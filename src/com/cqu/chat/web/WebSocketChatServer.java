package com.cqu.chat.web;

import java.io.BufferedInputStream;
import java.io.ByteArrayOutputStream;
import java.io.EOFException;
import java.io.File;
import java.io.IOException;
import java.io.OutputStream;
import java.net.InetAddress;
import java.net.ServerSocket;
import java.net.Socket;
import java.net.SocketException;
import java.net.SocketTimeoutException;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.security.MessageDigest;
import java.time.LocalTime;
import java.time.format.DateTimeFormatter;
import java.util.ArrayList;
import java.util.Base64;
import java.util.Collections;
import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.concurrent.ConcurrentHashMap;
import java.util.concurrent.CopyOnWriteArrayList;
import java.util.concurrent.ExecutorService;
import java.util.concurrent.Executors;
import java.util.concurrent.ScheduledExecutorService;
import java.util.concurrent.TimeUnit;
import java.util.concurrent.atomic.AtomicInteger;
import java.util.concurrent.atomic.AtomicLong;

/**
 * 纯 Java Socket (ServerSocket + Socket) 实现的 HTTP + RFC 6455 WebSocket 多人聊天服务器。
 * 零第三方依赖，单端口同时提供：
 * 1. 现代浏览器聊天前端页面 (/) 与服务端监控面板 (/monitor.html)；
 * 2. WebSocket 实时双向长连接（JSON 控制/文字帧 + 64KB 原始二进制分片帧）；
 * 3. 在线列表实时同步 + 心跳超时/断连自动剔除；
 * 4. 严格点对点私聊与群组定向转发（禁止全员广播冒充）。
 */
public class WebSocketChatServer {
    public static final int DEFAULT_PORT = 8080;
    private static final String WS_GUID = "258EAFA5-E914-47DA-95CA-C5AB0DC85B11";
    private static final long FILE_ACK_TIMEOUT_MS = 30_000L;
    private static final long HEARTBEAT_TIMEOUT_MS = 15_000L;
    private static final DateTimeFormatter LOG_FMT = DateTimeFormatter.ofPattern("HH:mm:ss");

    private static class TransferRoute {
        final WsSession sender;
        final Set<WsSession> recipients;
        final Set<WsSession> pending;
        final String scope;
        final String targetId;
        final String fileName;
        final boolean isImage;
        final long fileSize;
        final AtomicLong forwardedBytes = new AtomicLong();
        volatile long ackDeadline;

        TransferRoute(WsSession sender, Set<WsSession> recipients, String scope, String targetId,
                      String fileName, boolean isImage, long fileSize) {
            this.sender = sender;
            this.recipients = Set.copyOf(recipients);
            this.pending = ConcurrentHashMap.newKeySet();
            this.pending.addAll(recipients);
            this.scope = scope;
            this.targetId = targetId;
            this.fileName = fileName;
            this.isImage = isImage;
            this.fileSize = fileSize;
        }
    }

    private final int port;
    private final File webRoot;
    private final long startedAtMillis = System.currentTimeMillis();
    private final Map<String, WsSession> onlineClients = new ConcurrentHashMap<>();
    private final Set<WsSession> monitorSessions = ConcurrentHashMap.newKeySet();
    private final Map<String, GroupInfo> groups = new ConcurrentHashMap<>();
    private final Map<String, Long> emptyGroupSince = new ConcurrentHashMap<>();
    private final Map<String, TransferRoute> transferRoutes = new ConcurrentHashMap<>();
    private final List<String> recentLogs = new CopyOnWriteArrayList<>();
    private final AtomicInteger groupIdSeq = new AtomicInteger(1000);
    private final AtomicLong privateMsgCount = new AtomicLong(0);
    private final AtomicLong groupMsgCount = new AtomicLong(0);
    private final AtomicLong fileTransferCount = new AtomicLong(0);
    private final AtomicLong totalBytesForwarded = new AtomicLong(0);

    private ServerSocket serverSocket;
    private ExecutorService pool;
    private ScheduledExecutorService watchdog;
    private volatile boolean running = false;

    public WebSocketChatServer(int port, File webRoot) {
        this.port = port;
        this.webRoot = webRoot;
    }

    public void start() throws IOException {
        serverSocket = new ServerSocket(port);
        running = true;
        pool = Executors.newCachedThreadPool();
        watchdog = Executors.newSingleThreadScheduledExecutor();
        watchdog.scheduleAtFixedRate(this::checkTimeouts, 3, 3, TimeUnit.SECONDS);

        String localIp = "127.0.0.1";
        try {
            localIp = InetAddress.getLocalHost().getHostAddress();
        } catch (Exception ignored) {
        }
        log("WebSocket 聊天服务器已启动！监听端口: " + port);
        log("本机访问地址: http://localhost:" + port + "  |  局域网地址: http://" + localIp + ":" + port);
        log("服务端监控台: http://localhost:" + port + "/monitor.html");

        while (running) {
            try {
                Socket socket = serverSocket.accept();
                socket.setTcpNoDelay(true);
                pool.submit(() -> handleConnection(socket));
            } catch (SocketException e) {
                if (running) {
                    log("Accept 异常: " + e.getMessage());
                }
            }
        }
    }

    private void handleConnection(Socket socket) {
        try {
            socket.setSoTimeout(20_000);
            BufferedInputStream bis = new BufferedInputStream(socket.getInputStream(), 64 * 1024);
            String reqLine = readHttpLine(bis);
            if (reqLine == null || reqLine.isEmpty()) {
                socket.close();
                return;
            }

            Map<String, String> headers = new HashMap<>();
            String line;
            while ((line = readHttpLine(bis)) != null && !line.isEmpty()) {
                int colon = line.indexOf(':');
                if (colon > 0) {
                    headers.put(line.substring(0, colon).trim().toLowerCase(),
                            line.substring(colon + 1).trim());
                }
            }

            String[] parts = reqLine.split(" ");
            String path = parts.length >= 2 ? parts[1] : "/";
            int qIdx = path.indexOf('?');
            if (qIdx >= 0) {
                path = path.substring(0, qIdx);
            }

            // 判断是否为 WebSocket 升级请求
            String upgrade = headers.getOrDefault("upgrade", "");
            String wsKey = headers.get("sec-websocket-key");
            if ("websocket".equalsIgnoreCase(upgrade) && wsKey != null) {
                performWebSocketHandshake(socket.getOutputStream(), wsKey);
                handleWebSocketLoop(socket, bis, "/ws/monitor".equals(path));
                return;
            }

            // 否则提供静态前端页面 (HTML/CSS/JS)
            serveStaticFile(socket.getOutputStream(), path);
            socket.close();
        } catch (IOException ignored) {
            try {
                socket.close();
            } catch (IOException ignored2) {
            }
        }
    }

    private void performWebSocketHandshake(OutputStream out, String wsKey) throws IOException {
        try {
            MessageDigest sha1 = MessageDigest.getInstance("SHA-1");
            byte[] digest = sha1.digest((wsKey + WS_GUID).getBytes(StandardCharsets.UTF_8));
            String accept = Base64.getEncoder().encodeToString(digest);
            String resp = "HTTP/1.1 101 Switching Protocols\r\n"
                    + "Upgrade: websocket\r\n"
                    + "Connection: Upgrade\r\n"
                    + "Sec-WebSocket-Accept: " + accept + "\r\n\r\n";
            out.write(resp.getBytes(StandardCharsets.UTF_8));
            out.flush();
        } catch (Exception e) {
            throw new IOException("WebSocket 握手失败", e);
        }
    }

    private void serveStaticFile(OutputStream out, String path) throws IOException {
        if ("/".equals(path) || path.isEmpty()) {
            path = "/index.html";
        }
        if (path.contains("..")) {
            writeHttpResponse(out, "403 Forbidden", "text/plain; charset=utf-8", "Forbidden".getBytes(StandardCharsets.UTF_8));
            return;
        }
        File file = new File(webRoot, path.substring(1));
        if (!file.exists() || !file.isFile()) {
            writeHttpResponse(out, "404 Not Found", "text/plain; charset=utf-8", "Not Found".getBytes(StandardCharsets.UTF_8));
            return;
        }
        byte[] body = Files.readAllBytes(file.toPath());
        String contentType = "application/octet-stream";
        String lower = file.getName().toLowerCase();
        if (lower.endsWith(".html")) contentType = "text/html; charset=utf-8";
        else if (lower.endsWith(".css")) contentType = "text/css; charset=utf-8";
        else if (lower.endsWith(".js")) contentType = "application/javascript; charset=utf-8";
        else if (lower.endsWith(".png")) contentType = "image/png";
        else if (lower.endsWith(".svg")) contentType = "image/svg+xml";

        writeHttpResponse(out, "200 OK", contentType, body);
    }

    private void writeHttpResponse(OutputStream out, String status, String contentType, byte[] body) throws IOException {
        String header = "HTTP/1.1 " + status + "\r\n"
                + "Content-Type: " + contentType + "\r\n"
                + "Content-Length: " + body.length + "\r\n"
                + "Cache-Control: no-cache\r\n"
                + "Connection: close\r\n\r\n";
        out.write(header.getBytes(StandardCharsets.UTF_8));
        out.write(body);
        out.flush();
    }

    private void handleWebSocketLoop(Socket socket, BufferedInputStream bis, boolean isMonitor) {
        WsSession session;
        try {
            session = new WsSession(socket, bis);
            session.setMonitor(isMonitor);
        } catch (IOException e) {
            return;
        }

        if (isMonitor) {
            try {
                socket.setSoTimeout(0); // 监控台为只读推送连接，不设读超时
            } catch (SocketException ignored) {
            }
            monitorSessions.add(session);
            sendMonitorSnapshot(session);
        }

        try {
            while (running && !session.isClosed()) {
                WsSession.WsFrame frame = session.readFrame();
                session.touchActive();
                if (frame.opcode == WsSession.OP_CLOSE) {
                    break;
                } else if (frame.opcode == WsSession.OP_PING) {
                    session.sendPong(frame.payload);
                } else if (frame.opcode == WsSession.OP_TEXT) {
                    if (!isMonitor) {
                        handleTextMessage(session, frame.asText());
                    }
                } else if (frame.opcode == WsSession.OP_BINARY) {
                    if (!isMonitor) {
                        handleBinaryChunk(session, frame.payload);
                    }
                }
            }
        } catch (SocketTimeoutException e) {
            if (!isMonitor && session.getUsername() != null) {
                log("读超时（疑似断网），自动剔除: [" + session.getUsername() + "]");
            }
        } catch (EOFException | SocketException e) {
            if (!isMonitor && session.getUsername() != null) {
                log("连接断开: [" + session.getUsername() + "] (" + session.getRemoteAddress() + ")");
            }
        } catch (IOException e) {
            if (!isMonitor && session.getUsername() != null) {
                log("会话异常 [" + session.getUsername() + "]: " + e.getMessage());
            }
        } finally {
            cleanupSession(session);
        }
    }

    private void handleTextMessage(WsSession session, String json) throws IOException {
        Map<String, Object> msg = SimpleJson.parseObject(json);
        String type = str(msg.get("type"));

        if ("ping".equals(type)) {
            session.sendText("{\"type\":\"pong\",\"ts\":" + System.currentTimeMillis() + "}");
            broadcastMonitorState();
            return;
        }

        if ("login".equals(type)) {
            String name = str(msg.get("username")).trim();
            if (name.isEmpty() || name.length() > 24) {
                session.sendText(SimpleJson.obj("type", "login_resp", "ok", false, "message", "昵称长度需在 1~24 字符之间"));
                return;
            }
            session.setUsername(name);
            WsSession existing = onlineClients.putIfAbsent(name, session);
            if (existing != null) {
                session.setUsername(null);
                session.sendText(SimpleJson.obj("type", "login_resp", "ok", false, "message", "昵称 [" + name + "] 已在线，请换一个"));
                return;
            }
            session.sendText(SimpleJson.obj("type", "login_resp", "ok", true, "username", name, "message", "登录成功"));
            log("用户上线: [" + name + "] (" + session.getRemoteAddress() + ")");
            broadcastOnlineList();
            // 恢复该用户原本所属的群组（刷新或断网重连不掉群）
            for (GroupInfo g : groups.values()) {
                if (g.hasMember(name)) {
                    emptyGroupSince.remove(g.getGroupId());
                    String restoreJson = SimpleJson.obj(
                            "type", "group_created",
                            "groupId", g.getGroupId(),
                            "groupName", g.getGroupName(),
                            "creator", g.getCreator(),
                            "members", g.getMembersSnapshot(),
                            "restored", true
                    );
                    safeSendText(session, restoreJson);
                    notifyGroupUpdate(g, "用户 [" + name + "] 已重新上线", name);
                }
            }
            broadcastMonitorState();
            return;
        }

        String sender = session.getUsername();
        if (sender == null) {
            session.sendText(SimpleJson.obj("type", "error", "message", "请先登录"));
            return;
        }

        switch (type) {
            case "private_typing": {
                WsSession target = onlineClients.get(str(msg.get("to")));
                Object typing = msg.get("typing");
                if (target != null && target != session && !target.isClosed() && typing instanceof Boolean) {
                    safeSendText(target, SimpleJson.obj("type", "private_typing", "from", sender, "typing", typing));
                }
                break;
            }
            case "private_text": {
                String to = str(msg.get("to"));
                String text = str(msg.get("text"));
                String messageId = str(msg.get("messageId"));
                if (!messageId.matches("[a-zA-Z0-9_-]{1,64}")) messageId = "";
                WsSession target = onlineClients.get(to);
                if (target == null || target.isClosed()) {
                    sendPrivateResult(session, messageId, false, "用户 [" + to + "] 当前不在线");
                    break;
                }
                String outJson = SimpleJson.obj("type", "private_text", "from", sender, "to", to,
                        "text", text, "ts", System.currentTimeMillis());
                if (!safeSendText(target, outJson)) {
                    sendPrivateResult(session, messageId, false, "连接已断开，消息未能转发");
                    break;
                }
                privateMsgCount.incrementAndGet();
                sendPrivateResult(session, messageId, true, "");
                log("[私聊] " + sender + " -> " + to + " (" + text.length() + "字)"
                        + (messageId.isEmpty() ? "" : " | messageId=" + messageId));
                broadcastMonitorState();
                break;
            }
            case "group_create": {
                String groupName = str(msg.get("groupName")).trim();
                List<String> reqMembers = strList(msg.get("members"));
                if (groupName.isEmpty()) {
                    groupName = sender + "的讨论组";
                }
                List<String> validOthers = new ArrayList<>();
                for (String m : reqMembers) {
                    if (m != null && !m.equals(sender) && onlineClients.containsKey(m) && !validOthers.contains(m)) {
                        validOthers.add(m);
                    }
                }
                if (validOthers.size() < 2) {
                    session.sendText(SimpleJson.obj("type", "error", "message", "创建群组失败：必须选择至少 2 名其他在线用户！"));
                    return;
                }
                String groupId = "G" + groupIdSeq.incrementAndGet();
                GroupInfo group = new GroupInfo(groupId, groupName, sender, validOthers);
                groups.put(groupId, group);

                List<String> members = group.getMembersSnapshot();
                String outJson = SimpleJson.obj(
                        "type", "group_created",
                        "groupId", groupId,
                        "groupName", groupName,
                        "creator", sender,
                        "members", members
                );
                // 仅发送给群成员，严禁全员广播
                for (String member : members) {
                    WsSession t = onlineClients.get(member);
                    if (t != null) {
                        safeSendText(t, outJson);
                    }
                }
                log("[建群] " + groupId + " (" + groupName + ") 创建者=" + sender + " 成员=" + members);
                broadcastMonitorState();
                break;
            }
            case "group_text": {
                String groupId = str(msg.get("groupId"));
                String text = str(msg.get("text"));
                long ts = System.currentTimeMillis();
                GroupInfo group = groups.get(groupId);
                if (group == null || !group.hasMember(sender)) {
                    session.sendText(SimpleJson.obj("type", "error", "message", "群组不存在或您不在该群组中"));
                    return;
                }
                String outJson = SimpleJson.obj("type", "group_text", "groupId", groupId, "from", sender, "text", text, "ts", ts);
                for (String member : group.getMembersSnapshot()) {
                    if (!member.equals(sender)) {
                        WsSession t = onlineClients.get(member);
                        if (t != null) {
                            safeSendText(t, outJson);
                        }
                    }
                }
                groupMsgCount.incrementAndGet();
                log("[群聊:" + groupId + "] " + sender + " -> " + (group.size() - 1) + "人 (" + text.length() + "字)");
                broadcastMonitorState();
                break;
            }
            case "group_leave": {
                String groupId = str(msg.get("groupId"));
                GroupInfo group = groups.get(groupId);
                if (group != null && group.removeMember(sender)) {
                    for (Map.Entry<String, TransferRoute> entry : transferRoutes.entrySet()) {
                        TransferRoute route = entry.getValue();
                        if ("group".equals(route.scope) && groupId.equals(route.targetId)
                                && (route.sender == session || route.pending.contains(session))) {
                            cancelTransfer(entry.getKey(), route, "传输参与者已退出群组");
                        }
                    }
                    notifyGroupUpdate(group, "用户 [" + sender + "] 退出了群组");
                    if (group.size() == 0) {
                        groups.remove(groupId);
                    }
                    log("[退群] " + sender + " 退出群组 " + groupId);
                    broadcastMonitorState();
                }
                break;
            }
            case "file_meta": {
                String transferId = str(msg.get("transferId"));
                String scope = str(msg.get("scope"));
                String targetId = str(msg.get("targetId"));
                String fileName = str(msg.get("fileName"));
                long fileSize = num(msg.get("fileSize"));
                boolean isImage = bool(msg.get("isImage"));
                String mimeType = str(msg.get("mimeType"));
                int totalChunks = (int) num(msg.get("totalChunks"));
                long ts = System.currentTimeMillis();

                Set<WsSession> recipients = fileRecipients(session, scope, targetId);
                if (recipients.isEmpty()) {
                    sendFileCancel(session, transferId, "没有可接收文件的在线用户");
                    return;
                }
                TransferRoute route = new TransferRoute(session, recipients, scope, targetId, fileName, isImage, fileSize);
                if (transferRoutes.putIfAbsent(transferId, route) != null) {
                    sendFileCancel(session, transferId, "传输编号重复");
                    return;
                }
                if (session.isClosed()) {
                    cancelTransfer(transferId, route, "发送方已离线");
                    break;
                }
                String outJson = SimpleJson.obj(
                        "type", "file_meta",
                        "transferId", transferId,
                        "scope", scope,
                        "targetId", targetId,
                        "from", sender,
                        "fileName", fileName,
                        "fileSize", fileSize,
                        "isImage", isImage,
                        "mimeType", mimeType,
                        "totalChunks", totalChunks,
                        "ts", ts
                );
                for (WsSession recipient : route.recipients) {
                    if (transferRoutes.get(transferId) != route) break;
                    if (recipient.isClosed()) {
                        cancelTransfer(transferId, route, "接收方已离线");
                        break;
                    }
                    safeSendText(recipient, outJson);
                    // A disconnect can cancel the route while metadata is being written.
                    if (transferRoutes.get(transferId) != route) {
                        sendFileCancel(recipient, transferId, "传输已中止");
                    }
                }
                log("[" + (isImage ? "图片" : "文件") + "开始] " + sender + " -> " + scope + ":" + targetId
                        + " | " + fileName + " (" + fileSize + "B, " + totalChunks + "片)");
                broadcastMonitorState();
                break;
            }
            case "file_complete": {
                String transferId = str(msg.get("transferId"));
                TransferRoute route = transferRoutes.get(transferId);
                if (route == null || route.sender != session || route.ackDeadline != 0) break;
                route.ackDeadline = System.currentTimeMillis() + FILE_ACK_TIMEOUT_MS;
                String completion = SimpleJson.obj("type", "file_complete", "transferId", transferId);
                for (WsSession recipient : route.recipients) {
                    if (transferRoutes.get(transferId) != route) break;
                    if (recipient.isClosed()) {
                        cancelTransfer(transferId, route, "接收方已离线");
                        break;
                    }
                    safeSendText(recipient, completion);
                }
                break;
            }
            case "file_received": {
                String transferId = str(msg.get("transferId"));
                TransferRoute route = transferRoutes.get(transferId);
                if (route == null || route.ackDeadline == 0 || !route.pending.contains(session)) break;
                if (!bool(msg.get("ok"))) {
                    cancelTransfer(transferId, route, "接收方未收到完整文件");
                } else if (route.pending.remove(session) && route.pending.isEmpty()
                        && transferRoutes.remove(transferId, route)) {
                    safeSendText(route.sender, SimpleJson.obj("type", "file_delivered", "transferId", transferId));
                    fileTransferCount.incrementAndGet();
                    log("[接收已确认] " + route.sender.getUsername() + " | " + route.scope + ":" + route.targetId + " | " + route.fileName);
                    broadcastMonitorState();
                }
                break;
            }
            case "file_cancel": {
                String transferId = str(msg.get("transferId"));
                TransferRoute route = transferRoutes.get(transferId);
                if (route != null && route.sender == session) {
                    cancelTransfer(transferId, route, "发送方取消了传输");
                }
                break;
            }
            default:
                break;
        }
    }

    /**
     * 转发 64KB 原始二进制文件分片帧：
     * 帧载荷格式：[idLen: 2B BigEndian][transferId UTF-8][chunkIndex: 4B][rawBytes...]
     */
    private void handleBinaryChunk(WsSession session, byte[] payload) {
        String sender = session.getUsername();
        if (sender == null || payload.length < 6) {
            return;
        }
        int idLen = ((payload[0] & 0xFF) << 8) | (payload[1] & 0xFF);
        if (idLen <= 0 || 2 + idLen + 4 > payload.length) {
            return;
        }
        String transferId = new String(payload, 2, idLen, StandardCharsets.UTF_8);
        TransferRoute route = transferRoutes.get(transferId);
        if (route == null || route.sender != session || route.ackDeadline != 0) return;

        int chunkBytes = payload.length - (2 + idLen + 4);
        int forwarded = 0;
        for (WsSession recipient : route.recipients) {
            if (transferRoutes.get(transferId) != route) break;
            if (recipient.isClosed()) {
                cancelTransfer(transferId, route, "接收方已离线");
                break;
            }
            if (safeSendBinary(recipient, payload)) forwarded++;
        }
        if (forwarded > 0) {
            route.forwardedBytes.addAndGet(chunkBytes);
            totalBytesForwarded.addAndGet((long) chunkBytes * forwarded);
        }
    }

    private Set<WsSession> fileRecipients(WsSession sender, String scope, String targetId) {
        if ("private".equals(scope)) {
            WsSession recipient = onlineClients.get(targetId);
            return recipient == null || recipient.isClosed() ? Set.of() : Set.of(recipient);
        }
        GroupInfo group = "group".equals(scope) ? groups.get(targetId) : null;
        if (group == null || !group.hasMember(sender.getUsername())) return Set.of();

        Set<WsSession> recipients = new HashSet<>();
        for (String member : group.getMembersSnapshot()) {
            WsSession recipient = onlineClients.get(member);
            if (recipient != null && recipient != sender && !recipient.isClosed()) recipients.add(recipient);
        }
        return recipients;
    }

    private void sendFileCancel(WsSession session, String transferId, String reason) {
        if (!session.isClosed()) {
            safeSendText(session, SimpleJson.obj("type", "file_cancel", "transferId", transferId, "reason", reason));
        }
    }

    private void cancelTransfer(String transferId, TransferRoute route, String reason) {
        if (!transferRoutes.remove(transferId, route)) return;
        sendFileCancel(route.sender, transferId, reason);
        for (WsSession recipient : route.pending) {
            sendFileCancel(recipient, transferId, reason);
        }
        broadcastMonitorState();
    }

    private void checkTimeouts() {
        long now = System.currentTimeMillis();
        for (Map.Entry<String, TransferRoute> entry : transferRoutes.entrySet()) {
            TransferRoute route = entry.getValue();
            if (route.ackDeadline != 0 && now >= route.ackDeadline) {
                cancelTransfer(entry.getKey(), route, "等待接收确认超时");
            }
        }
        for (WsSession s : new ArrayList<>(onlineClients.values())) {
            if (now - s.getLastActiveTimeMillis() > HEARTBEAT_TIMEOUT_MS) {
                log("心跳超时，自动剔除离线用户: [" + s.getUsername() + "] (" + s.getRemoteAddress() + ")");
                s.closeQuietly();
                cleanupSession(s);
            }
        }
        // 自动清理全员离线超过 30 秒的僵尸群组（同时支持 30 秒内刷新页面不掉群）
        for (GroupInfo g : new ArrayList<>(groups.values())) {
            boolean anyOnline = false;
            for (String m : g.getMembersSnapshot()) {
                if (onlineClients.containsKey(m)) {
                    anyOnline = true;
                    break;
                }
            }
            if (anyOnline) {
                emptyGroupSince.remove(g.getGroupId());
            } else {
                long since = emptyGroupSince.computeIfAbsent(g.getGroupId(), k -> now);
                if (now - since > 30_000L) {
                    groups.remove(g.getGroupId());
                    emptyGroupSince.remove(g.getGroupId());
                    log("[群组清理] 群组 " + g.getGroupId() + " (" + g.getGroupName() + ") 全员离线超时，已自动释放");
                }
            }
        }
        broadcastMonitorState();
    }

    private void cleanupSession(WsSession session) {
        session.closeQuietly();
        if (session.isMonitor()) {
            monitorSessions.remove(session);
            return;
        }
        String username = session.getUsername();
        if (username != null && onlineClients.remove(username, session)) {
            log("用户下线并从在线列表移除: [" + username + "]");
            for (Map.Entry<String, TransferRoute> entry : transferRoutes.entrySet()) {
                TransferRoute route = entry.getValue();
                if (route.sender == session) {
                    cancelTransfer(entry.getKey(), route, "发送方已离线");
                } else if (route.pending.contains(session)) {
                    cancelTransfer(entry.getKey(), route, "接收方已离线");
                }
            }
            broadcastOnlineList();
            // 离线时仅从在线列表剔除并通知群内其他在线成员，保留群成员身份以便刷新/重连恢复；仅主动 group_leave 才移出群组
            for (GroupInfo g : new ArrayList<>(groups.values())) {
                if (g.hasMember(username)) {
                    notifyGroupUpdate(g, "用户 [" + username + "] 已离线", username);
                }
            }
            broadcastMonitorState();
        }
    }

    private void notifyGroupUpdate(GroupInfo group, String notice) {
        notifyGroupUpdate(group, notice, null);
    }

    private void notifyGroupUpdate(GroupInfo group, String notice, String excludeUser) {
        String outJson = SimpleJson.obj(
                "type", "group_update",
                "groupId", group.getGroupId(),
                "groupName", group.getGroupName(),
                "members", group.getMembersSnapshot(),
                "notice", notice
        );
        for (String member : group.getMembersSnapshot()) {
            if (excludeUser != null && excludeUser.equals(member)) {
                continue;
            }
            WsSession target = onlineClients.get(member);
            if (target != null) {
                safeSendText(target, outJson);
            }
        }
    }

    private void broadcastOnlineList() {
        List<String> users = new ArrayList<>(onlineClients.keySet());
        Collections.sort(users);
        String json = SimpleJson.obj("type", "online_list", "users", users);
        for (WsSession s : onlineClients.values()) {
            safeSendText(s, json);
        }
    }

    private void sendMonitorSnapshot(WsSession monitor) {
        safeSendText(monitor, buildMonitorStateJson());
        for (String line : recentLogs) {
            safeSendText(monitor, SimpleJson.obj("type", "monitor_log", "line", line));
        }
    }

    private void broadcastMonitorState() {
        if (monitorSessions.isEmpty()) return;
        String json = buildMonitorStateJson();
        for (WsSession m : monitorSessions) {
            safeSendText(m, json);
        }
    }

    private String buildMonitorStateJson() {
        long now = System.currentTimeMillis();
        List<Map<String, Object>> clientList = new ArrayList<>();
        for (WsSession s : onlineClients.values()) {
            Map<String, Object> item = new HashMap<>();
            item.put("username", s.getUsername());
            item.put("address", s.getRemoteAddress());
            item.put("loginTime", s.getLoginTimeText());
            item.put("lastActive", s.getLastActiveTimeText());
            item.put("idleMs", Math.max(0L, now - s.getLastActiveTimeMillis()));
            clientList.add(item);
        }
        List<Map<String, Object>> groupList = new ArrayList<>();
        for (GroupInfo g : groups.values()) {
            List<String> allMembers = g.getMembersSnapshot();
            List<String> onlineMembers = new ArrayList<>();
            for (String m : allMembers) {
                if (onlineClients.containsKey(m)) {
                    onlineMembers.add(m);
                }
            }
            Map<String, Object> item = new HashMap<>();
            item.put("groupId", g.getGroupId());
            item.put("groupName", g.getGroupName());
            item.put("creator", g.getCreator());
            item.put("members", allMembers);
            item.put("onlineMembers", onlineMembers);
            groupList.add(item);
        }
        List<Map<String, Object>> transferList = new ArrayList<>();
        for (Map.Entry<String, TransferRoute> e : transferRoutes.entrySet()) {
            TransferRoute tr = e.getValue();
            Map<String, Object> item = new HashMap<>();
            item.put("transferId", e.getKey());
            item.put("sender", tr.sender.getUsername());
            item.put("scope", tr.scope);
            item.put("targetId", tr.targetId);
            item.put("fileName", tr.fileName);
            item.put("isImage", tr.isImage);
            item.put("fileSize", tr.fileSize);
            item.put("forwardedBytes", tr.forwardedBytes.get());
            transferList.add(item);
        }
        Runtime rt = Runtime.getRuntime();
        long memUsedMB = (rt.totalMemory() - rt.freeMemory()) / (1024 * 1024);
        long memMaxMB = rt.maxMemory() / (1024 * 1024);
        return SimpleJson.obj(
                "type", "monitor_state",
                "port", port,
                "startedAt", startedAtMillis,
                "heartbeatTimeoutSec", HEARTBEAT_TIMEOUT_MS / 1000L,
                "monitorCount", monitorSessions.size(),
                "privateMsgCount", privateMsgCount.get(),
                "groupMsgCount", groupMsgCount.get(),
                "fileTransferCount", fileTransferCount.get(),
                "totalBytesForwarded", totalBytesForwarded.get(),
                "memoryUsedMB", memUsedMB,
                "memoryMaxMB", memMaxMB,
                "clients", clientList,
                "groups", groupList,
                "activeTransfers", transferList
        );
    }

    private void log(String message) {
        String line = "[" + LocalTime.now().format(LOG_FMT) + "] " + message;
        System.out.println(line);
        recentLogs.add(line);
        if (recentLogs.size() > 200) {
            recentLogs.remove(0);
        }
        if (!monitorSessions.isEmpty()) {
            String json = SimpleJson.obj("type", "monitor_log", "line", line);
            for (WsSession m : monitorSessions) {
                safeSendText(m, json);
            }
        }
    }

    private void sendPrivateResult(WsSession session, String messageId, boolean ok, String reason) {
        if (!messageId.isEmpty()) {
            safeSendText(session, SimpleJson.obj("type", "private_text_result", "messageId", messageId,
                    "ok", ok, "reason", reason));
        } else if (!ok) {
            safeSendText(session, SimpleJson.obj("type", "error", "message", reason));
        }
    }

    private boolean safeSendText(WsSession s, String json) {
        try {
            s.sendText(json);
            return true;
        } catch (IOException e) {
            cleanupSession(s);
            return false;
        }
    }

    private boolean safeSendBinary(WsSession s, byte[] data) {
        try {
            s.sendBinary(data);
            return true;
        } catch (IOException e) {
            cleanupSession(s);
            return false;
        }
    }

    private static String readHttpLine(BufferedInputStream bis) throws IOException {
        ByteArrayOutputStream baos = new ByteArrayOutputStream();
        int prev = -1;
        int cur;
        while ((cur = bis.read()) != -1) {
            if (cur == '\n') {
                byte[] bytes = baos.toByteArray();
                int len = (prev == '\r' && bytes.length > 0) ? bytes.length - 1 : bytes.length;
                return new String(bytes, 0, len, StandardCharsets.UTF_8);
            }
            baos.write(cur);
            prev = cur;
        }
        return baos.size() > 0 ? baos.toString(StandardCharsets.UTF_8) : null;
    }

    private static String str(Object o) {
        return o == null ? "" : String.valueOf(o);
    }

    private static long num(Object o) {
        if (o instanceof Number) return ((Number) o).longValue();
        try {
            return Long.parseLong(str(o));
        } catch (Exception e) {
            return 0L;
        }
    }

    private static boolean bool(Object o) {
        if (o instanceof Boolean) return (Boolean) o;
        return "true".equalsIgnoreCase(str(o));
    }

    @SuppressWarnings("unchecked")
    private static List<String> strList(Object o) {
        List<String> res = new ArrayList<>();
        if (o instanceof List) {
            for (Object item : (List<Object>) o) {
                if (item != null) res.add(String.valueOf(item));
            }
        }
        return res;
    }

    public static void main(String[] args) throws Exception {
        int port = DEFAULT_PORT;
        String envPort = System.getenv("PORT");
        if (args.length > 0) {
            port = Integer.parseInt(args[0]);
        } else if (envPort != null && !envPort.trim().isEmpty()) {
            port = Integer.parseInt(envPort.trim());
        }
        File webRoot = new File(args.length > 1 ? args[1] : "web");
        if (!webRoot.exists()) {
            webRoot = new File("MultiUserChatSystem/web");
        }
        new WebSocketChatServer(port, webRoot).start();
    }
}
