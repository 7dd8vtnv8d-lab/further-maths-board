-- Adaptability loader. The script online is locked: only a personal key opens it.
-- loadstring(game:HttpGet(".../loader.lua"))("YOUR-KEY")
local KEY, MODE = ...
local BASE = "https://raw.githubusercontent.com/7dd8vtnv8d-lab/further-maths-board/adaptability/"
local FILE, MARK, KEYFILE, SELF = "Adaptability.lua", "Adaptability_version.txt", "Adaptability_key.txt", "Adaptability_loader.lua"
local canSave = type(writefile) == "function" and type(readfile) == "function" and type(isfile) == "function"
local band, bxor, rrot, rshift, lrot = bit32.band, bit32.bxor, bit32.rrotate, bit32.rshift, bit32.lrotate
local function get(name)
    local ok, body = pcall(function() return game:HttpGet(BASE .. name .. "?t=" .. os.time()) end)
    return ok and type(body) == "string" and body or nil
end
local function saved(name)
    local ok, body = pcall(function() return canSave and isfile(name) and readfile(name) or nil end)
    return ok and body or nil
end
local function save(name, text) if canSave then pcall(writefile, name, text) end end
-- LOCK BEGIN
local K = {}
do -- (the first 32 bits of the cube roots of the primes)
    local n, p = 0, 2
    while n < 64 do
        local prime = true
        for d = 2, math.floor(math.sqrt(p)) do if p % d == 0 then prime = false break end end
        if prime then n = n + 1 K[n] = math.floor((p ^ (1 / 3) % 1) * 4294967296) end
        p = p + 1
    end
end
local function sha256(s) -- -> 32 bytes
    local h = { 0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19 }
    local len = #s
    s = s .. "\128" .. ("\0"):rep((55 - len) % 64) .. string.pack(">I8", len * 8)
    local w = {}
    for at = 1, #s, 64 do
        for i = 1, 16 do w[i] = string.unpack(">I4", s, at + (i - 1) * 4) end
        for i = 17, 64 do
            local a, b = w[i - 15], w[i - 2]
            w[i] = (w[i - 16] + bxor(rrot(a, 7), rrot(a, 18), rshift(a, 3)) + w[i - 7] + bxor(rrot(b, 17), rrot(b, 19), rshift(b, 10))) % 4294967296
        end
        local a, b, c, d, e, f, g, q = table.unpack(h)
        for i = 1, 64 do
            local t1 = q + bxor(rrot(e, 6), rrot(e, 11), rrot(e, 25)) + bxor(band(e, f), band(bit32.bnot(e), g)) + K[i] + w[i]
            local t2 = bxor(rrot(a, 2), rrot(a, 13), rrot(a, 22)) + bxor(band(a, b), band(a, c), band(b, c))
            q, g, f, e, d, c, b, a = g, f, e, (d + t1) % 4294967296, c, b, a, (t1 + t2) % 4294967296
        end
        local n = { a, b, c, d, e, f, g, q }
        for i = 1, 8 do h[i] = (h[i] + n[i]) % 4294967296 end
    end
    return string.pack(">I4I4I4I4I4I4I4I4", table.unpack(h))
end
local function hex(s) return (s:gsub(".", function(c) return ("%02x"):format(c:byte()) end)) end
local function unhex(s) return (s:gsub("%x%x", function(c) return string.char(tonumber(c, 16)) end)) end
local function chacha(key, nonce, buf, len) -- ChaCha20, in place
    local k1, k2, k3, k4, k5, k6, k7, k8 = string.unpack("<I4I4I4I4I4I4I4I4", key)
    local n1, n2, n3 = string.unpack("<I4I4I4", nonce)
    local out = buffer.create(64)
    local at, count = 0, 0
    while at < len do
        local a0, a1, a2, a3, b0, b1, b2, b3 = 0x61707865, 0x3320646e, 0x79622d32, 0x6b206574, k1, k2, k3, k4
        local c0, c1, c2, c3, d0, d1, d2, d3 = k5, k6, k7, k8, count, n1, n2, n3
        for _ = 1, 10 do
            a0 = band(a0 + b0, 0xffffffff) d0 = lrot(bxor(d0, a0), 16) c0 = band(c0 + d0, 0xffffffff) b0 = lrot(bxor(b0, c0), 12)
            a0 = band(a0 + b0, 0xffffffff) d0 = lrot(bxor(d0, a0), 8) c0 = band(c0 + d0, 0xffffffff) b0 = lrot(bxor(b0, c0), 7)
            a1 = band(a1 + b1, 0xffffffff) d1 = lrot(bxor(d1, a1), 16) c1 = band(c1 + d1, 0xffffffff) b1 = lrot(bxor(b1, c1), 12)
            a1 = band(a1 + b1, 0xffffffff) d1 = lrot(bxor(d1, a1), 8) c1 = band(c1 + d1, 0xffffffff) b1 = lrot(bxor(b1, c1), 7)
            a2 = band(a2 + b2, 0xffffffff) d2 = lrot(bxor(d2, a2), 16) c2 = band(c2 + d2, 0xffffffff) b2 = lrot(bxor(b2, c2), 12)
            a2 = band(a2 + b2, 0xffffffff) d2 = lrot(bxor(d2, a2), 8) c2 = band(c2 + d2, 0xffffffff) b2 = lrot(bxor(b2, c2), 7)
            a3 = band(a3 + b3, 0xffffffff) d3 = lrot(bxor(d3, a3), 16) c3 = band(c3 + d3, 0xffffffff) b3 = lrot(bxor(b3, c3), 12)
            a3 = band(a3 + b3, 0xffffffff) d3 = lrot(bxor(d3, a3), 8) c3 = band(c3 + d3, 0xffffffff) b3 = lrot(bxor(b3, c3), 7)
            a0 = band(a0 + b1, 0xffffffff) d3 = lrot(bxor(d3, a0), 16) c2 = band(c2 + d3, 0xffffffff) b1 = lrot(bxor(b1, c2), 12)
            a0 = band(a0 + b1, 0xffffffff) d3 = lrot(bxor(d3, a0), 8) c2 = band(c2 + d3, 0xffffffff) b1 = lrot(bxor(b1, c2), 7)
            a1 = band(a1 + b2, 0xffffffff) d0 = lrot(bxor(d0, a1), 16) c3 = band(c3 + d0, 0xffffffff) b2 = lrot(bxor(b2, c3), 12)
            a1 = band(a1 + b2, 0xffffffff) d0 = lrot(bxor(d0, a1), 8) c3 = band(c3 + d0, 0xffffffff) b2 = lrot(bxor(b2, c3), 7)
            a2 = band(a2 + b3, 0xffffffff) d1 = lrot(bxor(d1, a2), 16) c0 = band(c0 + d1, 0xffffffff) b3 = lrot(bxor(b3, c0), 12)
            a2 = band(a2 + b3, 0xffffffff) d1 = lrot(bxor(d1, a2), 8) c0 = band(c0 + d1, 0xffffffff) b3 = lrot(bxor(b3, c0), 7)
            a3 = band(a3 + b0, 0xffffffff) d2 = lrot(bxor(d2, a3), 16) c1 = band(c1 + d2, 0xffffffff) b0 = lrot(bxor(b0, c1), 12)
            a3 = band(a3 + b0, 0xffffffff) d2 = lrot(bxor(d2, a3), 8) c1 = band(c1 + d2, 0xffffffff) b0 = lrot(bxor(b0, c1), 7)
        end
        local x = { a0 + 0x61707865, a1 + 0x3320646e, a2 + 0x79622d32, a3 + 0x6b206574, b0 + k1, b1 + k2, b2 + k3, b3 + k4, c0 + k5, c1 + k6, c2 + k7, c3 + k8, d0 + count, d1 + n1, d2 + n2, d3 + n3 }
        if at + 64 <= len then
            for i = 1, 16 do local o = at + i * 4 - 4 buffer.writeu32(buf, o, bxor(buffer.readu32(buf, o), band(x[i], 0xffffffff))) end
        else
            for i = 1, 16 do buffer.writeu32(out, i * 4 - 4, band(x[i], 0xffffffff)) end
            for i = 0, len - at - 1 do buffer.writeu8(buf, at + i, bxor(buffer.readu8(buf, at + i), buffer.readu8(out, i))) end
        end
        at, count = at + 64, count + 1
        if count % 4000 == 0 then task.wait() end -- (no freeze)
    end
end
local function inflate(src, n, size) -- raw deflate -> buffer
    local out, op, ip, bits, have = buffer.create(size), 0, 0, 0, 0
    local function need(k) while have < k do bits = bits + (ip < n and buffer.readu8(src, ip) or 0) * 2 ^ have ip = ip + 1 have = have + 8 end end
    local function take(k)
        if k == 0 then return 0 end
        need(k)
        local p = 2 ^ k
        local v = bits % p
        bits, have = (bits - v) / p, have - k
        return v
    end
    local function tree(lens) -- a table that answers 10 bits at once, longer ones step by step
        local count, first, code = {}, {}, 0
        for i = 0, 15 do count[i] = 0 end
        for i = 1, #lens do count[lens[i]] = count[lens[i]] + 1 end
        count[0] = 0
        for l = 1, 15 do code = (code + count[l - 1]) * 2 first[l] = code end
        local fast, long = table.create(1024, 0), {}
        for i = 1, #lens do
            local l = lens[i]
            if l > 0 then
                local c, r = first[l], 0
                first[l] = c + 1
                for b = 0, l - 1 do if band(c, 2 ^ b) ~= 0 then r = r + 2 ^ (l - 1 - b) end end
                if l <= 10 then for j = r, 1023, 2 ^ l do fast[j + 1] = (i - 1) * 16 + l end else long[r * 16 + l] = i - 1 end
            end
        end
        return { fast, long }
    end
    local function sym(t)
        need(15)
        local e = t[1][bits % 1024 + 1]
        if e ~= 0 then
            local l = e % 16
            local p = 2 ^ l
            bits, have = (bits - bits % p) / p, have - l
            return (e - l) / 16
        end
        for l = 11, 15 do
            local p = 2 ^ l
            local r = bits % p
            local v = t[2][r * 16 + l]
            if v then bits, have = (bits - r) / p, have - l return v end
        end
        error("broken file", 0)
    end
    local LB, LX, DB, DX = {}, {}, {}, {}
    do
        local b = 3
        for i = 0, 27 do LX[i] = i < 8 and 0 or i // 4 - 1 LB[i] = b b = b + 2 ^ LX[i] end
        LX[28], LB[28] = 0, 258
        b = 1
        for i = 0, 29 do DX[i] = i < 4 and 0 or i // 2 - 1 DB[i] = b b = b + 2 ^ DX[i] end
    end
    local ORDER = { 17, 18, 19, 1, 9, 8, 10, 7, 11, 6, 12, 5, 13, 4, 14, 3, 15, 2, 16 }
    local rounds = 0
    repeat
        local last, kind = take(1), take(2)
        if kind == 0 then
            take(have % 8)
            local l = take(16) take(16)
            for _ = 1, l do buffer.writeu8(out, op, take(8)) op = op + 1 end
        else
            local lt, dt
            if kind == 1 then
                local l, d = {}, {}
                for i = 1, 288 do l[i] = i <= 144 and 8 or i <= 256 and 9 or i <= 280 and 7 or 8 end
                for i = 1, 30 do d[i] = 5 end
                lt, dt = tree(l), tree(d)
            else
                local nl, nd, nc = take(5) + 257, take(5) + 1, take(4) + 4
                local c = table.create(19, 0)
                for i = 1, nc do c[ORDER[i]] = take(3) end
                local ct, l = tree(c), {}
                while #l < nl + nd do
                    local s = sym(ct)
                    if s < 16 then l[#l + 1] = s
                    else
                        local v, k = 0, nil
                        if s == 16 then v, k = l[#l], take(2) + 3 elseif s == 17 then k = take(3) + 3 else k = take(7) + 11 end
                        for _ = 1, k do l[#l + 1] = v end
                    end
                end
                lt, dt = tree(table.move(l, 1, nl, 1, {})), tree(table.move(l, nl + 1, nl + nd, 1, {}))
            end
            while true do
                local s = sym(lt)
                if s < 256 then buffer.writeu8(out, op, s) op = op + 1
                elseif s == 256 then break
                else
                    local l = LB[s - 257] + take(LX[s - 257])
                    local ds = sym(dt)
                    local d = DB[ds] + take(DX[ds])
                    if d >= l then buffer.copy(out, op, out, op - d, l) op = op + l
                    else for _ = 1, l do buffer.writeu8(out, op, buffer.readu8(out, op - d)) op = op + 1 end end
                end
            end
        end
        rounds = rounds + 1
        if rounds % 6 == 0 then task.wait() end
    until last == 1
    return op == size and out or nil
end
local function clean(k) return (tostring(k or ""):upper():gsub("[^%w]", "")) end
local function open(list, key) -- the list of locks -> the key to the script, or nil
    local id, wrap = hex(sha256("id:" .. key)):sub(1, 16), sha256("wrap:" .. key)
    for lock, body in list:gmatch("(%x+) (%x+)") do
        if lock == id and #body == 64 then
            local b = buffer.fromstring(unhex(body))
            chacha(wrap, unhex(id) .. "lock", b, 32)
            return buffer.tostring(b)
        end
    end
end
-- LOCK END
local function say(t) warn("[Adaptability] " .. t) pcall(function() game:GetService("StarterGui"):SetCore("SendNotification", { Title = "Adaptability", Text = t, Duration = 8 }) end) end
local function start(code)
    local run, why = loadstring(code)
    if run then run() return true end
    warn("[Adaptability] " .. tostring(why))
    return false
end
KEY = clean(KEY)
if KEY == "" then KEY = clean(saved(KEYFILE)) end
local quiet = MODE == "update" -- (called by the hub itself: only fetch, never start) -> new version or nil, why
local list = get("version.txt") or ""
local version, plain, size, nonce, check = list:match("^(%d+) (%d+) (%d+) (%x+) (%x+)")
local mine, mark = saved(FILE), saved(MARK)
if quiet and not version then return nil, "Couldn't reach the update page" end
local master = version and KEY ~= "" and open(list, KEY) or nil
if master and hex(sha256(master)):sub(1, 16) ~= check then master = nil end
if version and not master then
    if quiet then return nil, "This key doesn't open it (any more)" end
    say(KEY == "" and "A key is needed: put it in the last brackets of the line" or "This key doesn't work")
    return
end
if version then
    save(KEYFILE, KEY)
    if not (mine and mark == version .. " " .. plain and #mine == tonumber(plain)) then
        for _ = 1, 3 do
            local body = get("script.bin")
            if body and #body == tonumber(size) then
                local ok, code = pcall(function()
                    local b = buffer.fromstring(body)
                    chacha(master, unhex(nonce), b, #body)
                    local o = inflate(b, #body, tonumber(plain))
                    return o and buffer.tostring(o)
                end)
                local run = ok and code and loadstring(code)
                if run then
                    save(FILE, code)
                    save(MARK, version .. " " .. plain)
                    local me = get("loader.lua")
                    if me and me:find("LOCK END", 1, true) then save(SELF, me) end
                    if quiet then return tonumber(version) end
                    run()
                    return
                end
            end
            task.wait(1)
        end
        if quiet then return nil, "The new version didn't arrive whole: trying again later" end
    elseif quiet then return tonumber(version), "newest" end
end
if not (mine and start(mine)) then say("Couldn't be downloaded: check your internet and try again") end
