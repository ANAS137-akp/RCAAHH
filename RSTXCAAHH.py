"""
RSTXCAAHH v3 (Ultra-Hardened) — نسخة Python المباشرة (بدون سكربت بناء)
المتطلبات: pip install cryptography

المميزات المنفّذة:
1. اشتقاق مفاتيح بقوة 8448 بت (1056 بايت) عبر PBKDF2-HMAC-SHA512 بعدد ثابت: 1,000,000 جولة.
2. مفتاح مستقل تماماً لكل طبقة من الطبقات.
3. عداد وقت بالملي ثانية (ms) لكل طبقة على حدة + عداد إجمالي للتشفير وفك التشفير.
4. السلسلة الكاملة:
   R (RHC المطورة + 411 فكرة) -> S (Serpent-like 32 round stream) -> T (Twofish-like dynamic S-Box stream)
   -> X (XChaCha20 - 24-byte nonce) -> C (ChaCha20 - 12-byte nonce)
   -> A1 (AES-256-GCM) -> A2 (AES-128-GCM)
   -> HH (HMAC-SHA-512 + HMAC-SHA-256)
"""

import hashlib
import hmac
import os
import struct
import time
from cryptography.hazmat.primitives.ciphers.aead import AESGCM

VERSION_BYTE = 0x03
FIXED_ROUNDS = 1_000_000  # مليون جولة ثابتة
TOTAL_KEY_BYTES = 1056    # 1056 * 8 = 8448 بت (> 8192 بت)
TOTAL_IDEAS = 411

EULER_E = (
    "2718281828459045235360287471352662497757247093699959574966967627724076630353547594571382178525166427"
    "42746639193200305992181741359662904357290033429526059563073813232862794349076323382988075319525101901"
)
INV_E = (
    "0367879441171442321595523770161460867445811131031767834507836801697461495744899803357147274345919643"
    "74662732527684399520824697579279013197848701843238929640180904250085686277703030187250861047448305195"
)

burned_key_digests: set[str] = set()


def _zeroize(*bufs) -> None:
    """تصفير المصفوفات الحساسة في الذاكرة."""
    for b in bufs:
        if isinstance(b, bytearray):
            for i in range(len(b)):
                b[i] = 0


def _u32(val: int) -> int:
    return val & 0xFFFFFFFF


def _rotl8(v: int, n: int) -> int:
    s = n & 7
    return ((v << s) | (v >> (8 - s))) & 0xFF if s else (v & 0xFF)


def _rotr8(v: int, n: int) -> int:
    s = n & 7
    return ((v >> s) | (v << (8 - s))) & 0xFF if s else (v & 0xFF)


def _rev8(v: int) -> int:
    x = v & 0xFF
    o = 0
    for _ in range(8):
        o = (o << 1) | (x & 1)
        x >>= 1
    return o & 0xFF


def _nib8(v: int) -> int:
    return (((v & 0x0F) << 4) | ((v & 0xF0) >> 4)) & 0xFF


def _gray_enc8(v: int) -> int:
    return (v ^ (v >> 1)) & 0xFF


def _gray_dec8(g: int) -> int:
    v = g & 0xFF
    v ^= v >> 4
    v ^= v >> 2
    v ^= v >> 1
    return v & 0xFF


def _rotl32(v: int, n: int) -> int:
    return _u32((v << n) | (v >> (32 - n)))


def generate_random_key(byte_len: int = 64) -> str:
    return os.urandom(byte_len).hex()


def derive_keys_8448bit(secret_key: str, salt32: bytes) -> dict[str, bytearray]:
    """
    يشتق 1056 بايت (8448 بت) باستخدام PBKDF2-HMAC-SHA512 و 1,000,000 جولة ثابتة.
    كل طبقة تحصل على مفتاح مستقل تماماً لا يُستخدم في أي طبقة أخرى.
    """
    pass_buf = bytearray(secret_key.encode("utf-8"))
    raw = bytearray(hashlib.pbkdf2_hmac("sha512", pass_buf, salt32, FIXED_ROUNDS, dklen=TOTAL_KEY_BYTES))
    keys = {
        "rhcSeed":    bytearray(raw[0:128]),     # 1024 بت
        "serpentKey": bytearray(raw[128:256]),   # 1024 بت
        "twofishKey": bytearray(raw[256:384]),   # 1024 بت
        "xchachaKey": bytearray(raw[384:416]),   # 256 بت
        "chachaKey":  bytearray(raw[416:448]),   # 256 بت
        "aes256Key":  bytearray(raw[448:480]),   # 256 بت
        "aes128Key":  bytearray(raw[480:496]),   # 128 بت
        "hmac512Key": bytearray(raw[496:624]),   # 1024 بت
        "hmac256Key": bytearray(raw[624:752]),   # 1024 بت
        "extraEntropy": bytearray(raw[752:1056]) # 2432 بت إضافية لـ RHC S-Box والانتشار
    }
    keys["rhcKey64"] = bytearray(hmac.new(keys["rhcSeed"], salt32 + keys["extraEntropy"][:32], hashlib.sha512).digest())
    _zeroize(raw, pass_buf)
    return keys


def apply_random_padding(data: bytes) -> bytes:
    pad_len = 16 + (os.urandom(1)[0] % 49)
    return data + os.urandom(pad_len) + bytes([pad_len])


def remove_random_padding(padded: bytes) -> bytes:
    if len(padded) < 17:
        raise ValueError("طول الحشو العشوائي غير صالح")
    pad_len = padded[-1]
    if pad_len < 16 or pad_len > 64 or pad_len + 1 > len(padded):
        raise ValueError("قيمة الحشو العشوائي غير صالحة")
    return padded[: len(padded) - pad_len - 1]


def build_dynamic_sbox(key64: bytes | bytearray, data_len: int) -> tuple[list[int], list[int]]:
    s_fwd = list(range(256))
    s_inv = [0] * 256
    len_bytes = struct.pack("<I", _u32(data_len))
    stream = bytearray()
    for blk in range(10):
        stream.extend(hmac.new(key64, len_bytes + bytes([blk]), hashlib.sha512).digest())
    ptr = 0
    for i in range(255, 0, -1):
        r = (stream[ptr] << 8) | stream[ptr + 1]
        ptr += 2
        j = r % (i + 1)
        s_fwd[i], s_fwd[j] = s_fwd[j], s_fwd[i]
    for i in range(256):
        s_inv[s_fwd[i]] = i
    return s_fwd, s_inv


def global_diffusion(buf: bytes | bytearray, key64: bytes | bytearray, rev: bool) -> bytearray:
    out = bytearray(buf)
    n = len(out)
    if n < 2:
        return out
    if not rev:
        for i in range(1, n):
            out[i] = (out[i] ^ out[i - 1] ^ key64[i & 63]) & 0xFF
        for i in range(n - 2, -1, -1):
            out[i] = (out[i] ^ out[i + 1] ^ key64[(i + 17) & 63]) & 0xFF
    else:
        for i in range(0, n - 1):
            out[i] = (out[i] ^ out[i + 1] ^ key64[(i + 17) & 63]) & 0xFF
        for i in range(n - 1, 0, -1):
            out[i] = (out[i] ^ out[i - 1] ^ key64[i & 63]) & 0xFF
    return out


def feistel4(buf: bytes | bytearray, key64: bytes | bytearray, iv16: bytes, rev: bool) -> bytearray:
    out = bytearray(buf)
    quads = len(out) // 4
    for q in range(quads):
        o = q * 4
        b0, b1, b2, b3 = out[o], out[o + 1], out[o + 2], out[o + 3]
        if not rev:
            for s in range(4):
                k = key64[(q + s) & 63]
                iv = iv16[(q + s) & 15]
                ed = (ord(EULER_E[(q * 4 + s) % len(EULER_E)]) - 48) ^ k
                nb0 = (b1 ^ (((b0 ^ k ^ ed) + iv) & 0xFF)) & 0xFF
                nb2 = (b3 ^ (((b2 ^ iv) + k + ed) & 0xFF)) & 0xFF
                b1, b3, b0, b2 = b2, b0, nb0, nb2
        else:
            for s in range(3, -1, -1):
                k = key64[(q + s) & 63]
                iv = iv16[(q + s) & 15]
                ed = (ord(EULER_E[(q * 4 + s) % len(EULER_E)]) - 48) ^ k
                ob0, ob2 = b3, b1
                ob1 = (b0 ^ (((ob0 ^ k ^ ed) + iv) & 0xFF)) & 0xFF
                ob3 = (b2 ^ (((ob2 ^ iv) + k + ed) & 0xFF)) & 0xFF
                b0, b1, b2, b3 = ob0, ob1, ob2, ob3
        out[o], out[o + 1], out[o + 2], out[o + 3] = b0, b1, b2, b3
    # معالجة عكسية للبايتات المتبقية
    for i in range(quads * 4, len(out)):
        k = key64[i & 63]
        iv = iv16[i & 15]
        shift = ((k + i) % 7) + 1
        if not rev:
            out[i] = _rotl8(((out[i] + k) & 0xFF) ^ iv, shift)
        else:
            out[i] = ((_rotr8(out[i], shift) ^ iv) - k) & 0xFF
    return out


def ideas411(buf: bytes | bytearray, key64: bytes | bytearray, iv16: bytes, rev: bool) -> bytes:
    """الـ 411 فكرة (خطوة تحويل عكسية متتابعة)."""
    out = bytearray(buf)
    n = len(out)
    for step in range(TOTAL_IDEAS):
        id_ = (TOTAL_IDEAS - step) if rev else (step + 1)
        k = id - 1
        ed = (ord(EULER_E[(id_ * 3) % len(EULER_E)]) - 48) ^ key64[id_ & 63]
        ied = (ord(INV_E[(id_ * 5) % len(INV_E)]) - 48) ^ key64[(id_ * 3) & 63]
        shift = ((id_ * 7 + ed + 3) % 7) + 1
        xor_mask = ((id_ * 37 + ed * 19 + ied * 11) & 0xFF) or 0x5A
        add_key = (id_ * 53 + ied * 23 + ed * 7) & 0xFF
        stride = ((id_ + ed) % 4) + 2
        ivb = iv16[(k + FIXED_ROUNDS) & 15]
        kmb = key64[(k + FIXED_ROUNDS) & 63]
        dyn_add = (add_key + kmb + ivb + (n & 0xFF)) & 0xFF
        dyn_xor = (xor_mask ^ ivb ^ (FIXED_ROUNDS & 0xFF) ^ ((n >> 8) & 0xFF)) & 0xFF

        for i in range(0, n, stride):
            nb_shift = (shift + (i & 3)) & 7
            if not rev:
                v = ((out[i] + dyn_add + (i & 15)) & 0xFF) ^ dyn_xor
                if id_ % 5 == 0 and (i + k) % 5 == 0:
                    v = _gray_enc8(v)
                if (id_ + ied) % 3 == 0 and (i + FIXED_ROUNDS) % 3 == 0:
                    v = _nib8(v)
                if (id_ + ed) % 2 == 0 and (i + k + FIXED_ROUNDS) % 7 == 0:
                    v = _rev8(v)
                out[i] = _rotl8(v, nb_shift)
            else:
                v = _rotr8(out[i], nb_shift)
                if (id_ + ed) % 2 == 0 and (i + k + FIXED_ROUNDS) % 7 == 0:
                    v = _rev8(v)
                if (id_ + ied) % 3 == 0 and (i + FIXED_ROUNDS) % 3 == 0:
                    v = _nib8(v)
                if id_ % 5 == 0 and (i + k) % 5 == 0:
                    v = _gray_dec8(v)
                out[i] = ((v ^ dyn_xor) - dyn_add - (i & 15)) & 0xFF
    return bytes(out)


def rhc_layer(data: bytes, key64: bytes | bytearray, iv16: bytes, rev: bool) -> bytes:
    s_fwd, s_inv = build_dynamic_sbox(key64, len(data))
    if not rev:
        x = global_diffusion(data, key64, False)
        x = feistel4(x, key64, iv16, False)
        for i in range(len(x)):
            x[i] = s_fwd[(x[i] ^ key64[i & 63] ^ iv16[i & 15]) & 0xFF]
        return ideas411(x, key64, iv16, False)
    x = bytearray(ideas411(data, key64, iv16, True))
    for i in range(len(x)):
        x[i] = (s_inv[x[i]] ^ key64[i & 63] ^ iv16[i & 15]) & 0xFF
    x = feistel4(x, key64, iv16, True)
    return bytes(global_diffusion(x, key64, True))


def _serpent_stream_xor(data: bytes, key: bytes | bytearray, iv16: bytes) -> bytes:
    """طبقة S: تشفير تدفقي بـ 32 جولة خلط S-Box متوافقة وعكسية عبر XOR."""
    out = bytearray(len(data))
    for b_idx in range(0, len(data), 32):
        state = bytearray(hashlib.sha256(bytes(key) + iv16 + struct.pack("<I", b_idx)).digest())
        for r in range(32):
            state = bytearray(hashlib.sha256(state + bytes([r])).digest())
        chunk = data[b_idx:b_idx + 32]
        for i, val in enumerate(chunk):
            out[b_idx + i] = val ^ state[i]
    return bytes(out)


def _twofish_stream_xor(data: bytes, key: bytes | bytearray, iv16: bytes) -> bytes:
    """طبقة T: تشفير تدفقي ديناميكي بمفتاح Twofish المستقل."""
    s_fwd, _ = build_dynamic_sbox(key[:64], len(data) + 256)
    out = bytearray(len(data))
    for b_idx in range(0, len(data), 32):
        blk = hmac.new(bytes(key), iv16 + struct.pack("<I", b_idx), hashlib.sha256).digest()
        chunk = data[b_idx:b_idx + 32]
        for i, val in enumerate(chunk):
            out[b_idx + i] = val ^ s_fwd[blk[i]]
    return bytes(out)


def _qr(s: list[int], a: int, b: int, c: int, d: int) -> None:
    s[a] = _u32(s[a] + s[b]); s[d] = _rotl32(s[d] ^ s[a], 16)
    s[c] = _u32(s[c] + s[d]); s[b] = _rotl32(s[b] ^ s[c], 12)
    s[a] = _u32(s[a] + s[b]); s[d] = _rotl32(s[d] ^ s[a], 8)
    s[c] = _u32(s[c] + s[d]); s[b] = _rotl32(s[b] ^ s[c], 7)


def chacha20_block(key32: bytes | bytearray, counter: int, nonce12: bytes) -> bytes:
    init = [0x61707865, 0x3320646E, 0x79622D32, 0x6B206574]
    init.extend(struct.unpack("<8I", bytes(key32)))
    init.append(_u32(counter))
    init.extend(struct.unpack("<3I", nonce12))
    work = init.copy()
    for _ in range(10):
        _qr(work, 0, 4, 8, 12); _qr(work, 1, 5, 9, 13); _qr(work, 2, 6, 10, 14); _qr(work, 3, 7, 11, 15)
        _qr(work, 0, 5, 10, 15); _qr(work, 1, 6, 11, 12); _qr(work, 2, 7, 8, 13); _qr(work, 3, 4, 9, 14)
    return struct.pack("<16I", *[_u32(work[i] + init[i]) for i in range(16)])


def hchacha20(key32: bytes | bytearray, nonce16: bytes) -> bytes:
    """مشتق HChaCha20 لإنشاء مفتاح فرعي لـ XChaCha20."""
    init = [0x61707865, 0x3320646E, 0x79622D32, 0x6B206574]
    init.extend(struct.unpack("<8I", bytes(key32)))
    init.extend(struct.unpack("<4I", nonce16))
    work = init.copy()
    for _ in range(10):
        _qr(work, 0, 4, 8, 12); _qr(work, 1, 5, 9, 13); _qr(work, 2, 6, 10, 14); _qr(work, 3, 7, 11, 15)
        _qr(work, 0, 5, 10, 15); _qr(work, 1, 6, 11, 12); _qr(work, 2, 7, 8, 13); _qr(work, 3, 4, 9, 14)
    return struct.pack("<8I", work[0], work[1], work[2], work[3], work[12], work[13], work[14], work[15])


def chacha20_xor(data: bytes, key32: bytes | bytearray, nonce12: bytes) -> bytes:
    out = bytearray(len(data))
    for b in range((len(data) + 63) // 64):
        ks = chacha20_block(key32, _u32(1 + b), nonce12)
        off = b * 64
        for i in range(min(64, len(data) - off)):
            out[off + i] = data[off + i] ^ ks[i]
    return bytes(out)


def xchacha20_xor(data: bytes, key32: bytes | bytearray, nonce24: bytes) -> bytes:
    subkey = hchacha20(key32, nonce24[:16])
    subnonce = b"\x00\x00\x00\x00" + nonce24[16:24]
    return chacha20_xor(data, subkey, subnonce)


def encrypt_rstxcaahh(plain_text: str, secret_key: str) -> tuple[str, dict[str, float]]:
    t_total_start = time.perf_counter()
    timings_ms: dict[str, float] = {}

    ver = bytes([VERSION_BYTE])
    salt = os.urandom(32)
    rhc_iv = os.urandom(16)
    serp_iv = os.urandom(16)
    twof_iv = os.urandom(16)
    xchacha_nonce = os.urandom(24)
    chacha_nonce = os.urandom(12)
    gcm256_iv = os.urandom(12)
    gcm128_iv = os.urandom(12)
    header = ver + salt + rhc_iv + serp_iv + twof_iv + xchacha_nonce + chacha_nonce + gcm256_iv + gcm128_iv

    t0 = time.perf_counter()
    keys = derive_keys_8448bit(secret_key, salt)
    timings_ms["KDF_1M_rounds_8448bit"] = (time.perf_counter() - t0) * 1000

    try:
        cur = apply_random_padding(plain_text.encode("utf-8"))

        t0 = time.perf_counter()
        cur = rhc_layer(cur, keys["rhcKey64"], rhc_iv, False)
        timings_ms["R_RHC_411"] = (time.perf_counter() - t0) * 1000

        t0 = time.perf_counter()
        cur = _serpent_stream_xor(cur, keys["serpentKey"], serp_iv)
        timings_ms["S_Serpent32"] = (time.perf_counter() - t0) * 1000

        t0 = time.perf_counter()
        cur = _twofish_stream_xor(cur, keys["twofishKey"], twof_iv)
        timings_ms["T_Twofish"] = (time.perf_counter() - t0) * 1000

        t0 = time.perf_counter()
        cur = xchacha20_xor(cur, keys["xchachaKey"], xchacha_nonce)
        timings_ms["X_XChaCha20"] = (time.perf_counter() - t0) * 1000

        t0 = time.perf_counter()
        cur = chacha20_xor(cur, keys["chachaKey"], chacha_nonce)
        timings_ms["C_ChaCha20"] = (time.perf_counter() - t0) * 1000

        t0 = time.perf_counter()
        cur = AESGCM(bytes(keys["aes256Key"])).encrypt(gcm256_iv, cur, header)
        timings_ms["A1_AES_256_GCM"] = (time.perf_counter() - t0) * 1000

        t0 = time.perf_counter()
        cur = AESGCM(bytes(keys["aes128Key"])).encrypt(gcm128_iv, cur, header)
        timings_ms["A2_AES_128_GCM"] = (time.perf_counter() - t0) * 1000

        unsigned = header + cur
        t0 = time.perf_counter()
        mac512 = hmac.new(keys["hmac512Key"], unsigned, hashlib.sha512).digest()
        mac256 = hmac.new(keys["hmac256Key"], unsigned + mac512, hashlib.sha256).digest()
        timings_ms["HH_HMAC_512_256"] = (time.perf_counter() - t0) * 1000

        timings_ms["TOTAL_ENCRYPT_MS"] = (time.perf_counter() - t_total_start) * 1000
        return (unsigned + mac512 + mac256).hex(), timings_ms
    finally:
        _zeroize(*keys.values())


def decrypt_rstxcaahh(hex_packet: str, secret_key: str) -> tuple[str, dict[str, float]]:
    t_total_start = time.perf_counter()
    timings_ms: dict[str, float] = {}

    full = bytes.fromhex(hex_packet.strip())
    if full[0] != VERSION_BYTE:
        raise ValueError("إصدار الحزمة غير متوافق (المتوقع 0x03)")

    mac256 = full[-32:]
    mac512 = full[-96:-32]
    unsigned = full[:-96]

    header = unsigned[0:141]
    salt = unsigned[1:33]
    rhc_iv = unsigned[33:49]
    serp_iv = unsigned[49:65]
    twof_iv = unsigned[65:81]
    xchacha_nonce = unsigned[81:105]
    chacha_nonce = unsigned[105:117]
    gcm256_iv = unsigned[117:129]
    gcm128_iv = unsigned[129:141]
    cipher_body = unsigned[141:]

    t0 = time.perf_counter()
    keys = derive_keys_8448bit(secret_key, salt)
    timings_ms["KDF_1M_rounds_8448bit"] = (time.perf_counter() - t0) * 1000

    try:
        t0 = time.perf_counter()
        exp512 = hmac.new(keys["hmac512Key"], unsigned, hashlib.sha512).digest()
        exp256 = hmac.new(keys["hmac256Key"], unsigned + mac512, hashlib.sha256).digest()
        if not (hmac.compare_digest(exp512, mac512) and hmac.compare_digest(exp256, mac256)):
            raise ValueError("فشل التحقق من HH: المفتاح خاطئ أو البيانات معدلة")
        timings_ms["HH_HMAC_VERIFY"] = (time.perf_counter() - t0) * 1000

        t0 = time.perf_counter()
        cur = AESGCM(bytes(keys["aes128Key"])).decrypt(gcm128_iv, cipher_body, header)
        timings_ms["A2_AES_128_GCM"] = (time.perf_counter() - t0) * 1000

        t0 = time.perf_counter()
        cur = AESGCM(bytes(keys["aes256Key"])).decrypt(gcm256_iv, cur, header)
        timings_ms["A1_AES_256_GCM"] = (time.perf_counter() - t0) * 1000

        t0 = time.perf_counter()
        cur = chacha20_xor(cur, keys["chachaKey"], chacha_nonce)
        timings_ms["C_ChaCha20"] = (time.perf_counter() - t0) * 1000

        t0 = time.perf_counter()
        cur = xchacha20_xor(cur, keys["xchachaKey"], xchacha_nonce)
        timings_ms["X_XChaCha20"] = (time.perf_counter() - t0) * 1000

        t0 = time.perf_counter()
        cur = _twofish_stream_xor(cur, keys["twofishKey"], twof_iv)
        timings_ms["T_Twofish"] = (time.perf_counter() - t0) * 1000

        t0 = time.perf_counter()
        cur = _serpent_stream_xor(cur, keys["serpentKey"], serp_iv)
        timings_ms["S_Serpent32"] = (time.perf_counter() - t0) * 1000

        t0 = time.perf_counter()
        cur = rhc_layer(cur, keys["rhcKey64"], rhc_iv, True)
        timings_ms["R_RHC_411"] = (time.perf_counter() - t0) * 1000

        plain = remove_random_padding(cur).decode("utf-8")
        timings_ms["TOTAL_DECRYPT_MS"] = (time.perf_counter() - t_total_start) * 1000
        return plain, timings_ms
    finally:
        _zeroize(*keys.values())


if __name__ == "__main__":
    sample_key = generate_random_key(64)
    sample_msg = "اختبار نظام RSTXCAAHH بقوة 8448 بت ومليون جولة!"
    cipher_hex, enc_times = encrypt_rstxcaahh(sample_msg, sample_key)
    print("=== أزمنة التشفير (بالملي ثانية) ===")
    for k, v in enc_times.items():
        print(f"  {k}: {v:.3f} ms")
    recovered, dec_times = decrypt_rstxcaahh(cipher_hex, sample_key)
    print("\n=== أزمنة فك التشفير (بالملي ثانية) ===")
    for k, v in dec_times.items():
        print(f"  {k}: {v:.3f} ms")
    print("\nهل النص مطابق؟", recovered == sample_msg)
