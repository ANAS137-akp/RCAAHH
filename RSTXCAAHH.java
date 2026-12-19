import javax.crypto.Cipher;
import javax.crypto.Mac;
import javax.crypto.SecretKeyFactory;
import javax.crypto.spec.GCMParameterSpec;
import javax.crypto.spec.PBEKeySpec;
import javax.crypto.spec.SecretKeySpec;
import java.nio.ByteBuffer;
import java.nio.ByteOrder;
import java.nio.charset.StandardCharsets;
import java.security.MessageDigest;
import java.security.SecureRandom;
import java.util.Arrays;
import java.util.LinkedHashMap;
import java.util.Map;

public class RSTXCAAHH {
    public static final byte VERSION_BYTE = 0x03;
    public static final int FIXED_ROUNDS = 1_000_000;
    public static final int TOTAL_KEY_BYTES = 1056; // 8448 bit
    public static final int TOTAL_IDEAS = 411;

    private static final String EULER_E =
            "2718281828459045235360287471352662497757247093699959574966967627724076630353547594571382178525166427" +
            "42746639193200305992181741359662904357290033429526059563073813232862794349076323382988075319525101901";
    private static final String INV_E =
            "0367879441171442321595523770161460867445811131031767834507836801697461495744899803357147274345919643" +
            "74662732527684399520824697579279013197848701843238929640180904250085686277703030187250861047448305195";

    private static final SecureRandom RNG = new SecureRandom();

    private static int rotl8(int v, int n) {
        int s = n & 7;
        v &= 0xFF;
        return s == 0 ? v : ((v << s) | (v >>> (8 - s))) & 0xFF;
    }

    private static int rotr8(int v, int n) {
        int s = n & 7;
        v &= 0xFF;
        return s == 0 ? v : ((v >>> s) | (v << (8 - s))) & 0xFF;
    }

    private static int rev8(int v) {
        int x = v & 0xFF, o = 0;
        for (int i = 0; i < 8; i++) { o = (o << 1) | (x & 1); x >>>= 1; }
        return o & 0xFF;
    }

    private static int nib8(int v) { return (((v & 0x0F) << 4) | ((v & 0xF0) >>> 4)) & 0xFF; }
    private static int grayEnc8(int v) { return ((v & 0xFF) ^ ((v & 0xFF) >>> 1)) & 0xFF; }
    private static int grayDec8(int g) {
        int v = g & 0xFF;
        v ^= v >>> 4; v ^= v >>> 2; v ^= v >>> 1;
        return v & 0xFF;
    }
    private static int rotl32(int v, int n) { return (v << n) | (v >>> (32 - n)); }

    private static byte[] randomBytes(int len) {
        byte[] b = new byte[len];
        RNG.nextBytes(b);
        return b;
    }

    public static String generateRandomKey(int byteLen) {
        return toHex(randomBytes(byteLen));
    }

    private static byte[] concat(byte[]... arrays) {
        int total = 0;
        for (byte[] a : arrays) total += a.length;
        byte[] out = new byte[total];
        int off = 0;
        for (byte[] a : arrays) { System.arraycopy(a, 0, out, off, a.length); off += a.length; }
        return out;
    }

    private static byte[] hmac(String alg, byte[] key, byte[] data) throws Exception {
        Mac mac = Mac.getInstance(alg);
        mac.init(new SecretKeySpec(key, alg));
        return mac.doFinal(data);
    }

    private static byte[] sha256(byte[] data) throws Exception {
        return MessageDigest.getInstance("SHA-256").digest(data);
    }

    private static Map<String, byte[]> deriveKeys8448bit(String secretKey, byte[] salt32) throws Exception {
        PBEKeySpec spec = new PBEKeySpec(secretKey.toCharArray(), salt32, FIXED_ROUNDS, TOTAL_KEY_BYTES * 8);
        SecretKeyFactory skf = SecretKeyFactory.getInstance("PBKDF2WithHmacSHA512");
        byte[] raw = skf.generateSecret(spec).getEncoded();
        spec.clearPassword();

        Map<String, byte[]> keys = new LinkedHashMap<>();
        keys.put("rhcSeed",      Arrays.copyOfRange(raw, 0, 128));
        keys.put("serpentKey",   Arrays.copyOfRange(raw, 128, 256));
        keys.put("twofishKey",   Arrays.copyOfRange(raw, 256, 384));
        keys.put("xchachaKey",   Arrays.copyOfRange(raw, 384, 416));
        keys.put("chachaKey",    Arrays.copyOfRange(raw, 416, 448));
        keys.put("aes256Key",    Arrays.copyOfRange(raw, 448, 480));
        keys.put("aes128Key",    Arrays.copyOfRange(raw, 480, 496));
        keys.put("hmac512Key",   Arrays.copyOfRange(raw, 496, 624));
        keys.put("hmac256Key",   Arrays.copyOfRange(raw, 624, 752));
        keys.put("extraEntropy", Arrays.copyOfRange(raw, 752, 1056));
        byte[] rhcInput = concat(salt32, Arrays.copyOfRange(keys.get("extraEntropy"), 0, 32));
        keys.put("rhcKey64", hmac("HmacSHA512", keys.get("rhcSeed"), rhcInput));
        Arrays.fill(raw, (byte) 0);
        return keys;
    }

    private static byte[] applyRandomPadding(byte[] data) {
        int padLen = 16 + (RNG.nextInt(49));
        byte[] pad = randomBytes(padLen);
        return concat(data, pad, new byte[]{(byte) padLen});
    }

    private static byte[] removeRandomPadding(byte[] padded) {
        if (padded.length < 17) throw new IllegalArgumentException("طول الحشو غير صالح");
        int padLen = padded[padded.length - 1] & 0xFF;
        if (padLen < 16 || padLen > 64 || padLen + 1 > padded.length) throw new IllegalArgumentException("قيمة الحشو غير صالحة");
        return Arrays.copyOf(padded, padded.length - padLen - 1);
    }

    private static int[][] buildDynamicSbox(byte[] key64, int dataLen) throws Exception {
        int[] sFwd = new int[256];
        int[] sInv = new int[256];
        for (int i = 0; i < 256; i++) sFwd[i] = i;
        byte[] lenBytes = ByteBuffer.allocate(4).order(ByteOrder.LITTLE_ENDIAN).putInt(dataLen).array();
        byte[] stream = new byte[640];
        for (int blk = 0; blk < 10; blk++) {
            byte[] h = hmac("HmacSHA512", key64, concat(lenBytes, new byte[]{(byte) blk}));
            System.arraycopy(h, 0, stream, blk * 64, 64);
        }
        int ptr = 0;
        for (int i = 255; i > 0; i--) {
            int r = ((stream[ptr] & 0xFF) << 8) | (stream[ptr + 1] & 0xFF);
            ptr += 2;
            int j = r % (i + 1);
            int tmp = sFwd[i]; sFwd[i] = sFwd[j]; sFwd[j] = tmp;
        }
        for (int i = 0; i < 256; i++) sInv[sFwd[i]] = i;
        return new int[][]{sFwd, sInv};
    }

    private static byte[] globalDiffusion(byte[] buf, byte[] key64, boolean rev) {
        byte[] out = Arrays.copyOf(buf, buf.length);
        int n = out.length;
        if (n < 2) return out;
        if (!rev) {
            for (int i = 1; i < n; i++) out[i] = (byte) ((out[i] ^ out[i - 1] ^ key64[i & 63]) & 0xFF);
            for (int i = n - 2; i >= 0; i--) out[i] = (byte) ((out[i] ^ out[i + 1] ^ key64[(i + 17) & 63]) & 0xFF);
        } else {
            for (int i = 0; i < n - 1; i++) out[i] = (byte) ((out[i] ^ out[i + 1] ^ key64[(i + 17) & 63]) & 0xFF);
            for (int i = n - 1; i > 0; i--) out[i] = (byte) ((out[i] ^ out[i - 1] ^ key64[i & 63]) & 0xFF);
        }
        return out;
    }

    private static byte[] feistel4(byte[] buf, byte[] key64, byte[] iv16, boolean rev) {
        byte[] out = Arrays.copyOf(buf, buf.length);
        int quads = out.length / 4;
        for (int q = 0; q < quads; q++) {
            int o = q * 4;
            int b0 = out[o] & 0xFF, b1 = out[o + 1] & 0xFF, b2 = out[o + 2] & 0xFF, b3 = out[o + 3] & 0xFF;
            if (!rev) {
                for (int s = 0; s < 4; s++) {
                    int k = key64[(q + s) & 63] & 0xFF;
                    int iv = iv16[(q + s) & 15] & 0xFF;
                    int ed = (EULER_E.charAt((q * 4 + s) % EULER_E.length()) - '0') ^ k;
                    int nb0 = (b1 ^ (((b0 ^ k ^ ed) + iv) & 0xFF)) & 0xFF;
                    int nb2 = (b3 ^ (((b2 ^ iv) + k + ed) & 0xFF)) & 0xFF;
                    b1 = b2; b3 = b0; b0 = nb0; b2 = nb2;
                }
            } else {
                for (int s = 3; s >= 0; s--) {
                    int k = key64[(q + s) & 63] & 0xFF;
                    int iv = iv16[(q + s) & 15] & 0xFF;
                    int ed = (EULER_E.charAt((q * 4 + s) % EULER_E.length()) - '0') ^ k;
                    int ob0 = b3, ob2 = b1;
                    int ob1 = (b0 ^ (((ob0 ^ k ^ ed) + iv) & 0xFF)) & 0xFF;
                    int ob3 = (b2 ^ (((ob2 ^ iv) + k + ed) & 0xFF)) & 0xFF;
                    b0 = ob0; b1 = ob1; b2 = ob2; b3 = ob3;
                }
            }
            out[o] = (byte) b0; out[o + 1] = (byte) b1; out[o + 2] = (byte) b2; out[o + 3] = (byte) b3;
        }
        for (int i = quads * 4; i < out.length; i++) {
            int k = key64[i & 63] & 0xFF;
            int iv = iv16[i & 15] & 0xFF;
            int shift = ((k + i) % 7) + 1;
            if (!rev) out[i] = (byte) rotl8((((out[i] & 0xFF) + k) & 0xFF) ^ iv, shift);
            else out[i] = (byte) (((rotr8(out[i] & 0xFF, shift) ^ iv) - k) & 0xFF);
        }
        return out;
    }

    private static byte[] ideas411(byte[] buf, byte[] key64, byte[] iv16, boolean rev) {
        byte[] out = Arrays.copyOf(buf, buf.length);
        int n = out.length;
        for (int step = 0; step < TOTAL_IDEAS; step++) {
            int id = rev ? (TOTAL_IDEAS - step) : (step + 1);
            int k = id - 1;
            int ed = (EULER_E.charAt((id * 3) % EULER_E.length()) - '0') ^ (key64[id & 63] & 0xFF);
            int ied = (INV_E.charAt((id * 5) % INV_E.length()) - '0') ^ (key64[(id * 3) & 63] & 0xFF);
            int shift = ((id * 7 + ed + 3) % 7) + 1;
            int xorMask = ((id * 37 + ed * 19 + ied * 11) & 0xFF);
            if (xorMask == 0) xorMask = 0x5A;
            int addKey = (id * 53 + ied * 23 + ed * 7) & 0xFF;
            int stride = ((id + ed) % 4) + 2;
            int ivb = iv16[(k + FIXED_ROUNDS) & 15] & 0xFF;
            int kmb = key64[(k + FIXED_ROUNDS) & 63] & 0xFF;
            int dynAdd = (addKey + kmb + ivb + (n & 0xFF)) & 0xFF;
            int dynXor = (xorMask ^ ivb ^ (FIXED_ROUNDS & 0xFF) ^ ((n >>> 8) & 0xFF)) & 0xFF;

            for (int i = 0; i < n; i += stride) {
                int nbShift = (shift + (i & 3)) & 7;
                if (!rev) {
                    int v = (((out[i] & 0xFF) + dynAdd + (i & 15)) & 0xFF) ^ dynXor;
                    if (id % 5 == 0 && (i + k) % 5 == 0) v = grayEnc8(v);
                    if ((id + ied) % 3 == 0 && (i + FIXED_ROUNDS) % 3 == 0) v = nib8(v);
                    if ((id + ed) % 2 == 0 && (i + k + FIXED_ROUNDS) % 7 == 0) v = rev8(v);
                    out[i] = (byte) rotl8(v, nbShift);
                } else {
                    int v = rotr8(out[i] & 0xFF, nbShift);
                    if ((id + ed) % 2 == 0 && (i + k + FIXED_ROUNDS) % 7 == 0) v = rev8(v);
                    if ((id + ied) % 3 == 0 && (i + FIXED_ROUNDS) % 3 == 0) v = nib8(v);
                    if (id % 5 == 0 && (i + k) % 5 == 0) v = grayDec8(v);
                    out[i] = (byte) (((v ^ dynXor) - dynAdd - (i & 15)) & 0xFF);
                }
            }
        }
        return out;
    }

    private static byte[] rhcLayer(byte[] data, byte[] key64, byte[] iv16, boolean rev) throws Exception {
        int[][] sboxes = buildDynamicSbox(key64, data.length);
        int[] sFwd = sboxes[0], sInv = sboxes[1];
        if (!rev) {
            byte[] x = globalDiffusion(data, key64, false);
            x = feistel4(x, key64, iv16, false);
            for (int i = 0; i < x.length; i++) x[i] = (byte) sFwd[((x[i] & 0xFF) ^ (key64[i & 63] & 0xFF) ^ (iv16[i & 15] & 0xFF)) & 0xFF];
            return ideas411(x, key64, iv16, false);
        }
        byte[] x = ideas411(data, key64, iv16, true);
        for (int i = 0; i < x.length; i++) x[i] = (byte) ((sInv[x[i] & 0xFF] ^ (key64[i & 63] & 0xFF) ^ (iv16[i & 15] & 0xFF)) & 0xFF);
        x = feistel4(x, key64, iv16, true);
        return globalDiffusion(x, key64, true);
    }

    private static byte[] serpentStreamXor(byte[] data, byte[] key, byte[] iv16) throws Exception {
        byte[] out = new byte[data.length];
        for (int bIdx = 0; bIdx < data.length; bIdx += 32) {
            byte[] idx = ByteBuffer.allocate(4).order(ByteOrder.LITTLE_ENDIAN).putInt(bIdx).array();
            byte[] state = sha256(concat(key, iv16, idx));
            for (int r = 0; r < 32; r++) state = sha256(concat(state, new byte[]{(byte) r}));
            int limit = Math.min(32, data.length - bIdx);
            for (int i = 0; i < limit; i++) out[bIdx + i] = (byte) (data[bIdx + i] ^ state[i]);
        }
        return out;
    }

    private static byte[] twofishStreamXor(byte[] data, byte[] key, byte[] iv16) throws Exception {
        int[] sFwd = buildDynamicSbox(Arrays.copyOf(key, 64), data.length + 256)[0];
        byte[] out = new byte[data.length];
        for (int bIdx = 0; bIdx < data.length; bIdx += 32) {
            byte[] idx = ByteBuffer.allocate(4).order(ByteOrder.LITTLE_ENDIAN).putInt(bIdx).array();
            byte[] blk = hmac("HmacSHA256", key, concat(iv16, idx));
            int limit = Math.min(32, data.length - bIdx);
            for (int i = 0; i < limit; i++) out[bIdx + i] = (byte) (data[bIdx + i] ^ sFwd[blk[i] & 0xFF]);
        }
        return out;
    }

    private static void qr(int[] s, int a, int b, int c, int d) {
        s[a] += s[b]; s[d] = rotl32(s[d] ^ s[a], 16);
        s[c] += s[d]; s[b] = rotl32(s[b] ^ s[c], 12);
        s[a] += s[b]; s[d] = rotl32(s[d] ^ s[a], 8);
        s[c] += s[d]; s[b] = rotl32(s[b] ^ s[c], 7);
    }

    private static byte[] chacha20Block(byte[] key32, int counter, byte[] nonce12) {
        ByteBuffer kbb = ByteBuffer.wrap(key32).order(ByteOrder.LITTLE_ENDIAN);
        ByteBuffer nbb = ByteBuffer.wrap(nonce12).order(ByteOrder.LITTLE_ENDIAN);
        int[] init = new int[]{
                0x61707865, 0x3320646E, 0x79622D32, 0x6B206574,
                kbb.getInt(), kbb.getInt(), kbb.getInt(), kbb.getInt(),
                kbb.getInt(), kbb.getInt(), kbb.getInt(), kbb.getInt(),
                counter, nbb.getInt(), nbb.getInt(), nbb.getInt()
        };
        int[] work = Arrays.copyOf(init, 16);
        for (int i = 0; i < 10; i++) {
            qr(work, 0, 4, 8, 12); qr(work, 1, 5, 9, 13); qr(work, 2, 6, 10, 14); qr(work, 3, 7, 11, 15);
            qr(work, 0, 5, 10, 15); qr(work, 1, 6, 11, 12); qr(work, 2, 7, 8, 13); qr(work, 3, 4, 9, 14);
        }
        ByteBuffer out = ByteBuffer.allocate(64).order(ByteOrder.LITTLE_ENDIAN);
        for (int i = 0; i < 16; i++) out.putInt(work[i] + init[i]);
        return out.array();
    }

    private static byte[] hchacha20(byte[] key32, byte[] nonce16) {
        ByteBuffer kbb = ByteBuffer.wrap(key32).order(ByteOrder.LITTLE_ENDIAN);
        ByteBuffer nbb = ByteBuffer.wrap(nonce16).order(ByteOrder.LITTLE_ENDIAN);
        int[] work = new int[]{
                0x61707865, 0x3320646E, 0x79622D32, 0x6B206574,
                kbb.getInt(), kbb.getInt(), kbb.getInt(), kbb.getInt(),
                kbb.getInt(), kbb.getInt(), kbb.getInt(), kbb.getInt(),
                nbb.getInt(), nbb.getInt(), nbb.getInt(), nbb.getInt()
        };
        for (int i = 0; i < 10; i++) {
            qr(work, 0, 4, 8, 12); qr(work, 1, 5, 9, 13); qr(work, 2, 6, 10, 14); qr(work, 3, 7, 11, 15);
            qr(work, 0, 5, 10, 15); qr(work, 1, 6, 11, 12); qr(work, 2, 7, 8, 13); qr(work, 3, 4, 9, 14);
        }
        ByteBuffer out = ByteBuffer.allocate(32).order(ByteOrder.LITTLE_ENDIAN);
        int[] idxs = {0, 1, 2, 3, 12, 13, 14, 15};
        for (int idx : idxs) out.putInt(work[idx]);
        return out.array();
    }

    private static byte[] chacha20Xor(byte[] data, byte[] key32, byte[] nonce12) {
        byte[] out = new byte[data.length];
        int blocks = (data.length + 63) / 64;
        for (int b = 0; b < blocks; b++) {
            byte[] ks = chacha20Block(key32, 1 + b, nonce12);
            int off = b * 64;
            int limit = Math.min(64, data.length - off);
            for (int i = 0; i < limit; i++) out[off + i] = (byte) (data[off + i] ^ ks[i]);
        }
        return out;
    }

    private static byte[] xchacha20Xor(byte[] data, byte[] key32, byte[] nonce24) {
        byte[] subkey = hchacha20(key32, Arrays.copyOfRange(nonce24, 0, 16));
        byte[] subnonce = concat(new byte[4], Arrays.copyOfRange(nonce24, 16, 24));
        return chacha20Xor(data, subkey, subnonce);
    }

    private static byte[] aesGcm(int mode, byte[] key, byte[] iv12, byte[] data, byte[] aad) throws Exception {
        Cipher c = Cipher.getInstance("AES/GCM/NoPadding");
        c.init(mode, new SecretKeySpec(key, "AES"), new GCMParameterSpec(128, iv12));
        c.updateAAD(aad);
        return c.doFinal(data);
    }

    public static String toHex(byte[] b) {
        StringBuilder sb = new StringBuilder(b.length * 2);
        for (byte x : b) sb.append(String.format("%02x", x));
        return sb.toString();
    }

    public static byte[] fromHex(String hex) {
        String s = hex.trim().replaceAll("\\s+", "");
        byte[] out = new byte[s.length() / 2];
        for (int i = 0; i < out.length; i++) out[i] = (byte) Integer.parseInt(s.substring(i * 2, i * 2 + 2), 16);
        return out;
    }

    public static String encrypt(String plainText, String secretKey, Map<String, Double> timingsMs) throws Exception {
        long tTotal = System.nanoTime();
        byte[] ver = {VERSION_BYTE};
        byte[] salt = randomBytes(32);
        byte[] rhcIv = randomBytes(16);
        byte[] serpIv = randomBytes(16);
        byte[] twofIv = randomBytes(16);
        byte[] xchachaNonce = randomBytes(24);
        byte[] chachaNonce = randomBytes(12);
        byte[] gcm256Iv = randomBytes(12);
        byte[] gcm128Iv = randomBytes(12);
        byte[] header = concat(ver, salt, rhcIv, serpIv, twofIv, xchachaNonce, chachaNonce, gcm256Iv, gcm128Iv);

        long t0 = System.nanoTime();
        Map<String, byte[]> keys = deriveKeys8448bit(secretKey, salt);
        timingsMs.put("KDF_1M_rounds_8448bit", (System.nanoTime() - t0) / 1e6);

        try {
            byte[] cur = applyRandomPadding(plainText.getBytes(StandardCharsets.UTF_8));
            t0 = System.nanoTime(); cur = rhcLayer(cur, keys.get("rhcKey64"), rhcIv, false); timingsMs.put("R_RHC_411", (System.nanoTime() - t0) / 1e6);
            t0 = System.nanoTime(); cur = serpentStreamXor(cur, keys.get("serpentKey"), serpIv); timingsMs.put("S_Serpent32", (System.nanoTime() - t0) / 1e6);
            t0 = System.nanoTime(); cur = twofishStreamXor(cur, keys.get("twofishKey"), twofIv); timingsMs.put("T_Twofish", (System.nanoTime() - t0) / 1e6);
            t0 = System.nanoTime(); cur = xchacha20Xor(cur, keys.get("xchachaKey"), xchachaNonce); timingsMs.put("X_XChaCha20", (System.nanoTime() - t0) / 1e6);
            t0 = System.nanoTime(); cur = chacha20Xor(cur, keys.get("chachaKey"), chachaNonce); timingsMs.put("C_ChaCha20", (System.nanoTime() - t0) / 1e6);
            t0 = System.nanoTime(); cur = aesGcm(Cipher.ENCRYPT_MODE, keys.get("aes256Key"), gcm256Iv, cur, header); timingsMs.put("A1_AES_256_GCM", (System.nanoTime() - t0) / 1e6);
            t0 = System.nanoTime(); cur = aesGcm(Cipher.ENCRYPT_MODE, keys.get("aes128Key"), gcm128Iv, cur, header); timingsMs.put("A2_AES_128_GCM", (System.nanoTime() - t0) / 1e6);

            byte[] unsigned = concat(header, cur);
            t0 = System.nanoTime();
            byte[] mac512 = hmac("HmacSHA512", keys.get("hmac512Key"), unsigned);
            byte[] mac256 = hmac("HmacSHA256", keys.get("hmac256Key"), concat(unsigned, mac512));
            timingsMs.put("HH_HMAC_512_256", (System.nanoTime() - t0) / 1e6);
            timingsMs.put("TOTAL_ENCRYPT_MS", (System.nanoTime() - tTotal) / 1e6);
            return toHex(concat(unsigned, mac512, mac256));
        } finally {
            for (byte[] v : keys.values()) Arrays.fill(v, (byte) 0);
        }
    }

    public static String decrypt(String hexPacket, String secretKey, Map<String, Double> timingsMs) throws Exception {
        long tTotal = System.nanoTime();
        byte[] full = fromHex(hexPacket);
        if (full[0] != VERSION_BYTE) throw new IllegalArgumentException("إصدار الحزمة غير متوافق (المتوقع 0x03)");

        byte[] mac256 = Arrays.copyOfRange(full, full.length - 32, full.length);
        byte[] mac512 = Arrays.copyOfRange(full, full.length - 96, full.length - 32);
        byte[] unsigned = Arrays.copyOfRange(full, 0, full.length - 96);

        byte[] header = Arrays.copyOfRange(unsigned, 0, 141);
        byte[] salt = Arrays.copyOfRange(unsigned, 1, 33);
        byte[] rhcIv = Arrays.copyOfRange(unsigned, 33, 49);
        byte[] serpIv = Arrays.copyOfRange(unsigned, 49, 65);
        byte[] twofIv = Arrays.copyOfRange(unsigned, 65, 81);
        byte[] xchachaNonce = Arrays.copyOfRange(unsigned, 81, 105);
        byte[] chachaNonce = Arrays.copyOfRange(unsigned, 105, 117);
        byte[] gcm256Iv = Arrays.copyOfRange(unsigned, 117, 129);
        byte[] gcm128Iv = Arrays.copyOfRange(unsigned, 129, 141);
        byte[] cipherBody = Arrays.copyOfRange(unsigned, 141, unsigned.length);

        long t0 = System.nanoTime();
        Map<String, byte[]> keys = deriveKeys8448bit(secretKey, salt);
        timingsMs.put("KDF_1M_rounds_8448bit", (System.nanoTime() - t0) / 1e6);

        try {
            t0 = System.nanoTime();
            byte[] exp512 = hmac("HmacSHA512", keys.get("hmac512Key"), unsigned);
            byte[] exp256 = hmac("HmacSHA256", keys.get("hmac256Key"), concat(unsigned, mac512));
            if (!MessageDigest.isEqual(exp512, mac512) || !MessageDigest.isEqual(exp256, mac256)) {
                throw new SecurityException("فشل التحقق من HH: المفتاح خاطئ أو البيانات معدلة");
            }
            timingsMs.put("HH_HMAC_VERIFY", (System.nanoTime() - t0) / 1e6);

            t0 = System.nanoTime(); byte[] cur = aesGcm(Cipher.DECRYPT_MODE, keys.get("aes128Key"), gcm128Iv, cipherBody, header); timingsMs.put("A2_AES_128_GCM", (System.nanoTime() - t0) / 1e6);
            t0 = System.nanoTime(); cur = aesGcm(Cipher.DECRYPT_MODE, keys.get("aes256Key"), gcm256Iv, cur, header); timingsMs.put("A1_AES_256_GCM", (System.nanoTime() - t0) / 1e6);
            t0 = System.nanoTime(); cur = chacha20Xor(cur, keys.get("chachaKey"), chachaNonce); timingsMs.put("C_ChaCha20", (System.nanoTime() - t0) / 1e6);
            t0 = System.nanoTime(); cur = xchacha20Xor(cur, keys.get("xchachaKey"), xchachaNonce); timingsMs.put("X_XChaCha20", (System.nanoTime() - t0) / 1e6);
            t0 = System.nanoTime(); cur = twofishStreamXor(cur, keys.get("twofishKey"), twofIv); timingsMs.put("T_Twofish", (System.nanoTime() - t0) / 1e6);
            t0 = System.nanoTime(); cur = serpentStreamXor(cur, keys.get("serpentKey"), serpIv); timingsMs.put("S_Serpent32", (System.nanoTime() - t0) / 1e6);
            t0 = System.nanoTime(); cur = rhcLayer(cur, keys.get("rhcKey64"), rhcIv, true); timingsMs.put("R_RHC_411", (System.nanoTime() - t0) / 1e6);

            String plain = new String(removeRandomPadding(cur), StandardCharsets.UTF_8);
            timingsMs.put("TOTAL_DECRYPT_MS", (System.nanoTime() - tTotal) / 1e6);
            return plain;
        } finally {
            for (byte[] v : keys.values()) Arrays.fill(v, (byte) 0);
        }
    }

    public static void main(String[] args) throws Exception {
        String key = generateRandomKey(64);
        String msg = "اختبار نظام RSTXCAAHH في Java بقوة 8448 بت ومليون جولة!";
        Map<String, Double> encT = new LinkedHashMap<>();
        String hex = encrypt(msg, key, encT);
        System.out.println("=== أزمنة التشفير (Java - ms) ===");
        encT.forEach((k, v) -> System.out.printf("  %s: %.3f ms%n", k, v));

        Map<String, Double> decT = new LinkedHashMap<>();
        String rec = decrypt(hex, key, decT);
        System.out.println("\n=== أزمنة فك التشفير (Java - ms) ===");
        decT.forEach((k, v) -> System.out.printf("  %s: %.3f ms%n", k, v));
        System.out.println("\nهل النص مطابق؟ " + msg.equals(rec));
    }
}
s.length, secretWord);
        if (!rev) {
            byte[] x = feistel4(bytes, key64, iv16, false);
            for (int i = 0; i < x.length; i++) {
                x[i] = (byte) sbox[0][((x[i] & 0xff) ^ (key64[i & 63] & 0xff) ^ (iv16[i & 15] & 0xff)) & 0xff];
            }
            return ideas411(x, key64, iv16, rounds, false);
        }
        byte[] x = ideas411(bytes, key64, iv16, rounds, true);
        for (int i = 0; i < x.length; i++) {
            x[i] = (byte) ((sbox[1][x[i] & 0xff] ^ (key64[i & 63] & 0xff) ^ (iv16[i & 15] & 0xff)) & 0xff);
        }
        return feistel4(x, key64, iv16, true);
    }

    // [C] الطبقة 2: ChaCha20 (20 جولة ARX)
    private static void qr(int[] s, int a, int b, int c, int d) {
        s[a] += s[b]; s[d] = Integer.rotateLeft(s[d] ^ s[a], 16);
        s[c] += s[d]; s[b] = Integer.rotateLeft(s[b] ^ s[c], 12);
        s[a] += s[b]; s[d] = Integer.rotateLeft(s[d] ^ s[a], 8);
        s[c] += s[d]; s[b] = Integer.rotateLeft(s[b] ^ s[c], 7);
    }

    private static byte[] chacha20Block(byte[] key32, int counter, byte[] nonce12) {
        int[] init = new int[16];
        init[0] = 0x61707865; init[1] = 0x3320646e; init[2] = 0x79622d32; init[3] = 0x6b206574;
        for (int i = 0; i < 8; i++) init[4 + i] = readLE32(key32, i * 4);
        init[12] = counter;
        for (int i = 0; i < 3; i++) init[13 + i] = readLE32(nonce12, i * 4);

        int[] work = Arrays.copyOf(init, 16);
        for (int r = 0; r < 10; r++) {
            qr(work, 0, 4, 8, 12); qr(work, 1, 5, 9, 13); qr(work, 2, 6, 10, 14); qr(work, 3, 7, 11, 15);
            qr(work, 0, 5, 10, 15); qr(work, 1, 6, 11, 12); qr(work, 2, 7, 8, 13); qr(work, 3, 4, 9, 14);
        }
        byte[] block = new byte[64];
        for (int i = 0; i < 16; i++) writeLE32(block, i * 4, work[i] + init[i]);
        return block;
    }

    private static byte[] chacha20Xor(byte[] bytes, byte[] key32, byte[] nonce12) {
        byte[] out = new byte[bytes.length];
        int blocks = (bytes.length + 63) / 64;
        for (int b = 0; b < blocks; b++) {
            byte[] ks = chacha20Block(key32, 1 + b, nonce12);
            int off = b * 64;
            int len = Math.min(64, bytes.length - off);
            for (int i = 0; i < len; i++) out[off + i] = (byte) (bytes[off + i] ^ ks[i]);
        }
        return out;
    }

    // [A, A] AES-256-CTR و AES-256-GCM
    private static byte[] aesCtr(int mode, byte[] key32, byte[] ctr16, byte[] data) throws Exception {
        Cipher c = Cipher.getInstance("AES/CTR/NoPadding");
        c.init(mode, new SecretKeySpec(key32, "AES"), new IvParameterSpec(ctr16));
        return c.doFinal(data);
    }

    private static byte[] aesGcm(int mode, byte[] key32, byte[] iv12, byte[] data, byte[] aad) throws Exception {
        Cipher c = Cipher.getInstance("AES/GCM/NoPadding");
        c.init(mode, new SecretKeySpec(key32, "AES"), new GCMParameterSpec(128, iv12));
        c.updateAAD(aad);
        return c.doFinal(data);
    }

    public static String encryptRCAAHH(String plainText, String secretKey, int rounds) throws Exception {
        if (secretKey == null || secretKey.isEmpty()) throw new IllegalArgumentException("يرجى إدخال أو توليد مفتاح");
        if (burnedKeys.contains(secretKey)) throw new IllegalStateException("هذا المفتاح تم إتلافه بعد استخدامه");

        int r = Math.max(1000, rounds);
        byte[] salt = new byte[32]; RNG.nextBytes(salt);
        byte[] rhcIv = new byte[16]; RNG.nextBytes(rhcIv);
        byte[] chachaNonce = new byte[12]; RNG.nextBytes(chachaNonce);
        byte[] ctrIv = new byte[16]; RNG.nextBytes(ctrIv);
        byte[] gcmIv = new byte[12]; RNG.nextBytes(gcmIv);

        DerivedKeys keys = deriveKeys(secretKey, salt, r);

        // R -> C -> A -> A
        byte[] cur = rhcLayer(plainText.getBytes(StandardCharsets.UTF_8), keys.rhcKey64, rhcIv, r, secretKey, false);
        cur = chacha20Xor(cur, keys.chachaKey, chachaNonce);
        cur = aesCtr(Cipher.ENCRYPT_MODE, keys.aesCtrKey, ctrIv, cur);
        cur = aesGcm(Cipher.ENCRYPT_MODE, keys.aesGcmKey, gcmIv, cur, salt);

        byte[] unsigned = concat(salt, rhcIv, chachaNonce, ctrIv, gcmIv, cur);

        // H -> H
        byte[] mac512 = hmac("HmacSHA512", keys.hmac512Key, unsigned);
        byte[] mac256 = hmac("HmacSHA256", keys.aesGcmKey, concat(unsigned, mac512));

        return toHex(concat(unsigned, mac512, mac256));
    }

    public static String decryptRCAAHH(String hexPacket, String secretKey, int rounds, boolean burnKey) throws Exception {
        if (secretKey == null || secretKey.isEmpty()) throw new IllegalArgumentException("يرجى إدخال المفتاح المستخدم في التشفير");
        if (burnedKeys.contains(secretKey)) throw new IllegalStateException("تم إتلاف هذا المفتاح مسبقاً");

        byte[] full = fromHex(hexPacket);
        if (full.length < 200) throw new IllegalArgumentException("البيانات المشفرة قصيرة أو غير صالحة");

        byte[] mac256 = Arrays.copyOfRange(full, full.length - 32, full.length);
        byte[] mac512 = Arrays.copyOfRange(full, full.length - 96, full.length - 32);
        byte[] unsigned = Arrays.copyOfRange(full, 0, full.length - 96);

        byte[] salt        = Arrays.copyOfRange(unsigned, 0, 32);
        byte[] rhcIv       = Arrays.copyOfRange(unsigned, 32, 48);
        byte[] chachaNonce = Arrays.copyOfRange(unsigned, 48, 60);
        byte[] ctrIv       = Arrays.copyOfRange(unsigned, 60, 76);
        byte[] gcmIv       = Arrays.copyOfRange(unsigned, 76, 88);
        byte[] cipherBody  = Arrays.copyOfRange(unsigned, 88, unsigned.length);

        int r = Math.max(1000, rounds);
        DerivedKeys keys = deriveKeys(secretKey, salt, r);

        byte[] expectedMac512 = hmac("HmacSHA512", keys.hmac512Key, unsigned);
        byte[] expectedMac256 = hmac("HmacSHA256", keys.aesGcmKey, concat(unsigned, mac512));
        if (!MessageDigest.isEqual(expectedMac512, mac512) || !MessageDigest.isEqual(expectedMac256, mac256)) {
            throw new SecurityException("فشل فك التشفير: المفتاح خاطئ أو عدد الجولات مختلف أو البيانات معدلة");
        }

        byte[] cur = aesGcm(Cipher.DECRYPT_MODE, keys.aesGcmKey, gcmIv, cipherBody, salt);
        cur = aesCtr(Cipher.DECRYPT_MODE, keys.aesCtrKey, ctrIv, cur);
        cur = chacha20Xor(cur, keys.chachaKey, chachaNonce);
        cur = rhcLayer(cur, keys.rhcKey64, rhcIv, r, secretKey, true);

        if (burnKey) burnedKeys.add(secretKey);
        return new String(cur, StandardCharsets.UTF_8);
    }

    public static void main(String[] args) throws Exception {
        String key = generateRandomKey(24);
        String msg = "اختبار تشفير RCAAHH بلغة Java";
        String enc = encryptRCAAHH(msg, key, 120000);
        String dec = decryptRCAAHH(enc, key, 120000, true);
        System.out.println("Key: " + key);
        System.out.println("Encrypted (Hex length): " + enc.length());
        System.out.println("Decrypted matches: " + msg.equals(dec));
    }
}
