#ifndef N_CLI_SHA256_H
#define N_CLI_SHA256_H

#include <stddef.h>
#include <stdint.h>
#include <string.h>

static uint32_t n_sha256_rotr(uint32_t word, unsigned int bits) {
    return (word >> bits) | (word << (32 - bits));
}

static void n_sha256_block(uint32_t state[8], const unsigned char input[64]) {
    static const uint32_t constants[64] = {
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5,
        0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
        0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3,
        0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
        0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc,
        0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
        0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
        0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
        0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13,
        0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
        0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3,
        0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
        0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5,
        0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208,
        0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
    };
    uint32_t schedule[64];
    for (size_t i = 0; i < 16; i++) {
        const unsigned char *word = input + i * 4;
        schedule[i] = ((uint32_t)word[0] << 24) | ((uint32_t)word[1] << 16) |
                      ((uint32_t)word[2] << 8) | (uint32_t)word[3];
    }
    for (size_t i = 16; i < 64; i++) {
        uint32_t left = schedule[i - 15], right = schedule[i - 2];
        uint32_t s0 = n_sha256_rotr(left, 7) ^ n_sha256_rotr(left, 18) ^ (left >> 3);
        uint32_t s1 = n_sha256_rotr(right, 17) ^ n_sha256_rotr(right, 19) ^ (right >> 10);
        schedule[i] = schedule[i - 16] + s0 + schedule[i - 7] + s1;
    }

    uint32_t a = state[0], b = state[1], c = state[2], d = state[3];
    uint32_t e = state[4], f = state[5], g = state[6], h = state[7];
    for (size_t i = 0; i < 64; i++) {
        uint32_t sum1 = n_sha256_rotr(e, 6) ^ n_sha256_rotr(e, 11) ^ n_sha256_rotr(e, 25);
        uint32_t choose = (e & f) ^ (~e & g);
        uint32_t t1 = h + sum1 + choose + constants[i] + schedule[i];
        uint32_t sum0 = n_sha256_rotr(a, 2) ^ n_sha256_rotr(a, 13) ^ n_sha256_rotr(a, 22);
        uint32_t majority = (a & b) ^ (a & c) ^ (b & c);
        uint32_t t2 = sum0 + majority;
        h = g;
        g = f;
        f = e;
        e = d + t1;
        d = c;
        c = b;
        b = a;
        a = t1 + t2;
    }
    state[0] += a;
    state[1] += b;
    state[2] += c;
    state[3] += d;
    state[4] += e;
    state[5] += f;
    state[6] += g;
    state[7] += h;
}

static void n_cli_sha256(const unsigned char *bytes, size_t size, char out[65]) {
    uint32_t state[8] = {
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
        0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
    };
    size_t complete = size - (size % 64);
    for (size_t offset = 0; offset < complete; offset += 64)
        n_sha256_block(state, bytes + offset);

    /* The tail is the remainder, one marker bit, and the big-endian bit length. */
    unsigned char tail[128] = {0};
    size_t remainder = size - complete;
    if (remainder != 0)
        memcpy(tail, bytes + complete, remainder);
    tail[remainder] = 0x80;
    size_t padded = remainder < 56 ? 64 : 128;
    uint64_t bit_length = (uint64_t)size * 8;
    for (size_t i = 0; i < 8; i++)
        tail[padded - 1 - i] = (unsigned char)(bit_length >> (i * 8));
    n_sha256_block(state, tail);
    if (padded == 128)
        n_sha256_block(state, tail + 64);

    static const char hex[] = "0123456789abcdef";
    for (size_t i = 0; i < 8; i++)
        for (size_t digit = 0; digit < 8; digit++)
            out[i * 8 + digit] = hex[(state[i] >> ((7 - digit) * 4)) & 15];
    out[64] = '\0';
}

#endif
