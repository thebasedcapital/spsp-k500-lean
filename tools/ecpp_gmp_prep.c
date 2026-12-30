/*
 * ecpp_gmp_prep.c: Zero-malloc-in-loop C/GMP mirror of Lean's projective ECPP arithmetic
 * (`onCurveProj`, `projDouble`, `projAdd`, `projMul5248`) for precomputing and
 * auditing Bézout inverse witnesses (`invDisc`, `invQz`) across all 275 Primo Format 4
 * ECPP steps of the 4,584-digit K=500 Strong Carmichael record.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <gmp.h>

typedef struct {
    mpz_t x, y, z;
} ProjPoint;

static mpz_t g_t[32];

static void scratch_init(void) {
    for (int i = 0; i < 32; i++) mpz_init2(g_t[i], 16384);
}

static void scratch_clear(void) {
    for (int i = 0; i < 32; i++) mpz_clear(g_t[i]);
}

static void pt_init(ProjPoint *P) {
    mpz_init2(P->x, 16384);
    mpz_init2(P->y, 16384);
    mpz_init2(P->z, 16384);
}

static void pt_clear(ProjPoint *P) {
    mpz_clear(P->x);
    mpz_clear(P->y);
    mpz_clear(P->z);
}

static inline void pt_set(ProjPoint *dst, const ProjPoint *src) {
    mpz_set(dst->x, src->x);
    mpz_set(dst->y, src->y);
    mpz_set(dst->z, src->z);
}

static inline void pt_set_inf(ProjPoint *P) {
    mpz_set_ui(P->x, 0);
    mpz_set_ui(P->y, 1);
    mpz_set_ui(P->z, 0);
}

/* modSub(a, b, n) = (a + n - (b % n)) % n; uses g_t[30], g_t[31] */
static inline void mod_sub(mpz_t out, const mpz_t a, const mpz_t b, const mpz_t n) {
    mpz_tdiv_r(g_t[30], b, n);
    mpz_add(g_t[31], a, n);
    mpz_sub(g_t[31], g_t[31], g_t[30]);
    mpz_tdiv_r(out, g_t[31], n);
}

static int on_curve_proj(const mpz_t n, const mpz_t a, const mpz_t b, const ProjPoint *P) {
    mpz_mul(g_t[0], P->y, P->y); mpz_tdiv_r(g_t[0], g_t[0], n);
    mpz_mul(g_t[0], g_t[0], P->z); mpz_tdiv_r(g_t[0], g_t[0], n);

    mpz_mul(g_t[1], P->x, P->x); mpz_tdiv_r(g_t[1], g_t[1], n);
    mpz_mul(g_t[1], g_t[1], P->x); mpz_tdiv_r(g_t[1], g_t[1], n);

    mpz_mul(g_t[2], P->z, P->z); mpz_tdiv_r(g_t[2], g_t[2], n);
    mpz_mul(g_t[3], g_t[2], P->z); mpz_tdiv_r(g_t[3], g_t[3], n);

    mpz_tdiv_r(g_t[4], a, n);
    mpz_tdiv_r(g_t[5], b, n);

    mpz_mul(g_t[6], P->x, g_t[2]); mpz_tdiv_r(g_t[6], g_t[6], n);
    mpz_mul(g_t[6], g_t[4], g_t[6]);

    mpz_mul(g_t[7], g_t[5], g_t[3]);

    mpz_add(g_t[8], g_t[1], g_t[6]);
    mpz_add(g_t[8], g_t[8], g_t[7]);
    mpz_tdiv_r(g_t[8], g_t[8], n);

    return mpz_cmp(g_t[0], g_t[8]) == 0;
}

/* Exact mirror of Lean's projDouble */
static void proj_double(ProjPoint *out, const mpz_t n, const mpz_t a, const ProjPoint *P) {
    mpz_tdiv_r(g_t[0], P->z, n);
    if (mpz_sgn(g_t[0]) == 0) { pt_set_inf(out); return; }
    mpz_tdiv_r(g_t[1], P->y, n);
    if (mpz_sgn(g_t[1]) == 0) { pt_set_inf(out); return; }

    /* am=0, zz=1, xx=2, w=3, s=4, b1=5, ww=6, b8=7, h=8, x3=9, b4=10, t1=11, yy=12, yy8=13, ss=14, t2=15, y3=16, ss8=17, z3=18 */
    mpz_tdiv_r(g_t[0], a, n);
    mpz_mul(g_t[1], P->z, P->z); mpz_tdiv_r(g_t[1], g_t[1], n);
    mpz_mul(g_t[2], P->x, P->x); mpz_tdiv_r(g_t[2], g_t[2], n);
    mpz_mul(g_t[3], g_t[0], g_t[1]);
    mpz_addmul_ui(g_t[3], g_t[2], 3);
    mpz_tdiv_r(g_t[3], g_t[3], n);

    mpz_mul(g_t[4], P->y, P->z); mpz_tdiv_r(g_t[4], g_t[4], n);

    mpz_mul(g_t[5], P->x, P->y); mpz_tdiv_r(g_t[5], g_t[5], n);
    mpz_mul(g_t[5], g_t[5], g_t[4]); mpz_tdiv_r(g_t[5], g_t[5], n);

    mpz_mul(g_t[6], g_t[3], g_t[3]); mpz_tdiv_r(g_t[6], g_t[6], n);
    mpz_mul_ui(g_t[7], g_t[5], 8); mpz_tdiv_r(g_t[7], g_t[7], n);
    mod_sub(g_t[8], g_t[6], g_t[7], n);

    mpz_mul_ui(g_t[9], g_t[8], 2); mpz_tdiv_r(g_t[9], g_t[9], n);
    mpz_mul(g_t[9], g_t[9], g_t[4]); mpz_tdiv_r(g_t[9], g_t[9], n);

    mpz_mul_ui(g_t[10], g_t[5], 4); mpz_tdiv_r(g_t[10], g_t[10], n);
    mod_sub(g_t[11], g_t[10], g_t[8], n);
    mpz_mul(g_t[11], g_t[3], g_t[11]); mpz_tdiv_r(g_t[11], g_t[11], n);

    mpz_mul(g_t[12], P->y, P->y); mpz_tdiv_r(g_t[12], g_t[12], n);
    mpz_mul_ui(g_t[13], g_t[12], 8); mpz_tdiv_r(g_t[13], g_t[13], n);
    mpz_mul(g_t[14], g_t[4], g_t[4]); mpz_tdiv_r(g_t[14], g_t[14], n);
    mpz_mul(g_t[15], g_t[13], g_t[14]); mpz_tdiv_r(g_t[15], g_t[15], n);
    mod_sub(g_t[16], g_t[11], g_t[15], n);

    mpz_mul_ui(g_t[17], g_t[14], 8); mpz_tdiv_r(g_t[17], g_t[17], n);
    mpz_mul(g_t[18], g_t[17], g_t[4]); mpz_tdiv_r(g_t[18], g_t[18], n);

    mpz_set(out->x, g_t[9]);
    mpz_set(out->y, g_t[16]);
    mpz_set(out->z, g_t[18]);
}

/* Exact mirror of Lean's projAdd */
static void proj_add(ProjPoint *out, const mpz_t n, const mpz_t a, const ProjPoint *P, const ProjPoint *Q) {
    mpz_tdiv_r(g_t[0], P->z, n);
    if (mpz_sgn(g_t[0]) == 0) { pt_set(out, Q); return; }
    mpz_tdiv_r(g_t[1], Q->z, n);
    if (mpz_sgn(g_t[1]) == 0) { pt_set(out, P); return; }

    /* u1=20, u2=21, v1=22, v2=23 */
    mpz_mul(g_t[20], Q->y, P->z); mpz_tdiv_r(g_t[20], g_t[20], n);
    mpz_mul(g_t[21], P->y, Q->z); mpz_tdiv_r(g_t[21], g_t[21], n);
    mpz_mul(g_t[22], Q->x, P->z); mpz_tdiv_r(g_t[22], g_t[22], n);
    mpz_mul(g_t[23], P->x, Q->z); mpz_tdiv_r(g_t[23], g_t[23], n);

    if (mpz_cmp(g_t[22], g_t[23]) == 0) {
        if (mpz_cmp(g_t[20], g_t[21]) == 0) {
            proj_double(out, n, a, P);
        } else {
            pt_set_inf(out);
        }
        return;
    }

    /* u=0, v=1, w=2, v2p=3, v3=4, uu=5, uuw=6, t1=7, two_v2p=8, two_v2p_v2=9, ap=10, x3=11, v2p_v2=12, t2=13, ut2=14, v3u2=15, y3=16, z3=17 */
    mod_sub(g_t[0], g_t[20], g_t[21], n);
    mod_sub(g_t[1], g_t[22], g_t[23], n);
    mpz_mul(g_t[2], P->z, Q->z); mpz_tdiv_r(g_t[2], g_t[2], n);
    mpz_mul(g_t[3], g_t[1], g_t[1]); mpz_tdiv_r(g_t[3], g_t[3], n);
    mpz_mul(g_t[4], g_t[3], g_t[1]); mpz_tdiv_r(g_t[4], g_t[4], n);

    mpz_mul(g_t[5], g_t[0], g_t[0]); mpz_tdiv_r(g_t[5], g_t[5], n);
    mpz_mul(g_t[6], g_t[5], g_t[2]); mpz_tdiv_r(g_t[6], g_t[6], n);
    mod_sub(g_t[7], g_t[6], g_t[4], n);

    mpz_mul_ui(g_t[8], g_t[3], 2); mpz_tdiv_r(g_t[8], g_t[8], n);
    mpz_mul(g_t[9], g_t[8], g_t[23]); mpz_tdiv_r(g_t[9], g_t[9], n);
    mod_sub(g_t[10], g_t[7], g_t[9], n);

    mpz_mul(g_t[11], g_t[1], g_t[10]); mpz_tdiv_r(g_t[11], g_t[11], n);

    mpz_mul(g_t[12], g_t[3], g_t[23]); mpz_tdiv_r(g_t[12], g_t[12], n);
    mod_sub(g_t[13], g_t[12], g_t[10], n);
    mpz_mul(g_t[14], g_t[0], g_t[13]); mpz_tdiv_r(g_t[14], g_t[14], n);
    mpz_mul(g_t[15], g_t[4], g_t[21]); mpz_tdiv_r(g_t[15], g_t[15], n);
    mod_sub(g_t[16], g_t[14], g_t[15], n);

    mpz_mul(g_t[17], g_t[4], g_t[2]); mpz_tdiv_r(g_t[17], g_t[17], n);

    mpz_set(out->x, g_t[11]);
    mpz_set(out->y, g_t[16]);
    mpz_set(out->z, g_t[17]);
}

static void proj_mul(ProjPoint *out, const mpz_t n, const mpz_t a, const mpz_t k_in, const ProjPoint *P_in) {
    ProjPoint acc, cur, tmp;
    pt_init(&acc); pt_init(&cur); pt_init(&tmp);
    pt_set_inf(&acc);
    pt_set(&cur, P_in);

    size_t nbits = mpz_sizeinbase(k_in, 2);
    if (mpz_sgn(k_in) > 0) {
        for (size_t i = 0; i < nbits; i++) {
            if (mpz_tstbit(k_in, i)) {
                proj_add(&tmp, n, a, &acc, &cur);
                pt_set(&acc, &tmp);
            }
            proj_double(&tmp, n, a, &cur);
            pt_set(&cur, &tmp);
        }
    }

    pt_set(out, &acc);
    pt_clear(&acc); pt_clear(&cur); pt_clear(&tmp);
}

int main(void) {
    scratch_init();
    char *line = NULL;
    size_t cap = 0;
    ssize_t len;
    int step = 0;

    mpz_t n, a, b, m, q, x, y, s, am, bm, disc, t1, t2, invDisc, invQz, rem;
    mpz_inits(n, a, b, m, q, x, y, s, am, bm, disc, t1, t2, invDisc, invQz, rem, NULL);
    ProjPoint P, Q, R;
    pt_init(&P); pt_init(&Q); pt_init(&R);

    while ((len = getline(&line, &cap, stdin)) != -1) {
        if (len <= 1 || line[0] == '#') continue;
        char *saveptr = NULL;
        char *tok_id = strtok_r(line, " \t\r\n", &saveptr);
        char *tok_n  = strtok_r(NULL, " \t\r\n", &saveptr);
        char *tok_a  = strtok_r(NULL, " \t\r\n", &saveptr);
        char *tok_b  = strtok_r(NULL, " \t\r\n", &saveptr);
        char *tok_m  = strtok_r(NULL, " \t\r\n", &saveptr);
        char *tok_q  = strtok_r(NULL, " \t\r\n", &saveptr);
        char *tok_x  = strtok_r(NULL, " \t\r\n", &saveptr);
        char *tok_y  = strtok_r(NULL, " \t\r\n", &saveptr);
        if (!tok_y) { fprintf(stderr, "Malformed line at step %d\n", step); return 1; }
        step++;
        mpz_set_str(n, tok_n, 0);
        mpz_set_str(a, tok_a, 0);
        mpz_set_str(b, tok_b, 0);
        mpz_set_str(m, tok_m, 0);
        mpz_set_str(q, tok_q, 0);
        mpz_set_str(x, tok_x, 0);
        mpz_set_str(y, tok_y, 0);

        mpz_tdiv_qr(s, rem, m, q);
        if (mpz_sgn(rem) != 0) { fprintf(stderr, "Step %s: q does not divide m\n", tok_id); return 1; }

        mpz_tdiv_r(am, a, n);
        mpz_tdiv_r(bm, b, n);
        mpz_mul(t1, am, am); mpz_tdiv_r(t1, t1, n);
        mpz_mul(t1, t1, am); mpz_tdiv_r(t1, t1, n);
        mpz_mul_ui(t1, t1, 4);
        mpz_mul(t2, bm, bm); mpz_tdiv_r(t2, t2, n);
        mpz_mul_ui(t2, t2, 27);
        mpz_add(disc, t1, t2);
        mpz_tdiv_r(disc, disc, n);

        if (!mpz_invert(invDisc, disc, n)) { fprintf(stderr, "Step %s: disc not invertible\n", tok_id); return 1; }

        mpz_tdiv_r(P.x, x, n);
        mpz_tdiv_r(P.y, y, n);
        mpz_set_ui(P.z, 1);

        if (!on_curve_proj(n, a, b, &P)) { fprintf(stderr, "Step %s: P not on curve\n", tok_id); return 1; }

        proj_mul(&Q, n, a, s, &P);
        if (!mpz_invert(invQz, Q.z, n)) { fprintf(stderr, "Step %s: Q.z not invertible\n", tok_id); return 1; }

        proj_mul(&R, n, a, q, &Q);
        mpz_tdiv_r(rem, R.z, n);
        if (mpz_sgn(rem) != 0) { fprintf(stderr, "Step %s: R.z %% n != 0\n", tok_id); return 1; }

        gmp_printf("%s 0x%Zx 0x%Zx\n", tok_id, invDisc, invQz);
    }

    free(line);
    mpz_clears(n, a, b, m, q, x, y, s, am, bm, disc, t1, t2, invDisc, invQz, rem, NULL);
    pt_clear(&P); pt_clear(&Q); pt_clear(&R);
    scratch_clear();
    return 0;
}
