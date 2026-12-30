/*
 * euler_gmp_prep.c: Computes (t ^ ((p + 1) / 4)) mod p via GMP mpz_powm
 * across all 500 consecutive prime bases (2..3571) plus the 501st prime 3581
 * for three 1,529-digit primes p1, p2, p3 === 3 (mod 4) in < 0.5 seconds.
 *
 * Input (stdin):
 *   Line 1: 0x<p1>
 *   Line 2: 0x<p2>
 *   Line 3: 0x<p3>
 *   Remaining lines: <q> (decimal prime)
 * Output (stdout):
 *   <q> <j1> <j2> <j3> 0x<r1> 0x<r2> 0x<r3>
 *   where j_i in {+1, -1} is Legendre(q, p_i), and r_i^2 === (j_i == 1 ? q : p_i - q) (mod p_i).
 */
#include <stdio.h>
#include <stdlib.h>
#include <gmp.h>

int main(void) {
    mpz_t p[3], exp[3], t, r[3], qz, chk;
    for (int i = 0; i < 3; i++) {
        mpz_init(p[i]);
        mpz_init(exp[i]);
        mpz_init(r[i]);
        if (gmp_scanf("%Zi", p[i]) != 1) {
            fprintf(stderr, "Failed to read p[%d]\n", i);
            return 1;
        }
        mpz_add_ui(exp[i], p[i], 1);
        mpz_tdiv_q_2exp(exp[i], exp[i], 2); /* (p_i + 1) / 4 */
    }
    mpz_inits(t, qz, chk, NULL);

    unsigned long q;
    while (scanf("%lu", &q) == 1) {
        mpz_set_ui(qz, q);
        int j[3];
        for (int i = 0; i < 3; i++) {
            j[i] = mpz_legendre(qz, p[i]);
            if (j[i] != 1 && j[i] != -1) {
                fprintf(stderr, "Unexpected legendre 0 for q=%lu\n", q);
                return 1;
            }
            if (j[i] == 1) {
                mpz_set_ui(t, q);
            } else {
                mpz_sub_ui(t, p[i], q);
            }
            mpz_powm(r[i], t, exp[i], p[i]);
            mpz_mul(chk, r[i], r[i]);
            mpz_tdiv_r(chk, chk, p[i]);
            if (mpz_cmp(chk, t) != 0) {
                fprintf(stderr, "Sqrt verification failed at q=%lu, i=%d\n", q, i);
                return 1;
            }
        }
        gmp_printf("%lu %d %d %d 0x%Zx 0x%Zx 0x%Zx\n", q, j[0], j[1], j[2], r[0], r[1], r[2]);
    }

    for (int i = 0; i < 3; i++) {
        mpz_clear(p[i]);
        mpz_clear(exp[i]);
        mpz_clear(r[i]);
    }
    mpz_clears(t, qz, chk, NULL);
    return 0;
}
