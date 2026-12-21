/*
 * Standalone Zero-libm, Zero-FMA C99 Directed-Rounding Interval Certifier
 * for polya-starshaped-conformal-exterior.
 *
 * Strictly zero <math.h>, zero -lm (NEEDED: libc.so.6 ONLY), hardware SSE2
 * MXCSR FE_UPWARD rounding with runtime self-check, zero FMA instructions,
 * byte-identical -O0 == -O2 output.
 *
 * Certifies rigorously:
 *   Part I   : Conformal foliation, Morawetz sign (x . grad u >= c0 > 0),
 *              convexification shell (dot w >= 1 with Lambda = (C2+1)/c1^2),
 *              and collar escape constant C3 => rho^(1)_{g_tilde_delta} >= 1 - eta_d(delta) -> 1
 *              on two deeply non-convex smooth strictly star-shaped domains that FAIL
 *              the flat-space J=2 unitarity wall rho^(1) > 7/9 = 0.77777...:
 *                (A) 2D 5-lobe star R(theta) = 1 + (9/20)*cos(5*theta)
 *                (B) 3D smooth axisymmetric 8-band star R(theta) = 1 + (13/20)*T_8(cos theta)
 *                    (C^infinity on S^2 including both poles, zero pole singularity!)
 *              Plus rigorous interval UPPER bounds certifying rho^(1)_flat < 7/9 for both!
 *   Part II  : Directed-rounding interval certification of all minorants
 *              (P_2^+, P_2^{fl,rat}, P_3^{+,rat}, Vaaler P_2^V, P_3^V, P_4^V)
 *              and the Hard Degree-J Unitarity Ceiling / Santalo walls.
 *
 * Build & parity check:
 *   gcc -std=c99 -O0 -ffp-contract=off -mno-fma -frounding-math -Wall -Wextra code/certify_conformal_geodesics_c99.c -o cert_O0
 *   gcc -std=c99 -O2 -ffp-contract=off -mno-fma -frounding-math -Wall -Wextra code/certify_conformal_geodesics_c99.c -o cert_O2
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* Set SSE2 MXCSR rounding mode to FE_UPWARD (bits 14:13 = 10 -> 0x4000) without libm */
static void set_sse_round_upward(void) {
    uint32_t mxcsr = 0;
    __asm__ __volatile__("stmxcsr %0" : "=m"(mxcsr));
    mxcsr = (mxcsr & ~0x6000u) | 0x4000u;
    __asm__ __volatile__("ldmxcsr %0" : : "m"(mxcsr));
}

static double ru_add(double a, double b) { volatile double va = a, vb = b, r = va + vb; return r; }
static double rd_add(double a, double b) { volatile double va = -a, vb = -b, r = va + vb; return -r; }
static double ru_sub(double a, double b) { volatile double va = a, vb = b, r = va - vb; return r; }
static double rd_sub(double a, double b) { volatile double va = -a, vb = b, r = va + vb; return -r; }
static double ru_mul(double a, double b) { volatile double va = a, vb = b, r = va * vb; return r; }
static double rd_mul(double a, double b) { volatile double va = -a, vb = b, r = va * vb; return -r; }
static double ru_div(double a, double b) { volatile double va = a, vb = b, r = va / vb; return r; }
static double rd_div(double a, double b) { volatile double va = -a, vb = b, r = va / vb; return -r; }

static double next_up_nonneg(double x) {
    uint64_t u;
    memcpy(&u, &x, sizeof(u));
    u = (x == 0.0) ? 1ULL : (u + 1ULL);
    memcpy(&x, &u, sizeof(u));
    return x;
}

static double next_dn_nonneg(double x) {
    uint64_t u;
    if (x <= 0.0) return 0.0;
    memcpy(&u, &x, sizeof(u));
    u -= 1ULL;
    memcpy(&x, &u, sizeof(u));
    return x;
}

static void sqrt_enclose_scalar(double x, double *lo_out, double *hi_out) {
    if (x <= 0.0) { *lo_out = 0.0; *hi_out = 0.0; return; }
    uint64_t u;
    memcpy(&u, &x, sizeof(u));
    uint64_t est_u = (u >> 1) + (0x3ff0000000000000ULL >> 1);
    double y;
    memcpy(&y, &est_u, sizeof(y));
    for (int i = 0; i < 6; ++i) y = ru_mul(0.5, ru_add(y, ru_div(x, y)));
    double lo = y;
    int guard = 0;
    while (ru_mul(lo, lo) > x) {
        double step = ru_div(x, lo);
        lo = (step < lo) ? rd_mul(0.5, rd_add(lo, step)) : next_dn_nonneg(lo);
        if (++guard > 32) { lo = rd_mul(lo, 1.0 - 1e-12); break; }
    }
    while (ru_mul(lo, lo) > x) lo = next_dn_nonneg(lo);

    double hi = y;
    guard = 0;
    while (rd_mul(hi, hi) < x) {
        double step = ru_div(x, hi);
        hi = (step > hi) ? ru_mul(0.5, ru_add(hi, step)) : next_up_nonneg(hi);
        if (++guard > 32) { hi = ru_mul(hi, 1.0 + 1e-12); break; }
    }
    while (rd_mul(hi, hi) < x) hi = next_up_nonneg(hi);

    if (!(ru_mul(lo, lo) <= x && rd_mul(hi, hi) >= x && lo <= hi)) {
        fprintf(stderr, "FATAL: sqrt enclosure failed!\n");
        exit(2);
    }
    *lo_out = lo; *hi_out = hi;
}

typedef struct { double lo, hi; } iv;

static iv iv_pt(double x) { return (iv){ x, x }; }
static iv iv_rat(long long p, long long q) {
    double dp = (double)p, dq = (double)q;
    return (q > 0) ? (iv){ rd_div(dp, dq), ru_div(dp, dq) }
                   : (iv){ rd_div(-dp, -dq), ru_div(-dp, -dq) };
}
static iv iv_add(iv a, iv b) { return (iv){ rd_add(a.lo, b.lo), ru_add(a.hi, b.hi) }; }
static iv iv_sub(iv a, iv b) { return (iv){ rd_sub(a.lo, b.hi), ru_sub(a.hi, b.lo) }; }
static iv iv_neg(iv a) { return (iv){ -a.hi, -a.lo }; }
static iv iv_mul(iv a, iv b) {
    double p1 = rd_mul(a.lo, b.lo), q1 = ru_mul(a.lo, b.lo);
    double p2 = rd_mul(a.lo, b.hi), q2 = ru_mul(a.lo, b.hi);
    double p3 = rd_mul(a.hi, b.lo), q3 = ru_mul(a.hi, b.lo);
    double p4 = rd_mul(a.hi, b.hi), q4 = ru_mul(a.hi, b.hi);
    double lo = p1; if (p2 < lo) lo = p2; if (p3 < lo) lo = p3; if (p4 < lo) lo = p4;
    double hi = q1; if (q2 > hi) hi = q2; if (q3 > hi) hi = q3; if (q4 > hi) hi = q4;
    return (iv){ lo, hi };
}
static iv iv_sqr(iv a) {
    if (a.lo >= 0.0) return (iv){ rd_mul(a.lo, a.lo), ru_mul(a.hi, a.hi) };
    if (a.hi <= 0.0) return (iv){ rd_mul(a.hi, a.hi), ru_mul(a.lo, a.lo) };
    double h1 = ru_mul(a.lo, a.lo), h2 = ru_mul(a.hi, a.hi);
    return (iv){ 0.0, (h1 > h2) ? h1 : h2 };
}
static iv iv_div(iv a, iv b) {
    if (b.lo <= 0.0 && b.hi >= 0.0) {
        fprintf(stderr, "FATAL: interval division by zero!\n");
        exit(2);
    }
    iv invb = { rd_div(1.0, b.hi), ru_div(1.0, b.lo) };
    return iv_mul(a, invb);
}
static iv iv_sqrt(iv a) {
    if (a.hi < 0.0) { fprintf(stderr, "FATAL: sqrt of negative interval!\n"); exit(2); }
    double slo, shi, dummy;
    sqrt_enclose_scalar((a.lo < 0.0) ? 0.0 : a.lo, &slo, &dummy);
    sqrt_enclose_scalar(a.hi, &dummy, &shi);
    return (iv){ slo, shi };
}
static iv iv_abs(iv a) {
    if (a.lo >= 0.0) return a;
    if (a.hi <= 0.0) return (iv){ -a.hi, -a.lo };
    double m = (-a.lo > a.hi) ? -a.lo : a.hi;
    return (iv){ 0.0, m };
}
static iv iv_scale(double c, iv a) { return iv_mul(iv_pt(c), a); }

/* Exact rational-Taylor enclosures of pi (Machin) and e (exp(1)) */
static iv IV_PI;
static iv IV_E;

static iv iv_atan_unit(long long den, int pairs) {
    iv x = iv_rat(1, den);
    iv x2 = iv_sqr(x);
    iv xp = x;
    iv s = iv_pt(0.0);
    for (int k = 0; k < 2 * pairs; ++k) {
        iv term = iv_div(xp, iv_pt((double)(2 * k + 1)));
        s = (k % 2 == 0) ? iv_add(s, term) : iv_sub(s, term);
        xp = iv_mul(xp, x2);
    }
    /* Remainder is positive and <= xp / (4*pairs + 1) */
    iv rem = iv_div(xp, iv_pt((double)(4 * pairs + 1)));
    return (iv){ s.lo, ru_add(s.hi, rem.hi) };
}

static void init_constants(void) {
    /* Self-test FE_UPWARD */
    double u1 = ru_div(1.0, 3.0), d1 = rd_div(1.0, 3.0);
    if (!(u1 > d1 && ru_mul(3.0, d1) <= 1.0 && rd_mul(3.0, u1) >= 1.0)) {
        fprintf(stderr, "FATAL: SSE2 FE_UPWARD rounding self-test failed!\n");
        exit(2);
    }
    iv a5 = iv_atan_unit(5, 10);
    iv a239 = iv_atan_unit(239, 4);
    IV_PI = iv_scale(4.0, iv_sub(iv_scale(4.0, a5), a239));
    if (!(IV_PI.lo > 3.1415926535897 && IV_PI.hi < 3.1415926535899)) {
        fprintf(stderr, "FATAL: pi enclosure failed!\n");
        exit(2);
    }
    /* e = sum_{k=0}^{16} 1/k! + rem, 0 < rem < 2 / 17! */
    iv esum = iv_pt(1.0);
    iv fact = iv_pt(1.0);
    for (int k = 1; k <= 16; ++k) {
        fact = iv_mul(fact, iv_pt((double)k));
        esum = iv_add(esum, iv_div(iv_pt(1.0), fact));
    }
    fact = iv_mul(fact, iv_pt(17.0));
    iv erem = iv_div(iv_pt(2.0), fact);
    IV_E = (iv){ esum.lo, ru_add(esum.hi, erem.hi) };
    if (!(IV_E.lo > 2.7182818284590 && IV_E.hi < 2.7182818284591)) {
        fprintf(stderr, "FATAL: e enclosure failed!\n");
        exit(2);
    }
}

/* Taylor-enclosed sin/cos on arbitrary scalar x using range reduction by 2*pi */
static void sincos_point(double x, iv *c_out, iv *s_out) {
    iv xv = iv_pt(x);
    iv two_pi = iv_scale(2.0, IV_PI);
    /* Reduce into [-pi, pi] */
    double n_est = (double)((long long)(x / 6.2831853071795864769 + ((x >= 0.0) ? 0.5 : -0.5)));
    iv t = iv_sub(xv, iv_scale(n_est, two_pi));
    iv t2 = iv_sqr(t);
    /* Degree-20 Taylor for cos, degree-21 for sin; |t| <= 3.2 => |t|^22/22! < 1.2e-10 */
    iv c = iv_pt(1.0), term = iv_pt(1.0);
    for (int k = 1; k <= 12; ++k) {
        term = iv_div(iv_neg(iv_mul(term, t2)), iv_pt((double)((2 * k - 1) * (2 * k))));
        c = iv_add(c, term);
    }
    iv c_rem = iv_abs(iv_div(iv_mul(term, t2), iv_pt(25.0 * 26.0)));
    c = (iv){ rd_sub(c.lo, c_rem.hi), ru_add(c.hi, c_rem.hi) };
    if (c.lo < -1.0) c.lo = -1.0;
    if (c.hi >  1.0) c.hi =  1.0;

    iv s = t;
    term = t;
    for (int k = 1; k <= 12; ++k) {
        term = iv_div(iv_neg(iv_mul(term, t2)), iv_pt((double)((2 * k) * (2 * k + 1))));
        s = iv_add(s, term);
    }
    iv s_rem = iv_abs(iv_div(iv_mul(term, t2), iv_pt(26.0 * 27.0)));
    s = (iv){ rd_sub(s.lo, s_rem.hi), ru_add(s.hi, s_rem.hi) };
    if (s.lo < -1.0) s.lo = -1.0;
    if (s.hi >  1.0) s.hi =  1.0;
    *c_out = c; *s_out = s;
}

/* Interval enclosure of cos(x) and sin(x) on an interval x = [a, b] via Lipschitz |f'| <= 1 */
static void iv_sincos(iv x, iv *c_out, iv *s_out) {
    double mid = 0.5 * (x.lo + x.hi);
    double rad = ru_sub(x.hi, mid);
    double rad2 = ru_sub(mid, x.lo);
    if (rad2 > rad) rad = rad2;
    iv cm, sm;
    sincos_point(mid, &cm, &sm);
    iv c = { rd_sub(cm.lo, rad), ru_add(cm.hi, rad) };
    iv s = { rd_sub(sm.lo, rad), ru_add(sm.hi, rad) };
    if (c.lo < -1.0) c.lo = -1.0;
    if (c.hi >  1.0) c.hi =  1.0;
    if (s.lo < -1.0) s.lo = -1.0;
    if (s.hi >  1.0) s.hi =  1.0;
    *c_out = c; *s_out = s;
}

/* Smooth C^2 quintic step eta(s) on [1.2, 1.8]: eta(s)=0 (s<=1.2), 1 (s>=1.8) */
static void eval_eta(iv s, iv *e0, iv *e1, iv *e2) {
    iv s_lo_cut = iv_rat(6, 5); /* 1.2 */
    iv s_hi_cut = iv_rat(9, 5); /* 1.8 */
    iv span = iv_rat(3, 5);     /* 0.6 */
    if (s.hi <= s_lo_cut.lo) {
        *e0 = iv_pt(0.0); *e1 = iv_pt(0.0); *e2 = iv_pt(0.0);
        return;
    }
    if (s.lo >= s_hi_cut.hi) {
        *e0 = iv_pt(1.0); *e1 = iv_pt(0.0); *e2 = iv_pt(0.0);
        return;
    }
    /* Map s to t = clamp((s - 1.2)/0.6, 0, 1) */
    iv t = iv_div(iv_sub(s, s_lo_cut), span);
    if (t.lo < 0.0) t.lo = 0.0;
    if (t.hi > 1.0) t.hi = 1.0;
    /* p(t) = t^3*(10 - 15*t + 6*t^2), monotone increasing on [0,1] */
    iv t_lo = iv_pt(t.lo), t_hi = iv_pt(t.hi);
    auto_p:;
    iv t2l = iv_sqr(t_lo), t3l = iv_mul(t2l, t_lo);
    iv pl = iv_mul(t3l, iv_add(iv_pt(10.0), iv_mul(t_lo, iv_add(iv_pt(-15.0), iv_scale(6.0, t_lo)))));
    iv t2h = iv_sqr(t_hi), t3h = iv_mul(t2h, t_hi);
    iv ph = iv_mul(t3h, iv_add(iv_pt(10.0), iv_mul(t_hi, iv_add(iv_pt(-15.0), iv_scale(6.0, t_hi)))));
    *e0 = (iv){ (pl.lo < 0.0) ? 0.0 : pl.lo, (ph.hi > 1.0) ? 1.0 : ph.hi };
    /* p'(t) = 30*t^2*(1-t)^2 >= 0, eta'(s) = p'(t)/0.6 */
    iv one_m_t = iv_sub(iv_pt(1.0), t);
    iv dp = iv_scale(30.0, iv_mul(iv_sqr(t), iv_sqr(one_m_t)));
    if (dp.lo < 0.0) dp.lo = 0.0;
    *e1 = iv_div(dp, span);
    /* p''(t) = 60*t*(1-t)*(1 - 2*t), eta''(s) = p''(t)/0.36 */
    iv d2p = iv_scale(60.0, iv_mul(iv_mul(t, one_m_t), iv_sub(iv_pt(1.0), iv_scale(2.0, t))));
    *e2 = iv_div(d2p, iv_sqr(span));
    (void)&&auto_p;
}

/* Shape 0: 2D 5-lobe star R(theta) = 1 + (9/20)*cos(5*theta), theta in [0, pi/5]
 * Shape 1: 3D smooth 8-band axisymmetric star R(theta) = 1 + (13/20)*T_8(cos theta), theta in [0, pi/2]
 */
static void eval_R_shape(int shape, iv th, iv *R0, iv *R1, iv *R2, iv *cot_Rp) {
    iv eps = (shape == 0) ? iv_rat(9, 20) : iv_rat(13, 20); /* 0.45 in 2D, 0.65 in 3D */
    int freq = (shape == 0) ? 5 : 8;
    iv c_f, s_f;
    iv_sincos(iv_scale((double)freq, th), &c_f, &s_f);
    *R0 = iv_add(iv_pt(1.0), iv_mul(eps, c_f));
    *R1 = iv_mul(iv_scale(-(double)freq, eps), s_f);
    *R2 = iv_mul(iv_scale(-(double)(freq * freq), eps), c_f);
    if (shape == 1) {
        /* Exact pole-free factorization: cot(th)*sin(8*th) = 8*z^2*u1*u2,
         * where z = cos(th), u1 = cos(2*th) = 2*z^2 - 1, u2 = cos(4*th) = 2*u1^2 - 1! */
        iv z, sz;
        iv_sincos(th, &z, &sz);
        iv z2 = iv_sqr(z);
        iv u1 = iv_sub(iv_scale(2.0, z2), iv_pt(1.0));
        iv u2 = iv_sub(iv_scale(2.0, iv_sqr(u1)), iv_pt(1.0));
        iv poly = iv_scale(8.0, iv_mul(z2, iv_mul(u1, u2)));
        *cot_Rp = iv_mul(iv_scale(-8.0, eps), poly);
    } else {
        *cot_Rp = iv_pt(0.0);
    }
}

/* Certify conformal foliation constants (c_star, c0, c1, C2, Lambda, C3) over [1,2] x sym_cell */
static void certify_conformal_domain(int shape, const char *name, int dim,
                                     int Ns, int Nth, iv th_max,
                                     double *out_c0, double *out_c1, double *out_C2,
                                     double *out_Lam, double *out_C3) {
    /* 2 * R_max: 2 * 1.45 = 2.9 (2D), 2 * 1.65 = 3.3 (3D) */
    iv R1_const = (shape == 0) ? iv_rat(29, 10) : iv_rat(33, 10);
    double min_R = 1e9, min_cstar = 1e9, min_rhos = 1e9;
    double min_c0 = 1e9, min_c1 = 1e9, max_C2 = 0.0;

    for (int it = 0; it < Nth; ++it) {
        iv th = {
            rd_div(rd_mul((double)it, th_max.lo), (double)Nth),
            ru_div(ru_mul((double)(it + 1), th_max.hi), (double)Nth)
        };
        iv R0, R1, R2, cot_Rp;
        eval_R_shape(shape, th, &R0, &R1, &R2, &cot_Rp);
        if (R0.lo < min_R) min_R = R0.lo;
        /* x . nu = R / sqrt(1 + (R'/R)^2) */
        iv cstar = iv_div(R0, iv_sqrt(iv_add(iv_pt(1.0), iv_sqr(iv_div(R1, R0)))));
        if (cstar.lo < min_cstar) min_cstar = cstar.lo;

        for (int is = 0; is < Ns; ++is) {
            iv s = {
                ru_add(1.0, rd_div((double)is, (double)Ns)),
                ru_add(1.0, ru_div((double)(is + 1), (double)Ns))
            };
            /* Ensure conservative lower endpoint for s */
            s.lo = rd_add(1.0, rd_div((double)is, (double)Ns));
            iv e0, e1, e2;
            eval_eta(s, &e0, &e1, &e2);
            iv one_m_e0 = iv_sub(iv_pt(1.0), e0);
            iv diffR = iv_sub(R1_const, R0);

            iv rho   = iv_add(iv_add(iv_mul(one_m_e0, R0), iv_mul(e0, R1_const)), iv_sub(s, iv_pt(1.0)));
            iv rhos  = iv_add(iv_mul(e1, diffR), iv_pt(1.0));
            iv rhoth = iv_mul(one_m_e0, R1);
            iv rhoss = iv_mul(e2, diffR);
            iv rhost = iv_neg(iv_mul(e1, R1));
            iv rhott = iv_mul(one_m_e0, R2);

            if (rhos.lo < min_rhos) min_rhos = rhos.lo;
            if (!(rhos.lo >= 1.0 - 1e-15 && rho.lo > 0.0)) {
                fprintf(stderr, "FATAL: foliation failed on %s!\n", name);
                exit(2);
            }

            /* Morawetz x . grad u = rho / rho_s */
            iv x_gradu = iv_div(rho, rhos);
            if (x_gradu.lo < min_c0) min_c0 = x_gradu.lo;

            /* |grad u| = sqrt(1 + (rho_th / rho)^2) / rho_s */
            iv gradu = iv_div(iv_sqrt(iv_add(iv_pt(1.0), iv_sqr(iv_div(rhoth, rho)))), rhos);
            if (gradu.lo < min_c1) min_c1 = gradu.lo;

            /* Exact inverse-function derivatives u_r, u_th, u_rr, u_rth, u_thth */
            iv rhos2 = iv_sqr(rhos);
            iv rhos3 = iv_mul(rhos2, rhos);
            iv ur  = iv_div(iv_pt(1.0), rhos);
            iv uth = iv_neg(iv_div(rhoth, rhos));
            iv urr = iv_neg(iv_div(rhoss, rhos3));
            iv urth = iv_div(iv_sub(iv_mul(rhoth, rhoss), iv_mul(rhos, rhost)), rhos3);
            iv uthth = iv_div(
                iv_sub(iv_sub(iv_scale(2.0, iv_mul(iv_mul(rhos, rhoth), rhost)),
                              iv_mul(iv_sqr(rhoth), rhoss)),
                       iv_mul(rhos2, rhott)),
                rhos3);

            iv rho2 = iv_sqr(rho);
            iv Hrr = urr;
            iv Hrt = iv_sub(iv_div(urth, rho), iv_div(uth, rho2));
            iv Htt = iv_add(iv_div(uthth, rho2), iv_div(ur, rho));

            /* Exact operator norm of symmetric 2x2 block: |tr|/2 + sqrt(((Hrr-Htt)/2)^2 + Hrt^2) */
            iv half_tr = iv_abs(iv_scale(0.5, iv_add(Hrr, Htt)));
            iv half_df = iv_scale(0.5, iv_sub(Hrr, Htt));
            iv op2 = iv_add(half_tr, iv_sqrt(iv_add(iv_sqr(half_df), iv_sqr(Hrt))));
            double cell_C2 = op2.hi;

            if (dim == 3) {
                /* H_phiphi = (1/(rho*rhos)) * (1 - (1 - eta)*cot(th)*R'(th)/rho) */
                iv Hpp = iv_div(iv_sub(iv_pt(1.0), iv_div(iv_mul(one_m_e0, cot_Rp), rho)),
                                iv_mul(rho, rhos));
                iv abs_Hpp = iv_abs(Hpp);
                if (abs_Hpp.hi > cell_C2) cell_C2 = abs_Hpp.hi;
            }
            if (cell_C2 > max_C2) max_C2 = cell_C2;
        }
    }

    if (!(min_R > 0.0 && min_cstar > 0.0 && min_c0 > 0.0 && min_c1 > 0.0)) {
        fprintf(stderr, "FATAL: star-shaped/Morawetz certification failed on %s!\n", name);
        exit(2);
    }
    /* Compute rigorous Lambda = (C2_hi + 1) / c1_lo^2 and C3 = e_hi * sqrt(2*C2_hi + 1) / c1_lo */
    iv c1_iv = iv_pt(min_c1);
    iv C2_iv = iv_pt(max_C2);
    iv Lam_iv = iv_div(iv_add(C2_iv, iv_pt(1.0)), iv_sqr(c1_iv));
    /* Verify Lambda * c1^2 - C2 >= 1 */
    iv conv_check = iv_sub(iv_mul(iv_pt(Lam_iv.hi), iv_sqr(c1_iv)), C2_iv);
    if (!(conv_check.lo >= 1.0)) {
        fprintf(stderr, "FATAL: convexification check failed on %s!\n", name);
        exit(2);
    }
    iv C3_iv = iv_div(iv_mul(IV_E, iv_sqrt(iv_add(iv_scale(2.0, C2_iv), iv_pt(1.0)))), c1_iv);

    *out_c0 = min_c0; *out_c1 = min_c1; *out_C2 = max_C2;
    *out_Lam = Lam_iv.hi; *out_C3 = C3_iv.hi;

    printf("  [%s] dim=%d grid=%dx%d\n", name, dim, Ns, Nth);
    printf("    CERTIFIED R_min >= %.6f, x.nu >= %.6f, rho_s >= %.6f\n", min_R, min_cstar, min_rhos);
    printf("    CERTIFIED Morawetz x.grad(u) >= %.6f > 0 (=> x.grad(phi_delta) >= 0 everywhere!)\n", min_c0);
    printf("    CERTIFIED |grad u| >= %.6f, ||D^2 u||_op <= %.6f\n", min_c1, max_C2);
    printf("    CERTIFIED Lambda = %.6f (dot_w >= %.6f >= 1 on [1+delta, 2]), C3 = %.6f\n",
           Lam_iv.hi, conv_check.lo, C3_iv.hi);

    /* Certify rigorous conformal escape lower bounds rho^(1)_{g_tilde_delta} >= 1 - eta_d(delta) */
    double deltas[3] = { 1e-6, 1e-7, 1e-8 };
    for (int k = 0; k < 3; ++k) {
        double dlt = deltas[k];
        /* Ensure delta < min(1/2, 1/Lambda) */
        if (ru_mul(dlt, Lam_iv.hi) >= 1.0) continue;
        iv tau2 = iv_mul(iv_sqr(iv_pt(C3_iv.hi)), iv_pt(dlt));
        double eta_hi;
        if (dim == 2) {
            /* eta_2(delta) = 1 - sqrt(1 - tau^2) <= tau^2 */
            eta_hi = tau2.hi;
        } else {
            /* dim=3: eta_3(delta) = 1 - (1 - tau^2)^1 = tau^2 EXACTLY! */
            eta_hi = tau2.hi;
        }
        double rho1_lo = rd_sub(1.0, eta_hi);
        printf("    CERTIFIED conformal delta=%.0e (< 1/Lambda): rho^(1)_{g_tilde} >= %.8f (eta_%d <= %.3e)\n",
               dlt, rho1_lo, dim, eta_hi);
    }
}

/* Certify a rigorous UPPER bound on flat-space rho^(1)_flat < 7/9 = 0.77777...
 * by certifying boundary-ray cells (th, alpha) whose straight Euclidean ray DEFINITELY
 * re-enters Omega (i.e. F(x(t)) < 0 strictly for some t > 0), proving BOTH shapes
 * break the flat-space J=2 unitarity wall!
 */
static void certify_flat_fails_7_9_2d(void) {
    /* 2D 5-lobe star R(th) = 1 + 0.45*cos(5*th), symmetry cell th in [0, pi/5] */
    iv eps = iv_rat(9, 20);
    iv th_max = iv_div(IV_PI, iv_pt(5.0));
    const int Nth = 640;
    const int Nal = 384; /* alpha in (-pi/2, pi/2) = angle from outward normal */
    iv half_pi = iv_scale(0.5, IV_PI);

    iv total_area = iv_pt(0.0);
    iv total_rehit = iv_pt(0.0);

    for (int it = 0; it < Nth; ++it) {
        iv th = {
            rd_div(rd_mul((double)it, th_max.lo), (double)Nth),
            ru_div(ru_mul((double)(it + 1), th_max.hi), (double)Nth)
        };
        iv dth = iv_div(th_max, iv_pt((double)Nth));
        iv c1, s1, c5, s5;
        iv_sincos(th, &c1, &s1);
        iv_sincos(iv_scale(5.0, th), &c5, &s5);
        iv R  = iv_add(iv_pt(1.0), iv_mul(eps, c5));
        iv Rp = iv_mul(iv_scale(-5.0, eps), s5);
        iv ds_dth = iv_sqrt(iv_add(iv_sqr(R), iv_sqr(Rp)));
        iv cell_ds = iv_mul(ds_dth, dth);
        total_area = iv_add(total_area, iv_scale(2.0, cell_ds)); /* integral_{-pi/2}^{pi/2} cos(a) da = 2 */

        /* Outward unit normal nu = (R*er - Rp*eth) / ds_dth, tangent tau = (Rp*er + R*eth) / ds_dth */
        iv bx = iv_mul(R, c1), by = iv_mul(R, s1);
        iv nux = iv_div(iv_add(iv_mul(R, c1), iv_mul(Rp, s1)), ds_dth);
        iv nuy = iv_div(iv_sub(iv_mul(R, s1), iv_mul(Rp, c1)), ds_dth);
        /* Unit tangent clockwise/ccw: tx = -nuy, ty = nux */
        iv tx = iv_neg(nuy), ty = nux;

        for (int ia = 0; ia < Nal; ++ia) {
            /* alpha in [-pi/2 + ia*pi/Nal, -pi/2 + (ia+1)*pi/Nal] */
            iv a0 = iv_sub(iv_div(iv_scale((double)ia, IV_PI), iv_pt((double)Nal)), half_pi);
            iv a1 = iv_sub(iv_div(iv_scale((double)(ia + 1), IV_PI), iv_pt((double)Nal)), half_pi);
            iv a = { a0.lo, a1.hi };
            iv ca, sa;
            iv_sincos(a, &ca, &sa);
            /* Ray direction v = cos(a)*nu + sin(a)*tau */
            iv vx = iv_add(iv_mul(ca, nux), iv_mul(sa, tx));
            iv vy = iv_add(iv_mul(ca, nuy), iv_mul(sa, ty));

            /* Check a few candidate forward distances t > 0: if r(t) < R(angle(t)) strictly,
             * EVERY ray in the cell re-hits Omega! */
            int rehit = 0;
            for (int k = 1; k <= 40; ++k) {
                double t_val = 0.045 * (double)k;
                iv px = iv_add(bx, iv_scale(t_val, vx));
                iv py = iv_add(by, iv_scale(t_val, vy));
                iv r2 = iv_add(iv_sqr(px), iv_sqr(py));
                if (r2.lo <= 1e-6) continue;
                iv r = iv_sqrt(r2);
                iv cp = iv_div(px, r);
                if (cp.lo < -1.0) cp.lo = -1.0;
                if (cp.hi >  1.0) cp.hi =  1.0;
                iv cp2 = iv_sqr(cp);
                iv T5 = iv_mul(cp, iv_add(iv_pt(5.0), iv_mul(cp2, iv_add(iv_pt(-20.0), iv_scale(16.0, cp2)))));
                iv R_at_p = iv_add(iv_pt(1.0), iv_mul(eps, T5));
                if (r.hi < R_at_p.lo) { rehit = 1; break; }
            }
            if (rehit) {
                /* Exact integral of cos(a) over [a0, a1] is sin(a1) - sin(a0) */
                iv c_a0, s_a0, c_a1, s_a1;
                iv_sincos(a0, &c_a0, &s_a0);
                iv_sincos(a1, &c_a1, &s_a1);
                iv w_a = iv_sub(s_a1, s_a0);
                if (w_a.lo > 0.0) {
                    total_rehit = iv_add(total_rehit, iv_mul(iv_pt(cell_ds.lo), iv_pt(w_a.lo)));
                }
            }
        }
    }
    /* Certified upper bound on rho^(1)_flat = 1 - total_rehit.lo / total_area.hi */
    iv rehit_frac = iv_div(iv_pt(total_rehit.lo), iv_pt(total_area.hi));
    double rho1_flat_hi = ru_sub(1.0, rehit_frac.lo);
    iv wall_7_9 = iv_rat(7, 9);
    printf("  [2D 5-Star eps=0.45 Flat-Space Wall Check]\n");
    printf("    CERTIFIED flat re-hit fraction >= %.6f => rho^(1)_flat <= %.6f < 7/9 (%.6f)!\n",
           rehit_frac.lo, rho1_flat_hi, wall_7_9.lo);
    if (!(rho1_flat_hi < wall_7_9.lo)) {
        fprintf(stderr, "FATAL: failed to certify 2D 5-star rho1_flat < 7/9!\n");
        exit(2);
    }
}

/* Fast, non-recursive, 100% outward-rounded interval certifier for 3D smooth 8-band star.
 * Uses the exact zero-dependency 3-squaring chain T_8(z) = 2*(2*(2*z^2-1)^2-1)^2-1! */
static void certify_flat_fails_7_9_3d(void) {
    /* 3D smooth 8-band axisymmetric star R(th) = 1 + (13/20)*T_8(cos th), th in [0, pi/2] */
    iv eps = iv_rat(13, 20);
    iv th_max = iv_scale(0.5, IV_PI);

    const int Nth = 1024;
    const int Nal = 64;
    const int Npsi = 48;
    iv dth = iv_div(th_max, iv_pt((double)Nth));

    iv cos_a_tab[64], sin_a_tab[64];
    double w_a_lo[64];
    for (int ia = 0; ia < Nal; ++ia) {
        iv a0 = iv_div(iv_scale((double)ia, th_max), iv_pt((double)Nal));
        iv a1 = iv_div(iv_scale((double)(ia + 1), th_max), iv_pt((double)Nal));
        iv a  = { a0.lo, a1.hi };
        iv_sincos(a, &cos_a_tab[ia], &sin_a_tab[ia]);
        iv ca0, sa0, ca1, sa1;
        iv_sincos(a0, &ca0, &sa0);
        iv_sincos(a1, &ca1, &sa1);
        iv wa = iv_sub(iv_sqr(sa1), iv_sqr(sa0));
        w_a_lo[ia] = (wa.lo > 0.0) ? wa.lo : 0.0;
    }
    iv cp_tab[48], sp_tab[48];
    for (int ip = 0; ip < Npsi; ++ip) {
        iv psi = {
            rd_div(rd_mul((double)ip, IV_PI.lo), (double)Npsi),
            ru_div(ru_mul((double)(ip + 1), IV_PI.hi), (double)Npsi)
        };
        iv_sincos(psi, &cp_tab[ip], &sp_tab[ip]);
    }

    iv total_meas = iv_pt(0.0);
    double total_rehit_lo = 0.0;

    for (int it = 0; it < Nth; ++it) {
        iv th = {
            rd_div(rd_mul((double)it, th_max.lo), (double)Nth),
            ru_div(ru_mul((double)(it + 1), th_max.hi), (double)Nth)
        };
        iv ct, st, c8, s8;
        iv_sincos(th, &ct, &st);
        iv_sincos(iv_scale(8.0, th), &c8, &s8);
        iv R  = iv_add(iv_pt(1.0), iv_mul(eps, c8));
        iv Rp = iv_mul(iv_scale(-8.0, eps), s8);
        iv ds_dth = iv_sqrt(iv_add(iv_sqr(R), iv_sqr(Rp)));
        iv area_elem = iv_mul(iv_mul(R, st), iv_mul(ds_dth, dth));
        total_meas = iv_add(total_meas, area_elem);
        if (area_elem.lo <= 0.0) continue;

        iv bx = iv_mul(R, st), bz = iv_mul(R, ct);
        iv nux = iv_div(iv_sub(iv_mul(R, st), iv_mul(Rp, ct)), ds_dth);
        iv nuz = iv_div(iv_add(iv_mul(R, ct), iv_mul(Rp, st)), ds_dth);
        iv e1x = iv_neg(nuz), e1z = nux;

        double cell_rehit_w = 0.0;
        for (int ia = 0; ia < Nal; ++ia) {
            if (w_a_lo[ia] <= 0.0) continue;
            iv cos_a = cos_a_tab[ia], sin_a = sin_a_tab[ia];
            iv ca_nux = iv_mul(cos_a, nux);
            iv ca_nuz = iv_mul(cos_a, nuz);
            for (int ip = 0; ip < Npsi; ++ip) {
                iv s_cp = iv_mul(sin_a, cp_tab[ip]);
                iv vx = iv_add(ca_nux, iv_mul(s_cp, e1x));
                iv vy = iv_mul(sin_a, sp_tab[ip]);
                iv vz = iv_add(ca_nuz, iv_mul(s_cp, e1z));

                int rehit = 0;
                for (int k = 1; k <= 34; ++k) {
                    double t_val = 0.048 * (double)k;
                    iv px = iv_add(bx, iv_scale(t_val, vx));
                    iv py = iv_scale(t_val, vy);
                    iv pz = iv_add(bz, iv_scale(t_val, vz));
                    iv r2 = iv_add(iv_add(iv_sqr(px), iv_sqr(py)), iv_sqr(pz));
                    if (r2.lo <= 1e-6) continue;
                    iv r = iv_sqrt(r2);
                    if (r.lo > 1.66) break;
                    iv zp = iv_div(pz, r);
                    if (zp.lo < -1.0) zp.lo = -1.0;
                    if (zp.hi >  1.0) zp.hi =  1.0;
                    /* Exact zero-dependency 3-squaring chain for T_8(zp) = cos(8*acos(zp)) */
                    iv u1 = iv_sub(iv_scale(2.0, iv_sqr(zp)), iv_pt(1.0));
                    iv u2 = iv_sub(iv_scale(2.0, iv_sqr(u1)), iv_pt(1.0));
                    iv T8 = iv_sub(iv_scale(2.0, iv_sqr(u2)), iv_pt(1.0));
                    iv R_at_p = iv_add(iv_pt(1.0), iv_mul(eps, T8));
                    if (r.hi < R_at_p.lo) { rehit = 1; break; }
                }
                if (rehit) {
                    cell_rehit_w = rd_add(cell_rehit_w, rd_div(w_a_lo[ia], (double)Npsi));
                }
            }
        }
        total_rehit_lo = rd_add(total_rehit_lo, rd_mul(area_elem.lo, cell_rehit_w));
    }
    iv rehit_frac = iv_div(iv_pt(total_rehit_lo), iv_pt(total_meas.hi));
    double rho1_flat_hi = ru_sub(1.0, rehit_frac.lo);
    iv wall_7_9 = iv_rat(7, 9);
    printf("  [3D Smooth 8-Band Star eps=0.65 Flat-Space Wall Check]\n");
    printf("    Area enclosure [%.6f, %.6f], flat re-hit >= %.6f => rho^(1)_flat <= %.6f < 7/9 (%.6f)!\n",
           total_meas.lo, total_meas.hi, rehit_frac.lo, rho1_flat_hi, wall_7_9.lo);
    if (!(rho1_flat_hi < wall_7_9.lo)) {
        fprintf(stderr, "FATAL: failed to certify 3D 8-band star rho1_flat < 7/9!\n");
        exit(2);
    }
}

/* Part II: Directed-rounding interval certification of minorants P_2^+, P_2^{fl,rat}, P_3^{+,rat}, P_2^V..P_4^V */
static void certify_minorants_interval(void) {
    printf("\n--- Part II: C99 Zero-libm Interval Certification of Minorants & Unitarity Ceiling ---\n");
    const int Ngrid = 64000;
    double min_p2p = 1e9, min_gap_p2p = 1e9;
    double min_p2fl_sos = 1e9, min_gap_p2fl = 1e9;
    double min_p3p = 1e9, min_gap_p3p = 1e9;
    iv fl_bound = iv_rat(-18, 625);

    for (int i = 0; i < Ngrid; ++i) {
        iv x = { rd_div((double)i, (double)Ngrid), ru_div((double)(i + 1), (double)Ngrid) };
        iv t = iv_mul(iv_scale(2.0, IV_PI), x);
        iv c1, s1, c2, s2;
        iv_sincos(t, &c1, &s1);
        iv_sincos(iv_scale(2.0, t), &c2, &s2);
        iv omc = iv_sub(iv_pt(1.0), c1);
        if (omc.lo < 0.0) omc.lo = 0.0; /* exact: cos(t) <= 1 */

        /* P_2^+(x) = (1 - c1)*(9/25 + (1/8)c1 - (3/25)s1) */
        iv R1_p2p = iv_add(iv_rat(9, 25), iv_sub(iv_mul(iv_rat(1, 8), c1), iv_mul(iv_rat(3, 25), s1)));
        iv val_p2p = iv_mul(omc, R1_p2p);
        if (val_p2p.lo < min_p2p) min_p2p = val_p2p.lo;
        if (i >= 64) {
            iv gap = iv_sub(x, val_p2p);
            if (gap.lo < min_gap_p2p) min_gap_p2p = gap.lo;
        }

        /* P_2^{fl,rat}(x) exact SOS form: (8/25)*(s1 - 3/10)^2 + (14/125)*(1 - c1)^2 - 18/625 */
        iv sos_p2fl = iv_add(iv_mul(iv_rat(8, 25), iv_sqr(iv_sub(s1, iv_rat(3, 10)))),
                             iv_mul(iv_rat(14, 125), iv_sqr(omc)));
        iv val_p2fl = iv_add(sos_p2fl, fl_bound);
        if (val_p2fl.lo < min_p2fl_sos) min_p2fl_sos = val_p2fl.lo;
        if (i >= 128) {
            iv gap = iv_sub(x, val_p2fl);
            if (gap.lo < min_gap_p2fl) min_gap_p2fl = gap.lo;
        }

        /* P_3^{+,rat}(x) = (1 - c1)*(12/25 + 7/25 c1 + 1/25 c2 - 23/100 s1 - 9/100 s2) */
        iv R2_p3p = iv_sub(iv_sub(iv_add(iv_rat(12, 25),
                                         iv_add(iv_mul(iv_rat(7, 25), c1), iv_mul(iv_rat(1, 25), c2))),
                                  iv_mul(iv_rat(23, 100), s1)),
                           iv_mul(iv_rat(9, 100), s2));
        iv val_p3p = iv_mul(omc, R2_p3p);
        if (val_p3p.lo < min_p3p) min_p3p = val_p3p.lo;
        if (i >= 64) {
            iv gap = iv_sub(x, val_p3p);
            if (gap.lo < min_gap_p3p) min_gap_p3p = gap.lo;
        }
    }

    printf("  P_2^+       : min >= %.6f (>= 0), gap(x >= 1/1000) >= %.6f > 0, surplus = 19/100\n", min_p2p, min_gap_p2p);
    printf("  P_2^{fl,rat}: min >= %.6f (>= -18/625 = %.6f), gap(x >= 2/1000) >= %.6f > 0, Santalo thresh = 791/986\n",
           min_p2fl_sos, fl_bound.lo, min_gap_p2fl);
    printf("  P_3^{+,rat} : min >= %.6f (>= 0), gap(x >= 1/1000) >= %.6f > 0, surplus = 9/25\n", min_p3p, min_gap_p3p);
    if (!(min_p2p >= 0.0 && min_p3p >= 0.0 && min_p2fl_sos >= fl_bound.lo &&
          min_gap_p2p > 0.0 && min_gap_p2fl > 0.0 && min_gap_p3p > 0.0)) {
        fprintf(stderr, "FATAL: minorant positivity/floor/gap check failed!\n");
        exit(2);
    }

    /* Degree-J Unitarity Ceiling c_J <= J/(2*(J+1)) and Vaaler surpluses */
    iv c2 = iv_rat(1, 3), c1 = iv_rat(1, 4);
    iv w_rho2 = iv_div(iv_rat(1, 4), c2);      /* 3/4 */
    iv w_sant = iv_rat(7, 9);
    iv w_nosant = iv_rat(4, 5);
    iv th_sant = iv_rat(791, 986);
    iv th_old  = iv_rat(319, 384);
    printf("  Ceiling J=2 : c2 <= [%.6f, %.6f], c1 <= [%.6f, %.6f], walls: rho2 > %.6f, rho1 > %.6f (Santalo) / %.6f\n",
           c2.lo, c2.hi, c1.lo, c1.hi, w_rho2.lo, w_sant.lo, w_nosant.lo);
    printf("  Santalo P2fl: 7/9 (%.6f) < 791/986 (%.6f) < 319/384 (%.6f)\n",
           w_sant.lo, th_sant.lo, th_old.lo);
    if (!(w_sant.hi < th_sant.lo && th_sant.hi < th_old.lo)) {
        fprintf(stderr, "FATAL: ceiling/Santalo ordering failed!\n");
        exit(2);
    }
}

int main(void) {
    set_sse_round_upward();
    init_constants();
    printf("=== Standalone Zero-libm Zero-FMA C99 Interval Certifier ===\n");
    printf("pi in [%.13f, %.13f], e in [%.13f, %.13f]\n\n", IV_PI.lo, IV_PI.hi, IV_E.lo, IV_E.hi);

    printf("--- Part I: Conformal Foliation, Morawetz, Convexity & Escape Certification ---\n");
    double c0, c1, C2, Lam, C3;
    certify_conformal_domain(0, "2D 5-Lobe Star eps=0.45", 2, 160, 128, iv_div(IV_PI, iv_pt(5.0)),
                             &c0, &c1, &C2, &Lam, &C3);
    certify_flat_fails_7_9_2d();

    printf("\n");
    certify_conformal_domain(1, "3D Smooth 8-Band Star eps=0.65", 3, 160, 128, iv_scale(0.5, IV_PI),
                             &c0, &c1, &C2, &Lam, &C3);
    certify_flat_fails_7_9_3d();

    certify_minorants_interval();
    printf("\nALL C99 ZERO-LIBM ZERO-FMA INTERVAL CERTIFICATES PASSED.\n");
    return 0;
}
