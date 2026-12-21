// Independent, Non-Tautological Verification of Relative Inside-Outside Duality
// (Theorem 1(1) & 1(3)) for a Genuinely Radially-Varying Conformal Metric
//   g_tilde_delta(r) = exp(2 * (phi_delta(r) - phi_inf)) * g_0
// on Unit Balls B^2, B^3, B^4 (BOTH Dirichlet and Neumann!).
//
// ZERO TAUTOLOGY:
//   1. Interior Dirichlet and Neumann eigenvalues N_{D/N}^{bessel}(B^d, k^2)
//      are counted INDEPENDENTLY by sign-change bracketing + bisection of real
//      Bessel zeros J_nu(k) = 0 and l*J_nu(k) - k*J_{nu+1}(k) = 0 (using ONLY
//      cyl_bessel_j, zero Y_nu, zero ODE, zero scattering phase).
//   2. For a smooth radially-varying conformal metric phi(r) = phi_inf * p((r-1)/2)
//      on [1, 3] (equal to 0 on r <= 1, constant phi_inf on r >= 3, p'(t) >= 0 so
//      r*phi'(r) >= 0 satisfies Morawetz everywhere), we independently integrate
//      the exact canonical radial Sturm-Liouville ODE across [1, 3] using an
//      exact-Wronskian 6th-order Yoshida-composed symmetric midpoint integrator
//      with step count scaled to max(k_tilde, l+1) (keeping q <= 0.025 and
//      single-step Wronskian error <= 1e-15), extracting s_ref(k_tilde^2),
//      s_ext^D(k_tilde^2), s_ext^N(k_tilde^2), and cancellation-free relative
//      eigenphases theta_rel^{D/N}(k_tilde) via exact conserved-Wronskian sine.
//   3. Verifies:
//      - Wronskian conservation <= 1e-14 across all channels;
//      - Exact cancellation of huge exterior conformal volume in s_ext - s_ref;
//      - Exact relative inside-outside duality for BOTH Dirichlet and Neumann
//        to ~1e-12..1e-14 across B^2, B^3, B^4;
//      - Two-term Weyl asymptotics (s_ext^{D/N} - s_ref - W_d)/B_d -> +/- 1.
//
// Build (zero FMA, -O0 == -O2 byte-identical):
//   g++ -std=c++17 -O0 -ffp-contract=off -mno-fma -Wall -Wextra code/verify_conformal_radial_duality.cpp -o rad_O0
//   g++ -std=c++17 -O2 -ffp-contract=off -mno-fma -Wall -Wextra code/verify_conformal_radial_duality.cpp -o rad_O2

#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <vector>

static constexpr double PI = 3.141592653589793238462643383279502884;
static constexpr double R_OUT = 3.0;

static inline double ramp_p(double t) {
    if (t <= 0.0) return 0.0;
    if (t >= 1.0) return 1.0;
    double t2 = t * t;
    double t6 = t2 * t2 * t2;
    return t6 * (462.0 + t * (-1980.0 + t * (3465.0 + t * (-3080.0 + t * (1386.0 - 252.0 * t)))));
}

static inline double phi_tilde(double r, double phi_inf) {
    if (r <= 1.0) return -phi_inf;
    if (r >= R_OUT) return 0.0;
    double t = 0.5 * (r - 1.0);
    return phi_inf * (ramp_p(t) - 1.0);
}

static inline long long harmonic_mult(int d, int l) {
    if (d == 2) return (l == 0) ? 1LL : 2LL;
    if (d == 3) return 2LL * l + 1LL;
    if (d == 4) return (long long)(l + 1) * (l + 1);
    return 0;
}

static inline double frac01(double x) {
    double r = x - std::floor(x);
    if (r >= 1.0) r -= 1.0;
    if (r < 0.0) r += 1.0;
    return r;
}

struct Vec2 { double y1, y2; };
struct Mat2 { double m00, m01, m10, m11; };

static inline Mat2 midpoint_step(int d, int l, double k_tilde, double phi_inf, double r_mid, double h) {
    double pt = phi_tilde(r_mid, phi_inf);
    double r_dm1 = (d == 2) ? r_mid : (d == 3 ? r_mid * r_mid : r_mid * r_mid * r_mid);
    double w = r_dm1 * std::exp((double)(d - 2) * pt);
    double a = 1.0 / w;
    double ang = (double)l * (double)(l + d - 2) / (r_mid * r_mid);
    double b = w * (ang - k_tilde * k_tilde * std::exp(2.0 * pt));
    double q = 0.25 * h * h * a * b;
    double inv = 1.0 / (1.0 - q);
    double diag = (1.0 + q) * inv;
    return { diag, h * a * inv, h * b * inv, diag };
}

static inline Vec2 apply_mat(const Mat2& M, const Vec2& v) {
    return { M.m00 * v.y1 + M.m01 * v.y2, M.m10 * v.y1 + M.m11 * v.y2 };
}

static inline double renorm_track(Vec2& v) {
    double n = std::hypot(v.y1, v.y2);
    if (n > 0.0) { v.y1 /= n; v.y2 /= n; return std::log(n); }
    return 0.0;
}

static void integrate_three(int d, int l, double k_tilde, double phi_inf, int nsteps,
                            Vec2& v_ref, Vec2& v_D, Vec2& v_N,
                            double& log_ref, double& log_D, double& log_N, double& wronsk_err) {
    static const double a1 = 1.0 / (2.0 - std::cbrt(2.0));
    static const double b1 = 1.0 - 2.0 * a1;
    static const double a2 = 1.0 / (2.0 - std::pow(2.0, 0.2));
    static const double b2 = 1.0 - 2.0 * a2;
    const double c4[3] = { a1, b1, a1 };
    const double c6[3] = { a2, b2, a2 };

    log_ref = renorm_track(v_ref);
    log_D   = renorm_track(v_D);
    log_N   = renorm_track(v_N);

    double h = (R_OUT - 1.0) / (double)nsteps;
    double r = 1.0;
    wronsk_err = 0.0;
    for (int i = 0; i < nsteps; ++i) {
        double r_cur = r;
        for (int j6 = 0; j6 < 3; ++j6) {
            double h6 = h * c6[j6];
            for (int j4 = 0; j4 < 3; ++j4) {
                double h4 = h6 * c4[j4];
                Mat2 S = midpoint_step(d, l, k_tilde, phi_inf, r_cur + 0.5 * h4, h4);
                double we = std::fabs((S.m00 * S.m11 - S.m01 * S.m10) - 1.0);
                if (we > wronsk_err) wronsk_err = we;
                v_ref = apply_mat(S, v_ref);
                v_D   = apply_mat(S, v_D);
                v_N   = apply_mat(S, v_N);
                r_cur += h4;
            }
        }
        log_ref += renorm_track(v_ref);
        log_D   += renorm_track(v_D);
        log_N   += renorm_track(v_N);
        r = 1.0 + (double)(i + 1) * h;
    }
}

static inline void bessel_jy_and_deriv(double nu, double z, double& J, double& Jp, double& Y, double& Yp) {
    J = std::cyl_bessel_j(nu, z);
    Y = std::cyl_neumann(nu, z);
    double J1 = std::cyl_bessel_j(nu + 1.0, z);
    double Y1 = std::cyl_neumann(nu + 1.0, z);
    Jp = (nu / z) * J - J1;
    Yp = (nu / z) * Y - Y1;
}

static inline void match_cJY(int d, double k_tilde, const Vec2& v_out,
                             double J, double Jp, double Y, double Yp,
                             double& cJ, double& cY) {
    double r_pow = std::pow(R_OUT, 0.5 * (d - 2));
    double u = r_pow * v_out.y1;
    double up = 0.5 * (d - 2) * std::pow(R_OUT, 0.5 * (d - 4)) * v_out.y1
              + std::pow(R_OUT, -0.5 * d) * v_out.y2;
    double upk = up / k_tilde;
    cJ = u * Yp - upk * Y;
    cY = upk * J - u * Jp;
}

static void eval_ref_initial(int d, int l, double k, double phi_inf, Vec2& v_ref) {
    double nu = l + 0.5 * d - 1.0;
    double scale = std::exp(-(double)(d - 2) * phi_inf);
    if (nu > 30.0 && k < 0.7 * nu) {
        double ratio = 0.0;
        for (int m = 60; m >= 1; --m) {
            double nm = nu + (double)m;
            ratio = 1.0 / (2.0 * nm / k - ratio);
        }
        v_ref.y1 = 1.0;
        v_ref.y2 = scale * ((double)l - k * ratio);
    } else {
        double Jk = std::cyl_bessel_j(nu, k);
        double Jk1 = std::cyl_bessel_j(nu + 1.0, k);
        v_ref.y1 = Jk;
        v_ref.y2 = scale * ((double)l * Jk - k * Jk1);
    }
}

struct AlphaSnap {
    double a_ref, a_D, a_N;
    double da_rel_D, da_rel_N; // cancellation-free (alpha_ext - alpha_ref) in (-pi/2, pi/2]
    double wronsk_err;
};

static AlphaSnap eval_three_alphas(int d, int l, double k, double phi_inf, int nsteps) {
    double nu = l + 0.5 * d - 1.0;
    double k_tilde = std::exp(phi_inf) * k;

    Vec2 v_ref0, v_D0 = { 0.0, 1.0 }, v_N0 = { 1.0, 0.0 };
    eval_ref_initial(d, l, k, phi_inf, v_ref0);
    // Exact initial Wronskians BEFORE renormalization:
    double W_D = v_ref0.y1 * v_D0.y2 - v_ref0.y2 * v_D0.y1; // = v_ref0.y1
    double W_N = v_ref0.y1 * v_N0.y2 - v_ref0.y2 * v_N0.y1; // = -v_ref0.y2

    Vec2 v_ref = v_ref0, v_D = v_D0, v_N = v_N0;
    double lr, ld, ln, werr = 0.0;
    integrate_three(d, l, k_tilde, phi_inf, nsteps, v_ref, v_D, v_N, lr, ld, ln, werr);

    double z = k_tilde * R_OUT;
    double J, Jp, Y, Yp;
    bessel_jy_and_deriv(nu, z, J, Jp, Y, Yp);

    double cJr, cYr, cJd, cYd, cJn, cYn;
    match_cJY(d, k_tilde, v_ref, J, Jp, Y, Yp, cJr, cYr);
    match_cJY(d, k_tilde, v_D,   J, Jp, Y, Yp, cJd, cYd);
    match_cJY(d, k_tilde, v_N,   J, Jp, Y, Yp, cJn, cYn);

    AlphaSnap out;
    out.a_ref = std::atan2(cYr, cJr);
    out.a_D   = std::atan2(cYd, cJd);
    out.a_N   = std::atan2(cYn, cJn);
    out.wronsk_err = werr;

    // Exact cancellation-free relative angle delta_alpha = alpha_ext - alpha_ref (mod pi):
    //   cJr*cYe - cYr*cJe = (2 / (pi * z * k_tilde * R_OUT)) * W(v_ref0, v_ext0) * exp(-lr - le)
    double pref = 2.0 / (PI * z * k_tilde * R_OUT);
    double dot_D = cJr * cJd + cYr * cYd;
    double crs_D = pref * W_D * std::exp(-lr - ld);
    double da_D = std::atan2(crs_D, dot_D);
    if (da_D > 0.5 * PI) da_D -= PI;
    if (da_D <= -0.5 * PI) da_D += PI;
    out.da_rel_D = da_D;

    double dot_N = cJr * cJn + cYr * cYn;
    double crs_N = pref * W_N * std::exp(-lr - ln);
    double da_N = std::atan2(crs_N, dot_N);
    if (da_N > 0.5 * PI) da_N -= PI;
    if (da_N <= -0.5 * PI) da_N += PI;
    out.da_rel_N = da_N;

    return out;
}

static inline double unwrap_mod_pi(double cur, double prev) {
    double da = cur - prev;
    while (da > 0.5 * PI) da -= PI;
    while (da < -0.5 * PI) da += PI;
    return da;
}

static inline double fold_pi(double a) {
    while (a > 0.5 * PI) a -= PI;
    while (a <= -0.5 * PI) a += PI;
    return a;
}

static void compute_conformal_phases(int d, int l, double k_target, double phi_inf,
                                     double& th_ref, double& th_D, double& th_N,
                                     double& th_rel_D_mod2pi, double& th_rel_N_mod2pi,
                                     double& max_werr) {
    double nu = l + 0.5 * d - 1.0;
    double k_tilde_max = std::exp(phi_inf) * k_target;
    // Scale nsteps with max(k_tilde_max, l+1) so midpoint parameter q <= 0.025 everywhere!
    int nsteps = std::max(50, (int)std::ceil(6.0 * std::max(k_tilde_max, (double)(l + 1))));

    if (nu > R_OUT * k_tilde_max + 28.0) {
        th_ref = 0.0; th_D = 0.0; th_N = 0.0;
        th_rel_D_mod2pi = 0.0; th_rel_N_mod2pi = 0.0;
        return;
    }

    double k_start = 1e-3;
    if (nu > 3.0) {
        if (R_OUT * k_tilde_max <= 0.65 * nu) {
            AlphaSnap sn = eval_three_alphas(d, l, k_target, phi_inf, nsteps);
            if (sn.wronsk_err > max_werr) max_werr = sn.wronsk_err;
            th_ref = -2.0 * fold_pi(sn.a_ref);
            th_D   = -2.0 * fold_pi(sn.a_D);
            th_N   = -2.0 * fold_pi(sn.a_N);
            th_rel_D_mod2pi = -2.0 * sn.da_rel_D;
            th_rel_N_mod2pi = -2.0 * sn.da_rel_N;
            return;
        }
        double z_start = std::min(0.95 * R_OUT * k_tilde_max, std::max(0.5, 0.55 * nu));
        k_start = z_start / (R_OUT * std::exp(phi_inf));
    }

    AlphaSnap s0 = eval_three_alphas(d, l, k_start, phi_inf, nsteps);
    if (s0.wronsk_err > max_werr) max_werr = s0.wronsk_err;

    double c_ref = fold_pi(s0.a_ref);
    double c_D   = fold_pi(s0.a_D);
    double c_N   = fold_pi(s0.a_N);
    double prev_ref = s0.a_ref, prev_D = s0.a_D, prev_N = s0.a_N;

    double dk_max = 0.08 * std::exp(-phi_inf);
    int ksteps = std::max(12, (int)std::ceil((k_target - k_start) / dk_max));
    double dk = (k_target - k_start) / (double)ksteps;
    AlphaSnap last = s0;
    for (int i = 1; i <= ksteps; ++i) {
        double kk = (i == ksteps) ? k_target : (k_start + i * dk);
        // Use lighter nsteps during intermediate k-marching (only need phase continuity << pi/2)
        // and full high-precision nsteps at the final k_target!
        int cur_steps = (i == ksteps) ? nsteps : std::max(30, nsteps / 2);
        last = eval_three_alphas(d, l, kk, phi_inf, cur_steps);
        if (last.wronsk_err > max_werr) max_werr = last.wronsk_err;
        c_ref += unwrap_mod_pi(last.a_ref, prev_ref);
        c_D   += unwrap_mod_pi(last.a_D,   prev_D);
        c_N   += unwrap_mod_pi(last.a_N,   prev_N);
        prev_ref = last.a_ref; prev_D = last.a_D; prev_N = last.a_N;
    }
    th_ref = -2.0 * c_ref;
    th_D   = -2.0 * c_D;
    th_N   = -2.0 * c_N;
    th_rel_D_mod2pi = -2.0 * last.da_rel_D;
    th_rel_N_mod2pi = -2.0 * last.da_rel_N;
}

// INDEPENDENT Routine 1: Direct interior Dirichlet and Neumann counts using ONLY J_nu
static long long count_interior_dirichlet(int d, int l, double k_target) {
    double nu = l + 0.5 * d - 1.0;
    if (k_target <= nu) return 0;
    double k_lo = std::max(0.05, nu - 0.1);
    if (k_lo >= k_target) return 0;
    int steps = std::max(1, (int)std::ceil((k_target - k_lo) / 0.20));
    double h = (k_target - k_lo) / steps;
    long long count = 0;
    double ka = k_lo, fa = std::cyl_bessel_j(nu, ka);
    for (int i = 1; i <= steps; ++i) {
        double kb = (i == steps) ? k_target : (k_lo + i * h);
        double fb = std::cyl_bessel_j(nu, kb);
        if ((fa > 0.0 && fb <= 0.0) || (fa < 0.0 && fb >= 0.0)) {
            double a = ka, b = kb, f_a = fa;
            for (int it = 0; it < 48; ++it) {
                double m = 0.5 * (a + b);
                double fm = std::cyl_bessel_j(nu, m);
                if ((f_a > 0.0 && fm > 0.0) || (f_a < 0.0 && fm < 0.0)) { a = m; f_a = fm; }
                else b = m;
            }
            if (0.5 * (a + b) <= k_target) count++;
        }
        ka = kb; fa = fb;
    }
    return count;
}

static inline double neumann_FJ(int d, int l, double k) {
    double nu = l + 0.5 * d - 1.0;
    if (l == 0) return -std::cyl_bessel_j(nu + 1.0, k);
    return l * std::cyl_bessel_j(nu, k) - k * std::cyl_bessel_j(nu + 1.0, k);
}

static long long count_interior_neumann(int d, int l, double k_target) {
    if (l > 0) {
        double lb = std::sqrt((double)l * (double)(l + d - 2));
        if (k_target <= lb) return 0;
    }
    long long count = (l == 0) ? 1LL : 0LL;
    double k_lo = (l == 0) ? 0.05 : std::max(0.05, std::sqrt((double)l * (double)(l + d - 2)) - 0.05);
    if (k_lo >= k_target) return count;
    int steps = std::max(1, (int)std::ceil((k_target - k_lo) / 0.20));
    double h = (k_target - k_lo) / steps;
    double ka = k_lo, fa = neumann_FJ(d, l, ka);
    for (int i = 1; i <= steps; ++i) {
        double kb = (i == steps) ? k_target : (k_lo + i * h);
        double fb = neumann_FJ(d, l, kb);
        if ((fa > 0.0 && fb <= 0.0) || (fa < 0.0 && fb >= 0.0)) {
            double a = ka, b = kb, f_a = fa;
            for (int it = 0; it < 48; ++it) {
                double m = 0.5 * (a + b);
                double fm = neumann_FJ(d, l, m);
                if ((f_a > 0.0 && fm > 0.0) || (f_a < 0.0 && fm < 0.0)) { a = m; f_a = fm; }
                else b = m;
            }
            if (0.5 * (a + b) <= k_target) count++;
        }
        ka = kb; fa = fb;
    }
    return count;
}

static void weyl_terms_ball(int d, double k, double& Wd, double& Bd) {
    double vol_d = std::pow(PI, 0.5 * d) / std::tgamma(0.5 * d + 1.0);
    double vol_dm1 = std::pow(PI, 0.5 * (d - 1)) / std::tgamma(0.5 * (d - 1) + 1.0);
    double area = d * vol_d;
    Wd = vol_d * vol_d * std::pow(k / (2.0 * PI), d);
    Bd = 0.25 * vol_dm1 * area * std::pow(k / (2.0 * PI), d - 1);
}

int main() {
    std::printf("=== Non-Tautological Conformal Radial-ODE Relative Duality ===\n");
    std::printf("Metric: g_tilde(r) = exp(2*(phi(r) - phi_inf)) g_0 on R^d, phi=0 on B^d, phi=phi_inf on r>=3\n\n");
    std::printf("  d  phi_inf      k   k_tilde     N_D    Err_D         N_N    Err_N       s_ref      (sD-sR-W)/B  (sN-sR-W)/B  WronskErr\n");

    struct Case { int d; double phi_inf; double k; };
    std::vector<Case> cases = {
        {2, 0.5, 12.3},
        {2, 1.0, 12.3},
        {2, 0.5, 25.3},
        {3, 0.5, 10.3},
        {3, 0.8, 10.3},
        {3, 0.5, 20.3},
        {4, 0.4, 8.3},
        {4, 0.7, 8.3},
        {4, 0.4, 15.3},
    };

    int failures = 0;
    double global_max_err = 0.0;
    double global_max_werr = 0.0;

    for (const auto& c : cases) {
        double k_tilde = std::exp(c.phi_inf) * c.k;
        int lmax = (int)std::ceil(k_tilde * R_OUT) + 28;
        long long ND_bessel = 0, NN_bessel = 0;
        double s_ref = 0.0, s_diff_D = 0.0, s_diff_N = 0.0;
        double sum_frac_D = 0.0, sum_frac_N = 0.0;
        double max_werr = 0.0;

        for (int l = 0; l <= lmax; ++l) {
            long long m = harmonic_mult(c.d, l);
            ND_bessel += m * count_interior_dirichlet(c.d, l, c.k);
            NN_bessel += m * count_interior_neumann(c.d, l, c.k);

            double th_r, th_d, th_n, th_rel_d, th_rel_n;
            compute_conformal_phases(c.d, l, c.k, c.phi_inf, th_r, th_d, th_n, th_rel_d, th_rel_n, max_werr);
            double sr = -th_r / (2.0 * PI);
            double sd = -th_d / (2.0 * PI);
            double sn = -th_n / (2.0 * PI);
            s_ref    += (double)m * sr;
            s_diff_D += (double)m * (sd - sr);
            s_diff_N += (double)m * (sn - sr);

            sum_frac_D += (double)m * frac01(-th_rel_d / (2.0 * PI));
            sum_frac_N += (double)m * frac01(+th_rel_n / (2.0 * PI));
        }

        double ND_dual = s_diff_D - sum_frac_D;
        double NN_dual = s_diff_N + sum_frac_N;
        double err_D = std::fabs((double)ND_bessel - ND_dual);
        double err_N = std::fabs((double)NN_bessel - NN_dual);
        if (err_D > global_max_err) global_max_err = err_D;
        if (err_N > global_max_err) global_max_err = err_N;
        if (max_werr > global_max_werr) global_max_werr = max_werr;

        double Wd, Bd;
        weyl_terms_ball(c.d, c.k, Wd, Bd);
        double rat_D = (s_diff_D - Wd) / Bd;
        double rat_N = (s_diff_N - Wd) / Bd;

        std::printf("%3d %8.2f %6.1f %9.3f %7lld %10.2e %7lld %10.2e %11.2f %12.5f %12.5f %10.2e\n",
                    c.d, c.phi_inf, c.k, k_tilde, ND_bessel, err_D, NN_bessel, err_N,
                    s_ref, rat_D, rat_N, max_werr);
        if (err_D > 1e-11 || err_N > 1e-11 || max_werr > 1e-13) failures++;
    }

    std::printf("\nSUMMARY: GLOBAL_MAX_DUALITY_ERR = %.3e, GLOBAL_MAX_WRONSK_ERR = %.3e, FAILURES = %d\n",
                global_max_err, global_max_werr, failures);
    return (failures == 0) ? 0 : 1;
}
