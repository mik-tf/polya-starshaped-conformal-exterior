#!/usr/bin/env python3
"""
Generate 4 publication-grade 1:1 print-width vector PDF figures for
polya-starshaped-conformal-exterior (copied identically to figures/ and intro/figures/).
File names match rendered figure order in paper.md (Figures 1 to 4).
"""

import shutil
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

plt.rcParams.update({
    "font.family": "serif",
    "font.serif": ["DejaVu Serif", "Computer Modern Roman", "Times New Roman"],
    "mathtext.fontset": "cm",
    "font.size": 8.5,
    "axes.titlesize": 9.0,
    "axes.labelsize": 8.4,
    "xtick.labelsize": 7.6,
    "ytick.labelsize": 7.6,
    "legend.fontsize": 7.0,
    "axes.linewidth": 0.75,
    "lines.linewidth": 1.35,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
})

TEAL = "#0f766e"
TEAL_LIGHT = "#99f6e4"
BLUE = "#1d4ed8"
BLUE_LIGHT = "#bfdbfe"
CRIMSON = "#be123c"
CRIMSON_LIGHT = "#fecdd3"
AMBER = "#b45309"
SLATE = "#334155"
SLATE_LIGHT = "#cbd5e1"


def star2d_R(theta, eps=0.45):
    return 1.0 + eps * np.cos(5.0 * theta)


def star2d_dR(theta, eps=0.45):
    return -5.0 * eps * np.sin(5.0 * theta)


def star2d_normal(theta, eps=0.45):
    r = star2d_R(theta, eps)
    dr = star2d_dR(theta, eps)
    er = np.array([np.cos(theta), np.sin(theta)])
    et = np.array([-np.sin(theta), np.cos(theta)])
    n = r * er - dr * et
    return n / np.linalg.norm(n)


def ray_hit_star2d(p0, v, eps=0.45, t_max=4.0, steps=2000):
    ts = np.linspace(0.02, t_max, steps)
    pts = p0[None, :] + ts[:, None] * v[None, :]
    rs = np.hypot(pts[:, 0], pts[:, 1])
    ths = np.arctan2(pts[:, 1], pts[:, 0])
    vals = rs - star2d_R(ths, eps)
    idx = np.where(vals <= 0.0)[0]
    if len(idx) == 0:
        return None
    i = idx[0]
    if i == 0:
        return ts[0]
    t1, t2 = ts[i - 1], ts[i]
    v1, v2 = vals[i - 1], vals[i]
    return t1 + (t2 - t1) * v1 / (v1 - v2)


def smooth_step(t):
    if t <= 1e-4:
        return 0.0
    if t >= 1.0 - 1e-4:
        return 1.0
    arg = 1.0 / t - 1.0 / (1.0 - t)
    if arg > 500.0:
        return 0.0
    if arg < -500.0:
        return 1.0
    return 1.0 / (1.0 + np.exp(arg))


def u_foliation_2d(x, y, eps=0.45, R1=2.15):
    r = np.hypot(x, y)
    th = np.arctan2(y, x)
    R = star2d_R(th, eps)
    if r <= R:
        return 1.0 + (r - R)
    lo, hi = 1.0, 1.0 + max(0.5, r)
    for _ in range(52):
        mid = 0.5 * (lo + hi)
        t = (mid - 1.2) / 0.7
        if t <= 0.0:
            eta = 0.0
        elif t >= 1.0:
            eta = 1.0
        else:
            eta = t**3 * (10.0 - 15.0 * t + 6.0 * t**2)
        rho = (1.0 - eta) * R + eta * R1 + (mid - 1.0)
        if rho < r:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def grad_u_2d(x, y, eps=0.45, h=1e-4):
    u0 = u_foliation_2d(x, y, eps)
    ux = (u_foliation_2d(x + h, y, eps) - u_foliation_2d(x - h, y, eps)) / (2.0 * h)
    uy = (u_foliation_2d(x, y + h, eps) - u_foliation_2d(x, y - h, eps)) / (2.0 * h)
    return u0, np.array([ux, uy])


def integrate_conformal_ray_2d(p0, v0, eps=0.45, lam=12.0, delta=0.04, ds=0.004, nsteps=900):
    """Exact Euclidean-arclength conformal geodesic ODE:
       dx/ds = hat_xi,  d(hat_xi)/ds = f'(u) * (grad u - (grad u . hat_xi) hat_xi).
       Uses a smooth collar ramp so trajectories leave visibly tangent to v0,
       curve smoothly outward through the convexification shell, and exit distinctly
       past the outer circle without pinching into a single point.
    """
    x = p0.copy()
    v = v0.copy() / np.linalg.norm(v0)
    traj = [x.copy()]

    def fprime(u):
        if u <= 1.0 or u >= 2.2:
            return 0.0
        return lam * smooth_step((u - 1.0) / delta) * (1.0 - smooth_step((u - 1.55) / 0.65))

    def rhs(xx, vv):
        u, gu = grad_u_2d(xx[0], xx[1], eps)
        gphi = fprime(u) * gu
        dv = gphi - np.dot(gphi, vv) * vv
        return vv, dv

    for _ in range(nsteps):
        dx1, dv1 = rhs(x, v)
        xm = x + 0.5 * ds * dx1
        vm = v + 0.5 * ds * dv1
        vm /= np.linalg.norm(vm)
        dx2, dv2 = rhs(xm, vm)
        x = x + ds * dx2
        v = v + ds * dv2
        v /= np.linalg.norm(v)
        traj.append(x.copy())
        if abs(x[0]) > 2.20 or abs(x[1]) > 2.20:
            break
    arr = np.array(traj)
    rs = np.hypot(arr[1:, 0], arr[1:, 1])
    ths = np.arctan2(arr[1:, 1], arr[1:, 0])
    assert np.all(rs >= star2d_R(ths, eps) - 2e-3), "Conformal 2D trajectory entered interior"
    return arr


def make_fig1(out_dir: Path) -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(6.4, 3.15), dpi=300)
    fig.subplots_adjust(left=0.08, right=0.985, top=0.89, bottom=0.14, wspace=0.22)

    th = np.linspace(0, 2 * np.pi, 1000)
    r_star = star2d_R(th)
    xs, ys = r_star * np.cos(th), r_star * np.sin(th)

    # Five flank/bisector rays across three distinct valleys: two flank re-hit pairs
    # in valleys 1 (pi/5) and 2 (3*pi/5) plus one valley-floor normal escaping alone
    # through valley 5 (-pi/5). Spreading the escaping ray to its own valley eliminates
    # triple crossings and makes every conformal trajectory cleanly distinguishable.
    launch_specs = [
        (0.35, 0.40),                          # valley 1 lower flank -> hits upper lobe in flat space
        (0.91, -0.40),                         # valley 1 upper flank -> hits right lobe in flat space
        (-np.pi / 5.0, 0.0),                   # valley 5 floor normal -> escapes cleanly in both metrics
        (0.35 + 2.0 * np.pi / 5.0, 0.40),      # valley 2 right flank -> hits left lobe in flat space
        (0.91 + 2.0 * np.pi / 5.0, -0.40),     # valley 2 left flank -> hits upper lobe in flat space
    ]

    # Panel (a): Flat Euclidean exterior
    ax1.fill(xs, ys, facecolor=BLUE_LIGHT, alpha=0.45, edgecolor=SLATE, linewidth=1.1, zorder=3)
    ax1.plot(0, 0, "o", color=SLATE, markersize=2.5, zorder=5)
    hit_pt = None
    for t0, offset_ang in launch_specs:
        r0 = star2d_R(t0)
        p0 = np.array([r0 * np.cos(t0), r0 * np.sin(t0)])
        n0 = star2d_normal(t0)
        n_ang = np.arctan2(n0[1], n0[0])
        v = np.array([np.cos(n_ang + offset_ang), np.sin(n_ang + offset_ang)])
        t_hit = ray_hit_star2d(p0, v)
        if t_hit is not None:
            p1 = p0 + t_hit * v
            ax1.plot([p0[0], p1[0]], [p0[1], p1[1]], color=CRIMSON, linewidth=1.35, zorder=4)
            ax1.plot(p1[0], p1[1], "x", color=CRIMSON, markersize=4.8, markeredgewidth=1.25, zorder=6)
            if hit_pt is None and t0 < 1.2:
                hit_pt = p1
        else:
            p1 = p0 + 1.50 * v
            ax1.plot([p0[0], p1[0]], [p0[1], p1[1]], color=TEAL, linewidth=1.1, linestyle="--", zorder=4)
        ax1.plot(p0[0], p0[1], "o", color=SLATE, markersize=2.6, zorder=6)

    ax1.set_xlim(-1.95, 2.05)
    ax1.set_ylim(-1.95, 2.05)
    ax1.set_aspect("equal")
    ax1.set_title(r"(a) Flat Euclidean $g_0$: valley re-hits", pad=6)
    ax1.set_xlabel(r"$x_1$")
    ax1.set_ylabel(r"$x_2$")
    ax1.grid(True, linestyle=":", alpha=0.35, linewidth=0.5)
    ax1.text(
        -1.85, -1.80,
        r"Certified $\rho^{(1)}_{\mathrm{flat}} \leq 0.7697 < \frac{7}{9}$",
        fontsize=7.3, color=CRIMSON,
        bbox=dict(boxstyle="round,pad=0.24", facecolor="#fff1f2", edgecolor=CRIMSON, linewidth=0.6, alpha=0.94),
        zorder=8,
    )
    if hit_pt is not None:
        ax1.annotate(
            "Re-hits on\nopposite lobes",
            xy=(hit_pt[0], hit_pt[1]), xytext=(1.32, 1.56),
            fontsize=7.0, color=CRIMSON,
            arrowprops=dict(arrowstyle="->", color=CRIMSON, lw=0.85, shrinkA=2, shrinkB=3),
            ha="center", zorder=9,
        )

    # Panel (b): Conformal exterior metric g_tilde_delta
    r_shell_out = 1.78 * np.ones_like(th)
    ax2.fill(r_shell_out * np.cos(th), r_shell_out * np.sin(th), facecolor=TEAL_LIGHT, alpha=0.20, edgecolor="none", zorder=1)
    ax2.plot(r_shell_out * np.cos(th), r_shell_out * np.sin(th), color=TEAL, linestyle=":", linewidth=0.75, alpha=0.75, zorder=2)
    ax2.fill(xs, ys, facecolor=BLUE_LIGHT, alpha=0.45, edgecolor=SLATE, linewidth=1.1, zorder=3)
    ax2.plot(0, 0, "o", color=SLATE, markersize=2.5, zorder=5)

    for t0, offset_ang in launch_specs:
        r0 = star2d_R(t0)
        p0 = np.array([r0 * np.cos(t0), r0 * np.sin(t0)])
        n0 = star2d_normal(t0)
        n_ang = np.arctan2(n0[1], n0[0])
        v = np.array([np.cos(n_ang + offset_ang), np.sin(n_ang + offset_ang)])
        # Milder conformal slope keeps outgoing rays cleanly separated past the shell
        traj = integrate_conformal_ray_2d(p0, v, lam=4.5, delta=0.09)
        ax2.plot(traj[:, 0], traj[:, 1], color=TEAL, linewidth=1.25, zorder=4)
        ax2.plot(p0[0], p0[1], "o", color=SLATE, markersize=2.6, zorder=6)

    ax2.set_xlim(-1.95, 2.05)
    ax2.set_ylim(-1.95, 2.05)
    ax2.set_aspect("equal")
    ax2.set_title(r"(b) Conformal $\tilde{g}_\delta$: artificial convexity ($\dot{w} \geq 1$)", pad=6)
    ax2.set_xlabel(r"$x_1$")
    ax2.set_ylabel(r"$x_2$")
    ax2.grid(True, linestyle=":", alpha=0.35, linewidth=0.5)
    ax2.text(
        -1.85, -1.80,
        r"Certified $1-\eta_2(10^{-8}) \geq 0.9993$",
        fontsize=7.3, color=TEAL,
        bbox=dict(boxstyle="round,pad=0.24", facecolor="#f0fdfa", edgecolor=TEAL, linewidth=0.6, alpha=0.94),
        zorder=8,
    )
    ax2.annotate(
        "Distinct escaping\nconformal rays",
        xy=(1.55, 1.45), xytext=(0.76, 1.72),
        fontsize=6.9, color=SLATE,
        bbox=dict(boxstyle="round,pad=0.20", facecolor="#f8fafc", edgecolor=SLATE, lw=0.55, alpha=0.95),
        arrowprops=dict(arrowstyle="->", color=SLATE, lw=0.85, shrinkA=2, shrinkB=3),
        ha="center", zorder=9,
    )

    fig.savefig(out_dir / "fig1_conformal_star_rays.pdf")
    plt.close(fig)


def make_fig2(out_dir: Path) -> None:
    """Figure 2: Flat-space J=2 unitarity ceiling (7/9) vs conformal escape scaling."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(6.4, 3.05), dpi=300)
    fig.subplots_adjust(left=0.11, right=0.98, top=0.88, bottom=0.19, wspace=0.28)

    labels = [
        "3D 8-band\nstar (flat)",
        "2D 5-lobe\nstar (flat)",
        "$J=2$ limit\n(Santaló)",
        "$P_2^{\\mathrm{fl,rat}}$\n(Santaló)",
        "$P_2^{\\mathrm{fl,rat}}$\n([Per26g])",
    ]
    vals = [0.720510, 0.769715, 7.0 / 9.0, 791.0 / 986.0, 319.0 / 384.0]
    colors = [CRIMSON, CRIMSON, AMBER, BLUE, SLATE]
    x = np.arange(len(labels))

    ax1.axhspan(0.65, 7.0 / 9.0, facecolor=CRIMSON_LIGHT, alpha=0.30, zorder=1)
    ax1.axhline(7.0 / 9.0, color=AMBER, linestyle="--", linewidth=1.05, zorder=2)
    bars = ax1.bar(x, vals, width=0.64, color=colors, alpha=0.86, edgecolor=SLATE, linewidth=0.7, zorder=3)
    for idx_b, (b, v) in enumerate(zip(bars, vals)):
        if idx_b == 1:
            ax1.text(b.get_x() + b.get_width() / 2.0, v - 0.018, f"{v:.4f}", ha="center", va="bottom", fontsize=5.9, color="#ffffff", fontweight="bold", zorder=5)
        else:
            ax1.text(b.get_x() + b.get_width() / 2.0, v + 0.005, f"{v:.4f}", ha="center", va="bottom", fontsize=6.5, color=SLATE, fontweight="bold", zorder=5)

    ax1.annotate(
        "Below flat $J=2$ ceiling\n($\\rho^{(1)} < 7/9$)",
        xy=(0.25, 0.774), xytext=(0.75, 0.840),
        fontsize=6.7, color=CRIMSON, ha="center",
        bbox=dict(boxstyle="round,pad=0.22", facecolor="#fff1f2", edgecolor=CRIMSON, lw=0.55, alpha=0.95),
        arrowprops=dict(arrowstyle="->", color=CRIMSON, lw=0.8, shrinkA=2, shrinkB=2),
        zorder=7,
    )
    ax1.set_xticks(x)
    ax1.set_xticklabels(labels, fontsize=6.1)
    ax1.set_ylim(0.65, 0.89)
    ax1.set_ylabel(r"Single-bounce escape ratio $\rho^{(1)}$")
    ax1.set_title(r"(a) Flat-space $J=2$ ceiling ($7/9$) vs. stars", pad=6)
    ax1.grid(True, axis="y", linestyle=":", alpha=0.35, linewidth=0.5)

    C3_2d = 256.479768
    C3_3d = 861.538184
    deltas = np.logspace(-9.2, -5.8, 300)
    tau2_2d = np.minimum(1.0, (C3_2d**2) * deltas)
    esc_2d = np.sqrt(1.0 - tau2_2d)
    tau2_3d = np.minimum(1.0, (C3_3d**2) * deltas)
    esc_3d = 1.0 - tau2_3d

    ax2.semilogx(deltas, esc_2d, color=TEAL, linewidth=1.6, label=r"2D 5-lobe star ($C_3 = 256.48$)")
    ax2.semilogx(deltas, esc_3d, color=BLUE, linewidth=1.6, linestyle="-.", label=r"3D 8-band star ($C_3 = 861.54$)")
    ax2.axhline(7.0 / 9.0, color=AMBER, linestyle="--", linewidth=1.0, label=r"Flat-space $J=2$ ceiling ($7/9$)")
    ax2.axhline(1.0, color=SLATE, linestyle=":", linewidth=0.8, alpha=0.6)

    d_mark = 1e-8
    e2_m = np.sqrt(1.0 - (C3_2d**2) * d_mark)
    e3_m = 1.0 - (C3_3d**2) * d_mark
    ax2.plot(d_mark, e2_m, "o", color=TEAL, markersize=4.8, zorder=6)
    ax2.plot(d_mark, e3_m, "s", color=BLUE, markersize=4.6, zorder=6)
    ax2.annotate(
        r"$\delta = 10^{-8}$:" + "\n" + r"2D $\geq 0.9993$" + "\n" + r"3D $\geq 0.9926$",
        xy=(d_mark, e3_m), xytext=(1.3e-9, 0.57),
        fontsize=6.9, color=SLATE,
        bbox=dict(boxstyle="round,pad=0.24", facecolor="#f8fafc", edgecolor=SLATE, lw=0.6),
        arrowprops=dict(arrowstyle="->", color=BLUE, lw=0.85, shrinkA=2, shrinkB=3),
        zorder=7,
    )

    ax2.set_xlim(6e-10, 1.5e-6)
    ax2.set_ylim(0.20, 1.06)
    ax2.set_xlabel(r"Conformal collar width $\delta$ (log scale)")
    ax2.set_ylabel(r"Certified escape bound $1 - \eta_d(\delta)$")
    ax2.set_title(r"(b) Conformal escape $1 - O(\delta) \to 1$", pad=6)
    ax2.grid(True, which="both", linestyle=":", alpha=0.35, linewidth=0.5)
    ax2.legend(loc="lower left", fontsize=6.6, framealpha=0.94)

    fig.savefig(out_dir / "fig2_ceiling_vs_conformal.pdf")
    plt.close(fig)


def make_fig3(out_dir: Path) -> None:
    """Figure 3: Non-tautological radial-ODE relative inside-outside duality on B^2, B^3, B^4."""
    rows = [
        (2, 0.50, 12.3, 2.84e-14, 2.84e-14, 7.11e-15, 1.02699, -0.97341),
        (2, 1.00, 12.3, 2.13e-14, 5.68e-14, 8.88e-15, 1.02699, -0.97341),
        (2, 0.50, 25.3, 8.53e-14, 2.84e-14, 8.88e-15, 1.01315, -0.98695),
        (3, 0.50, 10.3, 4.26e-14, 1.85e-13, 7.11e-15, 1.08320, -0.92284),
        (3, 0.80, 10.3, 3.48e-13, 5.68e-14, 8.88e-15, 1.08320, -0.92284),
        (3, 0.50, 20.3, 6.82e-13, 3.41e-13, 8.88e-15, 1.04202, -0.95957),
        (4, 0.40, 8.3,  1.24e-12, 5.12e-13, 7.11e-15, 1.18820, -0.84412),
        (4, 0.70, 8.3,  1.11e-12, 7.96e-13, 8.88e-15, 1.18826, -0.84417),
        (4, 0.40, 15.3, 2.39e-12, 2.73e-12, 8.88e-15, 1.10023, -0.90965),
    ]

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(6.4, 3.05), dpi=300)
    fig.subplots_adjust(left=0.105, right=0.98, top=0.88, bottom=0.19, wspace=0.30)

    idx = np.arange(len(rows))
    sD = [r[6] for r in rows]
    sN = [r[7] for r in rows]

    ax1.axhline(1.0, color=TEAL, linestyle="--", linewidth=0.9, alpha=0.75, label=r"Asymptotic $+1$ (Dir.)")
    ax1.axhline(-1.0, color=BLUE, linestyle=":", linewidth=1.0, alpha=0.85, label=r"Asymptotic $-1$ (Neu.)")
    ax1.plot(idx, sD, "o-", color=TEAL, markersize=4.3, linewidth=1.15, label=r"Dirichlet $(s_{\mathrm{ext}}^D - s_{\mathrm{ref}} - W_d)/B_d$")
    ax1.plot(idx, sN, "s-", color=BLUE, markersize=4.0, linewidth=1.15, label=r"Neumann $(s_{\mathrm{ext}}^N - s_{\mathrm{ref}} - W_d)/B_d$")
    ax1.axvline(2.5, color=SLATE_LIGHT, linestyle="-", linewidth=0.8)
    ax1.axvline(5.5, color=SLATE_LIGHT, linestyle="-", linewidth=0.8)
    ax1.text(1.0, 1.32, r"$\mathbb{B}^2$", ha="center", fontsize=8.0, color=SLATE, fontweight="bold")
    ax1.text(4.0, 1.32, r"$\mathbb{B}^3$", ha="center", fontsize=8.0, color=SLATE, fontweight="bold")
    ax1.text(7.0, 1.32, r"$\mathbb{B}^4$", ha="center", fontsize=8.0, color=SLATE, fontweight="bold")
    ax1.set_xticks(idx)
    ax1.set_xticklabels([f"C{i+1}" for i in range(9)], fontsize=7.3)
    ax1.set_xlabel("Test case (Table 1: C1-C9)")
    ax1.set_ylabel(r"$(s_{\mathrm{ext}}^{\bullet} - s_{\mathrm{ref}} - W_d)/B_d$")
    ax1.set_ylim(-1.30, 1.54)
    ax1.set_title(r"(a) Conformal volume cancellation", pad=6)
    ax1.grid(True, linestyle=":", alpha=0.35, linewidth=0.5)
    ax1.legend(loc="center", fontsize=6.4, framealpha=0.94, handlelength=1.8, bbox_to_anchor=(0.50, 0.48))

    eD = [r[3] for r in rows]
    eN = [r[4] for r in rows]
    wE = [r[5] for r in rows]
    ax2.semilogy(idx, eD, "o-", color=TEAL, markersize=4.3, linewidth=1.15, label="Dirichlet duality error")
    ax2.semilogy(idx, eN, "s--", color=BLUE, markersize=4.0, linewidth=1.15, label="Neumann duality error")
    ax2.semilogy(idx, wE, "^:", color=AMBER, markersize=4.0, linewidth=1.0, label="Wronskian conservation")
    ax2.axvline(2.5, color=SLATE_LIGHT, linestyle="-", linewidth=0.8)
    ax2.axvline(5.5, color=SLATE_LIGHT, linestyle="-", linewidth=0.8)
    ax2.text(1.0, 2.7e-15, r"$\mathbb{B}^2$", ha="center", fontsize=8.0, color=SLATE, fontweight="bold")
    ax2.text(4.0, 2.7e-15, r"$\mathbb{B}^3$", ha="center", fontsize=8.0, color=SLATE, fontweight="bold")
    ax2.text(7.0, 2.7e-15, r"$\mathbb{B}^4$", ha="center", fontsize=8.0, color=SLATE, fontweight="bold")
    ax2.set_xticks(idx)
    ax2.set_xticklabels([f"C{i+1}" for i in range(9)], fontsize=7.3)
    ax2.set_xlabel("Test case (Table 1: C1-C9)")
    ax2.set_ylabel("Absolute error (log scale)")
    ax2.set_ylim(1.6e-15, 2.5e-11)
    ax2.set_title("(b) ODE vs. Bessel count errors", pad=6)
    ax2.grid(True, which="both", linestyle=":", alpha=0.35, linewidth=0.5)
    ax2.legend(loc="upper left", fontsize=6.5, framealpha=0.94)

    fig.savefig(out_dir / "fig3_radial_ode_duality.pdf")
    plt.close(fig)


def u_foliation_3d_merid(rho, z, eps=0.65, R1=2.45):
    r = np.hypot(rho, z)
    th = np.arctan2(abs(rho), z)
    R = 1.0 + eps * np.cos(8.0 * th)
    if r <= R:
        return 1.0 + (r - R)
    lo, hi = 1.0, 1.0 + max(0.5, r)
    for _ in range(52):
        mid = 0.5 * (lo + hi)
        t = (mid - 1.2) / 0.7
        if t <= 0.0:
            eta = 0.0
        elif t >= 1.0:
            eta = 1.0
        else:
            eta = t**3 * (10.0 - 15.0 * t + 6.0 * t**2)
        rr = (1.0 - eta) * R + eta * R1 + (mid - 1.0)
        if rr < r:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def integrate_conformal_merid_3d(p0, v0, eps=0.65, lam=28.0, delta=0.055, ds=0.003, nsteps=950):
    """Smooth conformal geodesic in the meridional (rho, z) plane.
       Starts tangent to v0 inside the collar of width delta, then bends smoothly
       outward through the petal gap without abrupt kinks.
    """
    x = p0.copy()
    v = v0.copy() / np.linalg.norm(v0)
    traj = [x.copy()]

    def fprime(u):
        if u <= 1.0 or u >= 1.95:
            return 0.0
        return lam * smooth_step((u - 1.0) / delta) * (1.0 - smooth_step((u - 1.32) / 0.63))

    def rhs(xx, vv):
        h = 1e-4
        u = u_foliation_3d_merid(xx[0], xx[1], eps)
        ur = (u_foliation_3d_merid(xx[0] + h, xx[1], eps) - u_foliation_3d_merid(xx[0] - h, xx[1], eps)) / (2.0 * h)
        uz = (u_foliation_3d_merid(xx[0], xx[1] + h, eps) - u_foliation_3d_merid(xx[0], xx[1] - h, eps)) / (2.0 * h)
        gphi = fprime(u) * np.array([ur, uz])
        dv = gphi - np.dot(gphi, vv) * vv
        return vv, dv

    for _ in range(nsteps):
        dx1, dv1 = rhs(x, v)
        xm = x + 0.5 * ds * dx1
        vm = v + 0.5 * ds * dv1
        vm /= np.linalg.norm(vm)
        dx2, dv2 = rhs(xm, vm)
        x = x + ds * dx2
        v = v + ds * dv2
        v /= np.linalg.norm(v)
        traj.append(x.copy())
        if np.hypot(x[0], x[1]) > 2.22:
            break
    arr = np.array(traj)
    rs = np.hypot(arr[1:, 0], arr[1:, 1])
    ths = np.arctan2(np.abs(arr[1:, 0]), arr[1:, 1])
    assert np.all(rs >= (1.0 + eps * np.cos(8.0 * ths)) - 2e-3), "Conformal 3D trajectory entered interior"
    return arr


def make_fig4(out_dir: Path) -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(6.4, 3.10), dpi=300)
    fig.subplots_adjust(left=0.09, right=0.98, top=0.88, bottom=0.16, wspace=0.28)

    eps = 0.65
    th = np.linspace(0.0, np.pi, 1200)
    R = 1.0 + eps * np.cos(8.0 * th)
    rho_p = R * np.sin(th)
    z_p = R * np.cos(th)
    rho_all = np.concatenate([rho_p, -rho_p[::-1]])
    z_all = np.concatenate([z_p, z_p[::-1]])

    ax1.fill(rho_all, z_all, facecolor=BLUE_LIGHT, alpha=0.45, edgecolor=SLATE, linewidth=1.0, zorder=3)
    ang_c = np.linspace(0, 2 * np.pi, 300)
    ax1.plot(2.05 * np.cos(ang_c), 2.05 * np.sin(ang_c), color=TEAL, linestyle=":", linewidth=0.8, alpha=0.75, zorder=2)

    # Launch rays from petal flanks where the valley gap is wide enough to show
    # both the straight crimson re-hit chord and a visibly tangent, smoothly bending teal arc.
    for th_f, lam_val, del_val in [(0.18, 7.5, 0.16), (0.99, 8.5, 0.15)]:
        r0 = 1.0 + eps * np.cos(8.0 * th_f)
        dR = -8.0 * eps * np.sin(8.0 * th_f)
        p0 = np.array([r0 * np.sin(th_f), r0 * np.cos(th_f)])
        er = np.array([np.sin(th_f), np.cos(th_f)])
        et = np.array([np.cos(th_f), -np.sin(th_f)])
        n0 = r0 * er - dR * et
        n0 /= np.linalg.norm(n0)
        ts = np.linspace(0.03, 2.4, 1600)
        pts = p0[None, :] + ts[:, None] * n0[None, :]
        rs = np.hypot(pts[:, 0], pts[:, 1])
        ths = np.arctan2(np.abs(pts[:, 0]), pts[:, 1])
        vals = rs - (1.0 + eps * np.cos(8.0 * ths))
        hit = np.where(vals <= 0.0)[0]
        assert len(hit) > 0, f"Expected flat re-hit at th_f={th_f}"
        p1 = pts[hit[0]]
        ax1.plot([p0[0], p1[0]], [p0[1], p1[1]], color=CRIMSON, linewidth=1.35, zorder=4)
        ax1.plot(p1[0], p1[1], "x", color=CRIMSON, markersize=4.6, markeredgewidth=1.25, zorder=6)
        traj = integrate_conformal_merid_3d(p0, n0, lam=lam_val, delta=del_val)
        ax1.plot(traj[:, 0], traj[:, 1], color=TEAL, linewidth=1.30, zorder=5)
        ax1.plot(p0[0], p0[1], "o", color=SLATE, markersize=2.8, zorder=7)

    ax1.set_xlim(-2.25, 2.25)
    ax1.set_ylim(-2.25, 2.25)
    ax1.set_aspect("equal")
    ax1.set_xlabel(r"Cylindrical radius $\rho$")
    ax1.set_ylabel(r"Axis $z$")
    ax1.set_title(r"(a) 3D 8-band star meridian ($\varepsilon = 0.65$)", pad=6)
    ax1.grid(True, linestyle=":", alpha=0.35, linewidth=0.5)
    ax1.text(
        -2.12, -2.08,
        r"Flat $\rho^{(1)} \leq 0.7205 < \frac{7}{9}$" + "\n" + r"Conformal $\geq 0.9926$",
        fontsize=6.8, color=SLATE,
        bbox=dict(boxstyle="round,pad=0.22", facecolor="#f8fafc", edgecolor=SLATE, lw=0.6, alpha=0.94),
        zorder=8,
    )

    th_q = np.linspace(0.0, 0.5 * np.pi, 500)
    Rq = 1.0 + eps * np.cos(8.0 * th_q)
    dRq = -8.0 * eps * np.sin(8.0 * th_q)
    xdotnu = Rq / np.sqrt(1.0 + (dRq / Rq) ** 2)

    ax2.plot(th_q * 180.0 / np.pi, Rq, color=BLUE, linewidth=1.45, label=r"$R(\theta) = 1 + 0.65\, T_8(\cos\theta)$")
    ax2.plot(th_q * 180.0 / np.pi, xdotnu, color=TEAL, linewidth=1.45, linestyle="--", label=r"Support $x \cdot \nu(x) > 0$")
    ax2.axhline(0.057002, color=AMBER, linestyle=":", linewidth=1.05, label=r"Certified $\inf\, x\cdot\nu \geq 0.0570$")
    ax2.fill_between(th_q * 180.0 / np.pi, 0.0, xdotnu, facecolor=TEAL_LIGHT, alpha=0.25)
    ax2.set_xlim(0, 90)
    ax2.set_ylim(0.0, 2.42)
    ax2.set_xlabel(r"Polar colatitude $\theta$ (degrees)")
    ax2.set_ylabel("Radius / support value")
    ax2.set_title("(b) Smoothness and star-shapedness", pad=6)
    ax2.grid(True, linestyle=":", alpha=0.35, linewidth=0.5)
    ax2.legend(loc="upper right", fontsize=7.0, framealpha=0.94)

    fig.savefig(out_dir / "fig4_3d_star_escape.pdf")
    plt.close(fig)


def main() -> None:
    pdir = Path(__file__).resolve().parent.parent
    fig_dir = pdir / "figures"
    intro_fig_dir = pdir / "intro" / "figures"
    fig_dir.mkdir(parents=True, exist_ok=True)
    intro_fig_dir.mkdir(parents=True, exist_ok=True)

    # Remove old swapped filenames if present
    for old_name in ("fig2_radial_ode_duality.pdf", "fig3_ceiling_vs_conformal.pdf"):
        for d in (fig_dir, intro_fig_dir):
            p = d / old_name
            if p.exists():
                p.unlink()

    make_fig1(fig_dir)
    make_fig2(fig_dir)
    make_fig3(fig_dir)
    make_fig4(fig_dir)

    for pdf in sorted(fig_dir.glob("*.pdf")):
        shutil.copy2(pdf, intro_fig_dir / pdf.name)
        print(f"Wrote {pdf.name} ({pdf.stat().st_size} bytes)")


if __name__ == "__main__":
    main()
