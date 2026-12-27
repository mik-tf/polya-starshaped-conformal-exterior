---
title: "Bending Outside Rays to Count Star-Shaped Drum Vibrations"
description: "A plain-language companion introduction to Asymptotic Dirichlet and Neumann Polya Bounds for All Smooth Strictly Star-Shaped Domains in All Dimensions via Conformal Exterior Metrics."
author: "Michaël Perreault"
date: "2026-12-26"
format: "article"
mainfont: "Latin Modern Roman"
mainfontoptions: "SmallCapsFont=Latin Modern Roman Caps"
sansfont: "Latin Modern Sans"
monofont: "Latin Modern Mono"
greekfont: "cmunrm.otf"
greekfontoptions: "BoldFont=cmunbx.otf,ItalicFont=cmunti.otf,BoldItalicFont=cmunbi.otf"
toc: false
header_footer_policy: "all"
footer: "© 2026 Michaël Perreault · CC BY 4.0"
pageof: true
date_footer: "YYYY-MM-DD"
header_title: "Bending outside rays to count star-shaped drum vibrations"
---

Michaël Perreault, ORCID 0009-0003-0017-7658, Independent researcher.

**Abstract.** This companion introduction to the research paper *Asymptotic Dirichlet and Neumann Pólya Bounds for All Smooth Strictly Star-Shaped Domains in All Dimensions via Conformal Exterior Metrics* explains why deeply indented star-shaped cavities defeat earlier flat-space scattering proofs of Pólya's conjecture and how a smooth conformal deformation of the empty space outside the cavity removes that obstruction. Stronger unconditional asymptotic bounds ($\mp \frac{1}{2} B_d$ in all $d \ge 2$ and $\mp \frac{3}{5} B_2$ in $d = 2$) for all bounded smooth Euclidean domains were already proved by Filonov and Safarov [FS10] (with [Vor94] and [GK12]); here we give an independent, self-contained conformal-exterior-metric proof. For any bounded smooth strictly star-shaped cavity $\Omega \subset \mathbb{R}^d$ ($d \ge 2$), the paper proves that at high frequencies the clamped (Dirichlet) eigenvalue count stays below the Weyl volume benchmark $W_d(\Omega, k^2)$ by at least $(1/3) B_d(\Omega, k^2)$, while the free (Neumann) count stays above it by at least $(1/3) B_d(\Omega, k^2)$, without assuming convexity, shadow-ratio thresholds, or Ivrii's open periodic-billiard conjecture. Importing known measure-zero theorems for 3-bounce and 4-bounce interior billiards sharpens the factor $1/3$ to $1/2$ in all dimensions and $3/5$ in two dimensions, and extends the Neumann bound to perforated star-shaped domains with holes.

**Keywords.** Pólya's conjecture; Dirichlet and Neumann Laplacians; star-shaped domains; conformal exterior metric; relative scattering; Weyl asymptotics; Lean 4.

*Version 1.1, 2026-12-26. DOI: [10.5281/zenodo.25467547](https://doi.org/10.5281/zenodo.25467547). This text is licensed under CC BY 4.0.*

# Why deeply indented stars hit a ceiling in flat space {#sec.wall}

Imagine a $d$-dimensional acoustic cavity $\Omega$ shaped like a smooth star: there is a central point inside $\Omega$ from which every point of the boundary wall $\partial\Omega$ is visible in a straight line at a nonzero angle ($x \cdot \nu(x) > 0$). When the boundary is clamped, the cavity vibrates at Dirichlet squared frequencies $0 < \lambda_1 < \lambda_2 \le \cdots$, counted by $N_D(\Omega, k^2)$; when the boundary is free, it vibrates at Neumann squared frequencies $0 = \mu_0 < \mu_1 \le \cdots$, counted by $N_N(\Omega, k^2)$. Pólya's 1954 conjecture [Pol54] asks whether $N_D(\Omega, k^2) \le W_d(\Omega, k^2) \le N_N(\Omega, k^2)$ holds for every $k > 0$, where $W_d(\Omega, k^2)$ is the leading Weyl volume term and $B_d(\Omega, k^2)$ is the boundary surface-area term.

Pólya's inequality is known for all frequencies on Euclidean balls [FLPS23] and on simply connected planar regions for both clamped [TW26a] and free Lipschitz [TW26b] walls, while unconditional asymptotic Pólya bounds ($\mp \frac{1}{2} B_d$ in all $d \ge 2$ and $\mp \frac{3}{5} B_2$ in $d = 2$) for all bounded smooth Euclidean domains were already proved by Filonov and Safarov [FS10] (with [Vor94] and [GK12]). Within the independent exterior-scattering approach [Per26e, Per26f, Per26g], the interior counting problem is studied by bouncing waves off the outside of $\Omega$ in flat Euclidean space. That strategy works cleanly whenever $\Omega$ is convex or nearly convex, because almost every outside ray hits $\partial\Omega$ once and escapes cleanly to infinity.

When a star-shaped cavity has deep valleys, however, flat exterior rays launched from one lobe slam directly into neighboring lobes. The companion paper proves a sharp flat-space ceiling (Theorem 3) on the weakened single-parameter tiered guarantee with no periodic-orbit input: it stops whenever the fraction $\rho^{(1)}(\Omega)$ of single-bounce escaping rays drops to or below $7/9 \approx 0.7778$. Deeply indented stars easily fall below $7/9$, as illustrated in Figure 1 for the 2D 5-lobe star ($\rho^{(1)}_{\mathrm{flat}} \le 0.76972$) and the 3D smooth 8-band star ($\rho^{(1)}_{\mathrm{flat}} \le 0.72052$).

\begin{figure}[H]
\centering
\includegraphics[width=0.98\linewidth]{figures/fig2_ceiling_vs_conformal.pdf}
\caption{Why flat-space minorant scattering stops at $7/9$ and how conformal exterior deformation clears the ceiling. (a) Both deeply indented star benchmarks have certified flat single-bounce escape ratios strictly below the $J = 2$ flat-space minorant ceiling $7/9 \approx 0.7778$. (b) Turning on the smooth conformal exterior metric $\tilde g_\delta$ raises the certified escape fraction $1 - \eta_d(\delta)$ swiftly past $7/9$ toward $1$ as the collar width $\delta \downarrow 0^+$.}
\end{figure}

Figure 1 makes the obstruction concrete: no flat-space trigonometric minorant of this kind can rescue a star whose Euclidean valleys trap at least $2/9$ of exterior rays. To reach every smooth strictly star-shaped domain, the geometry outside $\Omega$ itself must change.

# Artificial convexity: bending the outside without touching the inside {#sec.bending}

The key observation of the companion paper is simple and geometric: the interior eigenvalues of $\Omega$ do not care what metric lives outside $\Omega$, so long as the metric inside $\overline{\Omega}$ remains flat Euclidean space up to a constant scale factor. Because $\Omega$ is strictly star-shaped, the exterior $\Omega^c$ can be sliced cleanly into smooth nested shells $\{u = c\}$ ($c \ge 1$) that start at $\partial\Omega = \{u = 1\}$ and blend smoothly into concentric spheres by $u = 2$.

We place a smooth compactly supported conformal metric $\tilde g_\delta = e^{2(\phi_\delta - \phi_\infty)} g_0$ on $\mathbb{R}^d$ that is constant ($e^{-2\phi_\infty} g_0$) throughout $\overline{\Omega}$ and to infinite order along $\partial\Omega$, increases radially with a steep slope $\Lambda$ across the shell $\{1 + \delta \le u \le 2\}$, and returns to ordinary unit Euclidean space outside a large ball $B_{R_3}$. Inside $\Omega$, rescaling frequency to $\tilde k = e^{\phi_\infty} k$ leaves $N_D(\Omega, k^2)$, $N_N(\Omega, k^2)$, $W_d(\Omega, k^2)$, and $B_d(\Omega, k^2)$ completely unchanged. Outside $\Omega$, the steep conformal gradient acts like an optical lens of increasing refractive index: every level surface $\{u = c\}$ ($c \ge 1 + \delta$) becomes strictly geodesically convex, bending exterior rays launched from the deepest valleys smoothly outward with zero re-hits, as shown in Figure 2.

\begin{figure}[H]
\centering
\includegraphics[width=0.88\linewidth]{figures/fig1_conformal_star_rays.pdf}
\caption{Artificial convexity on a deeply indented 2D 5-lobe star. (a) In flat space, four of the five straight rays launched from lobe flanks cross the valleys and re-hit the opposite lobe (crimson segments), while the dashed teal valley-bisector ray escapes. (b) Under the conformal exterior metric $\tilde g_\delta$, the exact same five rays curve cleanly outward through the valleys with zero re-hits, raising the certified escape fraction from at most $0.7697$ to at least $0.9993$ at $\delta = 10^{-8}$.}
\end{figure}

Because the conformal gradient points strictly outward ($x \cdot \nabla\phi_\delta \ge 0$), a global Morawetz estimate ensures that neither the boundaryless space $(\mathbb{R}^d, \tilde g_\delta)$ nor the exterior obstacle space $(\overline{\Omega^c}, \tilde g_\delta)$ traps any ray. Only a tiny grazing collar of Santaló measure $O_\Omega(\delta)$ escapes control, so comparing the exterior obstacle scattering matrix $S_{\mathrm{ext},\delta}^\bullet(\tilde k)$ against the conformal reference $S_{\mathrm{ref},\delta}(\tilde k)$ via $S_{\mathrm{rel},\delta}^\bullet(\tilde k) := S_{\mathrm{ref},\delta}(\tilde k)^* S_{\mathrm{ext},\delta}^\bullet(\tilde k)$ isolates the interior spectrum.

# Three limits in exact order and punctured domains {#sec.limits}

Comparing the obstacle against the boundaryless conformal reference cancels the entire curved exterior volume cleanly, yielding exact relative inside-outside spectral duality for both Dirichlet and Neumann boundary conditions (corroborated to $10^{-14}$ through $10^{-12}$ by independent radial-ODE and Bessel counts on $\mathbb{B}^2, \mathbb{B}^3, \mathbb{B}^4$ in Figure 3). On the non-grazing exterior core of measure $1 - O_\Omega(N\delta)$, the relative classical scattering map conjugates directly to the inverse interior Euclidean billiard map $\beta^{-1}$ of $\Omega$ itself.

\begin{figure}[H]
\centering
\includegraphics[width=0.98\linewidth]{figures/fig3_radial_ode_duality.pdf}
\caption{Independent radial-ODE corroboration of relative inside-outside duality on $\mathbb{B}^2, \mathbb{B}^3, \mathbb{B}^4$. (a) Even when $\phi_\infty$ doubles and the reference spectral shift quadruples, the exterior conformal volume cancels identically in $s_{\mathrm{ext}}^{D/N} - s_{\mathrm{ref}}$, approaching $+1$ (Dirichlet) and $-1$ (Neumann). (b) Discrepancies against independent real Bessel eigenvalue counts stay between $2.13 \times 10^{-14}$ and $2.73 \times 10^{-12}$.}
\end{figure}

To close the theorem without letting any constant blow up, the proof takes three limits in a strict order: first $k \to \infty$ at fixed $(\delta, \varepsilon)$, then the grazing buffer $\varepsilon \downarrow 0$ at fixed $\delta$, and finally the collar width $\delta \downarrow 0^+$. Because the original flat ratio $(N_{D/N}(\Omega, k^2) - W_d(\Omega, k^2))/B_d(\Omega, k^2)$ does not depend on $\delta$ at all, the $O_\Omega(\delta)$ collar penalty vanishes cleanly in the third limit.

Using only the elementary fact that normal-incidence 2-bounce chords have measure zero, Theorem 1 delivers the unconditional high-frequency bounds
$$N_D(\Omega, k^2) \;\le\; W_d(\Omega, k^2) - \frac{1}{3}\, B_d(\Omega, k^2) + o(k^{d-1}), \qquad N_N(\Omega, k^2) \;\ge\; W_d(\Omega, k^2) + \frac{1}{3}\, B_d(\Omega, k^2) + o(k^{d-1})$$
for every smooth strictly star-shaped domain in every dimension $d \ge 2$ (with $\mp \frac{19}{100} B_d$ along a strictly positive-operator path). Importing Vorobets's 3-bounce theorem [Vor94] raises the constant to $\frac{1}{2}$ in all dimensions, and importing Glutsyuk and Kudryashov's 4-bounce theorem [GK12] raises it to $\frac{3}{5}$ in two dimensions. Finally, variational Neumann bracketing turns this outer Neumann surplus into strict asymptotic Neumann Pólya for multiply-connected star-shaped domains punched with balls, ellipsoids, or arbitrary sufficiently small smooth holes.

# Independent verification and standalone Lean 4 audit {#sec.verif}

The companion verification archive keeps proof-supporting certificates cleanly separated from numerical corroboration. A standalone zero-Mathlib Lean 4 library (`PolyaStarShapedConformal`, Lean `v4.36.0`, 45 audited headline theorems, zero `sorry`, `leanchecker` exit 0) machine-checks the algebraic, foliation, Morawetz, convexification, collar-escape, minorant, unitarity-ceiling, Santaló, and constructive $\delta \downarrow 0^+$ limit-assembly steps, while all analytic PDE, spectral, and Gaussian-beam steps are proved on paper in the main manuscript. A zero-float exact-rational Python script independently certifies every rational inequality, a standalone zero-`libm`, zero-FMA C99 interval certifier (`libc.so.6` only, byte-identical `-O0 == -O2`) certifies both flat-space $7/9$ wall failure and conformal escape on 2D and 3D star benchmarks, and the C++ radial-ODE program corroborates exact conformal relative duality across $\mathbb{B}^2, \mathbb{B}^3, \mathbb{B}^4$.

# Concluding remarks {#sec.concluding}

Conformal exterior metrics show that exterior non-convexity is a removable obstruction for every smooth strictly star-shaped domain in every dimension $d \ge 2$: bending rays outside $\Omega$ leaves the interior spectrum unchanged up to rescaling while eliminating exterior multi-bounces outside an arbitrarily thin collar. The resulting high-frequency Dirichlet and Neumann Pólya bounds hold unconditionally without convexity, shadow-ratio thresholds, or Ivrii's conjecture, whereas all-frequency thresholds and non-star-shaped domains with trapped exterior cavities remain open.

# Use of AI {#sec.ai .unnumbered}

Claude (Anthropic) and Gemini (Google) were used in December 2026, under the author's direction, for drafting, figures and checks.

# References {#sec.references .unnumbered}

[FLPS23] N. Filonov, M. Levitin, I. Polterovich, D. A. Sher, "Pólya's conjecture for Euclidean balls", Invent. Math. 234 (2023), 129-169. https://doi.org/10.1007/s00222-023-01198-1

[FS10] N. D. Filonov, Yu. G. Safarov, "Asymptotic estimates of the difference between the Dirichlet and Neumann counting functions", Funct. Anal. Appl. 44 (2010), 286-294. https://doi.org/10.1007/s10688-010-0039-5

[GK12] A. Glutsyuk, Yu. Kudryashov, "No planar billiard possesses an open set of quadrilateral trajectories", J. Mod. Dyn. 6 (2012), 287-326.

[Ivr80] V. Ja. Ivrii, "Second term of the spectral asymptotic expansion of the Laplace-Beltrami operator on manifolds with boundary", Funct. Anal. Appl. 14 (1980), 98-106. https://doi.org/10.1007/BF01086550

[Per26e] M. Perreault, "Asymptotic Dirichlet Pólya Inequality for Strictly Convex Domains in All Dimensions via Exterior Scattering and Vaaler Minorants", Zenodo preprint (2026). https://doi.org/10.5281/zenodo.25422489

[Per26f] M. Perreault, "Asymptotic Dirichlet Pólya Bounds for Smooth Convex and Large-Shadow Exterior-Nontrapping Domains via Positive-Operator Minorants", Zenodo preprint (2026). https://doi.org/10.5281/zenodo.25428329

[Per26g] M. Perreault, "Asymptotic Neumann Pólya Bounds for Large-Shadow Non-Convex Exterior-Nontrapping Domains and Small-Hole Multiply-Connected Domains via Mirror Duality and Tiered-Harmonic Minorants", Zenodo preprint (2026). https://doi.org/10.5281/zenodo.25454864

[Pol54] G. Pólya, "Mathematics and Plausible Reasoning", Princeton University Press, Princeton, 1954.

[SV97] Yu. Safarov, D. Vassiliev, "The Asymptotic Distribution of Eigenvalues of Partial Differential Operators", Translations of Mathematical Monographs 155, AMS, Providence, RI, 1997.

[TW26a] Q. Tang, Z. Wang, "Strict Dirichlet Pólya Inequality for Simply Connected Planar Domains", arXiv:2610.13139 (2026). https://arxiv.org/abs/2610.13139

[TW26b] Q. Tang, Z. Wang, "Strict Neumann Pólya Inequality for Simply Connected Planar Lipschitz Domains", arXiv:2612.14211 (2026). https://arxiv.org/abs/2612.14211

[Vor94] Ya. B. Vorobets, "On the measure of the set of periodic points of the billiard", Math. Notes 55 (1994), 455-460. https://doi.org/10.1007/BF02110371
