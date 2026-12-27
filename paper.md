---
title: "Asymptotic Dirichlet and Neumann Pólya Bounds for All Smooth Strictly Star-Shaped Domains in All Dimensions via Conformal Exterior Metrics"
description: "An independent, self-contained conformal-exterior-metric proof of unconditional asymptotic Dirichlet and Neumann Polya inequalities with explicit two-term boundary constants for every smooth strictly star-shaped domain in all dimensions, with no convexity, shadow-ratio or periodic-orbit assumption. Core inequalities checked in Lean 4."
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
header_title: "Pólya bounds for star-shaped domains via conformal metrics"
---

Michaël Perreault, ORCID 0009-0003-0017-7658, Independent researcher.

**Abstract.** Let $\Omega \subset \mathbb{R}^d$ ($d \ge 2$) be any bounded open domain with $C^\infty$ boundary $\partial\Omega$ that is strictly star-shaped about a point ($x \cdot \nu(x) > 0$ on $\partial\Omega$), with arbitrary non-convex indentations and arbitrarily small Euclidean single-bounce escape ratio $\rho^{(1)}(\Omega)$. Stronger unconditional asymptotic Pólya bounds ($\mp \frac{1}{2} B_d$ in all $d \ge 2$ and $\mp \frac{3}{5} B_2$ in $d = 2$) for all bounded smooth Euclidean domains were already proved by Filonov and Safarov [FS10, Theorem 1.4 and proof of Theorem 2.1 at (2.3)] (with [Vor94] and [GK12]); without assuming convexity, Euclidean shadow-ratio thresholds, or Ivrii's open periodic-billiard conjecture, this paper gives an independent, self-contained conformal-exterior-metric scattering proof. Using a compactly supported smooth conformal exterior metric $\tilde g_\delta = e^{2(\phi_\delta - \phi_\infty)} g_0$ that leaves $\overline{\Omega}$ flat up to a constant scale factor, obeys a distributional Morawetz escape estimate across all contact sets, and bends exterior rays into monotone escape outside a collar of measure $O_\Omega(\delta)$, together with uniform forbidden-arc relative duality [Yaf07], compact-torus dilation-commutator unsmoothing [Saf89, DG14], and Vasy total-field propagation [Vas08] with plane-transform outgoing extraction, we prove $N_D(\Omega, k^2) \le W_d - \frac{1}{3} B_d + o(k^{d-1})$ and $N_N(\Omega, k^2) \ge W_d + \frac{1}{3} B_d + o(k^{d-1})$ (and $\mp \frac{19}{100} B_d$ via a strictly non-negative operator) with no periodic-orbit input. Importing [Vor94] and [GK12] sharpens the constants to $\mp \frac{1}{2} B_d$ in all $d \ge 2$ and $\mp \frac{3}{5} B_2$ in $d = 2$, and variational bracketing extends strict asymptotic Neumann Pólya to perforated smooth star-shaped domains with pairwise disjoint hole closures. A sharp degree-$J$ unitarity ceiling $c_J(P_N) \le J/(2(J+1))$ and exact Santaló bounce-count inequality $2\rho(\Omega) - \rho^{(1)}(\Omega) \le 1$ show why the weakened single-parameter flat-space tiered guarantee with no periodic-orbit input stops at $\rho^{(1)} > 7/9$, explaining the role of exterior metric deformation. The algebraic, collar, ceiling, Santaló, and limit-assembly inequalities are machine-checked in standalone zero-Mathlib Lean 4 (45 audited headline theorems, kernel check passed), supported by exact-rational, zero-`libm` C99 interval, and radial-ODE verifiers. Version 1.1 installs self-contained unconditional proofs of Lemmas 2, 4, and 6, corrects Lemma 7's sine signs and Theorem 3's scope, and credits [FS10] and [GK12]; see the Version history.

**Keywords.** Pólya's conjecture; Dirichlet and Neumann Laplacians; star-shaped domains; conformal exterior metric; relative scattering; Weyl asymptotics; Lean 4.

*Version 1.1, 2026-12-26. DOI: [10.5281/zenodo.25467547](https://doi.org/10.5281/zenodo.25467547). CC BY 4.0.*

# Introduction and Main Results {#sec.intro}

Let $d \ge 2$, and let $\Omega \subset \mathbb{R}^d$ be a bounded open domain with $C^\infty$ boundary $\partial\Omega$, interior volume $|\Omega|$, boundary $(d - 1)$-dimensional Hausdorff measure $|\partial\Omega|$, and outward unit normal $\nu$ on $\partial\Omega$ (pointing from $\Omega$ into the exterior $\Omega^c := \mathbb{R}^d \setminus \overline{\Omega}$). Denote the eigenvalues of the Dirichlet Laplacian $-\Delta_\Omega^D$ and Neumann Laplacian $-\Delta_\Omega^N$ on $L^2(\Omega)$, counted with multiplicity, by $0 < \lambda_1(\Omega) < \lambda_2(\Omega) \le \cdots$ and $0 = \mu_0(\Omega) < \mu_1(\Omega) \le \cdots$ (for connected $\Omega$), and define their counting functions by
$$N_D(\Omega, k^2) := \#\{j \ge 1 : \lambda_j(\Omega) \le k^2\}, \qquad N_N(\Omega, k^2) := \#\{j \ge 0 : \mu_j(\Omega) \le k^2\},$$
where $N_N$ includes the zero mode $\mu_0 = 0$. Let $\omega_n := \pi^{n/2}/\Gamma(n/2 + 1)$ denote the volume of the unit ball in $\mathbb{R}^n$, and define the Weyl volume and boundary terms by
$$W_d(\Omega, k^2) := \frac{\omega_d\,|\Omega|}{(2\pi)^d}\,k^d, \qquad B_d(\Omega, k^2) := \frac{\omega_{d-1}\,|\partial\Omega|}{4(2\pi)^{d-1}}\,k^{d-1}.$$

Pólya's conjecture [Pol54] asserts that $N_D(\Omega, k^2) \le W_d(\Omega, k^2) \le N_N(\Omega, k^2)$ for every $k > 0$. Under Ivrii's open periodic-billiard conjecture (that periodic billiard trajectories in $\Omega$ of all periods $p \ge 1$ form a set of Liouville measure zero), the sharp two-term Weyl law $N_{D/N}(\Omega, k^2) = W_d(\Omega, k^2) \mp B_d(\Omega, k^2) + o(k^{d-1})$ [Ivr80, SV97] immediately implies strict asymptotic Pólya inequalities for large $k$. Without Ivrii's conjecture, Filonov and Safarov [FS10, Theorem 1.4, (1.1)-(1.5), and proof of Theorem 2.1 at (2.3)] already established unconditional two-sided asymptotic Pólya bounds for **every** bounded smooth Euclidean domain $\Omega \subset \mathbb{R}^d$ ($d \ge 2$) (including non-convex and perforated domains) without excluding periodic families of all lengths: controlling the oscillatory periodic-billiard functional $Q_b$ via the primitive $j$-reflection boundary section sets $M_j$ yields $\sup_\lambda |Q_b(\lambda)| \le \frac{\pi}{(2\pi)^d}\sum_{j \ge 1} |M_j|/j$. Because $M_1 = \emptyset$ and $M_2$ lies in the null normal-incidence section ($d \ge 2$), elementary exclusions alone give $|Q_b| \le \frac{2}{3} B_d$ (so $c = 1/3$); incorporating Vorobets [Vor94] to remove $M_3$ yields $|N_b(\Omega, k^2) - W_d(\Omega, k^2) - s_b B_d(\Omega, k^2)| \le \frac{1}{2} B_d(\Omega, k^2) + o(k^{d-1})$ ($b \in \{D, N\}$, $s_D = -1$, $s_N = +1$) in every $d \ge 2$; and in $d = 2$, incorporating Glutsyuk and Kudryashov [GK12, Theorem 2] to remove $M_4$ sharpens this to $|N_b - W_2 - s_b B_2| \le \frac{2}{5} B_2 + o(k)$ ($c = 3/5$). Accordingly, **no priority claim** is made here for the unconditional asymptotic Dirichlet or Neumann Pólya inequalities in any dimension $d \ge 2$.

Unconditionally at all frequencies, Pólya inequalities are known for tiling domains [Pol61], Euclidean balls in all dimensions [FLPS23], and simply connected planar domains ($d = 2$) for both Dirichlet [TW26a] and Lipschitz Neumann [TW26b] boundary conditions. Within the independent exterior-scattering approach (which avoids interior wave parametrices altogether), trigonometric minorants of $\{x\}$ [Vaa85] gave asymptotic Pólya proofs first for strictly convex domains [Per26e], then for weakly convex and large-shadow non-convex Dirichlet domains with $\rho^{(2)}(\Omega) > 100/119$ [Per26f], and then for large-shadow non-convex Neumann domains with $\rho^{(1)}(\Omega) > 319/384$ [Per26g], where $\rho^{(1)}(\Omega)$ is the normalized Santaló measure of Euclidean exterior rays that escape after a single bounce. As we show in Theorem 3 below, the weakened single-parameter flat-space tiered guarantee with no periodic-orbit input stops at $\rho^{(1)}(\Omega) = 7/9 \approx 0.7778$.

The present paper removes both convexity and every Euclidean shadow-ratio threshold within the exterior-scattering framework for the entire class of smooth strictly star-shaped domains in every dimension $d \ge 2$, giving an independent, self-contained conformal-exterior-metric proof of Theorems 1 and 2 and Corollary 1. Recall that $\Omega$ is strictly star-shaped about a point $x_0 \in \Omega$ if, after translating $x_0$ to the origin, $\Omega = \{r\theta : \theta \in S^{d-1},\; 0 \le r < R(\theta)\}$ for a smooth strictly positive function $R \in C^\infty(S^{d-1})$, equivalently $x \cdot \nu(x) \ge c_{\mathrm{star}} > 0$ everywhere on $\partial\Omega$. We construct a one-parameter family of smooth compactly supported conformal exterior metrics $\tilde g_\delta = e^{2(\phi_\delta - \phi_\infty)} g_0$ ($\delta > 0$) that agree with a constant rescaling $e^{-2\phi_\infty} g_0$ of Euclidean space on $\overline{\Omega}$ (and to infinite order along $\partial\Omega$), coincide with unit Euclidean space outside a fixed ball $B_{R_3}$, satisfy a global Morawetz escape condition $x \cdot \nabla\phi_\delta \ge 0$, and render every exterior level set $\{u \le c\}$ ($c \ge 1 + \delta$) strictly geodesically convex. This artificial convexity forces all exterior $\tilde g_\delta$-geodesics of launch elevation above $C_3\sqrt{\delta}$ to escape monotonically to infinity with zero re-hits, raising the effective exterior single-bounce escape ratio from arbitrarily small $\rho^{(1)}(\Omega)$ to $1 - O_\Omega(\delta) \to 1$.

Our first main result establishes unconditional asymptotic Dirichlet and Neumann Pólya inequalities with explicit two-term boundary constants for all smooth strictly star-shaped domains in all dimensions with no periodic-orbit input.

```{=latex}
\begin{theorem}[Unconditional Zero-Periodic-Orbit Asymptotic Pólya Bounds for Smooth Strictly Star-Shaped Domains]\label{thm:1}
```

Let $d \ge 2$, and let $\Omega \subset \mathbb{R}^d$ be any bounded open domain with $C^\infty$ boundary $\partial\Omega$ that is strictly star-shaped about a point. Without assuming convexity, any Euclidean shadow-ratio threshold, or any periodic-orbit theorem:

1. (Sharp degree-2 Vaaler bound.) The Dirichlet and Neumann eigenvalue counting functions satisfy
   $$N_D(\Omega, k^2) \;\le\; W_d(\Omega, k^2) - \frac{1}{3}\, B_d(\Omega, k^2) + o(k^{d-1}), \qquad N_N(\Omega, k^2) \;\ge\; W_d(\Omega, k^2) + \frac{1}{3}\, B_d(\Omega, k^2) + o(k^{d-1})$$
   as $k \to \infty$.
2. (Pure positive-operator bound.) Using only the strictly non-negative rational minorant $P_2^+ \ge 0$ (which drops the grazing and exterior complement with zero error), $\Omega$ satisfies
   $$N_D(\Omega, k^2) \;\le\; W_d(\Omega, k^2) - \frac{19}{100}\, B_d(\Omega, k^2) + o(k^{d-1}), \qquad N_N(\Omega, k^2) \;\ge\; W_d(\Omega, k^2) + \frac{19}{100}\, B_d(\Omega, k^2) + o(k^{d-1})$$
   as $k \to \infty$.

```{=latex}
\end{theorem}
```

<!-- statement
id: thm-1
label: PROVED
-->

Importing known measure-zero theorems strictly for the interior Euclidean billiard map $\beta$ of $\Omega$ sharpens the two-term boundary constants further, and pairing the outer Neumann surplus with variational Neumann bracketing extends strict asymptotic Neumann Pólya to multiply-connected smooth domains.

```{=latex}
\begin{theorem}[Higher-Order Boundary Sharpenings via Interior Periodic-Orbit Null-Measure Theorems]\label{thm:2}
```

Let $\Omega \subset \mathbb{R}^d$ be a bounded open $C^\infty$ strictly star-shaped domain.

1. (All dimensions $d \ge 2$, via Vorobets [Vor94].) Importing the null-measure theorem for 3-periodic interior billiard trajectories of Vorobets [Vor94, Theorem 1] yields
   $$N_D(\Omega, k^2) \;\le\; W_d(\Omega, k^2) - c_3\, B_d(\Omega, k^2) + o(k^{d-1}), \qquad N_N(\Omega, k^2) \;\ge\; W_d(\Omega, k^2) + c_3\, B_d(\Omega, k^2) + o(k^{d-1})$$
   as $k \to \infty$, with $c_3 = \frac{9}{25}$ via the pure positive minorant $P_3^{+,\mathrm{rat}} \ge 0$ and $c_3 = \frac{1}{2}$ via the degree-3 Vaaler minorant $P_3^{\mathrm{V}}$.
2. (Dimension $d = 2$, via Glutsyuk and Kudryashov [GK12].) Importing the null-measure theorem for 4-periodic planar interior billiard trajectories of Glutsyuk and Kudryashov [GK12, Theorem 1.1] yields
   $$N_D(\Omega, k^2) \;\le\; W_2(\Omega, k^2) - \frac{3}{5}\, B_2(\Omega, k^2) + o(k), \qquad N_N(\Omega, k^2) \;\ge\; W_2(\Omega, k^2) + \frac{3}{5}\, B_2(\Omega, k^2) + o(k)$$
   as $k \to \infty$, via the degree-4 Vaaler minorant $P_4^{\mathrm{V}}$.

```{=latex}
\end{theorem}
```

<!-- statement
id: thm-2
label: PROVED
-->

Because Neumann bracketing reverses the inclusion direction relative to Dirichlet bracketing, the outer Neumann surplus of Theorems 1 and 2 immediately controls punctured star-shaped domains in every dimension $d \ge 2$, including planar multiply-connected domains outside the simply connected scope of [TW26b].

```{=latex}
\begin{corollary}[Perforated Smooth Neumann Domains with Star-Shaped Outer Boundary]\label{cor:1}
```

Let $d \ge 2$, let $\Omega_{\mathrm{out}} \subset \mathbb{R}^d$ be any bounded open $C^\infty$ strictly star-shaped domain, and let $H_1, \dots, H_m \Subset \Omega_{\mathrm{out}}$ be smooth bounded domains with pairwise disjoint closures ($\overline{H_i} \cap \overline{H_j} = \emptyset$ for $i \neq j$) and connected remainder $\Omega := \Omega_{\mathrm{out}} \setminus \bigcup_{i=1}^m \overline{H_i}$, each satisfying $N_N(H_i, k^2) \le W_d(H_i, k^2) + B_d(H_i, k^2) + o(k^{d-1})$ (for instance Euclidean balls, ellipsoids, or any Ivrii-admissible smooth holes). Whenever
$$\sum_{i=1}^m |\partial H_i| \;<\; c_{\mathrm{out}}\, |\partial\Omega_{\mathrm{out}}|,$$
where $c_{\mathrm{out}} = \frac{1}{3}$ unconditionally with no periodic-orbit input (or $\frac{19}{100}$ via $P_2^+$), $c_{\mathrm{out}} = \frac{1}{2}$ in all $d \ge 2$ via [Vor94] (or $\frac{9}{25}$ via $P_3^{+,\mathrm{rat}}$), or $c_{\mathrm{out}} = \frac{3}{5}$ in $d = 2$ via [GK12], the perforated domain $\Omega$ satisfies the strict asymptotic Neumann Pólya inequality
$$N_N(\Omega, k^2) \;\ge\; W_d(\Omega, k^2) + \frac{c_{\mathrm{out}}|\partial\Omega_{\mathrm{out}}| - \sum_{i=1}^m |\partial H_i|}{|\partial\Omega_{\mathrm{out}}| + \sum_{i=1}^m |\partial H_i|}\, B_d(\Omega, k^2) + o(k^{d-1}).$$
Furthermore, for arbitrary fixed bounded smooth hole shapes $\widetilde{H}_1, \dots, \widetilde{H}_m \subset \mathbb{R}^d$ (requiring no periodic-orbit or Ivrii hypothesis on either $\Omega_{\mathrm{out}}$ or the holes) and distinct interior centers $x_1, \dots, x_m \in \Omega_{\mathrm{out}}$, the scaled perforated domain $\Omega_\varepsilon := \Omega_{\mathrm{out}} \setminus \bigcup_{i=1}^m \overline{x_i + \varepsilon\widetilde{H}_i}$ (with pairwise disjoint closures and connected remainder for small $\varepsilon$) satisfies strict asymptotic Neumann Pólya for all sufficiently small $\varepsilon > 0$.

```{=latex}
\end{corollary}
```

<!-- statement
id: cor-1
label: PROVED
-->

Our third main result quantifies the sharp ceiling on weakened single-parameter flat-space trigonometric-minorant guarantees, clarifying the role of conformal exterior deformation within this scattering framework.

```{=latex}
\begin{theorem}[Hard Flat-Space Degree-$J$ Unitarity Ceiling and Exact Santaló Conservation Inequality]\label{thm:3}
```

Let $\Omega \subset \mathbb{R}^d$ ($d \ge 2$) be any bounded open $C^\infty$ domain in flat Euclidean space, with normalized shadow ratio $\rho(\Omega) := \mathrm{Vol}_{2d-2}(\mathcal{I})/(\omega_{d-1}|\partial\Omega|)$, single-bounce escape ratio $\rho^{(1)}(\Omega) := \mathrm{Vol}_{2d-2}(\mathcal{I}_1)/(\omega_{d-1}|\partial\Omega|)$, and two-step single-bounce ratio $\rho^{(2)}(\Omega) := \mathrm{Vol}_{2d-2}(\mathcal{I}_1 \cap \kappa^{-1}(\mathcal{I}_1))/(\omega_{d-1}|\partial\Omega|)$.

1. (Sharp Hard Degree-$J$ Unitarity Ceiling.) For every degree-$N$ 1-periodic trigonometric polynomial $P_N(x) = \mu_0 - \sum_{p=1}^N (a_p \cos 2\pi p x + b_p \sin 2\pi p x)$ satisfying $P_N(x) \le \{x\}$ on $[0, 1)$, with harmonic amplitudes $r_p := \sqrt{a_p^2 + b_p^2}$, every truncation index $J \in \{1, \dots, N\}$ obeys
   $$c_J(P_N) \;:=\; \mu_0 - \sum_{p=J+1}^N r_p \;\le\; \frac{J}{2(J + 1)},$$
   with equality attained by the Vaaler extremal minorant $P_J^{\mathrm{V}}$ at $N = J$.
2. (Exact Santaló Bounce-Count Conservation Inequality.) In flat Euclidean space,
   $$2\rho(\Omega) - \rho^{(1)}(\Omega) \;\le\; 1 \qquad \Longleftrightarrow \qquad \rho(\Omega) - \rho^{(1)}(\Omega) \;\le\; \frac{1 - \rho^{(1)}(\Omega)}{2}.$$
3. (Ceiling on Weakened Single-Parameter Flat-Space Guarantees and Sharpened Threshold.) In flat Euclidean space for an exterior-nontrapping domain with no periodic-orbit input ($J = 2$), every minorant of arbitrary degree $N \ge 2$ satisfies $c_2 \le \frac{1}{3}$ and $c_1 \le \frac{1}{4}$. For the single-tier positive-operator bound $c_2 \rho^{(2)}(\Omega)$ (with $m = 0$) and the weakened single-parameter tiered lower guarantee
   $$L_2^{\mathrm{red}}(\rho^{(1)}; P_N) := c_2 \rho^{(1)} - (c_2 - c_1 + m)\frac{1 - \rho^{(1)}}{2}$$
   obtained after substituting Santaló conservation $\rho - \rho^{(1)} \le (1 - \rho^{(1)})/2$ into the tiered bound $L_2(\Omega; P_N) \ge c_2 \rho^{(1)} - (c_2 - c_1 + m)(\rho - \rho^{(1)})$ of [Per26g], strict positivity $c_2 \rho^{(2)} > \frac{1}{4}$ requires $\rho^{(2)}(\Omega) > \frac{3}{4}$, while $L_2^{\mathrm{red}}(\rho^{(1)}; P_N) > \frac{1}{4}$ requires $\rho^{(1)}(\Omega) > \frac{7}{9}$ (and $> \frac{4}{5}$ if $1 - \rho^{(1)}$ is substituted without Santaló conservation; this bounds the single-parameter guarantee using $\rho^{(1)}$ alone, not the unweakened joint $(\rho, \rho^{(1)})$ expression). Substituting (2) into the rational minorant $P_2^{\mathrm{fl,rat}}$ of [Per26g] yields the sufficient flat-space threshold $\rho^{(1)}(\Omega) > \frac{791}{986} \approx 0.80223$, sharpening $\frac{319}{384} \approx 0.83073$.

```{=latex}
\end{theorem}
```

<!-- statement
id: thm-3
label: PROVED
-->

Three scope and positioning remarks clarify the exact boundaries of Theorems 1 to 3 and Corollary 1.

**Remark 1 (Relation to Filonov-Safarov [FS10], planar all-frequency theorems, and prior exterior-scattering work).** As noted in the introduction, Filonov and Safarov [FS10, Theorem 1.4 and proof of Theorem 2.1 at (2.3)] (with [Vor94]) and Glutsyuk and Kudryashov [GK12, Theorem 2] already proved the stronger unconditional asymptotic bounds $\mp \frac{1}{2} B_d$ in all $d \ge 2$ and $\mp \frac{3}{5} B_2$ in $d = 2$ for every bounded smooth Euclidean domain, and in dimension $d = 2$, Tang and Wang established the strict all-frequency Dirichlet [TW26a] and Lipschitz Neumann [TW26b] Pólya inequalities for every bounded simply connected planar domain. No priority claim is made over [FS10], [GK12], or [TW26a, TW26b]; rather, this paper provides an independent, self-contained conformal-exterior-metric scattering proof for all smooth strictly star-shaped domains in every dimension $d \ge 2$, removing the convexity and shadow-ratio restrictions of [Per26e, Per26f, Per26g] within the exterior-scattering framework.

**Remark 2 (Asymptotic scope and geometric boundary).** All spectral inequalities in Theorems 1 and 2 and Corollary 1 are asymptotic ($k \ge K_0(\Omega)$ with non-effective $K_0(\Omega)$ and remainder $o(k^{d-1})$). Non-star-shaped domains with trapped exterior cavities (such as horseshoes or spirals) lie outside our scope because they admit no global smooth radial foliation with $x \cdot \nabla u > 0$. Notice also the strict dependency separation: the phrase "zero periodic-orbit theorems" applies strictly to Theorem 1 (degree $N = 2$), which is completely independent of [Vor94] and [GK12]; Theorem 2 explicitly imports [Vor94] ($N = 3$) and [GK12] ($N = 4$) strictly for the interior Euclidean billiard map $\beta$ of $\Omega$, never for exterior virtual polygons, because Lemma 5 conjugates the relative scattering map directly to $\beta^{-1}$.

**Remark 3 (Formalization and computational trust boundary).** The companion standalone zero-Mathlib Lean 4 library `PolyaStarShapedConformal` (Lean `v4.36.0`, 45 audited headline theorems across four modules, zero `sorry`, zero `native_decide`, `leanchecker` exit 0) machine-checks strictly the algebraic, ordered-field, and rational-arithmetic inequalities underlying the radial foliation, Morawetz rates, convexification shell, collar escape step, rescaling cancellation, minorant floors, finite-grid LP-duality reduction of the degree-$J$ unitarity ceiling (taking discrete orthogonality and pointwise tail bounds as abstract hypotheses), Santaló conservation, constructive $\delta \downarrow 0^+$ limit elimination, and multiply-connected bracketing, together with a concrete exact-rational non-vacuity witness. All analytic PDE, spectral-shift, unique-continuation, wave-trace, Fourier-Tauberian, curved-metric Gaussian-beam, and billiard-dynamics steps are proved on paper in Sections 2 to 6. Independently, a zero-float exact-rational Python verifier certifies all rational inequalities and minorants, a standalone zero-`libm`, zero-FMA C99 outward-rounded interval certifier (`libc.so.6` only, `-O0 == -O2`) certifies both the flat-space $7/9$ wall failure and the conformal foliation/Morawetz/convexity/escape constants on 2D and 3D star-shaped benchmark domains, and a C++ radial-ODE program (`FMA=0`, `-O0 == -O2`, evidence only) corroborates exact conformal relative inside-outside duality on $\mathbb{B}^2, \mathbb{B}^3, \mathbb{B}^4$.

The remainder of the paper is organized as follows. Section 2 constructs the smooth radial foliation $u$ and conformal exterior metric $\tilde g_\delta$, proving uniform non-trapping and $O_\Omega(\delta)$ collar escape. Section 3 proves exact relative inside-outside duality and two-term relative spectral-shift asymptotics for $\tilde g_\delta$ in all dimensions $d \ge 2$. Section 4 establishes exact $N$-step symplectic conjugacy to $\beta^{-1}$, curved-metric Ralston Gaussian beams, trace-norm frame control, and the fixed-$\delta$ microlocal trace lower bound. Section 5 executes the explicit three-limit assembly ($k \to \infty$, then $\varepsilon \downarrow 0$, then $\delta \downarrow 0^+$) to prove Theorems 1 and 2 and Corollary 1. Section 6 proves Theorem 3 (the Hard Degree-$J$ Unitarity Ceiling and exact Santaló bounce-count inequality). Section 7 reports the independent computational verification suite, numerical corroboration, and standalone Lean 4 audit.

# Smooth Conformal Exterior Metrics and Artificial Convexity {#sec.conformal}

In this section we construct the compactly supported smooth conformal exterior metric $\tilde g_\delta$ on $\mathbb{R}^d$ and establish its two geometric engines: uniform non-trapping via a global Morawetz escape function, and strict geodesic convexity of exterior sublevel sets beyond a thin collar of thickness $\delta$.

## Smooth radial foliation {#sec.foliation}

Without loss of generality translate $\Omega$ so that $\Omega$ is strictly star-shaped about the origin $0 \in \Omega$, meaning $\Omega = \{r\theta : \theta \in S^{d-1},\; 0 \le r < R(\theta)\}$ with $R \in C^\infty(S^{d-1})$ and $0 < R_{\mathrm{lo}} \le R(\theta) \le R_{\mathrm{hi}} < \infty$. Since $\partial\Omega = \{|x|/R(x/|x|) = 1\}$, the outward unit normal $\nu(x)$ obeys
$$x \cdot \nu(x) \;=\; \frac{R(\hat x)}{\sqrt{1 + |\nabla_{S^{d-1}} \log R(\hat x)|^2}} \;\ge\; c_{\mathrm{star}} \;>\; 0 \qquad (\forall\, x \in \partial\Omega).$$
Set $R_1 := 2 R_{\mathrm{hi}}$ and fix a smooth non-decreasing step function $\eta \in C^\infty(\mathbb{R})$ satisfying $\eta(s) = 0$ for $s \le 1.2$, $\eta(s) = 1$ for $s \ge 1.8$, and $\eta'(s) \ge 0$ everywhere. Put $\epsilon_0 := \min(0.1, R_{\mathrm{lo}}/2) > 0$ and define $\rho : [1 - \epsilon_0, \infty) \times S^{d-1} \to (0, \infty)$ by
$$\rho(s, \theta) \;:=\; \big(1 - \eta(s)\big) R(\theta) + \eta(s) R_1 + (s - 1).$$
For every $(s, \theta) \in [1 - \epsilon_0, \infty) \times S^{d-1}$, we have $R_1 - R(\theta) \ge R_{\mathrm{hi}} > 0$, whence $\partial_s \rho(s, \theta) = \eta'(s)(R_1 - R(\theta)) + 1 \ge 1 > 0$ and $\rho(1 - \epsilon_0, \theta) = R(\theta) - \epsilon_0 \ge R_{\mathrm{lo}}/2 > 0$. Therefore $\Phi(s, \theta) := \rho(s, \theta)\theta$ is a $C^\infty$ diffeomorphism from $[1 - \epsilon_0, \infty) \times S^{d-1}$ onto a smooth neighborhood of $\overline{\Omega^c}$ in $\mathbb{R}^d \setminus \{0\}$. Define the smooth radial foliation coordinate $u(x) := s(\Phi^{-1}(x))$. The essential metric bounds on $u$ are collected in the next lemma.

```{=latex}
\begin{lemma}[Properties of the Smooth Radial Foliation $u$]\label{lem:1}
```

The foliation coordinate $u$ satisfies the following three properties.

1. $\{u = 1\} = \partial\Omega$, $\{u > 1\} = \Omega^c$, and on $\{u \ge 2\} = \{|x| \ge R_1 + 1\}$ we have $u(x) = 1 + |x| - R_1$, $\nabla u(x) = x/|x|$, and $D^2 u(x) = |x|^{-1}(I - \hat x \hat x^T) \succeq 0$.
2. Everywhere on $\overline{\Omega^c}$,
   $$x \cdot \nabla u(x) \;=\; r\,\partial_r u(x) \;=\; \frac{|x|}{\partial_s \rho(u(x), \hat x)} \;\ge\; c_0 \;>\; 0,$$
   where $c_0 := R_{\mathrm{lo}} / \big((\max \eta')(R_1 - R_{\mathrm{lo}}) + 1\big) > 0$ on the compact shell $\mathcal{S} := \{1 \le u \le 2\}$ and $x \cdot \nabla u(x) = |x| \ge R_1 + 1$ on $\{u \ge 2\}$.
3. On $\mathcal{S} = \{1 \le u \le 2\}$, $\nabla u \neq 0$, so there exist constants $c_1 > 0$ and $C_2 \ge 0$ depending only on $\Omega$ such that $|\nabla u(x)| \ge c_1 > 0$ and $\|D^2 u(x)\|_{\mathrm{op}} \le C_2$ for all $x \in \mathcal{S}$, with $\nabla u(y) = |\nabla u(y)|\,\nu(y)$ on $\partial\Omega = \{u = 1\}$.

```{=latex}
\end{lemma}
```

<!-- statement
id: lem-1
label: PROVED
-->

*Proof.* Differentiating the identity $r = \rho(u(r\theta), \theta)$ with respect to $r$ at fixed $\theta$ gives $1 = \partial_s \rho(u, \theta)\,\partial_r u$, which yields (2) directly using the upper bound $\partial_s \rho \le (\max \eta')(R_1 - R_{\mathrm{lo}}) + 1$ on $\mathcal{S}$ and $r \ge R_{\mathrm{lo}}$ on $\overline{\Omega^c}$. Because $\eta \equiv 1$ on $[1.8, \infty)$, $\rho(s, \theta) = R_1 + s - 1$ for $s \ge 1.8$, establishing (1). Compactness of $\mathcal{S}$ and the nonvanishing of $x \cdot \nabla u$ yield (3). $\square$

## Construction of the compactly supported conformal metric $\tilde g_\delta$ {#sec.metric}

Fix the $\delta$-independent slope constant
$$\Lambda \;:=\; \frac{C_2 + 1}{c_1^2} \;>\; 0,$$
and fix the standard $C^\infty$ non-decreasing bump ramp $\psi \in C^\infty(\mathbb{R})$ given by $\psi(t) = 0$ for $t \le 0$, $\psi(t) = 1$ for $t \ge 1$, and $\psi(t) = e^{-1/t}/(e^{-1/t} + e^{-1/(1-t)})$ for $0 < t < 1$, so that $0 \le \psi \le 1$, $\psi' \ge 0$, $\psi^{(m)}(0^+) = 0$ for all $m \ge 0$, and $\psi^{(m)}(1^-) = 0$ for all $m \ge 1$. For every $\delta \in (0, \delta_0)$ with $\delta_0 := \min(\frac{1}{2}, \frac{1}{\Lambda})$, define $h_\delta, f_\delta \in C^\infty(\mathbb{R})$ by
$$h_\delta(s) \;:=\; \Lambda\,\psi\!\left(\frac{s - 1}{\delta}\right)\big(1 - \psi(s - 2)\big), \qquad f_\delta(s) \;:=\; \begin{cases} 0, & s \le 1, \\ \int_1^s h_\delta(\tau)\,d\tau, & s > 1. \end{cases}$$
Because $f_\delta^{(m)}(1^+) = 0$ for every $m \ge 0$ and $u$ is smooth on a neighborhood of $\overline{\Omega^c}$, the function $\phi_\delta(x) := f_\delta(u(x))$ (extended by $0$ on $\Omega$, with $\nabla\phi_\delta \equiv 0$ on $\overline{\Omega}$) lies in $C^\infty(\mathbb{R}^d)$ and vanishes to infinite order along $\partial\Omega = \{u = 1\}$. Set $\phi_\infty(\delta) := f_\delta(3) = \int_1^3 h_\delta(\tau)\,d\tau \in (0, 2\Lambda]$, $\tilde\phi_\delta(x) := \phi_\delta(x) - \phi_\infty(\delta) \in C_c^\infty(\mathbb{R}^d)$, and define the pair of smooth conformal metrics on $\mathbb{R}^d$:
$$g_\delta \;:=\; e^{2\phi_\delta(x)} g_0, \qquad \tilde g_\delta \;:=\; e^{-2\phi_\infty(\delta)} g_\delta \;=\; e^{2\tilde\phi_\delta(x)} g_0 \;\in\; C^\infty(\mathbb{R}^d),$$
where $g_0$ is the standard Euclidean metric on $\mathbb{R}^d$. Putting $R_3 := R_1 + 2$ so that $\overline{\Omega} \cup \{1 \le u \le 3\} = \overline{B_{R_3}}$, we obtain four structural properties directly from the definition:

- *Smoothness and infinite-order flatness on $\overline{\Omega}$:* $\phi_\delta \equiv 0$ on $\overline{\Omega}$ and $\partial^\alpha \phi_\delta|_{\partial\Omega} = 0$ for every multi-index $\alpha$, so $\tilde g_\delta \equiv e^{-2\phi_\infty(\delta)} g_0$ on $\overline{\Omega}$ and to infinite order along $\partial\Omega$.
- *Compactly supported perturbation of unit Euclidean space:* for $|x| \ge R_3$ ($u(x) \ge 3$), $\phi_\delta(x) \equiv \phi_\infty(\delta)$ and hence $\tilde\phi_\delta(x) \equiv 0$, so $\tilde g_\delta \equiv g_0$ on $\mathbb{R}^d \setminus B_{R_3}$.
- *Uniform slope and collar bounds:* $0 \le f_\delta'(s) \le \Lambda$ everywhere, $f_\delta'(s) \equiv \Lambda$ on $[1 + \delta, 2]$, $0 \le \phi_\delta \le \phi_\infty(\delta)$ (so $\tilde\phi_\delta \le 0$ everywhere), and $0 \le \phi_\delta(x) \le \Lambda\delta \le 1$ throughout the thin collar $\{1 \le u \le 1 + \delta\}$.
- *Exact rescaling invariance of the interior spectrum and Weyl terms:* on $\Omega$, the Laplace-Beltrami operator of $\tilde g_\delta$ is $-\Delta_{(\Omega, \tilde g_\delta)}^{D/N} = e^{2\phi_\infty(\delta)}(-\Delta_{(\Omega, g_0)}^{D/N})$ with identical Dirichlet and Neumann boundary conditions (since $\tilde\nu = e^{\phi_\infty}\nu$ is a constant multiple of $\nu$). Setting $\tilde k := e^{\phi_\infty(\delta)} k$, we have exact identities
  $$N\big(\widetilde{H}_{\mathrm{int},\delta}^{D/N}, \tilde k^2\big) = N_{D/N}(\Omega, k^2), \qquad \mathrm{Vol}_{\tilde g_\delta}(\Omega)\,\tilde k^d = |\Omega|\,k^d, \qquad \mathrm{Area}_{\tilde g_\delta}(\partial\Omega)\,\tilde k^{d-1} = |\partial\Omega|\,k^{d-1},$$
  so $W_d((\Omega, \tilde g_\delta), \tilde k^2) = W_d(\Omega, k^2)$ and $B_d((\Omega, \tilde g_\delta), \tilde k^2) = B_d(\Omega, k^2)$ identically.

The rescaling cancellation ensures that every spectral quantity evaluated on $(\Omega, \tilde g_\delta)$ at frequency $\tilde k$ recovers the original flat-space counting function and Weyl terms at frequency $k$ without distortion.

## Uniform non-trapping and $O_\Omega(\delta)$ collar escape {#sec.escape}

We next verify that both the boundaryless reference space $(\mathbb{R}^d, \tilde g_\delta)$ and the exterior obstacle manifold $(\overline{\Omega^c}, \tilde g_\delta)$ are uniformly non-trapping, and that exterior $\tilde g_\delta$-geodesics escape strictly monotonically outside an $O_\Omega(\delta)$ grazing collar.

```{=latex}
\begin{lemma}[Uniform Non-Trapping of $(\mathbb{R}^d, \tilde g_\delta)$ and $(\overline{\Omega^c}, \tilde g_\delta)$]\label{lem:2}
```

For every $\delta \in (0, \delta_0)$, both $(\mathbb{R}^d, \tilde g_\delta)$ and $(\overline{\Omega^c}, \tilde g_\delta)$ are smooth and uniformly non-trapping: every unit-speed geodesic in $(\mathbb{R}^d, \tilde g_\delta)$ and every unit-speed Melrose-Sjöstrand generalized broken bicharacteristic in $(\overline{\Omega^c}, \tilde g_\delta)$ leaves any ball $B_R$ ($R > 0$) in $\tilde g_\delta$-time at most $2R$.

```{=latex}
\end{lemma}
```

<!-- statement
id: lem-2
label: PROVED
-->

*Proof.* Along any unit-speed $\tilde g_\delta$-geodesic, the cotangent Hamiltonian is $\widetilde{H}(x, \tilde\xi) = \frac{1}{2} e^{-2\tilde\phi_\delta(x)}|\tilde\xi|^2 = \frac{1}{2}$, so $|\tilde\xi| = e^{\tilde\phi_\delta(x)} \le 1$ (since $\tilde\phi_\delta \le 0$), and Hamilton's equations read $\dot x = e^{-2\tilde\phi_\delta(x)}\tilde\xi$, $\dot{\tilde\xi} = e^{-2\tilde\phi_\delta(x)}|\tilde\xi|^2 \nabla\tilde\phi_\delta(x) = \nabla\phi_\delta(x)$. Introduce the Morawetz escape function $\widetilde{E}(t) := x(t) \cdot \tilde\xi(t)$. Along any interior geodesic segment in $\mathbb{R}^d$ or $\Omega^c$ (using $\nabla\phi_\delta = 0$ in $\Omega$ and Lemma 1(2) with $f_\delta' \ge 0$ in $\Omega^c$),
$$\dot{\widetilde{E}}(t) \;=\; e^{-2\tilde\phi_\delta}|\tilde\xi|^2 + x \cdot \nabla\phi_\delta \;=\; 1 + f_\delta'(u(x))\big(x \cdot \nabla u(x)\big) \;\ge\; 1.$$
To handle arbitrary contact sets on $\partial\Omega$ (including accumulated reflections and infinite-order contact without any finite-type assumption), pass to boundary normal coordinates for $\tilde g_\delta$ on a collar of $\partial\Omega$ with normal distance $b > 0$ outside $\overline{\Omega}$. Along any generalized broken bicharacteristic [Vas08, Definition 1.1(iii)], the tangential coordinates and momenta obey Hamilton's equations also at glancing and are locally Lipschitz by bounded derivatives between hits and at glancing. The normal momentum $p = \dot b$ has bounded free derivative $F$, jumps from $-a_i$ to $+a_i$ ($a_i > 0$) at transverse reflections, and equals $0$ on the closed set of glancing times. On any compact collar interval, each outgoing jump requires waiting time at least $a_i / \sup|F|$ before the next contact (except possibly a final truncated interval), so the jumps are summable. Integrating on each connected component of the open complement of the closed glancing times (using zero one-sided $p$ at glancing endpoints) and summing gives the distributional derivative $dp = F \mathbf{1}_{\mathrm{free}}\, dt + \sum 2 a_i \delta_{t_i}$, with no singular continuous part. At any glancing point, $F > 0$ is strictly diffractive and contact is isolated by the Melrose-Sjöstrand rule [MS78, MS82], so $F \le 0$ a.e. on the glancing set; thus $dp - F\,dt$ is a non-negative measure supported on the contact set. Transforming back to Cartesian coordinates yields a non-negative outward conormal reaction measure $\mu_{\mathrm{react}} \ge 0$ supported at boundary contacts, so by strict star-shapedness ($x \cdot \nu(x) \ge c_{\mathrm{star}} > 0$),
$$d\widetilde{E} \;\ge\; \big(1 + x \cdot \nabla\phi_\delta\big)\,dt + (x \cdot \nu)\, d\mu_{\mathrm{react}} \;\ge\; dt$$
distributionally on every interval. Hence $\widetilde{E}(t_2) - \widetilde{E}(t_1) \ge t_2 - t_1$ across all contacts. Since $|\widetilde{E}(t)| = |x(t) \cdot \tilde\xi(t)| \le R$ inside $B_R$, no generalized broken bicharacteristic can remain inside $B_R$ for a time interval longer than $2R$. $\square$

With global non-trapping in hand, we prove that the conformal gradient in the convexification shell $\{1 + \delta \le u \le 2\}$ bends all non-grazing exterior geodesics strictly outward.

```{=latex}
\begin{lemma}[Strict Geodesic Convexity of $\{u \le c\}$ and $O_\Omega(\delta)$ Collar Escape]\label{lem:3}
```

Set $C_3 := \frac{e\sqrt{2 C_2 + 1}}{c_1} > 0$ (independent of $\delta$). For every $\delta \in (0, \delta_0)$ and every outward boundary state $(y, v) \in \mathcal{B}_{\mathrm{out}}(\partial\Omega) := \{(y, v) \in \partial\Omega \times S^{d-1} : v \cdot \nu(y) > 0\}$ satisfying $v \cdot \nu(y) > C_3\sqrt{\delta}$, the unit-speed $\tilde g_\delta$-geodesic launched from $y$ in direction $v$ obeys $\dot u(t) > 0$ for all $t \ge 0$, escapes strictly monotonically to $u(t) \to +\infty$, and never re-intersects $\partial\Omega$. Moreover, the excluded near-grazing set $\mathcal{B}_{\mathrm{graz},\delta} := \{(y, v) \in \mathcal{B}_{\mathrm{out}}(\partial\Omega) : 0 < v \cdot \nu(y) \le C_3\sqrt{\delta}\}$ has exact normalized Santaló Liouville measure
$$\eta_d(\delta) \;:=\; \frac{\mu_{\mathrm{Sant}}(\mathcal{B}_{\mathrm{graz},\delta})}{\omega_{d-1}|\partial\Omega|} \;=\; 1 - \Big(1 - \min(1, C_3^2\delta)\Big)^{(d-1)/2} \;\le\; \max\!\left(\frac{d-1}{2}, 1\right) C_3^2 \delta \;=\; O_\Omega(\delta).$$

```{=latex}
\end{lemma}
```

<!-- statement
id: lem-3
label: PROVED
-->

*Proof.* Unparametrized geodesics of $\tilde g_\delta$ coincide with those of $g_\delta = e^{2\phi_\delta} g_0$. Along a unit-speed $g_\delta$-geodesic ($|\xi| = e^{\phi_\delta}$, $\hat\xi := \xi/|\xi| \in S^{d-1}$, $\dot x = e^{-2\phi_\delta}\xi$, $\dot\xi = f_\delta'(u)\nabla u$), set $w(t) := \nabla u(x(t)) \cdot \xi(t) = e^{2\phi_\delta(x(t))}\,\dot u(t)$. Differentiating in $t$ and using $e^{-2\phi_\delta}\xi \otimes \xi = \hat\xi \otimes \hat\xi$ yields the exact identity
$$\dot w(t) \;=\; \hat\xi^T \big(D^2 u(x)\big) \hat\xi \;+\; f_\delta'(u)\,|\nabla u(x)|^2.$$
We follow $w(t)$ across the three exterior zones:

1. *Collar $\{1 \le u \le 1 + \delta\}$:* Here $f_\delta' \ge 0$, $\hat\xi^T(D^2 u)\hat\xi \ge -C_2$, and $\phi_\delta \le \Lambda\delta \le 1$, so $\dot w \ge -C_2$. As long as $w > 0$ ($\dot u = e^{-2\phi_\delta} w > 0$), parametrizing by $u$ yields $\frac{d}{du}(\frac{1}{2} w^2) = w\dot w/\dot u = e^{2\phi_\delta}\dot w \ge -C_2 e^2$. At $t = 0$ ($u = 1$, $\phi_\delta = 0$, $\xi(0) = v$), we have $w(0) = |\nabla u(y)|(v \cdot \nu(y)) \ge c_1(v \cdot \nu(y))$. Whenever $v \cdot \nu(y) > C_3\sqrt{\delta}$, integrating over $[1, u] \subset [1, 1 + \delta]$ gives
   $$w(u)^2 \;\ge\; w(0)^2 - 2 C_2 e^2(u - 1) \;>\; c_1^2 C_3^2 \delta - 2 C_2 e^2 \delta \;=\; e^2 \delta \;>\; 0.$$
   Hence $w > e\sqrt{\delta} > 0$ throughout $[1, 1 + \delta]$, reaching $\{u = 1 + \delta\}$ at a finite time $t_1 > 0$ with $w(t_1) > e\sqrt{\delta} > 0$.
2. *Convexification shell $\{1 + \delta \le u \le 2\}$:* Here $f_\delta'(u) \equiv \Lambda = (C_2 + 1)/c_1^2$ and $|\nabla u|^2 \ge c_1^2$, so $\dot w(t) \ge -C_2 + \Lambda c_1^2 = 1 > 0$. Thus $w$ increases strictly across $[1 + \delta, 2]$ and enters $\{u \ge 2\}$ at finite time $t_2$ with $w(t_2) > w(t_1) > 0$.
3. *Radial exterior $\{u \ge 2\}$:* Here $u(x) = 1 + |x| - R_1$, so $\hat\xi^T(D^2 u)\hat\xi = (1 - (\hat\xi\cdot\hat x)^2)/|x| \ge 0$ and $f_\delta'(u) \ge 0$, yielding $\dot w(t) \ge 0$ everywhere. Hence $w(t) \ge w(t_2) > 0$ and $\dot u(t) \ge e^{-2\phi_\infty} w(t_2) > 0$ for all $t \ge t_2$, driving $u(t) \to +\infty$ strictly monotonically with zero re-hits of $\partial\Omega$.

For the Santaló measure formula, set $s := v \cdot \nu(y) \in (0, 1]$ and $\tau := \min(1, C_3\sqrt{\delta})$. In spherical coordinates on the outward hemisphere at $y$, $dv = |S^{d-2}|(1 - s^2)^{(d-3)/2} ds$. Since $\frac{d}{ds}(-(1 - s^2)^{(d-1)/2}/(d - 1)) = s(1 - s^2)^{(d-3)/2}$ and $|S^{d-2}|/(d - 1) = \omega_{d-1}$, integrating $s\,dv$ over $0 < s \le \tau$ gives $\eta_d(\delta) = 1 - (1 - \tau^2)^{(d-1)/2}$. For $d = 2$, $1 - \sqrt{1 - \tau^2} = \tau^2/(1 + \sqrt{1 - \tau^2}) \le \tau^2$; for $d \ge 3$, Bernoulli's inequality (exponent $(d - 1)/2 \ge 1$) yields $(1 - \tau^2)^{(d-1)/2} \ge 1 - \frac{d-1}{2}\tau^2$, hence $\eta_d(\delta) \le \frac{d-1}{2}\tau^2$. $\square$

Figure 1 illustrates Lemma 3 directly on a deeply indented 2D 5-lobe star $R(\theta) = 1 + \frac{9}{20}\cos(5\theta)$, whose Euclidean single-bounce escape ratio is certified below the flat-space wall $7/9$ while the exact same rays launched under $\tilde g_\delta$ bend smoothly outward through the valley with zero re-hits.

\begin{figure}[H]
\centering
\includegraphics[width=0.98\linewidth]{figures/fig1_conformal_star_rays.pdf}
\caption{Artificial convexity on the deeply indented 2D 5-lobe star $R(\theta) = 1 + \frac{9}{20}\cos(5\theta)$. (a) In flat Euclidean space $g_0$, four of the five straight rays launched from the lobe flanks across the valleys re-intersect the opposite lobe (crimson segments with cross markers), while the dashed teal valley-bisector ray escapes; globally, $\rho^{(1)}_{\mathrm{flat}} \le 0.7697 < 7/9$. (b) Under the compactly supported conformal exterior metric $\tilde g_\delta$, the exact same five launch rays bend smoothly outward in the convexification shell ($\dot w \ge 1$) and escape monotonically to infinity with zero re-hits, yielding the certified Lemma 3 bound $1 - \eta_2(10^{-8}) \ge 0.9993$.}
\end{figure}

Having established the classical geodesic geometry of $\tilde g_\delta$, we now develop the exact relative quantum scattering theory linking the interior eigenvalues of $\Omega$ to the relative scattering matrices $S_{\mathrm{rel},\delta}^D$ and $S_{\mathrm{rel},\delta}^N$.

# Relative Inside-Outside Duality and Spectral-Shift Asymptotics {#sec.duality}

Fix $\delta \in (0, \delta_0)$ and work in the Riemannian Hilbert space $\mathcal{H}_\delta := L^2(\mathbb{R}^d, d\mathrm{vol}_{\tilde g_\delta}) = L^2(\Omega, d\mathrm{vol}_{\tilde g_\delta}) \oplus L^2(\Omega^c, d\mathrm{vol}_{\tilde g_\delta})$, where $d\mathrm{vol}_{\tilde g_\delta} = e^{d\tilde\phi_\delta(x)} dx$. Define the self-adjoint non-negative Laplace-Beltrami operators $\widetilde{H}_{\mathrm{ref},\delta} := -\Delta_{(\mathbb{R}^d, \tilde g_\delta)}$ on $H^2(\mathbb{R}^d)$ and the decoupled obstacle operators $\widetilde{H}^D := \widetilde{H}_{\mathrm{int},\delta}^D \oplus \widetilde{H}_{\mathrm{ext},\delta}^D$ and $\widetilde{H}^N := \widetilde{H}_{\mathrm{int},\delta}^N \oplus \widetilde{H}_{\mathrm{ext},\delta}^N$, ordered in quadratic-form sense by $\widetilde{H}^N \le \widetilde{H}_{\mathrm{ref},\delta} \le \widetilde{H}^D$.

Because $\tilde g_\delta \equiv g_0$ outside $B_{R_3}$, the unitary multiplication $U_\delta : L^2(\mathbb{R}^d, dx) \to \mathcal{H}_\delta$, $(U_\delta f)(x) := e^{-d\tilde\phi_\delta(x)/2} f(x)$, equals the identity outside $B_{R_3}$. The wave operators $W_\pm(\widetilde{H}_{\mathrm{ref},\delta}, H_0)$ and $W_\pm(\widetilde{H}_{\mathrm{ext},\delta}^{D/N}, H_0)$ exist and are complete [Yaf92]. By the limiting absorption principle and Mourre commutator method for compactly supported smooth elliptic perturbations [Agm75, Vai75, Mou81], the singular continuous spectra of $\widetilde{H}_{\mathrm{ref},\delta}$ and $\widetilde{H}_{\mathrm{ext},\delta}^{D/N}$ are empty. By Rellich's uniqueness lemma outside $B_{R_3}$ and Carleman unique continuation for smooth elliptic second-order operators [Aro57, Hor85, Theorem 17.2.6], these operators have zero embedded positive eigenvalues on $(0, \infty)$; at $\lambda = 0$, the non-negative quadratic forms and absence of non-zero $L^2$-constants on unbounded $\mathbb{R}^d$ and connected unbounded $\Omega^c$ exclude zero eigenvalues as well, so their spectra are purely absolutely continuous on $[0, \infty)$.

Let $S_{\mathrm{ref},\delta}(\tilde k)$ and $S_{\mathrm{ext},\delta}^{D/N}(\tilde k)$ denote the unitary scattering matrices on $L^2(S^{d-1})$ of $(\widetilde{H}_{\mathrm{ref},\delta}, H_0)$ and $(\widetilde{H}_{\mathrm{ext},\delta}^{D/N}, H_0)$, and define the relative scattering matrices
$$S_{\mathrm{rel},\delta}^D(\tilde k) \;:=\; S_{\mathrm{ref},\delta}(\tilde k)^*\, S_{\mathrm{ext},\delta}^D(\tilde k), \qquad S_{\mathrm{rel},\delta}^N(\tilde k) \;:=\; S_{\mathrm{ref},\delta}(\tilde k)^*\, S_{\mathrm{ext},\delta}^N(\tilde k),$$
satisfying $S_{\mathrm{rel},\delta}^\bullet(\tilde k) - I \in \mathfrak{S}_1(L^2(S^{d-1}))$ with eigenphases $e^{i\theta_j^{\mathrm{rel},\bullet}(\tilde k)}$. Denote by $s_{\mathrm{ref},\delta}(\lambda) := \xi(\lambda; \widetilde{H}_{\mathrm{ref},\delta}, H_0)$ and $s_{\mathrm{ext},\delta}^\bullet(\lambda) := \xi(\lambda; \widetilde{H}_{\mathrm{ext},\delta}^\bullet, H_0)$ the Birman-Krein spectral shift functions [BK62, Yaf92] normalized to $0$ on $(-\infty, 0)$, using Yafaev's sign convention $\det S_{\mathrm{ref},\delta}(\tilde k) = e^{-2\pi i s_{\mathrm{ref},\delta}(\tilde k^2)}$ and $\det S_{\mathrm{ext},\delta}^\bullet(\tilde k) = e^{-2\pi i s_{\mathrm{ext},\delta}^\bullet(\tilde k^2)}$ (opposite in sign to the Melrose-Zworski convention $\sigma = -s$). The exact relative spectral duality and relative Weyl asymptotics are established in the following lemma.

```{=latex}
\begin{lemma}[Relative Inside-Outside Duality and Two-Term Relative Spectral-Shift Asymptotics]\label{lem:4}
```

Let $d \ge 2$, let $\Omega \subset \mathbb{R}^d$ be a smooth strictly star-shaped domain, and fix $\delta \in (0, \delta_0)$. With $\tilde k := e^{\phi_\infty(\delta)} k$:

1. (Exact relative inside-outside duality.) For every $k > 0$ with $k^2 \notin \sigma(H_{\mathrm{int}}^D)$ (respectively $k^2 \notin \sigma(H_{\mathrm{int}}^N)$),
   $$N_D(\Omega, k^2) \;=\; s_{\mathrm{ext},\delta}^D(\tilde k^2) - s_{\mathrm{ref},\delta}(\tilde k^2) - \sum_{j=1}^\infty \left\{\frac{-\theta_j^{\mathrm{rel},D}(\tilde k)}{2\pi}\right\},$$
   $$N_N(\Omega, k^2) \;=\; s_{\mathrm{ext},\delta}^N(\tilde k^2) - s_{\mathrm{ref},\delta}(\tilde k^2) + \sum_{j=1}^\infty \left\{\frac{+\theta_j^{\mathrm{rel},N}(\tilde k)}{2\pi}\right\},$$
   where both series converge absolutely and $N_N$ includes $\mu_0 = 0$.
2. (All-$k$ minorant inequalities.) For every 1-periodic trigonometric polynomial $P$ with $P(0) = 0$ and $P(x) \le \{x\}$ on $[0, 1)$, setting $Q_{D,\delta}(\tilde k) := P(-\Theta_{\mathrm{rel},\delta}^D(\tilde k)/(2\pi))$ and $Q_{N,\delta}(\tilde k) := P(+\Theta_{\mathrm{rel},\delta}^N(\tilde k)/(2\pi))$ (both in $\mathfrak{S}_1(L^2(S^{d-1}))$), we have for all $k > 0$ (including interior eigenvalues)
   $$N_D(\Omega, k^2) \;\le\; s_{\mathrm{ext},\delta}^D(\tilde k^2) - s_{\mathrm{ref},\delta}(\tilde k^2) - \mathrm{Tr}\big(Q_{D,\delta}(\tilde k)\big),$$
   $$N_N(\Omega, k^2) \;\ge\; s_{\mathrm{ext},\delta}^N(\tilde k^2) - s_{\mathrm{ref},\delta}(\tilde k^2) + \mathrm{Tr}\big(Q_{N,\delta}(\tilde k)\big).$$
3. (Two-term relative spectral-shift asymptotics in all $d \ge 2$.) At fixed $\delta \in (0, \delta_0)$, as $k \to \infty$,
   $$s_{\mathrm{ext},\delta}^D(\tilde k^2) - s_{\mathrm{ref},\delta}(\tilde k^2) \;=\; W_d(\Omega, k^2) + B_d(\Omega, k^2) + o_\delta(k^{d-1}),$$
   $$s_{\mathrm{ext},\delta}^N(\tilde k^2) - s_{\mathrm{ref},\delta}(\tilde k^2) \;=\; W_d(\Omega, k^2) - B_d(\Omega, k^2) + o_\delta(k^{d-1}).$$

```{=latex}
\end{lemma}
```

<!-- statement
id: lem-4
label: PROVED
-->

*Proof.* We organize the argument into six self-contained steps.

*Step 1 (Monotone quadratic-form homotopies).* For $\alpha \in (0, \infty)$ define on $H^1(\mathbb{R}^d)$ the closed non-negative $\delta$-shell form $\tilde q_\alpha^D(u) := \int_{\mathbb{R}^d} |\nabla u|_{\tilde g_\delta}^2\,d\mathrm{vol}_{\tilde g_\delta} + \alpha \int_{\partial\Omega} |u|^2\,d\sigma_{\tilde g_\delta}$, generating $\widetilde{H}_\alpha^D \ge 0$ with transmission conditions $[u] = 0$, $\partial_{\tilde\nu} u_+ - \partial_{\tilde\nu} u_- = \alpha u$ on $\partial\Omega$. For $\beta \in (0, \infty)$ define on $H^1(\Omega) \oplus H^1(\Omega^c)$ the closed non-negative $\delta'$-shell form $\tilde q_\beta^N(u) := \int_\Omega |\nabla u_-|_{\tilde g_\delta}^2\,d\mathrm{vol}_{\tilde g_\delta} + \int_{\Omega^c} |\nabla u_+|_{\tilde g_\delta}^2\,d\mathrm{vol}_{\tilde g_\delta} + \beta \int_{\partial\Omega} |u_+ - u_-|^2\,d\sigma_{\tilde g_\delta}$, generating $\widetilde{H}_\beta^N \ge 0$ with $\partial_{\tilde\nu} u_- = \partial_{\tilde\nu} u_+ = \beta(u_+ - u_-)$ on $\partial\Omega$ (cf. [BLL13, BEL14]). By Simon's monotone convergence theorems [Sim78], $\widetilde{H}_\alpha^D \to \widetilde{H}_{\mathrm{ref},\delta}$ ($\alpha \downarrow 0^+$), $\widetilde{H}_\alpha^D \to \widetilde{H}^D$ ($\alpha \uparrow +\infty$), $\widetilde{H}_\beta^N \to \widetilde{H}_{\mathrm{ref},\delta}$ ($\beta \uparrow +\infty$), and $\widetilde{H}_\beta^N \to \widetilde{H}^N$ ($\beta \downarrow 0^+$) in strong resolvent sense.

*Step 2 (Krein resolvent formulas, boundary trace spaces, and $m$-th power $\mathfrak{S}_1$-continuity).* Set $R_1(z) := (\widetilde{H}_{\mathrm{ref},\delta} - z)^{-1}$ for $z \in \mathbb{C} \setminus [0, \infty)$, let $\tilde\tau_0 u := u|_{\partial\Omega}$ and $\tilde\tau_1 u := \partial_{\tilde\nu} u|_{\partial\Omega}$ be the traces on $(\partial\Omega, d\sigma_{\tilde g_\delta})$, and put $\tilde\gamma_j(z) := \tilde\tau_j R_1(z)$ ($j = 0, 1$). The single-layer operator $\widetilde{V}(z) := \tilde\tau_0 \tilde\gamma_0(\bar z)^* : H^{-1/2}(\partial\Omega) \to H^{1/2}(\partial\Omega)$ (of order $-1$) and the hypersingular finite-part normal trace of the double layer $\widetilde{T}(z) := -\tilde\tau_1 \tilde\gamma_1(\bar z)^* : H^{1/2}(\partial\Omega) \to H^{-1/2}(\partial\Omega)$ (of order $+1$) satisfy coercivity at $z = -1$: $\widetilde{V}(-1) \ge c_0 \Lambda_b^{-1}$ and $\widetilde{T}(-1) \ge c_0 \Lambda_b$, where $\Lambda_b := (1 - \Delta_{(\partial\Omega, \tilde g_\delta)})^{1/2}$ satisfies $\Lambda_b^{-s} \in \mathfrak{S}_p(L^2(\partial\Omega))$ for all $p > (d - 1)/s$. Writing $r := \alpha^{-1} \in [0, \infty]$ for Dirichlet ($\varepsilon = +1$, $B = \widetilde{V}$, $D_0 = \Lambda_b$, scaling exponent $\sigma_D = +1/2$) and $r := \beta \in [0, \infty]$ for Neumann ($\varepsilon = -1$, $B = \widetilde{T}$, $D_0 = \Lambda_b^{-1}$, scaling exponent $\sigma_N = -1/2$), conjugate $B(z) + r I$ on both sides by $\Lambda_b^{\sigma_\bullet}$ to act on $L^2(\partial\Omega)$:
$$M_r^\bullet(z) := \Lambda_b^{\sigma_\bullet}\big(B(z) + r I\big)\Lambda_b^{\sigma_\bullet}, \qquad H_i^\bullet := \Lambda_b^{\sigma_\bullet} B(-1)\Lambda_b^{\sigma_\bullet} \ge c_0 I, \qquad A_r^\bullet := H_i^\bullet + r D_0 \ge c_0 I$$
(with $(A_\infty^\bullet)^{-1} := 0$). The Krein resolvent formulas [BLL13, BMN17] read
$$D_r^\bullet(z) := (\widetilde{H}^{(r),\bullet} - z)^{-1} - R_1(z) = -\varepsilon\, K_+^\bullet(z)\, M_r^\bullet(z)^{-1}\, K_-^\bullet(z) \qquad (r \in [0, \infty)),$$
where $K_+^\bullet(z) := \tilde\gamma_j(\bar z)^*\Lambda_b^{-\sigma_\bullet}$ and $K_-^\bullet(z) := \Lambda_b^{-\sigma_\bullet}\tilde\gamma_j(z)$ ($j = 0$ for $D$, $j = 1$ for $N$). Since $D_0 > 0$ is injective and self-adjoint, $\|(A_r^\bullet)^{-1}\| \le c_0^{-1}$ is uniformly bounded and strongly continuous on $[0, \infty]$ with $(A_\infty^\bullet)^{-1} = 0$ (as $r \to 0^+$ for $D$, $\|(A_r^D)^{-1} - (H_i^D)^{-1}\| f \to 0$ on $H^1(\partial\Omega)$). Fix an integer $m > d + 2$. Differentiating $D_r^\bullet(z)$ $(m - 1)$ times at $z = -1$ expresses $T_r^\bullet - T_\infty^\bullet := -(\widetilde{H}^{(r),\bullet} + 1)^{-m} + (\widetilde{H}_{\mathrm{ref},\delta} + 1)^{-m}$ as a finite sum of words of total boundary order $-2m < -(d - 1)$ in $(A_r^\bullet)^{-1}$ and compact factors in Schatten classes whose reciprocal exponents sum to $1$. By Schatten-Hölder and strong continuity of $(A_r^\bullet)^{-1}$, $r \mapsto T_r^\bullet - T_\infty^\bullet$ is continuous from $[0, \infty]$ into $\mathfrak{S}_1(\mathcal{H}_\delta)$ and vanishes at $r = \infty$.

*Step 3 (Distorted Fourier restriction and scaled boundary scattering formula).* Let $\widetilde{F}_1^\pm(\tilde k) := F_0(\tilde k) W_\pm(\widetilde{H}_{\mathrm{ref},\delta}, H_0)^* : \mathcal{H}_{\delta,\mathrm{comp}} \to L^2(S^{d-1})$ be the distorted spectral restrictions of $\widetilde{H}_{\mathrm{ref},\delta}$, with $\widetilde{F}_1^+(\tilde k) = S_{\mathrm{ref},\delta}(\tilde k)\widetilde{F}_1^-(\tilde k)$ and $\mathrm{Im} R_1(\tilde k^2 + i0) = \pi \widetilde{F}_1^-(\tilde k)^*\widetilde{F}_1^-(\tilde k)$. Setting $\widetilde{L}_j^-(\tilde k) := \tilde\tau_j \widetilde{F}_1^-(\tilde k)^*$, $G_\bullet(\tilde k) := \sqrt{\pi}\,\Lambda_b^{\sigma_\bullet}\widetilde{L}_j^-(\tilde k)$ (smoothing, hence in $\mathfrak{S}_1$), $C_\bullet(\tilde k) := G_\bullet(\tilde k) G_\bullet(\tilde k)^* \ge 0$, and $H_\bullet(\tilde k) := \Lambda_b^{\sigma_\bullet}\mathrm{Re}\,B(\tilde k^2 + i0)\Lambda_b^{\sigma_\bullet}$, the resolvent identity $R_1(\tilde k^2 + i0) - R_1(-1) = (\tilde k^2 + 1) R_1(\tilde k^2 + i0) R_1(-1)$ gives a two-order gain on $\partial\Omega$, so $P_\bullet(\tilde k) := \Lambda_b^{\sigma_\bullet}(B(\tilde k^2 + i0) - B(-1))\Lambda_b^{\sigma_\bullet} = -K_\bullet(\tilde k) + i\varepsilon C_\bullet(\tilde k)$ is norm-continuous into $\mathfrak{S}_\infty(L^2(\partial\Omega))$ (order $-2$), yielding
$$H_\bullet(\tilde k) = H_i^\bullet - K_\bullet(\tilde k) \ge c_0 I - K_\bullet(\tilde k), \qquad M_r^\bullet(\tilde k) := M_r^\bullet(\tilde k^2 + i0) = H_\bullet(\tilde k) + r D_0 + i\varepsilon C_\bullet(\tilde k).$$
By stationary scattering theory [BGN18], whenever $M_r^\bullet(\tilde k)$ is invertible,
$$S_{\mathrm{rel}}^{(r),\bullet}(\tilde k) \;=\; I - 2i\varepsilon\, G_\bullet(\tilde k)^*\, M_r^\bullet(\tilde k)^{-1}\, G_\bullet(\tilde k),$$
with $S_{\mathrm{rel}}^{(\infty),\bullet}(\tilde k) = I$ and $S_{\mathrm{rel}}^{(0),\bullet}(\tilde k) = S_{\mathrm{rel},\delta}^\bullet(\tilde k)$.

*Step 4 (Uniform forbidden-arc form comparison and trace-norm continuous normalized lift).* Fix any compact interval $J \subset (0, \infty)$ with $J^2$ disjoint from $\sigma(\widetilde{H}_{\mathrm{int},\delta}^\bullet)$. First, $\ker C_\bullet(\tilde k) = \{0\}$ on $L^2(\partial\Omega)$ for every $\tilde k \in J$: if $C_\bullet(\tilde k) u = 0$, then $\phi := \Lambda_b^{\sigma_\bullet} u$ satisfies $\widetilde{L}_j^-(\tilde k)^*\phi = 0$, hence $\widetilde{L}_j^+(\tilde k)^*\phi = 0$, so the outgoing potential $w = \tilde\gamma_j(\tilde k^2 - i0)^*\phi$ has zero far-field pattern outside $B_{R_3}$; Rellich uniqueness outside $B_{R_3}$, Carleman unique continuation [Aro57, Hor85, Theorem 17.2.6] on connected $\Omega^c$, interior uniqueness off $\sigma(\widetilde{H}_{\mathrm{int},\delta}^\bullet)$, and the layer jump relation force $\phi = 0$ and $u = 0$. Consequently $M_r^\bullet(\tilde k) = A_r^\bullet(I + (A_r^\bullet)^{-1} P_\bullet(\tilde k))$ is Fredholm of index $0$ and injective (taking imaginary parts of $\langle u, M_r^\bullet u \rangle$ gives $\langle u, C_\bullet u \rangle = 0 \implies u = 0$), hence boundedly invertible on $J \times [0, \infty)$. Likewise, if $S_{\mathrm{rel}}^{(r),\bullet}(\tilde k) g = g$, setting $\psi := M_r^\bullet(\tilde k)^{-1} G_\bullet(\tilde k) g$ yields $0 = \mathrm{Re}\langle g, (I - S_{\mathrm{rel}}^{(r),\bullet}) g \rangle = 2\langle C_\bullet\psi, \psi \rangle$, so $\psi = 0$, $\widetilde{L}_j^-(\tilde k) g = 0$, and $u_g := \widetilde{F}_1^-(\tilde k)^* g$ vanishes on $\Omega$ and hence on $\mathbb{R}^d$ by unique continuation; the Lippmann-Schwinger identity [Yaf92, Section 5.2] forces $g = 0$, so $1 \notin \sigma_p(S_{\mathrm{rel}}^{(r),\bullet}(\tilde k))$ on $J \times [0, \infty)$.

Second, there exists $L = L(\Omega, \delta, J) > 0$, uniform over $\tilde k \in J$, such that $H_\bullet(\tilde k) + L C_\bullet(\tilde k) \ge 0$ on $L^2(\partial\Omega)$ (otherwise unit vectors $u_n$ with $\langle u_n, (H_\bullet(\tilde k_n) + L_n C_\bullet(\tilde k_n)) u_n \rangle < 0$ and $L_n \to \infty$ have a weak limit $u$ with $\langle u, C_\bullet(\tilde k_*) u \rangle = 0$, hence $u = 0$, contradicting $H_\bullet(\tilde k_n) \ge c_0 I - K_\bullet(\tilde k_n)$ by compactness of $K_\bullet$). For any $(\tilde k, r) \in J \times [0, \infty)$ and any eigenvalue $s = e^{-i\varepsilon a} \in \sigma(S_{\mathrm{rel}}^{(r),\bullet}(\tilde k)) \setminus \{1\}$ ($a \in (0, 2\pi)$) with eigenvector $g$, put $\psi := M_r^\bullet(\tilde k)^{-1} G_\bullet(\tilde k) g \neq 0$. Multiplying $(s - 1) g = -2i\varepsilon G_\bullet^*\psi$ by $G_\bullet$ yields
$$(H_\bullet(\tilde k) + r D_0)\psi = \cot(a/2)\, C_\bullet(\tilde k)\psi.$$
Pairing with $\psi$ using $r\langle \psi, D_0\psi \rangle \ge 0$ and $H_\bullet(\tilde k) + L C_\bullet(\tilde k) \ge 0$ gives $\cot(a/2) \ge -L$ uniformly on $J \times [0, \infty]$. Thus $a \in [0, 2\pi - \gamma_0(J)]$ ($\gamma_0(J) := 2\,\mathrm{arccot}(L) \in (0, \pi)$), so no eigenphase turn can disappear at the essential spectrum point $1$. By strong continuity of $(A_r^\bullet)^{-1}$ on $[0, \infty]$, compactness of $P_\bullet(\tilde k)$, and smoothing of $G_\bullet(\tilde k) \in \mathfrak{S}_1$, $(\tilde k, r) \mapsto S_{\mathrm{rel}}^{(r),\bullet}(\tilde k) - I$ is jointly $\mathfrak{S}_1$-continuous on $J \times [0, \infty]$ with $S_{\mathrm{rel}}^{(\infty),\bullet} - I = 0$. Defining $L_J^\bullet(U) := \frac{i}{2\pi}\mathrm{Log}_J^\bullet(U)$ via holomorphic functional calculus cut in the omitted arc $\{t e^{i\varepsilon\gamma_0(J)/2} : t \ge 0\}$ (normalized by $\mathrm{Log}_J^\bullet(1) = 0$) yields a trace-norm continuous normalized lift
$$F^\bullet(\lambda, r) := \mathrm{Tr}\big(L_J^\bullet(S_{\mathrm{rel}}^{(r),\bullet}(\sqrt{\lambda}))\big) = \varepsilon \sum_{j=1}^\infty \frac{a_j^\bullet(r, \sqrt{\lambda})}{2\pi}$$
jointly continuous on $J^2 \times [0, \infty]$ with $F^\bullet(\lambda, \infty) = 0$ and $\det S_{\mathrm{rel}}^{(r),\bullet}(\sqrt{\lambda}) = e^{-2\pi i F^\bullet(\lambda, r)}$.

*Step 5 (Resolvent-power smoothness [Yaf07], integer normalization, zero extension, and pole cancellation).* Applying Yafaev [Yaf07, Theorem 2.6 and Corollary 2.7] to $T_r^\bullet = -(\widetilde{H}^{(r),\bullet} + 1)^{-m}$ ($m > d + 2$, Step 2) yields $\int_0^\infty |\xi(\lambda; \widetilde{H}^{(r),\bullet}, \widetilde{H}_{\mathrm{ref},\delta})|(\lambda + 1)^{-m-1}\,d\lambda < \infty$, the resolvent-power trace identity $\Phi_r^\bullet(z) := \mathrm{Tr}_{\mathcal{H}_\delta}((\widetilde{H}^{(r),\bullet} - z)^{-m} - R_1(z)^m) = -m\int_0^\infty \xi(\lambda; \widetilde{H}^{(r),\bullet}, \widetilde{H}_{\mathrm{ref},\delta})(\lambda - z)^{-m-1}\,d\lambda$, and (via splitting $T_{r_1}^\bullet - T_{r_2}^\bullet = V_+ - V_-$) $L^1(J^2)$-continuity of $r \mapsto \xi(\cdot; \widetilde{H}^{(r),\bullet}, \widetilde{H}_{\mathrm{ref},\delta})$ on $[0, \infty]$. Differentiating Krein's formula $(m - 1)$ times before cycling the trace (using $K_-^\bullet K_+^\bullet = \varepsilon (M_r^\bullet)'$, which cancels the $-\varepsilon$ in $D_r^\bullet$) yields
$$\Phi_r^\bullet(z) = -\frac{1}{(m - 1)!}\,\mathrm{Tr}_{L^2(\partial\Omega)}\Big(\partial_z^{m-1}\big(M_r^\bullet(z)^{-1} (M_r^\bullet)'(z)\big)\Big).$$
On a compact collar of $\partial\Omega$, the outgoing reference kernel $R_1(z)$ continues smoothly across $J^2 + i0$ via the free outgoing kernel and compact elliptic Fredholm gluing (with no real poles by flux and Carleman unique continuation), so $\Phi_r^\bullet(\lambda + i0) \in C^\infty(J^2)$. Cutting off $\xi = \eta\xi + (1 - \eta)\xi$ inside [Yaf07, Corollary 2.7] and taking imaginary boundary values in $\mathcal{D}'(\mathrm{int}(J^2))$ gives $-\frac{\pi}{(m-1)!}\xi^{(m)} = \mathrm{Im}\,\Phi_r^\bullet(\lambda + i0) \in C^\infty(\mathrm{int}(J^2))$, providing a $C^\infty$ representative of $\xi$ on $\mathrm{int}(J^2)$. By Birman-Krein, $n^\bullet(\lambda, r) := \xi(\lambda; \widetilde{H}^{(r),\bullet}, \widetilde{H}_{\mathrm{ref},\delta}) - F^\bullet(\lambda, r) \in \mathbb{Z}$ is constant on $\mathrm{int}(J^2)$ and continuous in $r \in [0, \infty]$ by $L^1(J^2)$-continuity, hence identically $n_J^\bullet(\infty) = 0$. Setting $r = 0$ gives $\xi(\lambda; \widetilde{H}^\bullet, \widetilde{H}_{\mathrm{ref},\delta}) = F^\bullet(\lambda, 0)$ on $\mathrm{int}(J^2)$.

Extending exterior test functions by $0$ on $L^2(\Omega, d\mathrm{vol}_{\tilde g_\delta})$ and subtracting the interior trace $\sum_n f(\lambda_n) = -\int N(\widetilde{H}_{\mathrm{int},\delta}^\bullet, \lambda) f'(\lambda)\,d\lambda$ (including the Neumann zero mode $\mu_0 = 0$) yields $\sigma_\delta^\bullet(\lambda) := s_{\mathrm{ext},\delta}^\bullet(\lambda) - s_{\mathrm{ref},\delta}(\lambda) = \xi(\lambda; \widetilde{H}^\bullet, \widetilde{H}_{\mathrm{ref},\delta}) + N(\widetilde{H}_{\mathrm{int},\delta}^\bullet, \lambda)$ a.e. At any interior eigenvalue $\lambda_0 > 0$ of multiplicity $\mu_0$, block elimination of $M_0^\bullet(z)^{-1}$ cancels the interior resolvent-power pole $\mu_0(\lambda_0 - z)^{-m}$ identically, proving that $\sigma_\delta^\bullet(\lambda)$ extends smoothly across all $\lambda > 0$. Substituting $N(\widetilde{H}_{\mathrm{int},\delta}^\bullet, \tilde k^2) = N_\bullet(\Omega, k^2)$ proves Part (1) off $\sigma(H_{\mathrm{int}}^\bullet)$; diagonalizing $S_{\mathrm{rel},\delta}^\bullet(\tilde k)$ and passing to right limits $k_n \downarrow k_0$ proves the inequalities of Part (2) for all $k > 0$ (without asserting continuity of $F^\bullet$ across interior eigenvalues).

*Step 6 (Unconditional compact-comparison and dilation-commutator proof of Part (3)).* Set $P_X := \widetilde{H}_{\mathrm{ext},\delta}^\bullet$ (extended by $0$ on $\Omega$) and $P_Y := \widetilde{H}_{\mathrm{ref},\delta}$ (which agree with $-\Delta$ outside $B_{R_3}$), and write $\sigma(r) := \sigma_\delta^\bullet(r^2)$ for $r > 0$, so $\mathrm{Tr}_{\mathrm{rel}}(f(\sqrt{P_X}) - f(\sqrt{P_Y})) = \int_0^\infty f'(r)\sigma(r)\,dr$. As in finite-speed dyadic time partitioning via local Sobolev embedding of order $> d$, $d\sigma$ defines a continuous distribution on even Schwartz test functions.

1. *Compact torus comparison for fixed $T \ge 1$:* Take even non-negative Schwartz $\rho$ of mass $1$, positive on $[-1, 1]$, with $\mathrm{supp}\,\widehat{\rho} \subset (-1, 1)$, and set $\rho_T(s) := T\rho(Ts)$. Close $\mathbb{R}^d$ on a flat torus $\mathbb{T}_L^d$ of side $L \gg R_3 + 10T$ (also large compared with maximum coordinate speed times $T$), keeping $\Omega$ and $\tilde g_\delta$ unchanged inside $B_{R_3}$. No regular periodic geodesic/billiard orbit of length $\le T$ can wrap around $\mathbb{T}_L^d$, while any non-wrapping periodic orbit lifts to $(\overline{\Omega^c}, \tilde g_\delta)$ or $(\mathbb{R}^d, \tilde g_\delta)$, which are non-trapping by Lemma 2. Applying Safarov [Saf89, Theorem 1.2, (1.7), Section 5 (dispensing with Condition 2), Propositions 2.3 and 2.4, and proof of (2.10)] (simple reflection for the scalar Laplace-Beltrami operator, regular self-adjoint elliptic $D$ and $N$ boundary conditions) and convolving [Saf89, (1.7)] with $\rho_T \ge 0$ kills all surviving periodic sawtooth terms (whose frequencies exceed $T$). Taking the difference $Y - X$ of odd primitives and transferring from $\mathbb{T}_L^d$ to $\mathbb{R}^d$ by finite propagation speed for $|t| < T$ cancels the entire exterior $\tilde g_\delta$-volume of $\mathbb{T}_L^d \setminus \overline{\Omega}$ identically and yields
   $$(\rho_T * \sigma)(\tilde k) = c_d\,\mathrm{Vol}_{\tilde g_\delta}(\Omega)\,\tilde k^d - s_\bullet\,\frac{c_{d-1}\,\mathrm{Area}_{\tilde g_\delta}(\partial\Omega)}{4}\,\tilde k^{d-1} + o_{\delta, T}(\tilde k^{d-1}),$$
   where $c_j := \omega_j/(2\pi)^j$ and $s_D = -1$, $s_N = +1$.
2. *Local window bound independent of $T$:* Fix real smooth $\chi, \psi$ with $\chi^2 + \psi^2 = 1$, $\chi = 1$ on $B_{R_3}$ independently of $T$. On the torus cap, microlocal splitting of $\psi^2$ via [Saf89, (2.8)-(2.9) and proof of (2.10)] shows that the $\psi^2$-weighted smoothed count has leading coefficient $c_d\int\psi^2\,d\mathrm{vol}_{\tilde g_\delta}$ and zero second term. Subtracting from the global smoothed count cancels the $T$-growing torus volume and transfers to open space by finite speed, yielding $\limsup_{r\to\infty} r^{1-d}\mathrm{Tr}(\chi E_{\sqrt{P}}([r - 1/T, r + 1/T])\chi) \le C_{\chi,\delta}/T$ for $P \in \{P_X, P_Y\}$, with $C_{\chi,\delta}$ independent of $T$.
3. *Dilation-commutator unsmoothing [DG14]:* Let $A$ equal $x \cdot \partial_x + d/2$ outside $B_{R_3 + 2}$ and $0$ on $B_{R_3 + 1}$ (using the same transition in the flat annulus on both spaces), and put $C_P := P - \frac{1}{2}[P, A]$ (compactly supported in coefficients and equal to $P$ near $\partial\Omega$). Truncating $A$ far beyond propagation range and comparing on a large torus (where $\langle [P, A] u_j, u_j \rangle = 0$ since $A = 0$ near $\partial\Omega$) proves $\mathrm{Tr}_{\mathrm{rel}}(P_X f(\sqrt{P_X}) - P_Y f(\sqrt{P_Y})) = \mathrm{Tr}(C_X f(\sqrt{P_X})) - \mathrm{Tr}(C_Y f(\sqrt{P_Y}))$ for even Schwartz $f$. Away from zero, $r^2 d\sigma$ is therefore the difference of localized weighted spectral measures in order $Y - X$. Interior elliptic estimates $\|C_P u\| \le C_\delta(1 + r^2)\|\tilde\chi u\|$ on $P u = r^2 u$ (with Hilbert-Schmidt factorization and Cauchy-Schwarz over partitions) give $\limsup_{r\to\infty} r^{1-d}|d\sigma|([r - 1/T, r + 1/T]) \le C_{1,\delta}/T$ (and polynomial growth at $T = 1$). Telescoping $|\sigma(\tilde k) - \sigma(\tilde k - s/T)|$ in at most $1 + |s|$ windows and integrating against $\rho(s)$ yields $\limsup_{\tilde k \to \infty} \tilde k^{1-d}|\sigma(\tilde k) - (\rho_T * \sigma)(\tilde k)| \le C'_\delta/T$ with $C'_\delta$ independent of $T$. Sending $T \to \infty$ and substituting $\tilde k = e^{\phi_\infty(\delta)} k$ (using the exact rescaling cancellation of Section 2.2) proves Part (3) unconditionally in all $d \ge 2$. $\square$

With exact relative inside-outside duality and two-term relative spectral-shift asymptotics established, we turn to the microlocal lower bound on $\mathrm{Tr}(Q_{\bullet,\delta}(\tilde k))$.

# Symplectic Conjugacy, Curved-Metric Gaussian Beams, and the Microlocal Trace Bound {#sec.microlocal}

## Exact $N$-step symplectic conjugacy to $\beta^{-1}$ {#sec.conjugacy}

Because $(\mathbb{R}^d, \tilde g_\delta)$ is smooth, uniformly non-trapping, and equal to unit Euclidean space outside $B_{R_3}$, every incoming asymptotic ray $z = (\omega, \eta) \in T^* S^{d-1}$ defines a unique unit-speed $\tilde g_\delta$-geodesic $\gamma_z^{\mathrm{ref}}(t)$ coinciding with $\eta + t\omega$ for $t \ll -1$ and exiting $B_{R_3}$ along a unique outgoing ray $\kappa_{\mathrm{ref},\delta}(z) \in T^* S^{d-1}$. The reference scattering map $\kappa_{\mathrm{ref},\delta} : T^* S^{d-1} \to T^* S^{d-1}$ is a global symplectomorphism equal to the identity for $|\eta| > R_3$.

Let $\mathcal{I}_\delta \subset T^* S^{d-1}$ be the open $\tilde g_\delta$-shadow set of incoming rays whose reference geodesic intersects $\Omega$. Since the geodesic flow preserves Liouville measure, the first-entry map $\Psi_\delta : \mathcal{I}_\delta^{\mathrm{trans}} \to \mathcal{B}_-(\partial\Omega, \tilde g_\delta)$ is a measure-preserving diffeomorphism onto its image, giving
$$\mathrm{Vol}_{2d-2}(\mathcal{I}_\delta) \;\le\; \mu_{\mathrm{Sant}}\big(\mathcal{B}_-(\partial\Omega, \tilde g_\delta)\big) \;=\; \omega_{d-1}\,\mathrm{Area}_{\tilde g_\delta}(\partial\Omega) \;=\; \omega_{d-1}\,e^{-(d-1)\phi_\infty(\delta)}|\partial\Omega|,$$
with exact measure preservation $\mathrm{Vol}_{2d-2}(\Psi_\delta^{-1}(E)) = \mu_{\mathrm{Sant}}(E)$ for every measurable subset $E \subset \Psi_\delta(\mathcal{I}_\delta^{\mathrm{trans}})$. Identify $\mathcal{B}_-(\partial\Omega, \tilde g_\delta)$ with the Euclidean inward phase space $\mathcal{B}_-(\partial\Omega) := \{(y, v) \in \partial\Omega \times S^{d-1} : v \cdot \nu(y) < 0\}$ (via $v = e^{-\phi_\infty}\tilde v$, scaling Santaló measure by the constant factor $e^{-(d-1)\phi_\infty}$) and define the entry-non-grazing open subset $\mathcal{B}_-^{\mathrm{entry},\delta} := \{(y, v) \in \mathcal{B}_-(\partial\Omega) : -v \cdot \nu(y) > C_3\sqrt{\delta}\}$. Let $\beta : \mathcal{B}_-^\circ \to \mathcal{B}_-^\circ$ be the standard interior Euclidean billiard map of $\Omega$: for $(y, v) \in \mathcal{B}_-$, its inverse $\beta^{-1}(y, v)$ sets $v' := v - 2(v \cdot \nu(y))\nu(y)$ (so $(-v') \cdot \nu(y) = v \cdot \nu(y) < 0$), follows the straight Euclidean interior chord $y - t v'$ ($t > 0$) to its first boundary hit $y_- := y - t_*(y, v) v' \in \partial\Omega$ where $t_*(y, v) := \inf\{t > 0 : y - t v' \notin \Omega\} > 0$, and sets $\beta^{-1}(y, v) := (y_-, v')$. The following lemma establishes exact conjugacy up to iterate $N$ on a set of normalized measure $1 - O_\Omega(N\delta)$.

```{=latex}
\begin{lemma}[Automatic Exclusion of Internal Tangency and Exact $N$-Step Conjugacy to $\beta^{-1}$]\label{lem:5}
```

For every integer $N \ge 1$ and every $\delta \in (0, \delta_0)$, define
$$\mathcal{B}_-^{\mathrm{good},\delta,N} := \big\{(y, v) \in \mathcal{B}_-(\partial\Omega) : \beta^{-j}(y, v) \in \mathcal{B}_-^{\mathrm{entry},\delta} \text{ for all } j = 0, 1, \dots, N\big\}, \qquad \mathcal{U}_{\mathrm{good},\delta}^{(N)} := \Psi_\delta^{-1}\!\left(\mathcal{B}_-^{\mathrm{good},\delta,N}\right).$$
Then:

1. $\mathcal{B}_-^{\mathrm{good},\delta,N}$ is an open subset of $\mathcal{B}_-(\partial\Omega)$, disjoint from the closed measure-zero internal-tangency set $\Sigma_{\mathrm{int-glanc}} := \{(y, v) \in \mathcal{B}_- : (-v') \cdot \nu(y_-) = 0\}$, and every interior chord $(y_j, y_{j+1})$ ($0 \le j < N$) lies strictly inside $\Omega$ and crosses $\partial\Omega$ transversely at both endpoints with elevation above $C_3\sqrt{\delta}$.
2. Every $(y, v) \in \mathcal{B}_-^{\mathrm{entry},\delta}$ lies in $\mathrm{Im}(\Psi_\delta)$, and its reflected exterior $\tilde g_\delta$-geodesic from $(y, v')$ escapes monotonically to $+\infty$ with zero re-hits, defining the smooth exterior scattering map $\kappa_{\mathrm{ext},\delta}$ on $\Psi_\delta^{-1}(\mathcal{B}_-^{\mathrm{entry},\delta})$.
3. On $\mathcal{U}_{\mathrm{good},\delta}^{(N)}$, the relative classical scattering map $\kappa_{\mathrm{rel},\delta} := \kappa_{\mathrm{ref},\delta}^{-1} \circ \kappa_{\mathrm{ext},\delta}$ is $C^\infty$, symplectic, and exactly conjugate to $\beta^{-1}$ up to iterate $N$:
   $$\Psi_\delta\big(\kappa_{\mathrm{rel},\delta}^m(z)\big) \;=\; \beta^{-m}\big(\Psi_\delta(z)\big) \qquad (\forall\, z \in \mathcal{U}_{\mathrm{good},\delta}^{(N)},\; 1 \le m \le N).$$
4. Its normalized Liouville measure satisfies
   $$\frac{\mathrm{Vol}_{2d-2}\big(\mathcal{U}_{\mathrm{good},\delta}^{(N)}\big)}{\omega_{d-1}\,\mathrm{Area}_{\tilde g_\delta}(\partial\Omega)} \;\ge\; 1 - (N + 1)\,\eta_d(\delta) \;=\; 1 - O_\Omega(N\delta).$$

```{=latex}
\end{lemma}
```

<!-- statement
id: lem-5
label: PROVED
-->

*Proof.* For any $(y, v) \in \mathcal{B}_-^{\mathrm{entry},\delta}$, openness of $\Omega$ and minimality of $t_*(y, v)$ guarantee that the open straight chord $\{y - t v' : 0 < t < t_*(y, v)\}$ lies strictly inside $\Omega$. The condition $\beta^{-1}(y, v) = (y_-, v') \in \mathcal{B}_-^{\mathrm{entry},\delta}$ enforces $(-v') \cdot \nu(y_-) > C_3\sqrt{\delta} > 0$, excluding $\Sigma_{\mathrm{int-glanc}}$ and rendering $t_*$, $y_-$, and $\beta^{-1}$ smooth near $(y, v)$ by the implicit function theorem; iterating $N$ times proves (1). For (2) and (3), take $(y, v) \in \mathcal{B}_-^{\mathrm{entry},\delta}$. Because $(-v) \cdot \nu(y) > C_3\sqrt{\delta}$, Lemma 3 sends the time-reversed $\tilde g_\delta$-geodesic from $(y, -v)$ monotonically to $-\infty$ in $\Omega^c$, defining a unique incoming ray $z = \Psi_\delta^{-1}(y, v) \in \mathcal{I}_\delta$. Specular reflection at $y$ produces outward elevation $v' \cdot \nu(y) = -v \cdot \nu(y) > C_3\sqrt{\delta}$, so the reflected exterior geodesic escapes monotonically to $+\infty$ along $z_{\mathrm{out}} := \kappa_{\mathrm{ext},\delta}(z)$. Applying $\kappa_{\mathrm{ref},\delta}^{-1}$ traces the boundaryless reference geodesic backward from $z_{\mathrm{out}}$ back to $(y, v')$, straight across the flat interior $\Omega$ along $y - t v'$ to its first boundary hit $y_-$, and out into $\Omega^c$ at $(y_-, -v')$. When $\beta^{-1}(y, v) \in \mathcal{B}_-^{\mathrm{entry},\delta}$, Lemma 3 forces this backward reference geodesic to escape monotonically to $-\infty$ with zero re-hits, so its incoming ray is $\kappa_{\mathrm{ref},\delta}^{-1}(z_{\mathrm{out}}) = \Psi_\delta^{-1}(y_-, v') = \Psi_\delta^{-1}(\beta^{-1}(y, v))$. Induction from $m = 1$ to $N$ proves (3). Finally, since $\beta$ preserves the normalized Santaló measure and $\mathcal{B}_- \setminus \mathcal{B}_-^{\mathrm{entry},\delta}$ has normalized measure $\eta_d(\delta)$ (Lemma 3), a union bound over $j = 0, \dots, N$ proves (4). $\square$

## Total-field propagation, outgoing extraction, and coherent-state action {#sec.beams}

Fix $\chi \in C_c^\infty([0, 1/2]; [0, 1])$ with $\chi \equiv 1$ on $[0, 1/4]$. For $\tilde k \ge 16$ and $z = (\omega_0, \eta_0) \in T^* S^{d-1}$, define the **exactly $L^2$-normalized** rotational-cap coherent state $\phi_z(\omega; \tilde k) := b_{\tilde k}(\omega; \omega_0) e^{-i\tilde k \eta_0 \cdot \omega}$ with $b_{\tilde k}(\omega; \omega_0) := \widetilde{A}_{\tilde k} \chi(\tilde k^{1/4}|\omega - \omega_0|) e^{-\frac{\tilde k}{2}|\omega - \omega_0|^2}$ and scalar $\widetilde{A}_{\tilde k} > 0$ chosen so $\|\phi_z(\cdot; \tilde k)\|_{L^2(S^{d-1})} = 1$ identically. By Fourier inversion in $\eta_0 \in \omega_0^\perp$ with hemisphere projection Jacobian $1/|\omega \cdot \omega_0|$, $I_{\tilde k} := \int_{S^{d-1}} |b_{\tilde k}(\omega; \omega_0)|^2/|\omega \cdot \omega_0|\,d\omega_0 = 1 + O(\tilde k^{-1})$ is independent of $\omega$, yielding the exact trace formula $\mathrm{Tr}(A) = c_{\tilde k}\int_{T^* S^{d-1}} \langle \phi_z, A\phi_z\rangle\,dz$ with $c_{\tilde k} := (\tilde k/(2\pi))^{d-1}/I_{\tilde k} = (\tilde k/(2\pi))^{d-1}(1 + O(\tilde k^{-1}))$ for all $A \in \mathfrak{S}_1(L^2(S^{d-1}))$. (Note also that the grazing boundary $\partial\mathcal{I}_\delta$ and internal-tangency set $\Sigma_{\mathrm{int-glanc}}$ have measure zero: unit tangent states on $\partial\Omega$ have dimension $2d - 3$, projecting under the smooth geodesic flow across countably many transverse charts into $(2d - 2)$-dimensional $T^* S^{d-1}$, and any shadow-boundary ray must touch $\partial\Omega$ tangentially by compactness and stability.)

```{=latex}
\begin{lemma}[Unconditional Microlocal Propagation and Missing-Line Decay for $S_{\mathrm{rel},\delta}^\bullet(\tilde k)$]\label{lem:6}
```

Fix $\delta \in (0, \delta_0)$, $\bullet \in \{D, N\}$, and $N \in \{2, 3, 4\}$.

1. (Vasy total-field propagation and polynomial local bounds.) Setting $h = 1/\tilde k$, for $P \in \{\widetilde{H}_{\mathrm{ref},\delta}, \widetilde{H}_{\mathrm{ext},\delta}^\bullet\}$ let $u$ solve $(h^2 P - 1) u = 0$ with homogeneous $\bullet$-data (for $P = \widetilde{H}_{\mathrm{ext},\delta}^\bullet$) and $u - H_h f$ outgoing ($H_h f(x) := \int_{S^{d-1}} e^{ix\cdot\omega/h} f(\omega)\,d\omega$). Then $u$ obeys polynomial local $L^2$-bounds on every ball $B$, outgoing solutions to $(h^2 P - 1) w = F$ with $O(h^\infty)$ compact smooth forcing and homogeneous $\bullet$-data have $O(h^\infty)$ local norms and $O(h^\infty)$ far-field amplitude, and any failure of rapid microlocal decay propagates backward along generalized broken bicharacteristics to the incoming end.
2. (Missing-line and large-offset rapid decay.) For every integer $M \ge 1$, $\|(S_{\mathrm{rel},\delta}^\bullet(\tilde k) - I)\phi_z\|_{L^2(S^{d-1})} \le C_{M,\delta} \tilde k^{-M}(1 + |\eta_0|)^{-M}$ for all $z = (\omega_0, \eta_0)$ with $|\eta_0| > 2 R_3 + 2$ and $\tilde k \ge 16$; and for every bounded missing ray $z \in T^* S^{d-1} \setminus \overline{\mathcal{I}_\delta}$, $\|(S_{\mathrm{rel},\delta}^\bullet(\tilde k) - I)\phi_z\|_{L^2(S^{d-1})} = O_{z,\delta}(\tilde k^{-\infty})$.
3. (Pointwise $m$-step microlocal propagation and off-diagonal decay.) Let $\mathcal{P}'_{p,\delta} := \{z \in \mathcal{U}_{\mathrm{good},\delta}^{(N)} : \kappa_{\mathrm{rel},\delta}^p(z) = z\} = \Psi_\delta^{-1}(\mathrm{Fix}(\beta^p) \cap \mathcal{B}_-^{\mathrm{good},\delta,N})$. For every $z \in \mathcal{U}_{\mathrm{good},\delta}^{(N)} \setminus \bigcup_{p=1}^N \mathcal{P}'_{p,\delta}$ and every $1 \le m \le N$, $S_{\mathrm{rel},\delta}^\bullet(\tilde k)^m \phi_z$ has $L^2(S^{d-1})$-norm $O_{z, \delta, U}(\tilde k^{-\infty})$ outside every open neighborhood $U \subset T^* S^{d-1}$ of $\kappa_{\mathrm{rel},\delta}^m(z)$, and consequently
   $$\lim_{k \to \infty} \langle \phi_z,\, S_{\mathrm{rel},\delta}^\bullet(\tilde k)^m \phi_z \rangle \;=\; 0 \qquad (1 \le m \le N).$$

```{=latex}
\end{lemma}
```

<!-- statement
id: lem-6
label: PROVED
-->

*Proof of Lemma 6.* *(1)* Choose a smooth cutoff $\theta \in C^\infty(\mathbb{R}^d)$ equal to $0$ on $B_{R_3 + 1}$ and $1$ outside $B_{R_3 + 2}$. Since $\tilde g_\delta = g_0$ outside $B_{R_3}$, applying $(-h^2\Delta - 1)$ and outgoing uniqueness yields $\theta u = H_h f + R_{0,h}^+([-h^2\Delta, \theta] u)$ on $\mathbb{R}^d$, where $R_{0,h}^+ := (-h^2\Delta - 1 - i0)^{-1}$ carries no inward wavefront outside $\mathrm{supp}(\nabla\theta)$ for polynomially bounded sources and satisfies polynomial local bounds on bounded sets. For any polynomially locally bounded family solving $(h^2 P - 1) u_h = O(h^\infty)$ smoothly with homogeneous $\bullet$-data, any failure of rapid microlocal decay along a sequence persists on a lacunary subsequence $\tilde k_{j+1} > 4\tilde k_j$, whose single spacetime wave $U(t, x) := \sum_j \tilde k_j^{-M} e^{-i\tilde k_j t} u_{1/\tilde k_j}(x)$ satisfies $(\partial_t^2 + P) U \in C^\infty$ and the weak Neumann identity [Vas08, (8.1)] (or Dirichlet condition) termwise. Smooth time-cutoff Fourier extraction at $\tau = -\tilde k_j$ lifts spatial symbols $b(x, hD)$ to $b(x, D/|\tau|)$, so Vasy's propagation theorem [Vas08, Theorems 8.1 and 8.5] propagates any failure of rapid decay backward along a complete generalized broken bicharacteristic to the incoming end. By Lemma 2, both $(\mathbb{R}^d, \tilde g_\delta)$ and $(\overline{\Omega^c}, \tilde g_\delta)$ are non-trapping; normalizing along any sequence where $\|u_h\|_{L^2(B)}$ grows faster than every power yields empty incoming wavefront, hence empty wavefront everywhere by Vasy propagation, a contradiction. The identical contradiction proof applies to compact smooth forcing bounded polynomially in every Sobolev order, yielding the rapid-forcing implication (with no boundary derivative of a Neumann cutoff omitted, because every cutoff used below vanishes identically on a neighborhood of $\partial\Omega$).

*(2)* For $|\eta_0| > 2 R_3 + 2$, pick $\chi_0 \in C^\infty(\mathbb{R}^d)$ equal to $0$ on $B_{R_3 + 1/2}$ and $1$ outside $B_{R_3 + 1}$, and set $\widetilde{u} := \chi_0 H_h\phi_z$. Because $\widetilde{u} \equiv 0$ near $B_{R_3}$, it solves both reference and obstacle boundary conditions identically (zero boundary data for both $D$ and $N$), with compact forcing $(h^2 P - 1)\widetilde{u} = [-h^2\Delta, \chi_0] H_h\phi_z$ supported in $\{R_3 + 1/2 \le |x| \le R_3 + 1\}$. Non-stationary angular integration by parts yields $(h^{1/2}/|\eta_0|)^K$ decay for every $K \ge 1$; multiplying the forcing by $\langle\eta_0\rangle^M$ and applying Part (1) by linearity bounds $\|(S_{\mathrm{ext},\delta}^\bullet - I)\phi_z\|$ and $\|(S_{\mathrm{ref},\delta} - I)\phi_z\|$ by $C_{M,\delta}\tilde k^{-M}(1 + |\eta_0|)^{-M}$, hence the same for $(S_{\mathrm{rel},\delta}^\bullet - I)\phi_z = S_{\mathrm{ref},\delta}^*(S_{\mathrm{ext},\delta}^\bullet - S_{\mathrm{ref},\delta})\phi_z$. For any individual bounded missing ray $z \in T^* S^{d-1} \setminus \overline{\mathcal{I}_\delta}$, the reference geodesic $\gamma_z^{\mathrm{ref}}$ misses $\overline{\Omega}$ globally, so by Part (1) the exact reference solution $u_z^{\mathrm{ref}}$ with incoming data $\phi_z$ is $O_{z,\delta}(h^\infty)$ in $C^\infty$ on a neighborhood $V_z$ of $\overline{\Omega}$. Cutting $u_z^{\mathrm{ref}}$ to $0$ on a smaller neighborhood of $\partial\Omega$ inside $V_z$ produces a field satisfying BOTH homogeneous Dirichlet and homogeneous Neumann conditions on $\partial\Omega$ identically (zero omitted Neumann cutoff derivative!) with compact $O_{z,\delta}(h^\infty)$ commutator forcing; Part (1) corrects it with $O_{z,\delta}(h^\infty)$ outgoing amplitude, proving $\|(S_{\mathrm{ext},\delta}^\bullet - S_{\mathrm{ref},\delta})\phi_z\|_{L^2(S^{d-1})} = O_{z,\delta}(\tilde k^{-\infty})$ and hence $\|(S_{\mathrm{rel},\delta}^\bullet - I)\phi_z\|_{L^2(S^{d-1})} = O_{z,\delta}(\tilde k^{-\infty})$ including its phase.

*(3)* For any $z \in \mathcal{U}_{\mathrm{good},\delta}^{(1)}$ (or any polynomially smooth $L^2$-normalized family microlocalized at $z$), $H_h\phi_z$ has incoming wavefront solely along $L(z)$, while the scattered part has no inward wavefront outside $\mathrm{supp}(\nabla\theta)$. By Part (1) and Lemma 5, the unique continuation of $L(z)$ in $(\overline{\Omega^c}, \tilde g_\delta)$ hits $\partial\Omega$ transversely once and exits along $L(\kappa_{\mathrm{ext},\delta}(z))$, so the only possible outgoing wavefront of the total obstacle solution $u_{\mathrm{ext}}$ is $L(\kappa_{\mathrm{ext},\delta}(z))$. Taking a plane $x = R e + y$ ($y \perp e$) beyond $\mathrm{supp}(\nabla\theta)$ and forming the semiclassical Fourier transform $\widehat{u}_{\mathrm{ext}}(R, p) := (2\pi h)^{-(d-1)}\int_{e^\perp} e^{-i y\cdot p/h} u_{\mathrm{ext}}(R e + y)\,dy$ ($q = \sqrt{1 - |p|^2}$, $|p| < 1$),
$$\big(S_{\mathrm{ext},\delta}^\bullet(\tilde k) f\big)(p + q e) = q\, e^{-i R q/h}\,\tfrac{1}{2}\big(1 + h D_R / q\big)\,\widehat{u}_{\mathrm{ext}}(R, p), \qquad D_R := -i\partial_R,$$
extracts the **total** outgoing field directly (the negative root of $H_h f$ is annihilated identically by $\frac{1}{2}(1 + h D_R/q)$ and $R_{0,h}^+$ contributes only the positive root). In charts $q > c > 0$, non-stationary phase localizes $y$ to a bounded set modulo $O(h^\infty\langle y \rangle^{-\infty})$, on which the plane formula maps the outgoing line $L(\kappa_{\mathrm{ext},\delta}(z))$ to angular covector minus its transverse offset; hence $S_{\mathrm{ext},\delta}^\bullet(\tilde k)\phi_z$ has $L^2$-norm $O(h^\infty)$ outside every neighborhood of $\kappa_{\mathrm{ext},\delta}(z)$. Next, time reversal $(J f)(\omega) := \overline{f(-\omega)}$ gives $S_{\mathrm{ref},\delta}(\tilde k)^* = J S_{\mathrm{ref},\delta}(\tilde k) J$. Applying the identical propagation and plane extraction to $(\mathbb{R}^d, \tilde g_\delta)$ (whose inverse reference orbit is regular everywhere by Lemma 2) shows that $S_{\mathrm{rel},\delta}^\bullet(\tilde k)\phi_z = S_{\mathrm{ref},\delta}(\tilde k)^* S_{\mathrm{ext},\delta}^\bullet(\tilde k)\phi_z$ has $L^2$-norm $O(h^\infty)$ outside every neighborhood of $\kappa_{\mathrm{ref},\delta}^{-1}(\kappa_{\mathrm{ext},\delta}(z)) = \kappa_{\mathrm{rel},\delta}(z)$. Iterating $m \le N$ times for $z \in \mathcal{U}_{\mathrm{good},\delta}^{(N)} \setminus \bigcup_{p=1}^N \mathcal{P}'_{p,\delta}$ via microlocal localization to a compact neighborhood of $\kappa_{\mathrm{rel},\delta}^j(z)$ and unitarity of $S_{\mathrm{rel},\delta}^\bullet(\tilde k)$ localizes $S_{\mathrm{rel},\delta}^\bullet(\tilde k)^m \phi_z$ to $\kappa_{\mathrm{rel},\delta}^m(z) \neq z$ modulo $O(\tilde k^{-\infty})$, so disjoint microlocal cutoffs give $\langle \phi_z, S_{\mathrm{rel},\delta}^\bullet(\tilde k)^m \phi_z \rangle \to 0$. $\square$

## Trace-norm frame control and the microlocal trace lower bound {#sec.trace}

Before integrating $\langle \phi_z, Q_{\bullet,\delta}(\tilde k)\phi_z\rangle$ over $T^* S^{d-1}$, we record the trace-norm bound confirming that the $O(\tilde k^{-1})$ normalization error in $c_{\tilde k}$ is strictly $o_\delta(k^{d-1})$.

```{=latex}
\begin{lemma}[Trace-Norm Control of the Coherent-State Frame Error]\label{lem:7}
```

For every fixed $\delta \in (0, \delta_0)$ and $\bullet \in \{D, N\}$, as $k \to \infty$ ($\tilde k = e^{\phi_\infty(\delta)} k$),
$$\|S_{\mathrm{rel},\delta}^\bullet(\tilde k) - I\|_{\mathfrak{S}_1(L^2(S^{d-1}))} \;=\; O_\delta(k^{d-1}), \qquad \|Q_{\bullet,\delta}(\tilde k)\|_{\mathfrak{S}_1(L^2(S^{d-1}))} \;=\; O_\delta(k^{d-1}).$$
Consequently, replacing $c_{\tilde k} = (\frac{\tilde k}{2\pi})^{d-1}(1 + O(\tilde k^{-1}))$ by $(\frac{\tilde k}{2\pi})^{d-1}$ changes $\mathrm{Tr}(Q_{\bullet,\delta}(\tilde k))$ by strictly $O_\delta(k^{d-2}) = o_\delta(k^{d-1})$.

```{=latex}
\end{lemma}
```

<!-- statement
id: lem-7
label: PROVED
-->

*Proof of Lemma 7.* For any unitary $U$ with eigenphases $e^{i\theta_j}$, $\|U - I\|_{\mathfrak{S}_1} = \sum_j 2|\sin(\theta_j/2)| \le \sum_j |\theta_j|$. Off $\sigma(H_{\mathrm{int}}^\bullet)$, Lemma 4(1) gives $\theta_j^{\mathrm{rel},D} \in (-2\pi, 0)$ and $\theta_j^{\mathrm{rel},N} \in (0, 2\pi)$, yielding
$$\|S_{\mathrm{rel},\delta}^D(\tilde k) - I\|_{\mathfrak{S}_1} \le 2\pi\big(s_{\mathrm{ext},\delta}^D(\tilde k^2) - s_{\mathrm{ref},\delta}(\tilde k^2) - N_D(\Omega, k^2)\big),$$
$$\|S_{\mathrm{rel},\delta}^N(\tilde k) - I\|_{\mathfrak{S}_1} \le 2\pi\big(N_N(\Omega, k^2) - (s_{\mathrm{ext},\delta}^N(\tilde k^2) - s_{\mathrm{ref},\delta}(\tilde k^2))\big),$$
and these inequalities extend to interior eigenvalues by taking right limits $k_n \downarrow k_0$ (using $\mathfrak{S}_1$-continuity of $S_{\mathrm{rel},\delta}^\bullet$, smoothness of $s_{\mathrm{ext},\delta}^\bullet - s_{\mathrm{ref},\delta}$, and right-continuity of $N_\bullet$, without asserting continuity of the sawtooth identity across interior eigenvalues). By Lemma 4(3) and Seeley's unconditional sharp Weyl bound $N_{D/N}(\Omega, k^2) = W_d(\Omega, k^2) + O_\Omega(k^{d-1})$ [See80], both right-hand sides are $O_\delta(k^{d-1})$. Since $P_N(0) = 0$ and $\mathrm{Re}((a_p \pm i b_p) e^{ip\theta}) = a_p\cos(p\theta) \mp b_p\sin(p\theta)$, the explicit operator expansions are
$$Q_{D,\delta}(\tilde k) = -\sum_{p=1}^N \mathrm{Re}_{\mathrm{op}}\!\Big((a_p + i b_p)\big(S_{\mathrm{rel},\delta}^D(\tilde k)^p - I\big)\Big), \qquad Q_{N,\delta}(\tilde k) = -\sum_{p=1}^N \mathrm{Re}_{\mathrm{op}}\!\Big((a_p - i b_p)\big(S_{\mathrm{rel},\delta}^N(\tilde k)^p - I\big)\Big)$$
(matching $P_N(-\Theta/(2\pi)) = \mu_0 - \sum (a_p\cos p\theta - b_p\sin p\theta)$ for Dirichlet and $P_N(+\Theta/(2\pi)) = \mu_0 - \sum (a_p\cos p\theta + b_p\sin p\theta)$ for Neumann). Since $\|S^p - I\|_{\mathfrak{S}_1} \le p\|S - I\|_{\mathfrak{S}_1}$, $\|Q_{\bullet,\delta}(\tilde k)\|_{\mathfrak{S}_1} = O_\delta(k^{d-1})$, so $O(\tilde k^{-1})|\mathrm{Tr}(Q_{\bullet,\delta})| \le O(\tilde k^{-1})\|Q_{\bullet,\delta}\|_{\mathfrak{S}_1} = O_\delta(k^{d-2})$. $\square$

Combining Lemmas 5, 6, and 7 yields the fixed-$\delta$ microlocal trace lower bound for both pure positive and signed minorants.

```{=latex}
\begin{lemma}[Microlocal Trace Lower Bound at Fixed $\delta > 0$]\label{lem:8}
```

Fix $\delta \in (0, \delta_0)$, $\bullet \in \{D, N\}$, and $N \in \{2, 3, 4\}$. Assume that the interior Euclidean billiard map $\beta$ of $\Omega$ satisfies $\mu_{\mathrm{Sant}}(\mathrm{Fix}(\beta^p)) = 0$ for all $1 \le p \le N$. Let $P_N(x) = \mu_0 - \sum_{p=1}^N (a_p \cos 2\pi p x + b_p \sin 2\pi p x)$ satisfy $P_N(0) = 0$, $P_N(x) \le \{x\}$ on $[0, 1)$, and $P_N(x) \ge -m$ everywhere ($m \ge 0$). Then:

1. (Zero-error positive-operator path, $m = 0$.) If $P_N(x) \ge 0$ everywhere (so $Q_{\bullet,\delta}(\tilde k) \ge 0$), then without invoking Lemma 6(2),
   $$\liminf_{k\to\infty} \frac{\mathrm{Tr}\big(Q_{\bullet,\delta}(\tilde k)\big)}{4 B_d(\Omega, k^2)} \;\ge\; \mu_0 \big(1 - (N + 1)\,\eta_d(\delta)\big).$$
2. (General signed minorant path, $m > 0$.) Using Lemma 6(2) on missing lines and at infinity,
   $$\liminf_{k\to\infty} \frac{\mathrm{Tr}\big(Q_{\bullet,\delta}(\tilde k)\big)}{4 B_d(\Omega, k^2)} \;\ge\; \mu_0 - (\mu_0 + m)(N + 1)\,\eta_d(\delta).$$

```{=latex}
\end{lemma}
```

<!-- statement
id: lem-8
label: PROVED
-->

*Proof.* Set $B_{R_3}^{\mathrm{imp}} := \{z = (\omega, \eta) \in T^* S^{d-1} : |\eta| \le 2 R_3 + 2\}$ (compact, containing $\overline{\mathcal{I}_\delta}$). By Lemma 5(3) and the interior null-measure hypothesis, $\bigcup_{p=1}^N \mathcal{P}'_{p,\delta}$ has Liouville measure zero in $\mathcal{U}_{\mathrm{good},\delta}^{(N)}$, and $\partial\mathcal{I}_\delta$ has measure zero.

In Case 1 ($m = 0$, $Q_{\bullet,\delta}(\tilde k) \ge 0$), positivity yields $\langle \phi_z, Q_{\bullet,\delta}(\tilde k)\phi_z\rangle \ge 0$ everywhere, so dropping $T^* S^{d-1} \setminus \mathcal{U}_{\mathrm{good},\delta}^{(N)}$ loses nothing: $\mathrm{Tr}(Q_{\bullet,\delta}(\tilde k)) \ge c_{\tilde k}\int_{\mathcal{U}_{\mathrm{good},\delta}^{(N)}} \langle \phi_z, Q_{\bullet,\delta}(\tilde k)\phi_z\rangle\,dz$. By unitarity and $\|\phi_z\|_{L^2} = 1$, $0 \le \langle \phi_z, Q_{\bullet,\delta}\phi_z \rangle \le 1$, and by Lemma 6(3), $\langle \phi_z, Q_{\bullet,\delta}(\tilde k)\phi_z \rangle \to \mu_0$ a.e. on $\mathcal{U}_{\mathrm{good},\delta}^{(N)}$. Dominated Convergence, the exact rescaling identity $c_{\tilde k}\,\omega_{d-1}\mathrm{Area}_{\tilde g_\delta}(\partial\Omega) = 4 B_d(\Omega, k^2)(1 + O_\delta(k^{-1}))$, and Lemma 5(4) prove Part (1).

In Case 2 ($m > 0$), split the trace integral into $\{|\eta| > 2 R_3 + 2\}$ and $B_{R_3}^{\mathrm{imp}}$. On $\{|\eta| > 2 R_3 + 2\}$, Lemma 6(2) with $M \ge d + 1$ gives $c_{\tilde k}\int_{|\eta| > 2 R_3 + 2} |\langle \phi_z, Q_{\bullet,\delta}(\tilde k)\phi_z\rangle|\,dz = O_\delta(\tilde k^{-\infty})$. On $B_{R_3}^{\mathrm{imp}}$, unitarity and $P_N \ge -m$ give $\langle \phi_z, Q_{\bullet,\delta}(\tilde k)\phi_z\rangle + m \ge 0$ everywhere, while Lemma 6(2) gives $\langle \phi_z, Q_{\bullet,\delta}\phi_z\rangle \to 0$ on $B_{R_3}^{\mathrm{imp}} \setminus \overline{\mathcal{I}_\delta}$, Lemma 6(3) gives $\langle \phi_z, Q_{\bullet,\delta}\phi_z\rangle \to \mu_0$ a.e. on $\mathcal{U}_{\mathrm{good},\delta}^{(N)}$, and $\langle \phi_z, Q_{\bullet,\delta}\phi_z\rangle \ge -m$ on $\mathcal{I}_\delta \setminus \mathcal{U}_{\mathrm{good},\delta}^{(N)}$. Applying Fatou's lemma to $\langle \phi_z, Q_{\bullet,\delta}\phi_z\rangle + m$ on $B_{R_3}^{\mathrm{imp}}$, subtracting $m\,\mathrm{Vol}_{2d-2}(B_{R_3}^{\mathrm{imp}})$, dividing by $4 B_d(\Omega, k^2)$, and using $\mathrm{Vol}(\mathcal{I}_\delta) \le \omega_{d-1}\mathrm{Area}_{\tilde g_\delta}(\partial\Omega)$ with Lemma 5(4) gives $\mu_0(1 - (N + 1)\eta_d(\delta)) - m(N + 1)\eta_d(\delta) = \mu_0 - (\mu_0 + m)(N + 1)\eta_d(\delta)$. $\square$

# Explicit Three-Limit Assembly and Proofs of Theorems 1, 2, and Corollary 1 {#sec.assembly}

## Certified minorants {#sec.minorants}

We employ four explicit 1-periodic trigonometric minorants $P_N(x) \le \{x\}$ on $[0, 1)$ normalized by $P_N(0) = 0$:

- *Pure positive degree-2 rational minorant $P_2^+ \ge 0$ [Per26f]:*
  $$P_2^+(x) := (1 - \cos 2\pi x)\!\left(\frac{9}{25} + \frac{1}{8}\cos 2\pi x - \frac{3}{25}\sin 2\pi x\right), \qquad \mu_0 = \frac{119}{400},\quad m = 0,\quad 4\mu_0 - 1 = \frac{19}{100}.$$
- *Pure positive degree-3 rational minorant $P_3^{+,\mathrm{rat}} \ge 0$ [Per26g]:*
  $$P_3^{+,\mathrm{rat}}(x) := (1 - \cos 2\pi x)\!\left(\frac{12}{25} + \frac{7}{25}\cos 2\pi x + \frac{1}{25}\cos 4\pi x - \frac{23}{100}\sin 2\pi x - \frac{9}{100}\sin 4\pi x\right), \qquad \mu_0 = \frac{17}{50},\quad m = 0,\quad 4\mu_0 - 1 = \frac{9}{25}.$$
- *Extremal Vaaler minorants $P_N^{\mathrm{V}}$ [Vaa85, Theorem 18] for $N = 2, 3, 4$:*
  $$P_N^{\mathrm{V}}(x) := \sum_{p=1}^N \frac{1}{N+1}\!\left(1 - \frac{p}{N+1}\right)(1 - \cos 2\pi p x) - \sum_{p=1}^N \frac{1}{\pi p}\hat J\!\left(\frac{p}{N+1}\right)\sin(2\pi p x), \qquad \hat J(u) := \pi u(1 - u)\cot(\pi u) + u,$$
  with exact means $\mu_0 = \frac{N}{2(N + 1)}$, finite bounded floors $m_N := \sup_{x \in [0, 1)} (-P_N^{\mathrm{V}}(x)) < \infty$ (specifically $m_2 < 1/14$ certified in [Per26f], $m_3 \le 9/100$ certified in [Per26g], and $m_4 \approx 0.0955$ numerically; any finite floor $m_N < \infty$ suffices for Lemma 9 because $\eta_d(\delta) \to 0$ as $\delta \downarrow 0^+$), and exact boundary surpluses $4\mu_0 - 1 = \frac{N - 1}{N + 1} \in \{\frac{1}{3}, \frac{1}{2}, \frac{3}{5}\}$.

Each minorant enters the explicit three-limit conformal assembly below through its exact pair $(\mu_0, m)$.

## Three-limit assembly and proofs of the main spectral theorems {#sec.proofs}

The crucial structural point of the conformal exterior method is the order of limits: $k \to \infty$ is taken at fixed $(\delta, \varepsilon)$, then $\varepsilon \downarrow 0$ at fixed $\delta$, and only last $\delta \downarrow 0^+$ on a left-hand side that is completely independent of $\delta$.

```{=latex}
\begin{lemma}[Explicit Three-Limit Conformal Assembly]\label{lem:9}
```

Let $\Omega \subset \mathbb{R}^d$ ($d \ge 2$) be a smooth strictly star-shaped domain, let $N \in \{2, 3, 4\}$, assume $\mu_{\mathrm{Sant}}(\mathrm{Fix}(\beta^p)) = 0$ for all $1 \le p \le N$, and let $P_N \le \{x\}$ be a degree-$N$ minorant with $P_N(0) = 0$, mean $\mu_0$, and lower bound $-m$ ($m \ge 0$). Then
$$N_D(\Omega, k^2) \;\le\; W_d(\Omega, k^2) - (4\mu_0 - 1) B_d(\Omega, k^2) + o(k^{d-1}),$$
$$N_N(\Omega, k^2) \;\ge\; W_d(\Omega, k^2) + (4\mu_0 - 1) B_d(\Omega, k^2) + o(k^{d-1}).$$

```{=latex}
\end{lemma}
```

<!-- statement
id: lem-9
label: PROVED
-->

*Proof.* Fix any $\delta \in (0, \delta_0)$. Executing Limit 1 ($k \to \infty$ at fixed $(\delta, \varepsilon)$) and Limit 2 ($\varepsilon \downarrow 0$ at fixed $\delta$) via Lemma 4(2), Lemma 4(3), and Lemma 8 yields
$$\limsup_{k\to\infty} \frac{N_D(\Omega, k^2) - W_d(\Omega, k^2)}{B_d(\Omega, k^2)} \;\le\; 1 - 4\big(\mu_0 - (\mu_0 + m)(N + 1)\eta_d(\delta)\big) \;=\; -(4\mu_0 - 1) + 4(\mu_0 + m)(N + 1)\eta_d(\delta),$$
$$\liminf_{k\to\infty} \frac{N_N(\Omega, k^2) - W_d(\Omega, k^2)}{B_d(\Omega, k^2)} \;\ge\; -1 + 4\big(\mu_0 - (\mu_0 + m)(N + 1)\eta_d(\delta)\big) \;=\; +(4\mu_0 - 1) - 4(\mu_0 + m)(N + 1)\eta_d(\delta).$$
Now execute Limit 3 ($\delta \downarrow 0^+$): both left-hand sides depend solely on the original flat domain $\Omega$ and are completely independent of $\delta$, whereas $\eta_d(\delta) \le \max(\frac{d-1}{2}, 1) C_3^2 \delta \to 0$ as $\delta \downarrow 0^+$ by Lemma 3. Passing to $\delta \downarrow 0^+$ gives the stated $o(k^{d-1})$ inequalities. $\square$

*Proof of Theorem 1.* For any bounded open $C^\infty$ domain $\Omega \subset \mathbb{R}^d$ (convex or non-convex), the interior billiard map $\beta$ satisfies $\mathrm{Fix}(\beta) = \emptyset$ (an interior chord leaving $y$ hits a distinct boundary point $y_+ \neq y$) and $\mathrm{Fix}(\beta^2) \subset \{(y, -\nu(y)) : y \in \partial\Omega\}$ (a 2-periodic bounce reverses direction $v_+ = -v$, forcing normal incidence at both endpoints). Because $\{(y, -\nu(y)) : y \in \partial\Omega\}$ is a $(d - 1)$-dimensional submanifold of the $(2d - 2)$-dimensional manifold $\mathcal{B}_-(\partial\Omega)$ and $d - 1 < 2d - 2$ for all $d \ge 2$, $\mu_{\mathrm{Sant}}(\mathrm{Fix}(\beta^2)) = 0$ holds elementarily with zero periodic-orbit theorems. Applying Lemma 9 at $N = 2$ with $P_2^{\mathrm{V}}$ ($\mu_0 = 1/3$, $4\mu_0 - 1 = 1/3$) and $P_2^+$ ($\mu_0 = 119/400$, $m = 0$, $4\mu_0 - 1 = 19/100$) proves Parts (1) and (2). $\square$

*Proof of Theorem 2.* For Part (1), Vorobets [Vor94, Theorem 1] proves that for any bounded domain $\Omega \subset \mathbb{R}^d$ ($d \ge 2$) with piecewise $C^3$ boundary (with no convexity assumption), the set of 3-periodic interior billiard trajectories has Liouville measure zero, i.e., $\mu_{\mathrm{Sant}}(\mathrm{Fix}(\beta^3)) = 0$. Applying Lemma 9 at $N = 3$ with $P_3^{+,\mathrm{rat}} \ge 0$ ($\mu_0 = 17/50$, $4\mu_0 - 1 = 9/25$) and $P_3^{\mathrm{V}}$ ($\mu_0 = 3/8$, $4\mu_0 - 1 = 1/2$) proves Part (1). For Part (2), Glutsyuk and Kudryashov [GK12, Theorem 1.1] prove that for any bounded planar domain $\Omega \subset \mathbb{R}^2$ with piecewise $C^4$ boundary (no convexity assumption), quadrilateral (4-periodic) interior billiard trajectories have Lebesgue measure zero (and degenerate folded 2-bounce trajectories lie inside the 1-dimensional normal-incidence submanifold), giving $\mu_{\mathrm{Sant}}(\mathrm{Fix}(\beta^4)) = 0$. Applying Lemma 9 at $N = 4$ with $P_4^{\mathrm{V}}$ ($\mu_0 = 2/5$, $4\mu_0 - 1 = 3/5$) proves Part (2). $\square$

*Proof of Corollary 1.* By variational Neumann bracketing, $H^1(\Omega_{\mathrm{out}}) \subset H^1(\Omega) \oplus \bigoplus_{i=1}^m H^1(H_i)$ implies $N_N(\Omega, k^2) \ge N_N(\Omega_{\mathrm{out}}, k^2) - \sum_{i=1}^m N_N(H_i, k^2)$. Substituting Theorems 1 or 2 for $\Omega_{\mathrm{out}}$, the upper bound $N_N(H_i, k^2) \le W_d(H_i, k^2) + B_d(H_i, k^2) + o(k^{d-1})$ for each hole, $|\Omega| = |\Omega_{\mathrm{out}}| - \sum_i |H_i|$, and $|\partial\Omega| = |\partial\Omega_{\mathrm{out}}| + \sum_i |\partial H_i|$ yields the stated boundary fraction. For arbitrary smooth holes scaled by $\varepsilon > 0$, Neumann eigenvalue scaling gives $N_N(x_i + \varepsilon\widetilde{H}_i, k^2) = N_N(\widetilde{H}_i, (\varepsilon k)^2)$, which evaluates the Neumann counting function on each single fixed smooth domain $\widetilde{H}_i$ (so no uniformity over a family of shapes is required). Applying the unconditional sharp Neumann Weyl remainder [Ivr80; SV97, Theorem 1.6.1] to each fixed smooth domain $\widetilde{H}_i$ yields $N_N(\widetilde{H}_i, \mu^2) \le W_d(\widetilde{H}_i, \mu^2) + C_i \mu^{d-1} + C_i'$ uniformly for all $\mu \ge 0$ (where $C_i'$ absorbs $\mu_0 = 0$ and low frequencies, and $C_i$ depends only on the fixed unscaled shape $\widetilde{H}_i$). Setting $\mu = \varepsilon k$ gives $N_N(x_i + \varepsilon\widetilde{H}_i, k^2) \le W_d(x_i + \varepsilon\widetilde{H}_i, k^2) + C_i \varepsilon^{d-1} k^{d-1} + C_i'$. Choosing $\varepsilon > 0$ small enough that $\sum_i C_i \varepsilon^{d-1} < c_{\mathrm{out}}\,\frac{\omega_{d-1}|\partial\Omega_{\mathrm{out}}|}{4(2\pi)^{d-1}}$ leaves a strictly positive $k^{d-1}$ surplus as $k \to \infty$. $\square$

# Proof of Theorem 3: Flat-Space Unitarity Ceiling and Santaló Conservation {#sec.ceiling}

We now prove Theorem 3, showing precisely why flat-space trigonometric-minorant proofs with no periodic-orbit input stop at $\rho^{(1)} = 7/9$, clarifying why the conformal exterior metric of Section 2 unlocks deeply indented star-shaped domains.

*Proof of Theorem 3.*

*(1) Hard Degree-$J$ Unitarity Ceiling.* Define the degree-$J$ trigonometric polynomial
$$\widetilde{P}_J(x) \;:=\; c_J(P_N) - \sum_{p=1}^J \big(a_p \cos 2\pi p x + b_p \sin 2\pi p x\big), \qquad c_J(P_N) := \mu_0 - \sum_{p=J+1}^N r_p.$$
By Cauchy-Schwarz on the unit circle, $a_p \cos 2\pi p x + b_p \sin 2\pi p x \le \sqrt{a_p^2 + b_p^2} = r_p$ for every $x \in \mathbb{R}$ and every $p \in \{J + 1, \dots, N\}$. Summing over $p = J + 1, \dots, N$ yields $\widetilde{P}_J(x) \le P_N(x) \le \{x\}$ for all $x \in [0, 1)$. By Vaaler's extremality theorem [Vaa85, Theorem 18], every degree-$J$ trigonometric minorant of $\{x\}$ has mean at most $\frac{J}{2(J + 1)}$, proving $c_J(P_N) = \int_0^1 \widetilde{P}_J(x)\,dx \le \frac{J}{2(J + 1)}$. Equality is attained at $N = J$ by the Vaaler extremal minorant $P_J^{\mathrm{V}}$ (and confirmed by linear-programming duality with equal point masses at $j/(J + 1)$ for $j = 0, \dots, J$).

*(2) Exact Santaló Bounce-Count Conservation Inequality.* In flat Euclidean space, let $p_1 : \mathcal{I}^{\mathrm{trans}} \to \mathcal{B}_{\mathrm{out}}(\partial\Omega)$ map each incoming ray $z$ hitting $\overline{\Omega}$ to its first bounce state $(y_1(z), \omega_1(z))$, and let $q_2 : (\mathcal{I} \setminus \mathcal{I}_1)^{\mathrm{trans}} \to \mathcal{B}_{\mathrm{out}}(\partial\Omega)$ map each multi-bounce incoming ray $z$ to its second bounce state $(y_2(z), \omega_2(z))$. Both $p_1$ and $q_2$ are injective and preserve Santaló Liouville measure. Moreover, their images are disjoint: if $q_2(z_1) = p_1(z_2)$, time-reversing the specular reflection at $y_2(z_1) = y_1(z_2)$ forces the incoming Euclidean line $L(z_2)$ to pass through $y_1(z_1) \in \partial\Omega$ strictly before reaching $y_1(z_2)$, contradicting that $y_1(z_2)$ is the first contact of $L(z_2)$ with $\overline{\Omega}$. Therefore
$$\mathrm{Vol}_{2d-2}(\mathcal{I}) + \mathrm{Vol}_{2d-2}(\mathcal{I} \setminus \mathcal{I}_1) \;\le\; \mu_{\mathrm{Sant}}\big(\mathcal{B}_{\mathrm{out}}(\partial\Omega)\big) \;=\; \omega_{d-1}|\partial\Omega|.$$
Dividing by $\omega_{d-1}|\partial\Omega|$ gives $\rho(\Omega) + (\rho(\Omega) - \rho^{(1)}(\Omega)) = 2\rho(\Omega) - \rho^{(1)}(\Omega) \le 1$, equivalently $\rho(\Omega) - \rho^{(1)}(\Omega) \le \frac{1 - \rho^{(1)}(\Omega)}{2}$.

*(3) Ceiling on Weakened Single-Parameter Flat-Space Guarantees and Sharpened Threshold.* Recall from [Per26g] that for a flat-space exterior-nontrapping domain, the single-tier positive-operator bound ($m = 0$) gives $L_2 \ge c_2 \rho^{(2)}(\Omega)$ and the tiered single-bounce bound gives $L_2(\Omega; P_N) \ge c_2 \rho^{(1)}(\Omega) - (c_2 - c_1 + m)(\rho(\Omega) - \rho^{(1)}(\Omega))$, where strict asymptotic Pólya requires $L_2 > \frac{1}{4}$. At $J = 2$, Part (1) enforces $c_2 \le \frac{1}{3}$ and $c_1 = c_2 - r_2 \le \frac{1}{4}$ for every minorant of arbitrary degree $N \ge 2$. Consequently, $c_2 \rho^{(2)} > \frac{1}{4}$ requires $\rho^{(2)}(\Omega) > \frac{3}{4}$. Substituting Santaló conservation $\rho - \rho^{(1)} \le \frac{1 - \rho^{(1)}}{2}$ into the tiered bound produces the weakened single-parameter lower guarantee $L_2^{\mathrm{red}}(\rho^{(1)}; P_N) := c_2 \rho^{(1)} - \frac{c_2 - c_1 + m}{2}(1 - \rho^{(1)})$. Using $m \ge 0$ and $c_2 \ge c_1$, for $\rho^{(1)} \in [\frac{1}{3}, 1]$ we have
$$L_2^{\mathrm{red}}(\rho^{(1)}; P_N) \;\le\; \frac{3\rho^{(1)} - 1}{2}\, c_2 + \frac{1 - \rho^{(1)}}{2}\, c_1 \;\le\; \frac{3\rho^{(1)} - 1}{6} + \frac{1 - \rho^{(1)}}{8} \;=\; \frac{3}{8}\rho^{(1)} - \frac{1}{24},$$
which exceeds $\frac{1}{4}$ if and only if $\rho^{(1)}(\Omega) > \frac{7}{9}$, while for $\rho^{(1)} < \frac{1}{3}$ we have $L_2^{\mathrm{red}}(\rho^{(1)}; P_N) \le c_2 \rho^{(1)} \le \frac{1}{3}\rho^{(1)} < \frac{1}{9} < \frac{1}{4}$ directly. Similarly, substituting $\rho - \rho^{(1)} \le 1 - \rho^{(1)}$ without Santaló conservation gives $(2\rho^{(1)} - 1) c_2 + (1 - \rho^{(1)}) c_1 \le \frac{5}{12}\rho^{(1)} - \frac{1}{12} > \frac{1}{4} \iff \rho^{(1)}(\Omega) > \frac{4}{5}$ (and $\le \frac{1}{3}\rho^{(1)} < \frac{1}{4}$ for $\rho^{(1)} < \frac{1}{2}$). (Note that these ceilings apply to the weakened single-parameter guarantees using $\rho^{(1)}$ alone, rather than claiming a universal obstruction for the unweakened joint $(\rho, \rho^{(1)})$ expression.) Finally, substituting Part (2) into the small-floor rational minorant $P_2^{\mathrm{fl,rat}}$ of [Per26g] ($\mu_0 = 41/125$, $r_2 = 13/125$, $m = 18/625$, so $c_2 - c_1 + m = r_2 + m$) yields
$$L_2(\Omega; P_2^{\mathrm{fl,rat}}) \;\ge\; \frac{41}{125}\rho^{(1)} - \frac{1}{2}\!\left(\frac{13}{125} + \frac{18}{625}\right)\!\big(1 - \rho^{(1)}\big) \;=\; \frac{493}{1250}\rho^{(1)} - \frac{83}{1250},$$
which exceeds $\frac{1}{4}$ precisely for $\rho^{(1)}(\Omega) > \frac{791}{986} \approx 0.802231$, strictly tightening the flat-space threshold $\frac{319}{384} \approx 0.830729$ of [Per26g]. $\square$

Figure 2 contrasts this flat-space $7/9$ method ceiling against the certified escape bounds of our two deeply indented star benchmarks and illustrates how the conformal exterior metric drives $1 - \eta_d(\delta)$ rapidly above $7/9$ and to $1$ as $\delta \downarrow 0^+$.

\begin{figure}[H]
\centering
\includegraphics[width=0.86\linewidth]{figures/fig2_ceiling_vs_conformal.pdf}
\caption{Flat-space unitarity ceiling versus conformal collar escape scaling. (a) Both certified benchmark stars (3D 8-band star, $\rho^{(1)}_{\mathrm{flat}} \le 0.7205$; 2D 5-lobe star, $\rho^{(1)}_{\mathrm{flat}} \le 0.7697$) lie strictly below the $J = 2$ ceiling $7/9 \approx 0.7778$, which sits below the Santaló threshold $791/986 \approx 0.8022$ and prior bound $319/384 \approx 0.8307$ [Per26g]. (b) Under $\tilde g_\delta$, the certified Lemma 3 bound $1 - \eta_d(\delta)$ climbs swiftly above $7/9$ toward $1 - O_\Omega(\delta)$, reaching $0.9993$ (2D) and $0.99257$ (3D) at $\delta = 10^{-8}$.}
\end{figure}

Having completed all analytic proofs, we now document the independent computational verifiers and standalone Lean 4 audit accompanying this paper.

# Independent Verification, Numerical Corroboration, and Standalone Lean 4 Audit {#sec.verification}

Four independent computational layers accompany the analytical proof, maintaining a clean separation between exact/certified proof-supporting verifiers and double-precision corroborating evidence.

## Exact rational verifier and C++ radial-ODE relative duality corroboration {#sec.verif-exact}

First, the exact-rational verifier `code/verify_conformal_constants_exact.py` (Python `fractions.Fraction` only, zero floating-point arithmetic) certifies the Machin $\pi$ bracket ($392699/125000 < \pi < 3141593/1000000$), all Fourier identities, positivity bounds, and sawtooth anchor-interval inequalities for $P_2^+$ ($\mu_0 = 119/400$, $R_1 \ge 37/200$, surplus $19/100$), $P_2^{\mathrm{fl,rat}}$ (exact two-square sum-of-squares floor $-18/625$, Santaló threshold $791/986 < 319/384$), $P_3^{+,\mathrm{rat}}$ ($\mu_0 = 17/50$, $R_2 \ge 1/100$, surplus $9/25$), Vaaler surpluses $1/3, 1/2, 3/5$, the Hard Degree-$J$ Unitarity Ceiling walls $3/4$, $7/9$, and $4/5$, and all five multiply-connected Neumann bracketing margins.

Second, to test Lemma 4 non-tautologically on a genuinely radially varying conformal metric $\tilde g_\delta(r) = e^{2(\phi_\delta(r) - \phi_\infty)} g_0$ ($\phi_\delta = 0$ on $r \le 1$, monotone $C^5$ ramp with $r\phi_\delta'(r) \ge 0$ on $[1, 3]$, constant $\phi_\infty$ on $r \ge 3$), the C++ corroborator `code/verify_conformal_radial_duality.cpp` (compiled with `-std=c++17 -Wall -Wextra -Werror -ffp-contract=off -mno-fma`, verified `FMA=0` and byte-identical `-O0 == -O2`, evidence only) independently counts interior Dirichlet and Neumann eigenvalues $N_{D/N}^{\mathrm{bessel}}(\mathbb{B}^d, k^2)$ via real Bessel zero bracketing (with zero $Y_\nu$, zero ODE, and zero phase input) and independently integrates the exact canonical radial Sturm-Liouville ODE of $-\Delta_{\tilde g_\delta}$ using a 6th-order Yoshida-composed symmetric midpoint integrator. Table 1 records all nine test cases across $\mathbb{B}^2, \mathbb{B}^3, \mathbb{B}^4$, achieving global maximum Wronskian conservation error $8.882 \times 10^{-15}$ and zero failures.

| Case | $d, \phi_\infty$ | $k$ | $N_D$ | Dir. Err | $N_N$ | Neu. Err | $s_{\mathrm{ref}}$ | Dir. / Neu. shift |
|------|-----------|-----:|-----:|----------|-----:|----------|---------:|------------------|
| C1 | 2, 0.50 | 12.3 | 32 | 2.84e-14 | 44 | 2.84e-14 | 285.41 | +1.027 / -0.973 |
| C2 | 2, 1.00 | 12.3 | 32 | 2.13e-14 | 44 | 5.68e-14 | 1132.43 | +1.027 / -0.973 |
| C3 | 2, 0.50 | 25.3 | 144 | 8.53e-14 | 172 | 2.84e-14 | 1207.54 | +1.013 / -0.987 |
| C4 | 3, 0.50 | 10.3 | 46 | 4.26e-14 | 110 | 1.85e-13 | 2663.01 | +1.083 / -0.923 |
| C5 | 3, 0.80 | 10.3 | 46 | 3.48e-13 | 110 | 5.68e-14 | 8282.75 | +1.083 / -0.923 |
| C6 | 3, 0.50 | 20.3 | 503 | 6.82e-13 | 676 | 3.41e-13 | 20395.20 | +1.042 / -0.960 |
| C7 | 4, 0.40 | 8.3 | 31 | 1.24e-12 | 154 | 5.12e-13 | 6468.11 | +1.188 / -0.844 |
| C8 | 4, 0.70 | 8.3 | 31 | 1.11e-12 | 154 | 7.96e-13 | 28630.64 | +1.188 / -0.844 |
| C9 | 4, 0.40 | 15.3 | 560 | 2.39e-12 | 1210 | 2.73e-12 | 74839.12 | +1.100 / -0.910 |

: Non-tautological radial-ODE relative inside-outside duality corroboration for a radially varying conformal exterior metric $\tilde g_\delta(r)$ on $\mathbb{B}^2$, $\mathbb{B}^3$, and $\mathbb{B}^4$ (evidence only, zero failures, FMA disabled, byte-identical `-O0` and `-O2` output; Dir. / Neu. shift denotes $(s_{\mathrm{ext}}^{D/N} - s_{\mathrm{ref}} - W_d)/B_d$; global maximum Wronskian conservation error $8.882 \times 10^{-15}$; full $\tilde k$ and five-decimal values archived in `results/verify_conformal_radial_duality.txt`).

As Table 1 and Figure 3 demonstrate, doubling $\phi_\infty$ from $0.50$ to $1.00$ in $d = 2$ (Cases C1 and C2) quadruples $s_{\mathrm{ref}}(\tilde k^2)$ from $285.41$ to $1132.43$, and raising $\phi_\infty$ from $0.40$ to $0.70$ in $d = 4$ (Cases C7 and C8) more than quadruples $s_{\mathrm{ref}}$ from $6468.11$ to $28630.64$, yet the exterior conformal volume cancels in $s_{\mathrm{ext}}^{D/N} - s_{\mathrm{ref}}$ (which agrees to 3 decimals in Table 1 while showing small finite-$k$ differences such as $1.18820$ vs. $1.18826$ in $d = 4$ at 5 decimals) while exact relative inside-outside duality holds to $2.13 \times 10^{-14}$ through $2.73 \times 10^{-12}$ (roughly $3.6 \times 10^{-17}$ relative to $s_{\mathrm{ref}} = 74{,}839.12$).

\begin{figure}[H]
\centering
\includegraphics[width=0.98\linewidth]{figures/fig3_radial_ode_duality.pdf}
\caption{Non-tautological radial-ODE corroboration of Lemma 4 across $\mathbb{B}^2$, $\mathbb{B}^3$, and $\mathbb{B}^4$ (Cases C1 to C9 of Table 1). (a) The normalized relative spectral shifts $(s_{\mathrm{ext}}^{D/N} - s_{\mathrm{ref}} - W_d)/B_d$ remain invariant under large changes in $\phi_\infty$ (C1 vs. C2, C4 vs. C5, C7 vs. C8) and approach $+1$ (Dirichlet) and $-1$ (Neumann) as $k$ increases. (b) Absolute discrepancies between independent real Bessel eigenvalue counts and radial-ODE relative duality formulas lie between $2.13 \times 10^{-14}$ and $2.73 \times 10^{-12}$, with global Wronskian conservation error at or below $8.88 \times 10^{-15}$.}
\end{figure}

The moderate-$k$ offsets in Panel (a) (such as $+1.188$ at $d = 4, k = 8.3$, tightening to $+1.100$ at $k = 15.3$) reflect expected pre-asymptotic curvature terms that decay toward $\pm 1$ as $k \to \infty$, complementing the flat-space ball checks up to $N_N = 167{,}125{,}601$ in [Per26f, Per26g].

## Standalone zero-`libm`, zero-FMA C99 interval certifier {#sec.c99}

Third, the standalone C99 directed-rounding interval certifier `code/certify_conformal_geodesics_c99.c` is compiled with `-std=c99 -Wall -Wextra -Werror -frounding-math -fno-fast-math -ffp-contract=off -mno-fma -fno-builtin` and zero `-lm` link flag (verified via `readelf -d` to link `libc.so.6` only, via `objdump -d` to emit zero FMA instructions, and to produce byte-identical stdout SHA-256 digests at `-O0` and `-O2`). Using hardware SSE2 `FE_UPWARD` directed rounding with a runtime rounding-mode self-test, Part I rigorously certifies (i) by direct interval ray-marching that both deeply indented star benchmarks break the flat-space $J = 2$ wall $\rho^{(1)} > 7/9 \approx 0.777778$, and (ii) rigorous enclosures for $(c_0, c_1, C_2, \Lambda, C_3)$ over the entire shell $\{1 \le u \le 2\}$, which plug into Lemma 3's proved formula $1 - \eta_d(\delta)$ to yield certified conformal escape lower bounds. Table 2 records these certified quantities.

| Benchmark domain | Flat $\rho^{(1)} \le$ | $x \cdot \nabla u \ge$ | $\Lambda$ | $C_3$ | $1 - \eta_d(10^{-8}) \ge$ |
|----------------------------------|-------------------:|------------:|----------:|--------:|-------------------:|
| 2D 5-lobe star ($\varepsilon = 9/20$) | 0.76972 ($< 7/9$) | 0.19914 | 4488.75 | 256.49 | 0.99934 |
| 3D 8-band star ($\varepsilon = 13/20$) | 0.72052 ($< 7/9$) | 0.15019 | 50282.44 | 861.55 | 0.99257 |

: Certified flat-space $7/9$ wall failure (direct interval ray-marching) and conformal foliation, Morawetz, artificial convexity ($\dot w \ge 1$), and Lemma 3 escape bounds from the standalone zero-libm, zero-FMA C99 interval certifier (`libc.so.6` only, `-O0 == -O2`) on $R(\theta) = 1 + \frac{9}{20}\cos(5\theta)$ (2D) and $R(\theta) = 1 + \frac{13}{20} T_8(\cos\theta)$ (3D), printed with outward rounding (lower bounds truncated downward, upper bounds rounded upward from `results/certify_conformal_geodesics_c99.txt`).

Note on implementation details: in `code/certify_conformal_geodesics_c99.c`, the ramp $\eta$ uses a clamped $C^2$ quintic polynomial (whose derivatives through order $2$ determine $c_0, c_1, C_2, \Lambda, C_3$, which carry strict slack for any $C^2$-close $C^\infty$ approximation), and the Part II minorant grid skips the tiny initial strip $[0, 0.002]$, where $P(0) = 0$, $1 - \cos t \le t^2/2$ ($t = 2\pi x$), and non-positive sine terms close the gap analytically (while the full rigorous minorant proofs are given in [Per26f, Per26g]); the ray plots in Figures 1 and 4 are illustrative visualizations generated by `code/make_figures.py` with visually magnified collar widths. Part II of the same zero-`libm` C99 binary rigorously certifies $P_2^+ \ge 0$, $P_2^{\mathrm{fl,rat}} \ge -18/625$, $P_3^{+,\mathrm{rat}} \ge 0$, strict positive sawtooth gaps across $[0.002, 1)$, and the $J = 2$ ceiling and Santaló ordering $7/9 < 791/986 < 319/384$. Figure 4 visualizes the 3D smooth axisymmetric 8-band star $R(\theta) = 1 + \frac{13}{20} T_8(\cos\theta)$ ($C^\infty$ at both poles because $T_8(\cos\theta)$ is an even polynomial in $\cos\theta$), displaying its certified flat-space valley re-hits against its escaping conformal geodesics and strict star-shapedness $x \cdot \nu(x) \ge 0.0570 > 0$.

\begin{figure}[H]
\centering
\includegraphics[width=0.98\linewidth]{figures/fig4_3d_star_escape.pdf}
\caption{Certified 3D smooth axisymmetric 8-band star $R(\theta) = 1 + \frac{13}{20} T_8(\cos\theta)$ ($\varepsilon = 0.65$, smooth at both poles). (a) Meridional cross-section in the $(\rho, z)$-plane contrasting flat Euclidean rays launched from petal flanks that slam into adjacent petals (crimson chords with cross markers, certifying $\rho^{(1)}_{\mathrm{flat}} \le 0.72052 < 7/9$) with illustrative curved rays under $\tilde g_\delta$ bending smoothly out through the gaps with zero re-hits (teal curves; Lemma 3 certifies $1 - \eta_3(10^{-8}) \ge 0.99257$). (b) Polar radius $R(\theta)$ and outward support function $x \cdot \nu(x)$ over $\theta \in [0^\circ, 90^\circ]$, confirming strict star-shapedness with certified global minimum $x \cdot \nu(x) \ge 0.0570 > 0$.}
\end{figure}

Both 2D and 3D star benchmarks confirm quantitatively that domains well below the flat-space $7/9$ minorant ceiling are handled cleanly by the smooth conformal exterior metric.

## Standalone zero-Mathlib Lean 4 algebraic formalization {#sec.lean}

Fourth, the standalone zero-Mathlib Lean 4 library `PolyaStarShapedConformal` (Lean `v4.36.0`, four modules plus `AxiomsCheck.lean`, zero external dependencies) machine-checks all 45 audited headline algebraic, rational-arithmetic, and conditional three-limit assembly theorems:

- `OrderedField.lean`: self-contained `OrderedField R` axiomatization and exact rational model `ExactRat.Q`.
- `ConformalGeometry.lean` (14 audited theorems): algebraic shells for the radial foliation ($\partial_s \rho \ge 1$, $x \cdot \nabla u > 0$), Morawetz interior, reflection, and gliding rates ($\ge 1$), convexification shell ($\dot w \ge 1$), collar ODE escape step ($w(u)^2 > e^2 \delta > 0$), exact rescaling cancellation of $W_d$ and $B_d$, Bernoulli's inequality, and $O(\delta)$ collar measure bounds ($d = 2$ and odd $d$).
- `MinorantsAndCeiling.lean` (17 audited theorems, plus two internal rational helpers and five private finite-sum lemmas): unit-circle Cauchy-Schwarz, exact boundary surpluses ($19/100, 39/125, 9/25, 1/3, 1/2, 3/5$), global non-negativity $P_2^+ \ge 0$, two-square sum-of-squares floor for $P_2^{\mathrm{fl,rat}}$, first-principles finite-grid LP-duality proof of the degree-$J$ unitarity ceiling (`degree_J_unitarity_ceiling`), flat-space thresholds $3/4$ and $7/9$, Santaló bounce-count conservation $2\rho - \rho^{(1)} \le 1$, and threshold ordering $7/9 < 791/986 < 319/384$.
- `ConformalAssembly.lean` (14 audited theorems): positive-operator zero-error trace drop, constructive $\delta \downarrow 0^+$ limit elimination in any `OrderedField R` (`delta_limit_ge`, `delta_limit_le`), master conformal assembly, all five spectral tiers of Theorems 1 and 2, multiply-connected Neumann bracketing (Corollary 1), and a concrete `ExactRat.Q` consistency witness (`witness_vaaler2_Q_check`).

Running `lake clean && lake build` (12/12 jobs, 0 errors, 0 warnings), `lake env lean AxiomsCheck.lean` (45/45 audited declarations strictly within `{propext, Classical.choice, Quot.sound}`, zero `sorry`, zero `native_decide`), and the independent kernel verifier `lake env leanchecker PolyaStarShapedConformal` exits with code 0 (`LEANCHECKER_EXIT=0`). Table 3 summarizes all five proved asymptotic spectral tiers and their corresponding Lean 4 theorems.

| Tier | Minorant | PO input | Boundary term | Dim. | Lean 4 suffix |
|-----|----------------|--------------|-----------------|----------|--------------------|
| 1 | $P_2^+ \ge 0$ | None ($p=2$) | $\mp (19/100) B_d$ | $d \ge 2$ | `p2plus_zero_po` |
| 2 | $P_2^{\mathrm{V}}$ | None ($p=2$) | $\mp (1/3) B_d$ | $d \ge 2$ | `vaaler2_zero_po` |
| 3 | $P_3^{+,\mathrm{rat}} \ge 0$ | [Vor94] | $\mp (9/25) B_d$ | $d \ge 2$ | `p3plus_vorobets` |
| 4 | $P_3^{\mathrm{V}}$ | [Vor94] | $\mp (1/2) B_d$ | $d \ge 2$ | `vaaler3_vorobets` |
| 5 | $P_4^{\mathrm{V}}$ | [GK12] | $\mp (3/5) B_2$ | $d = 2$ | `vaaler4_gk12_dim2` |

: Summary of all five asymptotic Dirichlet and Neumann two-term Pólya tiers proved for smooth strictly star-shaped domains and their corresponding conditional assembly theorems `theorem_starshaped_<suffix>` in `PolyaStarShapedConformal`.

As emphasized in Remark 3, Lean 4 checks strictly these algebraic and rational-arithmetic shells; all analytic PDE, spectral-shift, unique-continuation, wave-trace, curved-metric Gaussian-beam, and billiard-dynamics steps are proved analytically in Sections 2 to 6.

# Concluding remarks {#sec.concluding}

By deforming the exterior metric via a compactly supported smooth conformal factor $\tilde g_\delta = e^{2(\phi_\delta - \phi_\infty)} g_0$ while keeping $\overline{\Omega}$ flat up to a constant rescaling, we have given an independent, self-contained conformal-exterior-metric proof of unconditional two-term asymptotic Dirichlet and Neumann Pólya inequalities ($\mp \frac{1}{3} B_d$ with zero periodic-orbit theorems, $\mp \frac{1}{2} B_d$ in all $d \ge 2$ via [Vor94], and $\mp \frac{3}{5} B_2$ in $d = 2$ via [GK12]) for every bounded smooth strictly star-shaped domain in every dimension $d \ge 2$, together with a perforated smooth Neumann corollary. Stronger unconditional bounds ($\mp \frac{1}{2} B_d$ in all $d \ge 2$ and $\mp \frac{3}{5} B_2$ in $d = 2$) for all bounded smooth Euclidean domains (without star-shape or exterior assumptions) were already established by Filonov and Safarov [FS10, Theorem 1.4 and proof of Theorem 2.1 at (2.3)] (with [Vor94]) and Glutsyuk and Kudryashov [GK12, Theorem 2]; no priority claim is made over those results. The sharp Hard Degree-$J$ Unitarity Ceiling and exact Santaló bounce-count inequality show that the weakened single-parameter flat-space tiered guarantee with no periodic-orbit input stops at $\rho^{(1)} > 7/9$, clarifying why artificial convexity via conformal exterior metrics unlocks deeply indented star-shaped domains within the exterior-scattering framework. All spectral inequalities remain strictly asymptotic ($k \ge K_0(\Omega)$ non-effective), and non-star-shaped domains with trapped exterior cavities lie outside the global radial foliation mechanism used here.

# Version history {#sec.version-history .unnumbered}

**Version 1.1 (26 December 2026).** Replaces the essential-spectrum phase-lift step and wave-trace unsmoothing step of Lemma 4 and the curved-metric beam construction of Lemma 6 with self-contained unconditional proofs: distributional positive conormal reaction across accumulated contacts in Lemma 2; uniform forbidden-arc form comparison $H_\bullet(\tilde k) + L C_\bullet(\tilde k) \ge 0$, holomorphic normalized phase lift, and resolvent-power trace smoothness [Yaf07] in Lemma 4 (Steps 2-5); compact torus comparison [Saf89], $T$-independent local spectral-window bounds, and dilation-commutator unsmoothing [DG14] across all $d \ge 2$ in Lemma 4 (Step 6); exact unit-packet frame normalization, Vasy total-field propagation [Vas08] with weak Neumann identity, plane-transform total-field outgoing extraction, and zero-boundary-derivative missing-line/large-offset cutoffs in Lemma 6; corrected sine signs ($a_p + i b_p$ for $D$, $a_p - i b_p$ for $N$) in Lemma 7; Fatou/dominated-convergence trace assembly in Lemma 8; pairwise disjoint hole closures in Corollary 1; narrowed weakened single-parameter guarantee scope in Theorem 3(3); outward-rounded Table 2 endpoints (`0.99257`) and $C^2$-quintic / illustrative-figure notes in Section 7; and explicit literature credit to Filonov and Safarov [FS10, Theorem 1.4 and proof of Theorem 2.1 at (2.3)] and Glutsyuk and Kudryashov [GK12, Theorem 2] across the manuscript.

**Version 1.0.1 (21 December 2026).** Stamped the Zenodo DOI and bibliographic metadata.

# Code and data {#sec.code}

The code and data are archived at https://github.com/mik-tf/polya-starshaped-conformal-exterior (DOI: 10.5281/zenodo.25467547). Table 4 summarizes the layout of the companion verification archive.

| Directory | Contents |
|------------|--------------------------------------------------------------------------|
| `code/` | Zero-float exact-rational verifier (`verify_conformal_constants_exact.py`), standalone zero-`libm`, zero-FMA C99 directed-rounding interval certifier (`certify_conformal_geodesics_c99.c`, `libc.so.6` only, `FMA=0`, `-O0 == -O2`), non-tautological C++ radial-ODE duality corroborator (`verify_conformal_radial_duality.cpp`, `FMA=0`, `-O0 == -O2`), build-and-parity script (`build_and_verify.sh`, `c99_build_check.log`), deterministic SHA-256 and Lean audit crosscheck (`crosscheck_results.py`), and vector figure generator (`make_figures.py`). |
| `results/` | Archived outputs from the exact-rational verifier, zero-`libm` C99 interval certifier, C++ radial-ODE corroborator, build-parity log, and crosscheck run, together with `SHA256SUMS.txt` (23 verified digests). |
| `lean/` | Standalone zero-Mathlib Lean 4 (`v4.36.0`) package `PolyaStarShapedConformal` (`OrderedField.lean`, `ConformalGeometry.lean`, `MinorantsAndCeiling.lean`, `ConformalAssembly.lean`, `AxiomsCheck.lean`), `README.md`, `axioms_check.txt` (45/45 exported theorems, standard kernel axioms only, zero `sorry`), and `leanchecker.txt` (exit code 0). |
| `intro/` | Plain-language companion introduction and vector figures. |

: Layout of the companion verification code, standalone zero-libm C99 interval certifier, Lean 4 algebraic formalization, and archived verification outputs.

Complete reproduction commands for the C99/C++ build-and-parity suite, exact-rational and SHA-256 crosscheck scripts, and standalone Lean 4 build, axiom check, and kernel verification are recorded in the repository `README.md`.

# Acknowledgements {#sec.ack .unnumbered}

We are grateful to the authors of the foundational scattering, spectral-geometry, microlocal, and billiard-dynamics literature cited below, especially M. Sh. Birman, M. G. Krein, C. S. Morawetz, R. B. Melrose, J. Sjöstrand, J. Ralston, D. Robert, J. D. Vaaler, Ya. B. Vorobets, A. Glutsyuk, and Yu. Kudryashov, whose results underlie the constructions developed here.

# Use of AI {#sec.ai .unnumbered}

Claude (Anthropic) and Gemini (Google) were used in December 2026, under the author's direction, for exploratory computation, derivations, C99, C++, Python, and Lean 4 code, checks, figures, literature search, and drafting.

# References {#sec.references .unnumbered}

[Agm75] S. Agmon, "Spectral properties of Schrödinger operators and scattering theory", Ann. Scuola Norm. Sup. Pisa Cl. Sci. (4) 2 (1975), 151-218.

[Aro57] N. Aronszajn, "A unique continuation theorem for solutions of elliptic partial differential equations or inequalities of second order", J. Math. Pures Appl. (9) 36 (1957), 235-249.

[BEL14] J. Behrndt, P. Exner, V. Lotoreichik, "Schrödinger operators with $\delta$ and $\delta'$-interactions on Lipschitz surfaces and chromatic numbers of associated partitions", Rev. Math. Phys. 26 (2014), 1450015. https://doi.org/10.1142/S0129055X14500159

[BGN18] J. Behrndt, F. Gesztesy, S. Nakamura, "Spectral shift functions and Dirichlet-to-Neumann maps", Math. Ann. 371 (2018), 1255-1300. https://doi.org/10.1007/s00208-017-1593-4

[BK62] M. Sh. Birman, M. G. Krein, "On the theory of wave operators and scattering operators", Dokl. Akad. Nauk SSSR 144 (1962), 475-478.

[BLL13] J. Behrndt, M. Langer, V. Lotoreichik, "Schrödinger operators with $\delta$ and $\delta'$-potentials supported on hypersurfaces", Ann. Henri Poincaré 14 (2013), 385-423. https://doi.org/10.1007/s00023-012-0189-5

[BMN17] J. Behrndt, M. M. Malamud, H. Neidhardt, "Scattering matrices and Dirichlet-to-Neumann maps", J. Funct. Anal. 273 (2017), 1970-2025. https://doi.org/10.1016/j.jfa.2017.06.001

[BSW16] D. Baskin, E. A. Spence, J. Wunsch, "Sharp high-frequency estimates for the Helmholtz equation and applications to boundary integral equations", SIAM J. Math. Anal. 48 (2016), 229-267. https://doi.org/10.1137/15M102530X

[Chr98] T. J. Christiansen, "Spectral asymptotics for compactly supported perturbations of the Laplacian on $\mathbb{R}^n$", Comm. Partial Differential Equations 23 (1998), 933-948. https://doi.org/10.1080/03605309808821373

[DG14] S. Dyatlov, C. Guillarmou, "Microlocal limits of plane waves and Eisenstein functions", Ann. Sci. Éc. Norm. Supér. (4) 47 (2014), 371-448 (and "Scattering phase asymptotics", preprint). https://doi.org/10.24033/asens.2217

[FLPS23] N. Filonov, M. Levitin, I. Polterovich, D. A. Sher, "Pólya's conjecture for Euclidean balls", Invent. Math. 234 (2023), 129-169. https://doi.org/10.1007/s00222-023-01198-1

[FS10] N. D. Filonov, Yu. G. Safarov, "Asymptotic estimates of the difference between the Dirichlet and Neumann counting functions", Funct. Anal. Appl. 44 (2010), 286-294. https://doi.org/10.1007/s10688-010-0039-5

[GK12] A. Glutsyuk, Yu. Kudryashov, "No planar billiard possesses an open set of quadrilateral trajectories", J. Mod. Dyn. 6 (2012), 287-326.

[GRI19] J. Gell-Redman, M. Ingremeau, "Equidistribution of phase shifts in obstacle scattering", Comm. Partial Differential Equations 44 (2019), 1-19. https://doi.org/10.1080/03605302.2018.1499778

[Hor85] L. Hörmander, "The Analysis of Linear Partial Differential Operators III", Grundlehren der mathematischen Wissenschaften 274, Springer, Berlin, 1985.

[Ivr80] V. Ja. Ivrii, "Second term of the spectral asymptotic expansion of the Laplace-Beltrami operator on manifolds with boundary", Funct. Anal. Appl. 14 (1980), 98-106. https://doi.org/10.1007/BF01086550

[LSW21] D. Lafontaine, E. A. Spence, J. Wunsch, "For most frequencies, strong trapping has a weak effect in frequency-domain scattering", Comm. Pure Appl. Math. 74 (2021), 2025-2063. https://doi.org/10.1002/cpa.21932

[Mel88] R. B. Melrose, "Weyl asymptotics for the phase in obstacle scattering", Comm. Partial Differential Equations 13 (1988), 1431-1439. https://doi.org/10.1080/03605308808820582

[Mel95] R. B. Melrose, "Geometric Scattering Theory", Stanford Lectures, Cambridge University Press, Cambridge, 1995.

[Mou81] E. Mourre, "Absence of singular continuous spectrum for certain self-adjoint operators", Comm. Math. Phys. 78 (1981), 391-408. https://doi.org/10.1007/BF01942331

[MRS77] C. S. Morawetz, J. V. Ralston, W. A. Strauss, "Decay of solutions of the wave equation outside nontrapping obstacles", Comm. Pure Appl. Math. 30 (1977), 447-508. https://doi.org/10.1002/cpa.3160300405

[MS78] R. B. Melrose, J. Sjöstrand, "Singularities of boundary value problems. I", Comm. Pure Appl. Math. 31 (1978), 593-617. https://doi.org/10.1002/cpa.3160310504

[MS82] R. B. Melrose, J. Sjöstrand, "Singularities of boundary value problems. II", Comm. Pure Appl. Math. 35 (1982), 129-168. https://doi.org/10.1002/cpa.3160350202

[Per26e] M. Perreault, "Asymptotic Dirichlet Pólya Inequality for Strictly Convex Domains in All Dimensions via Exterior Scattering and Vaaler Minorants", Zenodo preprint (2026). https://doi.org/10.5281/zenodo.25422489

[Per26f] M. Perreault, "Asymptotic Dirichlet Pólya Bounds for Smooth Convex and Large-Shadow Exterior-Nontrapping Domains via Positive-Operator Minorants", Zenodo preprint (2026). https://doi.org/10.5281/zenodo.25428329

[Per26g] M. Perreault, "Asymptotic Neumann Pólya Bounds for Large-Shadow Non-Convex Exterior-Nontrapping Domains and Small-Hole Multiply-Connected Domains via Mirror Duality and Tiered-Harmonic Minorants", Zenodo preprint (2026). https://doi.org/10.5281/zenodo.25454864

[Pol54] G. Pólya, "Mathematics and Plausible Reasoning", Princeton University Press, Princeton, 1954.

[Pol61] G. Pólya, "On the eigenvalues of vibrating membranes", Proc. London Math. Soc. (3) 11 (1961), 419-433. https://doi.org/10.1112/plms/s3-11.1.419

[PP82] V. Petkov, G. Popov, "Asymptotic behaviour of the scattering phase for non-trapping obstacles", Ann. Inst. Fourier (Grenoble) 32 (1982), 111-149. https://doi.org/10.5802/aif.882

[Ral82] J. Ralston, "Gaussian beams and the propagation of singularities", in: Studies in Partial Differential Equations, MAA Studies in Mathematics 23, Mathematical Association of America, Washington, D.C., 1982, 206-248.

[Rob92] D. Robert, "Asymptotique de la phase de diffusion à haute énergie pour des perturbations du second ordre du laplacien", Ann. Sci. École Norm. Sup. (4) 25 (1992), 107-134.

[Rob94] D. Robert, "Relative time-delay for perturbations of elliptic operators and semiclassical asymptotics", J. Funct. Anal. 126 (1994), 36-82. https://doi.org/10.1006/jfan.1994.1141

[Saf89] Yu. G. Safarov, "Exact asymptotics of the spectrum of a boundary value problem, and periodic billiards", Math. USSR Izv. 33 (1989), 553-573. https://doi.org/10.1070/IM1989v033n03ABEH000856

[See80] R. Seeley, "An estimate near the boundary for the spectral function of the Laplace operator", Amer. J. Math. 102 (1980), 869-902. https://doi.org/10.2307/2374196

[Sim78] B. Simon, "A canonical decomposition for quadratic forms with applications to monotone convergence theorems", J. Funct. Anal. 28 (1978), 377-385. https://doi.org/10.1016/0022-1236(78)90094-0

[SV97] Yu. Safarov, D. Vassiliev, "The Asymptotic Distribution of Eigenvalues of Partial Differential Operators", Translations of Mathematical Monographs 155, AMS, Providence, RI, 1997.

[TW26a] Q. Tang, Z. Wang, "Strict Dirichlet Pólya Inequality for Simply Connected Planar Domains", arXiv:2610.13139 (2026). https://arxiv.org/abs/2610.13139

[TW26b] Q. Tang, Z. Wang, "Strict Neumann Pólya Inequality for Simply Connected Planar Lipschitz Domains", arXiv:2612.14211 (2026). https://arxiv.org/abs/2612.14211

[Vaa85] J. D. Vaaler, "Some extremal functions in Fourier analysis", Bull. Amer. Math. Soc. (N.S.) 12 (1985), 183-216. https://doi.org/10.1090/S0273-0979-1985-15349-2

[Vai75] B. R. Vainberg, "On the short wave asymptotic behaviour of solutions of stationary problems and the asymptotic behaviour as $t \to \infty$ of solutions of non-stationary problems", Russian Math. Surveys 30 (1975), 1-58. https://doi.org/10.1070/RM1975v030n02ABEH001406

[Vas08] A. Vasy, "Propagation of singularities for the wave equation on manifolds with corners", Ann. of Math. (2) 168 (2008), 749-812. https://doi.org/10.4007/annals.2008.168.749

[Vor94] Ya. B. Vorobets, "On the measure of the set of periodic points of the billiard", Math. Notes 55 (1994), 455-460. https://doi.org/10.1007/BF02110371

[Yaf07] D. R. Yafaev, "The Schrödinger operator: perturbation determinants, the spectral shift function, trace identities, and more", Funct. Anal. Appl. 41 (2007), 217-236; arXiv:math/0701301. https://doi.org/10.1007/s10688-007-0019-6

[Yaf92] D. R. Yafaev, "Mathematical Scattering Theory: General Theory", Translations of Mathematical Monographs 105, AMS, Providence, RI, 1992.
