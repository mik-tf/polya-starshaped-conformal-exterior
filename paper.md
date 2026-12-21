---
title: "Asymptotic Dirichlet and Neumann Pólya Bounds for All Smooth Strictly Star-Shaped Domains in All Dimensions via Conformal Exterior Metrics"
description: "Unconditional asymptotic Dirichlet and Neumann Polya inequalities with explicit two-term boundary constants for every smooth strictly star-shaped domain in all dimensions, with no convexity, shadow-ratio or periodic-orbit assumption, using a conformal exterior metric that bends exterior rays outward. Core inequalities checked in Lean 4."
author: "Michaël Perreault"
date: "2026-12-21"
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

**Abstract.** Let $\Omega \subset \mathbb{R}^d$ ($d \ge 2$) be any bounded open domain with $C^\infty$ boundary $\partial\Omega$ that is strictly star-shaped about a point ($x \cdot \nu(x) > 0$ on $\partial\Omega$), with arbitrary non-convex indentations and arbitrarily small Euclidean single-bounce escape ratio $\rho^{(1)}(\Omega)$. Without assuming convexity, Euclidean shadow-ratio thresholds, or Ivrii's open periodic-billiard conjecture, we prove that every such domain satisfies the two-term asymptotic Dirichlet and Neumann Pólya inequalities $N_D(\Omega, k^2) \le W_d(\Omega, k^2) - (1/3) B_d(\Omega, k^2) + o(k^{d-1})$ and $N_N(\Omega, k^2) \ge W_d(\Omega, k^2) + (1/3) B_d(\Omega, k^2) + o(k^{d-1})$ (and $\pm (19/100) B_d$ via a strictly non-negative operator) with no periodic-orbit input. Importing the interior periodic-orbit null-measure theorems of Vorobets [Vor94] and Glutsyuk-Kudryashov [GK12] sharpens the boundary constants to $\pm (1/2) B_d$ in all $d \ge 2$ and $\pm (3/5) B_2$ in $d = 2$, and variational bracketing proves strict asymptotic Neumann Pólya for multiply-connected smooth star-shaped domains with balls, Ivrii-admissible holes, or arbitrary sufficiently small holes. The engine is a compactly supported smooth conformal exterior metric $\tilde g_\delta = e^{2(\phi_\delta - \phi_\infty)} g_0$ that leaves $\overline{\Omega}$ flat up to a constant scale factor, obeys a global Morawetz escape estimate, and bends exterior rays into monotone escape outside a collar of measure $O_\Omega(\delta)$. A sharp flat-space unitarity ceiling $c_J(P_N) \le J/(2(J+1))$ and exact Santaló bounce-count inequality $2\rho(\Omega) - \rho^{(1)}(\Omega) \le 1$ show why flat-space trigonometric-minorant proofs with no periodic-orbit input stop at $\rho^{(1)} > 7/9$, explaining the role of exterior metric deformation. The algebraic, collar, ceiling, Santaló, and three-limit assembly inequalities are machine-checked in standalone zero-Mathlib Lean 4 (45 audited headline theorems, kernel check passed), supported by exact-rational, zero-`libm` C99 interval, and radial-ODE verifiers.

**Keywords.** Pólya's conjecture; Dirichlet and Neumann Laplacians; star-shaped domains; conformal exterior metric; relative scattering; Weyl asymptotics; Lean 4.

*Version 1.0.1, 2026-12-21. DOI: [10.5281/zenodo.25467547](https://doi.org/10.5281/zenodo.25467547). CC BY 4.0.*

# Introduction and Main Results {#sec.intro}

Let $d \ge 2$, and let $\Omega \subset \mathbb{R}^d$ be a bounded open domain with $C^\infty$ boundary $\partial\Omega$, interior volume $|\Omega|$, boundary $(d - 1)$-dimensional Hausdorff measure $|\partial\Omega|$, and outward unit normal $\nu$ on $\partial\Omega$ (pointing from $\Omega$ into the exterior $\Omega^c := \mathbb{R}^d \setminus \overline{\Omega}$). Denote the eigenvalues of the Dirichlet Laplacian $-\Delta_\Omega^D$ and Neumann Laplacian $-\Delta_\Omega^N$ on $L^2(\Omega)$, counted with multiplicity, by $0 < \lambda_1(\Omega) < \lambda_2(\Omega) \le \cdots$ and $0 = \mu_0(\Omega) < \mu_1(\Omega) \le \cdots$ (for connected $\Omega$), and define their counting functions by
$$N_D(\Omega, k^2) := \#\{j \ge 1 : \lambda_j(\Omega) \le k^2\}, \qquad N_N(\Omega, k^2) := \#\{j \ge 0 : \mu_j(\Omega) \le k^2\},$$
where $N_N$ includes the zero mode $\mu_0 = 0$. Let $\omega_n := \pi^{n/2}/\Gamma(n/2 + 1)$ denote the volume of the unit ball in $\mathbb{R}^n$, and define the Weyl volume and boundary terms by
$$W_d(\Omega, k^2) := \frac{\omega_d\,|\Omega|}{(2\pi)^d}\,k^d, \qquad B_d(\Omega, k^2) := \frac{\omega_{d-1}\,|\partial\Omega|}{4(2\pi)^{d-1}}\,k^{d-1}.$$

Pólya's conjecture [Pol54] asserts that $N_D(\Omega, k^2) \le W_d(\Omega, k^2) \le N_N(\Omega, k^2)$ for every $k > 0$. Under Ivrii's open periodic-billiard conjecture (that periodic billiard trajectories in $\Omega$ of all periods $p \ge 1$ form a set of Liouville measure zero), the sharp two-term Weyl law $N_{D/N}(\Omega, k^2) = W_d(\Omega, k^2) \mp B_d(\Omega, k^2) + o(k^{d-1})$ [Ivr80, SV97] immediately implies strict asymptotic Pólya inequalities for large $k$. Without Ivrii's conjecture, the unconditional two-term formula of Safarov and Vassiliev [SV97, Theorem 1.6.1] introduces an oscillating correction $Q_{D/N}(\Omega, k)$ built from periodic billiard trajectories of arbitrary period $p \ge 1$:
$$N_{D/N}(\Omega, k^2) = W_d(\Omega, k^2) + \big(\mp 1 + Q_{D/N}(\Omega, k)\big)\,B_d(\Omega, k^2) + o(k^{d-1}).$$
Because a hypothetical positive-measure family of high-period ($p \ge 5$) periodic trajectories could force $\mp 1 + Q_{D/N}(\Omega, k)$ across $0$ infinitely often, [SV97] alone does not yield asymptotic Pólya bounds unconditionally.

Unconditionally, all-frequency Pólya inequalities are known for tiling domains [Pol61], Euclidean balls in all dimensions [FLPS23], and simply connected planar domains ($d = 2$) for both Dirichlet [TW26a] and Neumann [TW26b] boundary conditions. In higher dimensions $d \ge 3$, exterior-scattering methods using trigonometric minorants of the sawtooth function $\{x\}$ [Vaa85] established unconditional asymptotic Pólya inequalities first for strictly convex domains [Per26e], then for weakly convex and large-shadow non-convex Dirichlet domains satisfying $\rho^{(2)}(\Omega) > 100/119$ [Per26f], and then for large-shadow non-convex Neumann domains satisfying $\rho^{(1)}(\Omega) > 319/384$ [Per26g], where $\rho^{(1)}(\Omega)$ is the normalized Santaló measure of Euclidean exterior rays that escape after a single bounce. However, as we prove in Theorem 3 below, every flat-space exterior-scattering argument of this trigonometric-minorant type with no periodic-orbit input hits a sharp method ceiling at $\rho^{(1)}(\Omega) = 7/9 \approx 0.7778$: deeply indented non-convex domains whose valleys cause more than $2/9$ of exterior Euclidean rays to re-intersect $\partial\Omega$ lie beyond flat-space minorants of any degree.

The present paper removes both convexity and every Euclidean shadow-ratio threshold for the entire class of smooth strictly star-shaped domains in every dimension $d \ge 2$. Recall that $\Omega$ is strictly star-shaped about a point $x_0 \in \Omega$ if, after translating $x_0$ to the origin, $\Omega = \{r\theta : \theta \in S^{d-1},\; 0 \le r < R(\theta)\}$ for a smooth strictly positive function $R \in C^\infty(S^{d-1})$, equivalently $x \cdot \nu(x) \ge c_{\mathrm{star}} > 0$ everywhere on $\partial\Omega$. We construct a one-parameter family of smooth compactly supported conformal exterior metrics $\tilde g_\delta = e^{2(\phi_\delta - \phi_\infty)} g_0$ ($\delta > 0$) that agree with a constant rescaling $e^{-2\phi_\infty} g_0$ of Euclidean space on $\overline{\Omega}$ (and to infinite order along $\partial\Omega$), coincide with unit Euclidean space outside a fixed ball $B_{R_3}$, satisfy a global Morawetz escape condition $x \cdot \nabla\phi_\delta \ge 0$, and render every exterior level set $\{u \le c\}$ ($c \ge 1 + \delta$) strictly geodesically convex. This artificial convexity forces all exterior $\tilde g_\delta$-geodesics of launch elevation above $C_3\sqrt{\delta}$ to escape monotonically to infinity with zero re-hits, raising the effective exterior single-bounce escape ratio from arbitrarily small $\rho^{(1)}(\Omega)$ to $1 - O_\Omega(\delta) \to 1$.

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
\begin{corollary}[Multiply-Connected Smooth Neumann Domains with Star-Shaped Outer Boundary]\label{cor:1}
```

Let $d \ge 2$, let $\Omega_{\mathrm{out}} \subset \mathbb{R}^d$ be any bounded open $C^\infty$ strictly star-shaped domain, and let $H_1, \dots, H_m \Subset \Omega_{\mathrm{out}}$ be pairwise disjoint smooth bounded domains satisfying $N_N(H_i, k^2) \le W_d(H_i, k^2) + B_d(H_i, k^2) + o(k^{d-1})$ (for instance Euclidean balls, ellipsoids, or any Ivrii-admissible smooth holes). Set $\Omega := \Omega_{\mathrm{out}} \setminus \bigcup_{i=1}^m \overline{H_i}$. Whenever
$$\sum_{i=1}^m |\partial H_i| \;<\; c_{\mathrm{out}}\, |\partial\Omega_{\mathrm{out}}|,$$
where $c_{\mathrm{out}} = \frac{1}{3}$ unconditionally with no periodic-orbit input (or $\frac{19}{100}$ via $P_2^+$), $c_{\mathrm{out}} = \frac{1}{2}$ in all $d \ge 2$ via [Vor94] (or $\frac{9}{25}$ via $P_3^{+,\mathrm{rat}}$), or $c_{\mathrm{out}} = \frac{3}{5}$ in $d = 2$ via [GK12], the multiply-connected domain $\Omega$ satisfies the strict asymptotic Neumann Pólya inequality
$$N_N(\Omega, k^2) \;\ge\; W_d(\Omega, k^2) + \frac{c_{\mathrm{out}}|\partial\Omega_{\mathrm{out}}| - \sum_{i=1}^m |\partial H_i|}{|\partial\Omega_{\mathrm{out}}| + \sum_{i=1}^m |\partial H_i|}\, B_d(\Omega, k^2) + o(k^{d-1}).$$
Furthermore, for arbitrary smooth hole shapes $\widetilde{H}_1, \dots, \widetilde{H}_m \subset \mathbb{R}^d$ (requiring no periodic-orbit or Ivrii hypothesis on either $\Omega_{\mathrm{out}}$ or the holes) and distinct interior centers $x_1, \dots, x_m \in \Omega_{\mathrm{out}}$, the scaled punctured domain $\Omega_\varepsilon := \Omega_{\mathrm{out}} \setminus \bigcup_{i=1}^m \overline{x_i + \varepsilon\widetilde{H}_i}$ satisfies strict asymptotic Neumann Pólya for all sufficiently small $\varepsilon > 0$.

```{=latex}
\end{corollary}
```

<!-- statement
id: cor-1
label: PROVED
-->

Our third main result explains why flat-space trigonometric-minorant proofs cannot reach deeply indented star-shaped domains merely by raising the minorant degree $N \to \infty$, clarifying the role of conformal exterior deformation within this scattering framework.

```{=latex}
\begin{theorem}[Hard Flat-Space Degree-$J$ Unitarity Ceiling and Exact Santaló Conservation Inequality]\label{thm:3}
```

Let $\Omega \subset \mathbb{R}^d$ ($d \ge 2$) be any bounded open $C^\infty$ domain in flat Euclidean space, with normalized shadow ratio $\rho(\Omega) := \mathrm{Vol}_{2d-2}(\mathcal{I})/(\omega_{d-1}|\partial\Omega|)$ and single-bounce escape ratio $\rho^{(1)}(\Omega) := \mathrm{Vol}_{2d-2}(\mathcal{I}_1)/(\omega_{d-1}|\partial\Omega|)$.

1. (Sharp Hard Degree-$J$ Unitarity Ceiling.) For every degree-$N$ 1-periodic trigonometric polynomial $P_N(x) = \mu_0 - \sum_{p=1}^N (a_p \cos 2\pi p x + b_p \sin 2\pi p x)$ satisfying $P_N(x) \le \{x\}$ on $[0, 1)$, with harmonic amplitudes $r_p := \sqrt{a_p^2 + b_p^2}$, every truncation index $J \in \{1, \dots, N\}$ obeys
   $$c_J(P_N) \;:=\; \mu_0 - \sum_{p=J+1}^N r_p \;\le\; \frac{J}{2(J + 1)},$$
   with equality attained by the Vaaler extremal minorant $P_J^{\mathrm{V}}$ at $N = J$.
2. (Exact Santaló Bounce-Count Conservation Inequality.) In flat Euclidean space,
   $$2\rho(\Omega) - \rho^{(1)}(\Omega) \;\le\; 1 \qquad \Longleftrightarrow \qquad \rho(\Omega) - \rho^{(1)}(\Omega) \;\le\; \frac{1 - \rho^{(1)}(\Omega)}{2}.$$
3. (Flat-Space Zero-Periodic-Orbit Method Ceiling and Sharpened Threshold.) In flat Euclidean space with no periodic-orbit input ($J = 2$), every minorant of arbitrary degree $N \ge 2$ satisfies $c_2 \le \frac{1}{3}$ and $c_1 \le \frac{1}{4}$. In the flat-space single-tier bound $L_2 \ge c_2 \rho^{(2)}(\Omega)$ and the tiered single-bounce bound $L_2(\Omega; P_N) \ge c_2 \rho^{(1)}(\Omega) - (c_2 - c_1 + m)(\rho(\Omega) - \rho^{(1)}(\Omega))$ of [Per26g], the strict Pólya condition $L_2 > \frac{1}{4}$ requires $\rho^{(2)}(\Omega) > \frac{3}{4}$ for single-tier bounds and $\rho^{(1)}(\Omega) > \frac{7}{9}$ for tiered single-bounce bounds under Santaló conservation (or $\rho^{(1)}(\Omega) > \frac{4}{5}$ without Santaló). Substituting (2) into the rational minorant $P_2^{\mathrm{fl,rat}}$ of [Per26g] sharpens its flat-space threshold from $\rho^{(1)}(\Omega) > \frac{319}{384} \approx 0.83073$ to $\rho^{(1)}(\Omega) > \frac{791}{986} \approx 0.80223$.

```{=latex}
\end{theorem}
```

<!-- statement
id: thm-3
label: PROVED
-->

Three scope and positioning remarks clarify the exact boundaries of Theorems 1 to 3 and Corollary 1.

**Remark 1 (Relation to planar all-frequency theorems and prior exterior-scattering work).** In dimension $d = 2$, Tang and Wang established the strict all-frequency Dirichlet Pólya inequality [TW26a] and strict all-frequency Neumann Pólya inequality [TW26b] for every bounded simply connected planar domain. Our contribution in $d = 2$ is therefore strictly (i) the explicit two-term asymptotic boundary constants $\mp \frac{1}{3}, \mp \frac{1}{2}, \mp \frac{3}{5}$ without assuming Ivrii's conjecture, and (ii) Corollary 1 for multiply-connected punctured planar star-shaped domains outside simple connectivity. In all higher dimensions $d \ge 3$, establishing asymptotic Dirichlet and Neumann Pólya inequalities (with explicit boundary constants $\mp \frac{1}{3}$ unconditionally and $\mp \frac{1}{2}$ via [Vor94]) for every smooth strictly star-shaped domain without convexity, shadow-ratio thresholds, or Ivrii's conjecture is new and recovers and extends [Per26e, Per26f, Per26g] on the smooth strictly star-shaped class.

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

*Proof.* Differentiating the identity $r = \rho(u(r\theta), \theta)$ with respect to $r$ at fixed $\theta$ gives $1 = \partial_s \rho(u, \theta)\,\partial_r u$, which yields (2) directly since $\partial_s \rho \ge 1$ and $r \ge R_{\mathrm{lo}}$ on $\overline{\Omega^c}$. Because $\eta \equiv 1$ on $[1.8, \infty)$, $\rho(s, \theta) = R_1 + s - 1$ for $s \ge 1.8$, establishing (1). Compactness of $\mathcal{S}$ and the nonvanishing of $x \cdot \nabla u$ yield (3). $\square$

## Construction of the compactly supported conformal metric $\tilde g_\delta$ {#sec.metric}

Fix the $\delta$-independent slope constant
$$\Lambda \;:=\; \frac{C_2 + 1}{c_1^2} \;>\; 0,$$
and fix the standard $C^\infty$ non-decreasing bump ramp $\psi \in C^\infty(\mathbb{R})$ given by $\psi(t) = 0$ for $t \le 0$, $\psi(t) = 1$ for $t \ge 1$, and $\psi(t) = e^{-1/t}/(e^{-1/t} + e^{-1/(1-t)})$ for $0 < t < 1$, so that $0 \le \psi \le 1$, $\psi' \ge 0$, and $\psi^{(m)}(0^+) = \psi^{(m)}(1^-) = 0$ for every integer $m \ge 0$. For every $\delta \in (0, \delta_0)$ with $\delta_0 := \min(\frac{1}{2}, \frac{1}{\Lambda})$, define $h_\delta, f_\delta \in C^\infty(\mathbb{R})$ by
$$h_\delta(s) \;:=\; \Lambda\,\psi\!\left(\frac{s - 1}{\delta}\right)\big(1 - \psi(s - 2)\big), \qquad f_\delta(s) \;:=\; \begin{cases} 0, & s \le 1, \\ \int_1^s h_\delta(\tau)\,d\tau, & s > 1. \end{cases}$$
Because $f_\delta^{(m)}(1^+) = 0$ for every $m \ge 0$ and $u$ is smooth on a neighborhood of $\overline{\Omega^c}$, the function $\phi_\delta(x) := f_\delta(u(x))$ (extended by $0$ on $\Omega$) lies in $C^\infty(\mathbb{R}^d)$ and vanishes to infinite order along $\partial\Omega = \{u = 1\}$. Set $\phi_\infty(\delta) := f_\delta(3) = \int_1^3 h_\delta(\tau)\,d\tau \in (0, 2\Lambda]$, $\tilde\phi_\delta(x) := \phi_\delta(x) - \phi_\infty(\delta) \in C_c^\infty(\mathbb{R}^d)$, and define the pair of smooth conformal metrics on $\mathbb{R}^d$:
$$g_\delta \;:=\; e^{2\phi_\delta(x)} g_0, \qquad \tilde g_\delta \;:=\; e^{-2\phi_\infty(\delta)} g_\delta \;=\; e^{2\tilde\phi_\delta(x)} g_0 \;\in\; C^\infty(\mathbb{R}^d),$$
where $g_0$ is the standard Euclidean metric on $\mathbb{R}^d$. Putting $R_3 := R_1 + 2$ so that $\{u \le 3\} = \overline{B_{R_3}}$, we obtain four structural properties directly from the definition:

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

*Proof.* Along any unit-speed $\tilde g_\delta$-geodesic, the cotangent Hamiltonian is $\widetilde{H}(x, \tilde\xi) = \frac{1}{2} e^{-2\tilde\phi_\delta(x)}|\tilde\xi|^2 = \frac{1}{2}$, so $|\tilde\xi| = e^{\tilde\phi_\delta(x)} \le 1$ (since $\tilde\phi_\delta \le 0$), and Hamilton's equations read $\dot x = e^{-2\tilde\phi_\delta(x)}\tilde\xi$, $\dot{\tilde\xi} = e^{-2\tilde\phi_\delta(x)}|\tilde\xi|^2 \nabla\tilde\phi_\delta(x) = \nabla\phi_\delta(x)$. Introduce the Morawetz escape function $\widetilde{E}(t) := x(t) \cdot \tilde\xi(t)$. Along any interior geodesic segment in $\mathbb{R}^d$ or $\Omega^c$, Lemma 1(2) and $f_\delta' \ge 0$ give
$$\dot{\widetilde{E}}(t) \;=\; e^{-2\tilde\phi_\delta}|\tilde\xi|^2 + x \cdot \nabla\phi_\delta \;=\; 1 + f_\delta'(u(x))\big(x \cdot \nabla u(x)\big) \;\ge\; 1.$$
At any transverse reflection off $\partial\Omega$ from incoming covector $\tilde\xi_-$ ($\tilde\xi_- \cdot \nu(x) < 0$) to outgoing covector $\tilde\xi_+ = \tilde\xi_- - 2(\tilde\xi_- \cdot \nu(x))\nu(x)$, strict star-shapedness yields a strictly positive jump
$$\Delta\widetilde{E} \;=\; x \cdot (\tilde\xi_+ - \tilde\xi_-) \;=\; 2|\tilde\xi_- \cdot \nu(x)|\big(x \cdot \nu(x)\big) \;>\; 0.$$
Along any exterior gliding segment on $\partial\Omega$, $\nabla\tilde\phi_\delta|_{\partial\Omega} = 0$ implies that the bicharacteristic moves along $\partial\Omega$ with constrained Hamiltonian system $\dot x = e^{2\phi_\infty}\tilde\xi$, $\dot{\tilde\xi} = \alpha(t)\nu(x(t))$. Crucially, by the Melrose-Sjöstrand classification of glancing points [MS78, Section 3; MS82, Section 1], gliding rays in the exterior domain $(\overline{\Omega^c}, \tilde g_\delta)$ occur exclusively on the exterior-concave (gliding) region of $\partial\Omega$, where the boundary bends into $\Omega^c$ and the normal curvature along the ray forces the centripetal reaction $\alpha(t)\nu(x(t))$ to point outward into $\Omega^c$ (hence $\alpha(t) \ge 0$); at exterior-convex (diffractive) glancing points, such as on a round sphere, the generalized broken bicharacteristic does not glide along $\partial\Omega$ and instead departs tangentially into $\Omega^c$ along the free geodesic. Consequently $\dot{\widetilde{E}}(t) = 1 + \alpha(t)(x(t) \cdot \nu(x(t))) \ge 1$ along every gliding segment as well. Since $|\widetilde{E}(t)| = |x(t) \cdot \tilde\xi(t)| \le R$ inside $B_R$, no generalized broken bicharacteristic can remain inside $B_R$ for a time interval longer than $2R$. $\square$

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

Because $\tilde g_\delta \equiv g_0$ outside $B_{R_3}$, the unitary multiplication $U_\delta : L^2(\mathbb{R}^d, dx) \to \mathcal{H}_\delta$, $(U_\delta f)(x) := e^{-d\tilde\phi_\delta(x)/2} f(x)$, equals the identity outside $B_{R_3}$. The wave operators $W_\pm(\widetilde{H}_{\mathrm{ref},\delta}, H_0)$ and $W_\pm(\widetilde{H}_{\mathrm{ext},\delta}^{D/N}, H_0)$ exist and are complete [Yaf92]. By the limiting absorption principle and Mourre commutator method for compactly supported smooth elliptic perturbations [Agm75, Vai75, Mou81], the singular continuous spectra of $\widetilde{H}_{\mathrm{ref},\delta}$ and $\widetilde{H}_{\mathrm{ext},\delta}^{D/N}$ are empty. By Rellich's uniqueness lemma outside $B_{R_3}$ and Carleman unique continuation for smooth elliptic second-order operators [Aro57, Hor85, Theorem 17.2.6], these operators have zero embedded eigenvalues on $[0, \infty)$, so their spectra are purely absolutely continuous on $[0, \infty)$.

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

*Step 2 (Krein resolvent formulas and $m$-th power $\mathfrak{S}_1$-continuity).* Set $R_1(z) := (\widetilde{H}_{\mathrm{ref},\delta} - z)^{-1}$ for $z \in \mathbb{C} \setminus [0, \infty)$, let $\tilde\tau_0 u := u|_{\partial\Omega}$ and $\tilde\tau_1 u := \partial_{\tilde\nu} u|_{\partial\Omega}$ be the traces on $(\partial\Omega, d\sigma_{\tilde g_\delta})$, and put $\tilde\gamma_j(z) := \tilde\tau_j R_1(z)$ ($j = 0, 1$), $\widetilde{V}(z) := \tilde\tau_0 \tilde\gamma_0(\bar z)^*$, and $\widetilde{T}(z) := -\tilde\tau_1 \tilde\gamma_1(\bar z)^*$. At $z = -1$, Green's identity yields coercivity $\widetilde{V}(-1) \ge c_0 \Lambda_b^{-1}$ and $\widetilde{T}(-1) \ge c_0 \Lambda_b$, where $\Lambda_b := (1 - \Delta_{(\partial\Omega, \tilde g_\delta)})^{1/2}$ satisfies $\Lambda_b^{-s} \in \mathfrak{S}_p(L^2(\partial\Omega))$ for all $p > (d - 1)/s$. The exact Krein resolvent formulas read [BLL13, BMN17]
$$D_\alpha^D(z) := (\widetilde{H}_\alpha^D - z)^{-1} - R_1(z) = -\tilde\gamma_0(\bar z)^*(\alpha^{-1} I + \widetilde{V}(z))^{-1}\tilde\gamma_0(z) \qquad (\alpha \in (0, \infty]),$$
$$D_\beta^N(z) := (\widetilde{H}_\beta^N - z)^{-1} - R_1(z) = +\tilde\gamma_1(\bar z)^*(\beta I + \widetilde{T}(z))^{-1}\tilde\gamma_1(z) \qquad (\beta \in [0, \infty)).$$
By smooth elliptic regularity ($\mathrm{dom}(\widetilde{H}_{\mathrm{ref},\delta}^a) = H^{2a}(\mathbb{R}^d)$ for every integer $a \ge 0$) and Sobolev trace theory, $\tilde\gamma_0(-1) R_1(-1)^a : \mathcal{H}_\delta \to H^{2a+3/2}(\partial\Omega)$ and $\tilde\gamma_1(-1) R_1(-1)^a : \mathcal{H}_\delta \to H^{2a+1/2}(\partial\Omega)$ are bounded. Factoring $D_\beta^N(-1) = (A_1^* \Lambda_b^{-1}) B_\beta^N (\Lambda_b^{-1} A_1)$ with $A_1 := \Lambda_b^{1/2}\tilde\gamma_1(-1)$ and $B_\beta^N := \Lambda_b^{1/2}(\beta I + \widetilde{T}(-1))^{-1}\Lambda_b^{1/2}$, and $D_\alpha^D(-1) = -(A_0^* \Lambda_b^{-1}) B_\alpha^D (\Lambda_b^{-1} A_0)$ with $A_0 := \Lambda_b^{3/2}\tilde\gamma_0(-1)$ and $B_\alpha^D := \Lambda_b^{-1/2}(\alpha^{-1} I + \widetilde{V}(-1))^{-1}\Lambda_b^{-1/2}$, both $B_\alpha^D$ and $B_\beta^N$ are uniformly bounded by $c_0^{-1}$ and converge strongly to $0$ at the reference endpoints ($\alpha \downarrow 0^+$, $\beta \uparrow +\infty$) and to their decoupled limits at the obstacle endpoints ($\alpha \uparrow +\infty$, $\beta \downarrow 0^+$; for $B_\alpha^D \to B_\infty^D$, note $(B_\alpha^D - B_\infty^D)f = -\alpha^{-1} B_\alpha^D \Lambda_b B_\infty^D f \to 0$ on the dense subspace $C^\infty(\partial\Omega)$). Since $R_1(-1)^a A_j^* \Lambda_b^{-1} \in \mathfrak{S}_p$ for $p > (d - 1)/(2a + 1)$ and $\Lambda_b^{-1} A_j R_1(-1)^a A_j^* \Lambda_b^{-1} \in \mathfrak{S}_q$ for $q > (d - 1)/(2a + 2)$, expanding $(R_1(-1) + D)^m - R_1(-1)^m$ into $2^m - 1$ words and applying Schatten Hölder's inequality places every word in $\mathfrak{S}_s$ for $1/s < 2m/(d - 1)$. Hence for every integer $m > (d - 1)/2$, $(\widetilde{H}_\alpha^D + 1)^{-m} - (\widetilde{H}_{\mathrm{ref},\delta} + 1)^{-m}$ and $(\widetilde{H}_\beta^N + 1)^{-m} - (\widetilde{H}_{\mathrm{ref},\delta} + 1)^{-m}$ lie in $\mathfrak{S}_1(\mathcal{H}_\delta)$ and converge in $\mathfrak{S}_1$-norm at both endpoints by strong-times-compact convergence [Yaf92, Lemma 6.1.3].

*Step 3 (Distorted Fourier restriction and monotone relative phase flows).* Let $\widetilde{F}_1^\pm(\tilde k) := F_0(\tilde k) W_\pm(\widetilde{H}_{\mathrm{ref},\delta}, H_0)^* : \mathcal{H}_{\delta,\mathrm{comp}} \to L^2(S^{d-1})$ be the distorted spectral restrictions of $\widetilde{H}_{\mathrm{ref},\delta}$, where $(F_0(\tilde k)f)(\omega) := \sqrt{\tilde k^{d-2}/2}\,(2\pi)^{-d/2}\int_{\mathbb{R}^d} e^{-i\tilde k x\cdot\omega} f(x)\,dx$. Since $\widetilde{H}_{\mathrm{ref},\delta}$ has purely absolutely continuous spectrum, $\widetilde{F}_1^+(\tilde k) = S_{\mathrm{ref},\delta}(\tilde k)\widetilde{F}_1^-(\tilde k)$ and $\mathrm{Im} R_1(\tilde k^2 + i0) = \pi\widetilde{F}_1^-(\tilde k)^*\widetilde{F}_1^-(\tilde k) = \pi\widetilde{F}_1^+(\tilde k)^*\widetilde{F}_1^+(\tilde k)$. Setting $\widetilde{L}_j^\pm(\tilde k) := \tilde\tau_j \widetilde{F}_1^\pm(\tilde k)^*$, solving the $\delta$ and $\delta'$ transmission conditions for $u_2 = \widetilde{F}_1^-(\tilde k)^* g + u_{\mathrm{sc}}$, and left-multiplying by $S_{\mathrm{ref},\delta}(\tilde k)^*$ yields the exact relative stationary formulas (cf. [BGN18]):
$$S_{\mathrm{rel},\alpha}^D(\tilde k) = I - 2\pi i\,\widetilde{L}_0^-(\tilde k)^*\big(\alpha^{-1} I + \widetilde{V}(\tilde k^2 + i0)\big)^{-1}\widetilde{L}_0^-(\tilde k),$$
$$S_{\mathrm{rel},\beta}^N(\tilde k) = I + 2\pi i\,\widetilde{L}_1^-(\tilde k)^*\big(\beta I + \widetilde{T}(\tilde k^2 + i0)\big)^{-1}\widetilde{L}_1^-(\tilde k).$$
From $\mathrm{Im} R_1(\tilde k^2 + i0) = \pi \widetilde{F}_1^-(\tilde k)^*\widetilde{F}_1^-(\tilde k)$ and Green's second identity outside $B_{R_3}$ (where $\tilde g_\delta = g_0$), the imaginary parts have exact opposite signs: $\mathrm{Im}\widetilde{V}(\tilde k^2 + i0) = +\pi \widetilde{L}_0^-\widetilde{L}_0^{-*} \ge 0$ and $\mathrm{Im}\widetilde{T}(\tilde k^2 + i0) = -\pi \widetilde{L}_1^-\widetilde{L}_1^{-*} \le 0$. Writing $M_\alpha := (\alpha^{-1} I + \widetilde{V}(\tilde k^2 + i0))^{-1}$ and $M_\beta := (\beta I + \widetilde{T}(\tilde k^2 + i0))^{-1}$, the identity $S^* L^* M = L^* M^*$ yields both unitarity and exact monotone eigenphase derivatives:
$$-i\, S_{\mathrm{rel},\alpha}^{D*} \frac{\partial S_{\mathrm{rel},\alpha}^D}{\partial \alpha} = -2\pi \alpha^{-2} \widetilde{L}_0^{-*} M_\alpha^* M_\alpha \widetilde{L}_0^- \le 0, \qquad -i\, S_{\mathrm{rel},\beta}^{N*} \frac{\partial S_{\mathrm{rel},\beta}^N}{\partial \beta} = -2\pi \widetilde{L}_1^{-*} M_\beta^* M_\beta \widetilde{L}_1^- \le 0.$$
Thus as $\alpha$ increases from $0^+$ to $+\infty$, every Dirichlet relative eigenphase moves clockwise from $0$; as $\beta$ decreases from $+\infty$ to $0^+$, every Neumann relative eigenphase moves counter-clockwise from $0$.

*Step 4 (Carleman no-crossing lemma on $(\mathbb{R}^d, \tilde g_\delta)$).* Fix $k > 0$ with $k^2 \notin \sigma(H_{\mathrm{int}}^\bullet)$. Both $\alpha^{-1} I + \widetilde{V}(\tilde k^2 + i0)$ and $\beta I + \widetilde{T}(\tilde k^2 + i0)$ are Fredholm of index $0$ and injective: if $(\beta I + \widetilde{T}(\tilde k^2 + i0))\psi = 0$, taking the imaginary part gives $\widetilde{L}_1^-(\tilde k)^*\psi = 0$, hence $\widetilde{L}_1^+(\tilde k)^*\psi = 0$, so the outgoing double-layer potential $w = \tilde\gamma_1(\tilde k^2 - i0)^*\psi$ has zero far-field pattern outside $B_{R_3}$. By Rellich's uniqueness lemma outside $B_{R_3}$ and Carleman unique continuation [Aro57, Hor85, Theorem 17.2.6] on connected $\Omega^c$, $w \equiv 0$ on $\Omega^c$, so $\partial_{\tilde\nu} w_- = \partial_{\tilde\nu} w_+ = 0$ on $\partial\Omega$; since $\tilde k^2 \notin \sigma(\widetilde{H}_{\mathrm{int},\delta}^N)$, $w_- \equiv 0$ on $\Omega$ and thus $\psi = w_+ - w_- = 0$. The identical argument proves injectivity of $\alpha^{-1} I + \widetilde{V}(\tilde k^2 + i0)$. Now suppose $S_{\mathrm{rel},\beta}^N(\tilde k) g = g$. Setting $\psi := M_\beta \widetilde{L}_1^-(\tilde k) g$ yields $\widetilde{L}_1^-(\tilde k)^* \psi = 0$, hence $\langle (\beta I + \widetilde{T}(\tilde k^2 + i0))\psi, \psi\rangle = 0$; taking imaginary parts and using injectivity gives $\psi = 0$ and $\widetilde{L}_1^-(\tilde k) g = 0$. Thus $u_g := \widetilde{F}_1^-(\tilde k)^* g$ solves $(-\Delta_{\tilde g_\delta} - \tilde k^2) u_g = 0$ on $\mathbb{R}^d$ with $\partial_{\tilde\nu} u_g|_{\partial\Omega} = 0$, forcing $u_g \equiv 0$ on $\Omega$ (as $\tilde k^2 \notin \sigma(\widetilde{H}_{\mathrm{int},\delta}^N)$) and hence $u_g \equiv 0$ on all of $\mathbb{R}^d$ by unique continuation. Writing $V := U_\delta^* \widetilde{H}_{\mathrm{ref},\delta} U_\delta - H_0$ (compactly supported in $B_{R_3}$), the Lippmann-Schwinger identity [Yaf92, Section 5.2] gives $F_0(\tilde k)^* g = U_\delta^* u_g + R_0(\tilde k^2 + i0)(V U_\delta^* u_g) \equiv 0$, forcing $g = 0$ by injectivity of the free Herglotz wave $F_0(\tilde k)^*$. The identical argument proves $1 \notin \sigma_p(S_{\mathrm{rel},\alpha}^D(\tilde k))$. Consequently no eigenphase ever reaches $\pm 2\pi$ along either homotopy, pinning $\theta_j^{\mathrm{rel},D}(\tilde k) \in (-2\pi, 0)$ and $\theta_j^{\mathrm{rel},N}(\tilde k) \in (0, 2\pi)$ at the decoupled endpoints.

*Step 5 (Birman-Krein invariance principle and exact phase normalization).* Because $\widetilde{H}_\alpha^D, \widetilde{H}_\beta^N \ge 0$ have zero negative spectrum, their spectral shift functions relative to $\widetilde{H}_{\mathrm{ref},\delta}$ vanish on $(-\infty, 0)$. By the Birman-Krein invariance principle [BK62, Yaf92] with $\varphi(t) = -(t + 1)^{-m}$ ($m > (d - 1)/2$), Step 2, and Step 4, at every $k^2 \notin \sigma(H_{\mathrm{int}}^\bullet)$ we have
$$\xi(\tilde k^2; \widetilde{H}^D, \widetilde{H}_{\mathrm{ref},\delta}) = \sum_{j=1}^\infty \left\{\frac{-\theta_j^{\mathrm{rel},D}(\tilde k)}{2\pi}\right\}, \qquad -\xi(\tilde k^2; \widetilde{H}^N, \widetilde{H}_{\mathrm{ref},\delta}) = \sum_{j=1}^\infty \left\{\frac{+\theta_j^{\mathrm{rel},N}(\tilde k)}{2\pi}\right\}.$$
Applying Krein's trace formula to $f \in C_c^\infty(\mathbb{R})$ with $\widetilde{H}^\bullet = \widetilde{H}_{\mathrm{int},\delta}^\bullet \oplus \widetilde{H}_{\mathrm{ext},\delta}^\bullet$ and invoking the spectral-shift chain rule $\xi(\lambda; \widetilde{H}_{\mathrm{ext},\delta}^\bullet, \widetilde{H}_{\mathrm{ref},\delta}) = s_{\mathrm{ext},\delta}^\bullet(\lambda) - s_{\mathrm{ref},\delta}(\lambda)$ shows that $\xi(\lambda; \widetilde{H}^\bullet, \widetilde{H}_{\mathrm{ref},\delta}) = s_{\mathrm{ext},\delta}^\bullet(\lambda) - s_{\mathrm{ref},\delta}(\lambda) - N(\widetilde{H}_{\mathrm{int},\delta}^\bullet, \lambda)$ holds in $L^1_{\mathrm{loc}}(\mathbb{R})$, and hence pointwise on $(0, \infty) \setminus \sigma(\widetilde{H}_{\mathrm{int},\delta}^\bullet)$ by continuity of both $s_{\mathrm{ext},\delta}^\bullet - s_{\mathrm{ref},\delta}$ and the eigenphase sum (as $1 \notin \sigma_p(S_{\mathrm{rel},\delta}^\bullet)$). Substituting $N(\widetilde{H}_{\mathrm{int},\delta}^\bullet, \tilde k^2) = N_\bullet(\Omega, k^2)$ proves Part (1). Diagonalizing $S_{\mathrm{rel},\delta}^\bullet(\tilde k)$ and passing to right limits $k_n \downarrow k_0$ at interior eigenvalues (via right-continuity of $N_\bullet$ and $\mathfrak{S}_1$-continuity of $Q_{\bullet,\delta}$) proves Part (2).

*Step 6 (Self-contained wave-trace and Fourier-Tauberian proof of Part (3)).* Set $\sigma_\delta^\bullet(\lambda) := s_{\mathrm{ext},\delta}^\bullet(\lambda) - s_{\mathrm{ref},\delta}(\lambda)$ and consider the distributional relative wave trace $\mathcal{W}_\delta^\bullet(t) := \mathrm{Tr}(\cos(t\sqrt{\widetilde{H}_{\mathrm{ext},\delta}^\bullet}) - \cos(t\sqrt{\widetilde{H}_{\mathrm{ref},\delta}}))$ (supporting literature context for compactly supported metric and obstacle perturbations is provided by [PP82, Mel88, Rob92, Rob94, Chr98]). By Lemma 2, every generalized broken bicharacteristic in $(\overline{\Omega^c}, \tilde g_\delta)$ and every geodesic in $(\mathbb{R}^d, \tilde g_\delta)$ escapes $B_{R_3}$ in time at most $2R_3$ with zero periodic trajectories; Melrose-Sjöstrand propagation of singularities [MS78, MS82] and Vainberg's non-trapping parametrix [Vai75] therefore give $\mathcal{W}_\delta^\bullet \in C^\infty(\mathbb{R} \setminus \{0\})$. Fix $T_0 > 0$ small and enclose $B_{R_3}$ inside $B_{R_4}$ ($R_4 = R_3 + 4T_0$) with Dirichlet boundary on $\partial B_{R_4}$. By unit-speed finite propagation, for $|t| < T_0$ the kernel of $\cos(t\sqrt{\widetilde{H}_{\mathrm{ext},\delta}^\bullet}) - \cos(t\sqrt{\widetilde{H}_{\mathrm{ref},\delta}})$ vanishes outside $B_{R_3 + T_0}$ and coincides inside $B_{R_3 + T_0}$ with the compact-manifold difference on $(B_{R_4} \setminus \overline{\Omega}, \tilde g_\delta)$ versus $(B_{R_4}, \tilde g_\delta)$. By Ivrii's local $t = 0$ wave-trace expansion [Ivr80, Theorem 2.1] (see also [SV97, Theorem 1.6.1]), for any even $\rho \in C_c^\infty((-T_0, T_0))$ with $\rho \equiv 1$ near $0$,
$$-\int_{\mathbb{R}} \rho(t) e^{it\mu}\,\mathcal{W}_\delta^{D/N}(t)\,dt \;=\; \pi\!\left(\frac{d\,\omega_d\,\mathrm{Vol}_{\tilde g_\delta}(\Omega)}{(2\pi)^d}\,\mu^{d-1} \;\pm\; \frac{(d-1)\,\omega_{d-1}\,\mathrm{Area}_{\tilde g_\delta}(\partial\Omega)}{4(2\pi)^{d-1}}\,\mu^{d-2}\right) + O_\delta(\mu^{d-3}).$$
Because $\mathcal{W}_\delta^\bullet \in C^\infty(\mathbb{R} \setminus \{0\})$, replacing $\rho$ by any even $\rho_T \in C_c^\infty((-T, T))$ equal to $1$ near $0$ changes the Fourier transform by $O_{\delta, T}(\mu^{-\infty})$. By the non-trapping cutoff resolvent bound (Lemma 6(1) below) and the Birman-Krein time-delay formula [Rob94, Proposition 2.4], $|d\sigma_\delta^\bullet(\mu^2)/d\mu| \le C_\delta \mu^{d-1}$ for $\mu \ge 1$, so $M(\mu) := \sigma_\delta^\bullet(\mu^2) + \frac{C_\delta}{d}\mu^d$ is monotone non-decreasing. Applying the Hörmander-Levitan-Safarov-Vassiliev Fourier-Tauberian theorem [SV97, Theorem B.2.1] to $M(\mu)$, subtracting $\frac{C_\delta}{d}\mu^d$, letting $T \to \infty$, and substituting $\mu = \tilde k = e^{\phi_\infty} k$ (using the exact rescaling cancellation of Section 2.2) proves Part (3). $\square$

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

## Curved-metric Ralston Gaussian beams and coherent-state action {#sec.beams}

Let $\{\phi_z\}_{z \in T^* S^{d-1}} \subset L^2(S^{d-1})$ be the coherent-state frame of Gell-Redman and Ingremeau [GRI19] at frequency $\tilde k = e^{\phi_\infty(\delta)} k$, resolving $\mathrm{Tr}(A) = c_{\tilde k}\int_{T^* S^{d-1}} \langle \phi_z, A\phi_z\rangle\,dz$ with $c_{\tilde k} = (\frac{\tilde k}{2\pi})^{d-1}(1 + O(\tilde k^{-1}))$. The following lemma quantifies the action of $S_{\mathrm{rel},\delta}^\bullet(\tilde k)$ on $\phi_z$ across both the deep exterior and the non-periodic interior core.

```{=latex}
\begin{lemma}[Microlocal Action of $S_{\mathrm{rel},\delta}^\bullet(\tilde k)$ on Coherent States]\label{lem:6}
```

Fix $\delta \in (0, \delta_0)$, $\bullet \in \{D, N\}$, and $N \in \{2, 3, 4\}$.

1. (Uniform non-trapping cutoff resolvent bounds.) For every $\chi \in C_c^\infty(\mathbb{R}^d)$, there exist $C_\delta(\chi) > 0$ and $\tilde k_1(\delta) > 0$ such that for all $\tilde k \ge \tilde k_1(\delta)$,
   $$\|\chi R_{\mathrm{ref},\delta}(\tilde k^2 + i0)\chi\|_{L^2 \to L^2} + \|\chi R_{\mathrm{ext},\delta}^\bullet(\tilde k^2 + i0)\chi\|_{L^2 \to L^2} \;\le\; C_\delta \tilde k^{-1},$$
   $$\|\chi R_{\mathrm{ref},\delta}(\tilde k^2 + i0)\chi\|_{L^2 \to H^1} + \|\chi R_{\mathrm{ext},\delta}^\bullet(\tilde k^2 + i0)\chi\|_{L^2 \to H^1} \;\le\; C_\delta.$$
2. (Deep-exterior rapid decay.) Fix $\varepsilon > 0$ and set $G_{\varepsilon,\delta} := \{z \in T^* S^{d-1} : \mathrm{dist}(z, \partial\mathcal{I}_\delta) < \varepsilon\}$ and $\mathcal{E}_{\varepsilon,\delta} := (T^* S^{d-1} \setminus \mathcal{I}_\delta) \setminus G_{\varepsilon,\delta}$. For every $M \ge 1$, there exists $C_{M,\varepsilon,\delta} > 0$ such that for all $z \in \mathcal{E}_{\varepsilon,\delta}$ and all $\tilde k \ge \tilde k_1(\delta)$,
   $$\big\|\big(S_{\mathrm{rel},\delta}^\bullet(\tilde k) - I\big)\phi_z\big\|_{L^2(S^{d-1})} \;\le\; C_{M,\varepsilon,\delta}\,\tilde k^{-M}(1 + |\eta|)^{-M}.$$
3. (Curved-metric Ralston Gaussian beams and $m$-step off-diagonal decay.) Let $\mathcal{P}'_{p,\delta} := \{z \in \mathcal{U}_{\mathrm{good},\delta}^{(N)} : \kappa_{\mathrm{rel},\delta}^p(z) = z\} = \Psi_\delta^{-1}(\mathrm{Fix}(\beta^p) \cap \mathcal{B}_-^{\mathrm{good},\delta,N})$. For every compact subset $K \subset \mathcal{U}_{\mathrm{good},\delta}^{(N)} \setminus \bigcup_{p=1}^N \mathcal{P}'_{p,\delta}$, there exist $\tilde k_0(K, \delta) \ge \tilde k_1(\delta)$ and $C_{K,\delta} > 0$ such that for all $\tilde k \ge \tilde k_0(K, \delta)$, all $z \in K$, and all $1 \le m \le N$,
   $$S_{\mathrm{rel},\delta}^\bullet(\tilde k)^m \phi_z \;=\; \psi_z^{(m)} + O_{K,\delta}(\tilde k^{-2}) \quad \text{in } L^2(S^{d-1}), \qquad \big|\langle \phi_z, S_{\mathrm{rel},\delta}^\bullet(\tilde k)^m \phi_z\rangle\big| \;\le\; C_{K,\delta}\,\tilde k^{-2},$$
   where $\psi_z^{(m)}$ is a squeezed complex-phase Gaussian beam centered at $\kappa_{\mathrm{rel},\delta}^m(z)$ with positive-definite imaginary Hessian $\mathrm{Im} M_m(z) \ge c_{K,\delta} I > 0$.

```{=latex}
\end{lemma}
```

<!-- statement
id: lem-6
label: PROVED
-->

*Proof of Lemma 6.* *(1)* Since $(\mathbb{R}^d, \tilde g_\delta)$ and $(\overline{\Omega^c}, \tilde g_\delta)$ are smooth and uniformly non-trapping (Lemma 2), Vainberg's high-frequency non-trapping estimate [Vai75] combined with Melrose-Sjöstrand propagation of singularities [MS78, MS82] (see also [MRS77, BSW16, LSW21]) yields $\|\chi R\chi\|_{L^2 \to L^2} \le C_\delta \tilde k^{-1}$; integration by parts $\|\nabla(\chi u)\|_{\tilde g_\delta}^2 = \mathrm{Re}\langle (-\Delta_{\tilde g_\delta} - \tilde k^2)(\chi u), \chi u\rangle + \tilde k^2 \|\chi u\|^2$ gives the $L^2 \to H^1$ bound $C_\delta$.

*(2)* Split $\mathcal{E}_{\varepsilon,\delta}$ into $|\eta| > R_3 + 1$ and $|\eta| \le R_3 + 1$. For $|\eta| > R_3 + 1$, the incoming Euclidean line misses $B_{R_3} \supset \mathrm{supp}(\tilde g_\delta - g_0) \cup \overline{\Omega}$ by at least $|\eta| - R_3 \ge 1$, so non-stationary phase on $v_z^{\mathrm{inc}} = F_0(\tilde k)^*\phi_z$ gives $\|v_z^{\mathrm{inc}}\|_{C^s(B_{R_3})} \le C_{M,s,\delta} \tilde k^{-M}(1 + |\eta|)^{-M}$; applying Part (1) and $\|F_0(\tilde k)\chi_0\|_{L^2 \to L^2(S^{d-1})} \le C \tilde k^{-1/2}$ bounds $\|(S_{\mathrm{ext},\delta}^\bullet - S_{\mathrm{ref},\delta})\phi_z\| \le 2 C_{M,\delta}\tilde k^{-M}(1 + |\eta|)^{-M}$, and left-multiplying by the unitary $S_{\mathrm{ref},\delta}^*$ finishes the far region. On the compact near-exterior region $|\eta| \le R_3 + 1$, $z \in \mathcal{E}_{\varepsilon,\delta}$, the reference geodesic $\gamma_z^{\mathrm{ref}}$ misses $\overline{\Omega}$ by a uniform distance $\ge c(\varepsilon, \delta) > 0$. Constructing an arbitrary-order curved-metric Ralston Gaussian beam [Ral82] along $\gamma_z^{\mathrm{ref}}$ on $(\mathbb{R}^d, \tilde g_\delta)$ and correcting its $O(\tilde k^{-\infty})$ residual via Part (1) for $R_{\mathrm{ref},\delta}$ shows that $u_z^{\mathrm{ref}} = \widetilde{F}_1^-(\tilde k)^*\phi_z$ satisfies $\|u_z^{\mathrm{ref}}\|_{H^s(\partial\Omega)} + \|\partial_{\tilde\nu} u_z^{\mathrm{ref}}\|_{H^s(\partial\Omega)} \le C_{M,s,\varepsilon,\delta}\tilde k^{-M}$ for every $M, s \ge 0$. Lifting the boundary trace of $w_z := u_z^{\mathrm{ext}} - u_z^{\mathrm{ref}}$ smoothly into $B_{R_3} \cap \Omega^c$, applying Part (1) for $R_{\mathrm{ext},\delta}^\bullet$, and extracting the outgoing far-field pattern proves (2).

*(3)* Put $K' := \bigcup_{j=0}^{N-1} \kappa_{\mathrm{rel},\delta}^j(K) \subset \mathcal{U}_{\mathrm{good},\delta}^{(1)}$ (compact). We propagate any squeezed Gaussian beam $\psi_z$ centered at $z \in K'$ ($\mathrm{Im} M(z) \ge c I > 0$) through $S_{\mathrm{rel},\delta}^\bullet(\tilde k) = S_{\mathrm{ref},\delta}(\tilde k)^* S_{\mathrm{ext},\delta}^\bullet(\tilde k)$ at beam order $N_{\mathrm{beam}} = 4$ in two finite-time non-trapping steps. First, propagate the incoming beam along $\gamma_z^{\mathrm{ref}}$ in $(\mathbb{R}^d, \tilde g_\delta)$ as an order-4 curved-metric Ralston beam [Ral82]; in Fermi coordinates along $\gamma$, the matrix Riccati ODE $\dot M + M^2 + R_{\tilde g_\delta}(\dot\gamma) = 0$ preserves $\{\mathrm{Im} M > 0\}$ globally (zero caustics, zero Maslov jump). At the transverse hit $y_1(z) \in \partial\Omega$ (where $\tilde g_\delta \equiv e^{-2\phi_\infty} g_0$ to infinite order), reflect the beam to tangential order $2 N_{\mathrm{beam}} + 2 = 10$ to cancel the Dirichlet ($a_0^{\mathrm{ref}} = -a_0^{\mathrm{inc}}$) or Neumann ($a_0^{\mathrm{ref}} = +a_0^{\mathrm{inc}}$) boundary condition to $O(\tilde k^{1/2 - N_{\mathrm{beam}}})$ in $H^{3/2}(\partial\Omega)$ (Dirichlet) or $H^{1/2}(\partial\Omega)$ (Neumann), preserving $\mathrm{Im} M_{\mathrm{ref}} > 0$, and propagate the reflected beam along the escaping exterior geodesic $\gamma_z^{\mathrm{out}}$ out of $B_{R_3}$. Correcting the $O(\tilde k^{-4})$ interior and $O(\tilde k^{-7/2})$ boundary residuals via Part (1) for $R_{\mathrm{ext},\delta}^\bullet$ yields $S_{\mathrm{ext},\delta}^\bullet(\tilde k)\psi_z = \psi_{z,\mathrm{out}} + O_{K',\delta}(\tilde k^{-2})$, centered at $z_{\mathrm{out}} = \kappa_{\mathrm{ext},\delta}(z)$. Second, because $-\Delta_{\tilde g_\delta}$ has real coefficients, scattering reciprocity [Yaf92, Section 2.8; Mel95, Section 1.5] gives $S_{\mathrm{ref},\delta}(\tilde k)^* = \mathcal{A}\mathcal{C}\, S_{\mathrm{ref},\delta}(\tilde k)\,\mathcal{C}\mathcal{A}$ (complex conjugation $\mathcal{C}$ and antipodal reflection $\mathcal{A}$). Applying $\mathcal{C}\mathcal{A}$ preserves $\mathrm{Im} M > 0$; propagating forward through the boundaryless non-trapping manifold $(\mathbb{R}^d, \tilde g_\delta)$ along the reversed reference geodesic (which retraces $\gamma_z^{\mathrm{out}}$, crosses straight through $\Omega$ along $(y_1, y_-)$, and exits $B_{R_3}$ in time $\le 2R_3$ with zero boundary conditions), correcting the $O(\tilde k^{-4})$ residual via Part (1) for $R_{\mathrm{ref},\delta}$, and applying $\mathcal{A}\mathcal{C}$ yields $S_{\mathrm{rel},\delta}^\bullet(\tilde k)\psi_z = \psi_z^{(1)} + O_{K',\delta}(\tilde k^{-2})$, centered at $\kappa_{\mathrm{ref},\delta}^{-1}(z_{\mathrm{out}}) = \kappa_{\mathrm{rel},\delta}(z)$. Iterating $m$ times ($1 \le m \le N$) by unitarity gives $S_{\mathrm{rel},\delta}^\bullet(\tilde k)^m \phi_z = \psi_z^{(m)} + O_{K,\delta}(\tilde k^{-2})$. Since $K$ is compact and disjoint from $\bigcup_{p=1}^N \mathcal{P}'_{p,\delta}$, $\mathrm{dist}(z, \kappa_{\mathrm{rel},\delta}^m(z)) \ge \delta_K > 0$ uniformly on $K$, so non-stationary phase gives $|\langle \phi_z, \psi_z^{(m)}\rangle| = O_{K,\delta}(\tilde k^{-\infty})$ and hence $|\langle \phi_z, S_{\mathrm{rel},\delta}^\bullet(\tilde k)^m \phi_z\rangle| \le C_{K,\delta}\tilde k^{-2}$. $\square$

## Trace-norm frame control and the microlocal trace lower bound {#sec.trace}

Before integrating $\langle \phi_z, Q_{\bullet,\delta}(\tilde k)\phi_z\rangle$ over $T^* S^{d-1}$, we verify that the $O(\tilde k^{-1})$ normalization error in $c_{\tilde k}$ is strictly $o_\delta(k^{d-1})$.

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

*Proof of Lemma 7.* For any unitary $U$ with eigenphases $e^{i\theta_j}$, $\|U - I\|_{\mathfrak{S}_1} = \sum_j 2|\sin(\theta_j/2)| \le \sum_j |\theta_j|$. By Lemma 4(1) (extended to all $k > 0$ by $\mathfrak{S}_1$-continuity), $\theta_j^{\mathrm{rel},D} \in (-2\pi, 0)$ and $\theta_j^{\mathrm{rel},N} \in (0, 2\pi)$, giving
$$\|S_{\mathrm{rel},\delta}^D(\tilde k) - I\|_{\mathfrak{S}_1} \le 2\pi\big(s_{\mathrm{ext},\delta}^D(\tilde k^2) - s_{\mathrm{ref},\delta}(\tilde k^2) - N_D(\Omega, k^2)\big),$$
$$\|S_{\mathrm{rel},\delta}^N(\tilde k) - I\|_{\mathfrak{S}_1} \le 2\pi\big(N_N(\Omega, k^2) - (s_{\mathrm{ext},\delta}^N(\tilde k^2) - s_{\mathrm{ref},\delta}(\tilde k^2))\big).$$
By Lemma 4(3) and Seeley's unconditional sharp Weyl bound $N_{D/N}(\Omega, k^2) = W_d(\Omega, k^2) + O_\Omega(k^{d-1})$ [See80], both right-hand sides are $O_\delta(k^{d-1})$. Since $P_N(0) = 0$ gives the explicit operator expansions
$$Q_{D,\delta}(\tilde k) = -\sum_{p=1}^N \mathrm{Re}_{\mathrm{op}}\!\Big((a_p - i b_p)\big(S_{\mathrm{rel},\delta}^D(\tilde k)^p - I\big)\Big), \qquad Q_{N,\delta}(\tilde k) = -\sum_{p=1}^N \mathrm{Re}_{\mathrm{op}}\!\Big((a_p + i b_p)\big(S_{\mathrm{rel},\delta}^N(\tilde k)^p - I\big)\Big)$$
(where the opposite signs of $i b_p$ reflect $P_N(-\Theta/(2\pi))$ for Dirichlet versus $P_N(+\Theta/(2\pi))$ for Neumann) and $\|S^p - I\|_{\mathfrak{S}_1} \le p\|S - I\|_{\mathfrak{S}_1}$, we obtain $\|Q_{\bullet,\delta}(\tilde k)\|_{\mathfrak{S}_1} = O_\delta(k^{d-1})$, so $O(\tilde k^{-1})|\mathrm{Tr}(Q_{\bullet,\delta})| \le O(\tilde k^{-1})\|Q_{\bullet,\delta}\|_{\mathfrak{S}_1} = O_\delta(k^{d-2})$. $\square$

Combining Lemmas 5, 6, and 7 yields the fixed-$\delta$ microlocal trace lower bound for both pure positive and signed minorants.

```{=latex}
\begin{lemma}[Microlocal Trace Lower Bound at Fixed $\delta > 0$]\label{lem:8}
```

Fix $\delta \in (0, \delta_0)$, $\bullet \in \{D, N\}$, and $N \in \{2, 3, 4\}$. Assume that the interior Euclidean billiard map $\beta$ of $\Omega$ satisfies $\mu_{\mathrm{Sant}}(\mathrm{Fix}(\beta^p)) = 0$ for all $1 \le p \le N$. Let $P_N(x) = \mu_0 - \sum_{p=1}^N (a_p \cos 2\pi p x + b_p \sin 2\pi p x)$ satisfy $P_N(0) = 0$, $P_N(x) \le \{x\}$ on $[0, 1)$, and $P_N(x) \ge -m$ everywhere ($m \ge 0$). Then:

1. (Zero-error positive-operator path, $m = 0$.) If $P_N(x) \ge 0$ everywhere (so $Q_{\bullet,\delta}(\tilde k) \ge 0$), then without invoking Lemma 6(2),
   $$\liminf_{k\to\infty} \frac{\mathrm{Tr}\big(Q_{\bullet,\delta}(\tilde k)\big)}{4 B_d(\Omega, k^2)} \;\ge\; \mu_0 \big(1 - (N + 1)\,\eta_d(\delta)\big).$$
2. (General signed minorant path, $m > 0$.) Using Lemma 6(2) on the deep exterior $\mathcal{E}_{\varepsilon,\delta}$,
   $$\liminf_{k\to\infty} \frac{\mathrm{Tr}\big(Q_{\bullet,\delta}(\tilde k)\big)}{4 B_d(\Omega, k^2)} \;\ge\; \mu_0 - (\mu_0 + m)(N + 1)\,\eta_d(\delta).$$

```{=latex}
\end{lemma}
```

<!-- statement
id: lem-8
label: PROVED
-->

*Proof.* Fix $\varepsilon > 0$. By Lemma 5(3) and the interior null-measure hypothesis, $\bigcup_{p=1}^N \mathcal{P}'_{p,\delta}$ has Liouville measure zero in $\mathcal{U}_{\mathrm{good},\delta}^{(N)}$. Choose a compact subset $K_{\delta,\varepsilon} \subset \mathcal{U}_{\mathrm{good},\delta}^{(N)} \setminus (\bigcup_{p=1}^N \mathcal{P}'_{p,\delta} \cup G_{\varepsilon,\delta})$ with $\mathrm{Vol}_{2d-2}((\mathcal{U}_{\mathrm{good},\delta}^{(N)} \setminus G_{\varepsilon,\delta}) \setminus K_{\delta,\varepsilon}) < \varepsilon\,\omega_{d-1}\mathrm{Area}_{\tilde g_\delta}(\partial\Omega)$, and put $R_{\delta,\varepsilon} := (\mathcal{I}_\delta \setminus G_{\varepsilon,\delta}) \setminus K_{\delta,\varepsilon}$.

In Case 1 ($m = 0$, $Q_{\bullet,\delta}(\tilde k) \ge 0$), positivity yields $\langle \phi_z, Q_{\bullet,\delta}(\tilde k)\phi_z\rangle \ge 0$ for every $z$, so dropping $\mathcal{E}_{\varepsilon,\delta}$, $G_{\varepsilon,\delta}$, and $R_{\delta,\varepsilon}$ loses nothing: $\mathrm{Tr}(Q_{\bullet,\delta}(\tilde k)) \ge c_{\tilde k}\int_{K_{\delta,\varepsilon}} \langle \phi_z, Q_{\bullet,\delta}(\tilde k)\phi_z\rangle\,dz$. By Lemma 6(3), $\langle \phi_z, Q_{\bullet,\delta}(\tilde k)\phi_z\rangle = \mu_0 - O_{K_{\delta,\varepsilon},\delta}(\tilde k^{-2})$ uniformly on $K_{\delta,\varepsilon}$. Using the exact rescaling identity $c_{\tilde k}\,\omega_{d-1}\mathrm{Area}_{\tilde g_\delta}(\partial\Omega) = 4 B_d(\Omega, k^2)(1 + O_\delta(k^{-1}))$, taking first $\liminf_{k\to\infty}$ at fixed $(\delta, \varepsilon)$ and then $\varepsilon \downarrow 0$ (noting $\mathrm{Vol}(G_{\varepsilon,\delta}) \to 0$ since $\partial\mathcal{I}_\delta$ has measure zero, and applying Lemma 5(4)) proves Part (1).

In Case 2 ($m > 0$), partition $T^* S^{d-1} = K_{\delta,\varepsilon} \sqcup R_{\delta,\varepsilon} \sqcup G_{\varepsilon,\delta} \sqcup \mathcal{E}_{\varepsilon,\delta}$. By Lemma 7, replacing $c_{\tilde k}$ by $(\frac{\tilde k}{2\pi})^{d-1}$ incurs $o_\delta(k^{d-1})$. On $K_{\delta,\varepsilon}$, Lemma 6(3) gives $\langle \phi_z, Q_{\bullet,\delta}\phi_z\rangle \ge \mu_0 - O_{K_{\delta,\varepsilon},\delta}(\tilde k^{-2})$; on $R_{\delta,\varepsilon} \subset \mathcal{I}_\delta$, $P_N \ge -m$ gives $\langle \phi_z, Q_{\bullet,\delta}\phi_z\rangle \ge -m$; on $G_{\varepsilon,\delta}$, $\|Q_{\bullet,\delta}\| \le 1 + m$ gives $\ge -(1 + m)$; and on $\mathcal{E}_{\varepsilon,\delta}$, Lemma 6(2) with $M = 2d + 2$ yields an integral of size $O_{\varepsilon,\delta}(\tilde k^{-(d+3)}) = o_{\varepsilon,\delta}(k^{d-1})$. Dividing by $4 B_d(\Omega, k^2)$, taking first $\liminf_{k\to\infty}$ at fixed $(\delta, \varepsilon)$ and then $\varepsilon \downarrow 0$ at fixed $\delta$ (using $\mathrm{Vol}(\mathcal{I}_\delta) \le \omega_{d-1}\mathrm{Area}_{\tilde g_\delta}(\partial\Omega)$, so $\limsup_{\varepsilon\downarrow 0} \mathrm{Vol}(R_{\delta,\varepsilon})/(\omega_{d-1}\mathrm{Area}_{\tilde g_\delta}(\partial\Omega)) \le (N + 1)\eta_d(\delta)$) gives $\mu_0(1 - (N + 1)\eta_d(\delta)) - m(N + 1)\eta_d(\delta) = \mu_0 - (\mu_0 + m)(N + 1)\eta_d(\delta)$. $\square$

# Explicit Three-Limit Assembly and Proofs of Theorems 1, 2, and Corollary 1 {#sec.assembly}

## Certified minorants {#sec.minorants}

We employ four explicit 1-periodic trigonometric minorants $P_N(x) \le \{x\}$ on $[0, 1)$ normalized by $P_N(0) = 0$:

- *Pure positive degree-2 rational minorant $P_2^+ \ge 0$ [Per26f]:*
  $$P_2^+(x) := (1 - \cos 2\pi x)\!\left(\frac{9}{25} + \frac{1}{8}\cos 2\pi x - \frac{3}{25}\sin 2\pi x\right), \qquad \mu_0 = \frac{119}{400},\quad m = 0,\quad 4\mu_0 - 1 = \frac{19}{100}.$$
- *Pure positive degree-3 rational minorant $P_3^{+,\mathrm{rat}} \ge 0$ [Per26g]:*
  $$P_3^{+,\mathrm{rat}}(x) := (1 - \cos 2\pi x)\!\left(\frac{12}{25} + \frac{7}{25}\cos 2\pi x + \frac{1}{25}\cos 4\pi x - \frac{23}{100}\sin 2\pi x - \frac{9}{100}\sin 4\pi x\right), \qquad \mu_0 = \frac{17}{50},\quad m = 0,\quad 4\mu_0 - 1 = \frac{9}{25}.$$
- *Extremal Vaaler minorants $P_N^{\mathrm{V}}$ [Vaa85, Theorem 18] for $N = 2, 3, 4$:*
  $$P_N^{\mathrm{V}}(x) := \sum_{p=1}^N \frac{1}{N+1}\!\left(1 - \frac{p}{N+1}\right)(1 - \cos 2\pi p x) - \sum_{p=1}^N \frac{1}{\pi p}\hat J\!\left(\frac{p}{N+1}\right)\sin(2\pi p x), \qquad \hat J(u) := \pi u(1 - u)\cot(\pi u) + u,$$
  with exact means $\mu_0 = \frac{N}{2(N + 1)}$, bounded floors $m_N := \sup_{x \in [0, 1)} (-P_N^{\mathrm{V}}(x)) < \frac{1}{10}$ (specifically $m_2 < 0.071$, $m_3 \le \frac{9}{100}$, $m_4 < 0.096$), and exact boundary surpluses $4\mu_0 - 1 = \frac{N - 1}{N + 1} \in \{\frac{1}{3}, \frac{1}{2}, \frac{3}{5}\}$.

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

*(3) Flat-Space Zero-Periodic-Orbit Method Ceiling and Sharpened Threshold.* Recall from [Per26g] that in flat Euclidean space, splitting the shadow set $\mathcal{I} = \mathcal{I}_1 \sqcup (\mathcal{I} \setminus \mathcal{I}_1)$ and applying unitary amplitude bounds on harmonics $p > 2$ (plus $p = 2$ on the multi-bounce set $\mathcal{I} \setminus \mathcal{I}_1$, where $P_N \ge -m$) yields the flat-space lower bounds
$$L_2(\Omega; P_N) \;\ge\; c_2 \rho^{(2)}(\Omega) \quad (\text{single-tier}), \qquad L_2(\Omega; P_N) \;\ge\; c_2 \rho^{(1)}(\Omega) - (c_2 - c_1 + m)\big(\rho(\Omega) - \rho^{(1)}(\Omega)\big) \quad (\text{tiered single-bounce}),$$
where strict asymptotic Pólya requires $L_2(\Omega; P_N) > \frac{1}{4}$. At $J = 2$, Part (1) enforces $c_2 \le \frac{1}{3}$ and $c_1 = c_2 - r_2 \le \frac{1}{4}$ for every minorant of arbitrary degree $N \ge 2$. Consequently, single-tier flat-space bounds $c_2 \rho^{(2)} > \frac{1}{4}$ require $\rho^{(2)}(\Omega) > \frac{3}{4}$. Under Santaló conservation $\rho - \rho^{(1)} \le \frac{1 - \rho^{(1)}}{2}$ and $m \ge 0$, tiered single-bounce flat-space bounds satisfy for all $\rho^{(1)} \in [\frac{1}{3}, 1]$:
$$c_2 \rho^{(1)} - \frac{c_2 - c_1 + m}{2}\big(1 - \rho^{(1)}\big) \;\le\; \frac{3\rho^{(1)} - 1}{2}\, c_2 + \frac{1 - \rho^{(1)}}{2}\, c_1 \;\le\; \frac{3\rho^{(1)} - 1}{6} + \frac{1 - \rho^{(1)}}{8} \;=\; \frac{3}{8}\rho^{(1)} - \frac{1}{24},$$
which exceeds $\frac{1}{4}$ if and only if $\rho^{(1)}(\Omega) > \frac{7}{9}$ (without Santaló conservation, $(2\rho^{(1)} - 1)c_2 + (1 - \rho^{(1)})c_1 \le \frac{5}{12}\rho^{(1)} - \frac{1}{12} > \frac{1}{4} \iff \rho^{(1)}(\Omega) > \frac{4}{5}$). Finally, substituting Part (2) into the small-floor rational minorant $P_2^{\mathrm{fl,rat}}$ of [Per26g] ($\mu_0 = 41/125$, $r_2 = 13/125$, $m = 18/625$, so $c_2 - c_1 + m = r_2 + m$) yields
$$L_2(\Omega; P_2^{\mathrm{fl,rat}}) \;\ge\; \frac{41}{125}\rho^{(1)} - \frac{1}{2}\!\left(\frac{13}{125} + \frac{18}{625}\right)\!\big(1 - \rho^{(1)}\big) \;=\; \frac{493}{1250}\rho^{(1)} - \frac{83}{1250},$$
which exceeds $\frac{1}{4}$ precisely for $\rho^{(1)}(\Omega) > \frac{791}{986} \approx 0.802231$, strictly tightening the flat-space threshold $\frac{319}{384} \approx 0.830729$ of [Per26g]. $\square$

Figure 2 contrasts this flat-space $7/9$ method ceiling against the certified escape bounds of our two deeply indented star benchmarks and illustrates how the conformal exterior metric drives $1 - \eta_d(\delta)$ rapidly above $7/9$ and to $1$ as $\delta \downarrow 0^+$.

\begin{figure}[H]
\centering
\includegraphics[width=0.86\linewidth]{figures/fig2_ceiling_vs_conformal.pdf}
\caption{Flat-space unitarity ceiling versus conformal collar escape scaling. (a) Both certified benchmark stars (3D 8-band star, $\rho^{(1)}_{\mathrm{flat}} \le 0.7205$; 2D 5-lobe star, $\rho^{(1)}_{\mathrm{flat}} \le 0.7697$) lie strictly below the $J = 2$ ceiling $7/9 \approx 0.7778$, which sits below the Santaló threshold $791/986 \approx 0.8022$ and prior bound $319/384 \approx 0.8307$ [Per26g]. (b) Under $\tilde g_\delta$, the certified Lemma 3 bound $1 - \eta_d(\delta)$ climbs swiftly above $7/9$ toward $1 - O_\Omega(\delta)$, reaching $0.9993$ (2D) and $0.9926$ (3D) at $\delta = 10^{-8}$.}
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

As Table 1 and Figure 3 demonstrate, doubling $\phi_\infty$ from $0.50$ to $1.00$ in $d = 2$ (Cases C1 and C2) quadruples $s_{\mathrm{ref}}(\tilde k^2)$ from $285.41$ to $1132.43$, and raising $\phi_\infty$ from $0.40$ to $0.70$ in $d = 4$ (Cases C7 and C8) more than quadruples $s_{\mathrm{ref}}$ from $6468.11$ to $28630.64$, yet the exterior conformal volume cancels identically in $s_{\mathrm{ext}}^{D/N} - s_{\mathrm{ref}}$ while exact relative inside-outside duality holds to $2.13 \times 10^{-14}$ through $2.73 \times 10^{-12}$ (roughly $3.6 \times 10^{-17}$ relative to $s_{\mathrm{ref}} = 74{,}839.12$).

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
| 2D 5-lobe star ($\varepsilon = 9/20$) | 0.769715 ($< 7/9$) | 0.199147 | 4488.74 | 256.48 | 0.999342 |
| 3D 8-band star ($\varepsilon = 13/20$) | 0.720510 ($< 7/9$) | 0.150191 | 50282.43 | 861.54 | 0.992578 |

: Certified flat-space $7/9$ wall failure (direct interval ray-marching) and conformal foliation, Morawetz, artificial convexity ($\dot w \ge 1$), and Lemma 3 escape bounds from the standalone zero-libm, zero-FMA C99 interval certifier (`libc.so.6` only, `-O0 == -O2`) on $R(\theta) = 1 + \frac{9}{20}\cos(5\theta)$ (2D) and $R(\theta) = 1 + \frac{13}{20} T_8(\cos\theta)$ (3D).

Part II of the same zero-`libm` C99 binary rigorously certifies $P_2^+ \ge 0$, $P_2^{\mathrm{fl,rat}} \ge -18/625$, $P_3^{+,\mathrm{rat}} \ge 0$, strict positive sawtooth gaps across $[0, 1)$, and the $J = 2$ ceiling and Santaló ordering $7/9 < 791/986 < 319/384$. Figure 4 visualizes the 3D smooth axisymmetric 8-band star $R(\theta) = 1 + \frac{13}{20} T_8(\cos\theta)$ ($C^\infty$ at both poles because $T_8(\cos\theta)$ is an even polynomial in $\cos\theta$), displaying its certified flat-space valley re-hits against its escaping conformal geodesics and strict star-shapedness $x \cdot \nu(x) \ge 0.0570 > 0$.

\begin{figure}[H]
\centering
\includegraphics[width=0.98\linewidth]{figures/fig4_3d_star_escape.pdf}
\caption{Certified 3D smooth axisymmetric 8-band star $R(\theta) = 1 + \frac{13}{20} T_8(\cos\theta)$ ($\varepsilon = 0.65$, smooth at both poles). (a) Meridional cross-section in the $(\rho, z)$-plane contrasting flat Euclidean rays launched from petal flanks that slam into adjacent petals (crimson chords with cross markers, certifying $\rho^{(1)}_{\mathrm{flat}} \le 0.7205 < 7/9$) with the exact same launch rays under $\tilde g_\delta$ bending smoothly out through the gaps with zero re-hits (teal curves, certifying $1 - \eta_3(10^{-8}) \ge 0.9926$). (b) Polar radius $R(\theta)$ and outward support function $x \cdot \nu(x)$ over $\theta \in [0^\circ, 90^\circ]$, confirming strict star-shapedness with certified global minimum $x \cdot \nu(x) \ge 0.0570 > 0$.}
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

By deforming the exterior metric via a compactly supported smooth conformal factor $\tilde g_\delta = e^{2(\phi_\delta - \phi_\infty)} g_0$ while keeping $\overline{\Omega}$ flat up to a constant rescaling, we have established unconditional two-term asymptotic Dirichlet and Neumann Pólya inequalities ($\mp \frac{1}{3} B_d$ with zero periodic-orbit theorems, $\mp \frac{1}{2} B_d$ in all $d \ge 2$ via [Vor94], and $\mp \frac{3}{5} B_2$ in $d = 2$ via [GK12]) for every bounded smooth strictly star-shaped domain in every dimension $d \ge 2$, together with a multiply-connected smooth Neumann corollary. The sharp Hard Degree-$J$ Unitarity Ceiling and exact Santaló bounce-count inequality show that flat-space trigonometric-minorant proofs with no periodic-orbit input are restricted to $\rho^{(1)} > 7/9$, clarifying why artificial convexity via conformal exterior metrics unlocks deeply indented star-shaped domains. All spectral inequalities remain strictly asymptotic ($k \ge K_0(\Omega)$ non-effective), and non-star-shaped domains with trapped exterior cavities lie outside the global radial foliation mechanism used here.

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

[FLPS23] N. Filonov, M. Levitin, I. Polterovich, D. A. Sher, "Pólya's conjecture for Euclidean balls", Invent. Math. 234 (2023), 129-169. https://doi.org/10.1007/s00222-023-01198-1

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

[See80] R. Seeley, "An estimate near the boundary for the spectral function of the Laplace operator", Amer. J. Math. 102 (1980), 869-902. https://doi.org/10.2307/2374196

[Sim78] B. Simon, "A canonical decomposition for quadratic forms with applications to monotone convergence theorems", J. Funct. Anal. 28 (1978), 377-385. https://doi.org/10.1016/0022-1236(78)90094-0

[SV97] Yu. Safarov, D. Vassiliev, "The Asymptotic Distribution of Eigenvalues of Partial Differential Operators", Translations of Mathematical Monographs 155, AMS, Providence, RI, 1997.

[TW26a] Q. Tang, Z. Wang, "Strict Dirichlet Pólya Inequality for Simply Connected Planar Domains", arXiv:2610.13139 (2026). https://arxiv.org/abs/2610.13139

[TW26b] Q. Tang, Z. Wang, "Strict Neumann Pólya Inequality for Simply Connected Planar Lipschitz Domains", arXiv:2612.14211 (2026). https://arxiv.org/abs/2612.14211

[Vaa85] J. D. Vaaler, "Some extremal functions in Fourier analysis", Bull. Amer. Math. Soc. (N.S.) 12 (1985), 183-216. https://doi.org/10.1090/S0273-0979-1985-15349-2

[Vai75] B. R. Vainberg, "On the short wave asymptotic behaviour of solutions of stationary problems and the asymptotic behaviour as $t \to \infty$ of solutions of non-stationary problems", Russian Math. Surveys 30 (1975), 1-58. https://doi.org/10.1070/RM1975v030n02ABEH001406

[Vor94] Ya. B. Vorobets, "On the measure of the set of periodic points of the billiard", Math. Notes 55 (1994), 455-460. https://doi.org/10.1007/BF02110371

[Yaf92] D. R. Yafaev, "Mathematical Scattering Theory: General Theory", Translations of Mathematical Monographs 105, AMS, Providence, RI, 1992.
