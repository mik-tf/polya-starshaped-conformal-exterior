# PolyaStarShapedConformal (Standalone Zero-Mathlib Lean 4 Formalization)

Machine-checks the algebraic, conformal-collar, Morawetz, rescaling, minorant, unitarity-ceiling, Santalo, and constructive three-limit assembly core of `polya-starshaped-conformal-exterior` in Lean `v4.36.0` with zero external library dependencies.

## Reproduce
```bash
lake clean && lake build
lake env lean AxiomsCheck.lean
ulimit -s unlimited && lake env leanchecker PolyaStarShapedConformal
```

## Honest Scope Boundary
Lean 4 machine-checks the abstract `OrderedField` and exact rational algebra of:
- radial foliation (`foliation_drho_ge_one`, `foliation_x_dot_grad_u_pos`),
- Morawetz escape inequalities (interior flow, transverse reflection jump, exterior gliding),
- convexification shell (`dot w >= 1`) and collar ODE escape (`collar_ode_escape_strict_pos`),
- exact rescaling cancellation of `W_d` and `B_d` (`rescaling_exact_cancellation`),
- `O(delta)` Santalo collar measure bounds (`collar_measure_odd_dim_bound`, `collar_measure_dim2_bound`),
- rational minorants (`P_2^+`, `P_2^{fl,rat}`, `P_3^{+,rat}`, Vaaler `P_2^V/P_3^V/P_4^V`),
- Hard Degree-`J` Unitarity Ceiling and flat-space walls (`3/4`, `7/9`),
- Santalo bounce-count conservation (`2*rho - rho^(1) <= 1`, `791/986 < 319/384`),
- constructive `delta -> 0+` limit elimination (`delta_limit_ge`, `delta_limit_le`),
- conditional master assembly for Dirichlet, Neumann, and multiply-connected star-shaped domains,
- concrete `ExactRat.Q` consistency witness.

All analytic PDE, microlocal, spectral-shift, and billiard-dynamics inputs (Theorems 1, 3.2, 3.3, Vaaler [Vaa85], [Vor94], [GK12]) enter as explicit hypotheses proved or cited in `paper.md`.
