import PolyaStarShapedConformal.OrderedField

/-!
# PolyaStarShapedConformal.ConformalGeometry

Formalizes the algebraic core of the smooth conformal exterior metric
`g_tilde_delta = exp(2*(phi_delta - phi_inf)) * g_0` on smooth strictly
star-shaped domains in any dimension `d >= 2`:

1. Radial foliation derivative `d_s rho >= 1` and Morawetz radial sign `x . grad u > 0`.
2. Global Morawetz escape inequalities:
   - interior flow: `dot E = 1 + f'(u) * (x . grad u) >= 1`,
   - transverse reflection jump: `Delta E = 2 * |xi_- . nu| * (x . nu) > 0`,
   - exterior gliding flow: `dot E = 1 + alpha * (x . nu) >= 1`.
3. Strict geodesic convexity on the convexification shell `[1 + delta, 2]`:
   with `Lambda = (C2 + 1) / c1^2`, `dot w = hess_dir + Lambda * |grad u|^2 >= 1 > 0`.
4. Collar ODE lower bound on `[1, 1 + delta]`:
   if `w(u)^2 >= w(1)^2 - 2 * C2 * e^2 * delta` and `v . nu > C3 * sqrt(delta)`
   where `C3^2 = e^2 * (2 * C2 + 1) / c1^2`, then `w(u)^2 > e^2 * delta > 0`.
5. Exact rescaling invariance of `W_d`, `B_d`, and the coherent-state normalization
   `c_{k_tilde} * Area_{g_tilde}(dOmega) = c_k * |dOmega|` (exact cancellation of
   `exp(+- d * phi_inf)` and `exp(+- (d-1) * phi_inf)`).
6. Exact `O(delta)` Santalo near-grazing collar measure bound via Bernoulli's
   inequality for all `d >= 2` (and exact radical bound for `d = 2`).
-/

namespace PolyaStarShapedConformal

section ConformalGeometryCore

variable {R : Type} [OrderedField R]

/-- Radial foliation slope `eta' * (R1 - R) + 1 >= 1` whenever `eta' >= 0` and `R <= R1`. -/
theorem foliation_drho_ge_one {eta_p R1 R_val : R}
    (heta : (0 : R) ≤ eta_p) (hR : R_val ≤ R1) :
    (1 : R) ≤ eta_p * (R1 - R_val) + 1 := by
  have hdiff : (0 : R) ≤ R1 - R_val := sub_nonneg_of_le hR
  have hprod : (0 : R) ≤ eta_p * (R1 - R_val) := OrderedField.mul_nonneg heta hdiff
  have h1 := add_le_add_right hprod (1 : R)
  rwa [OrderedField.zero_add] at h1

/-- Morawetz radial projection `x . grad u = r / rho_s > 0` whenever `r > 0` and `rho_s >= 1`. -/
theorem foliation_x_dot_grad_u_pos {r rho_s : R}
    (hr : (0 : R) < r) (hrhos : (1 : R) ≤ rho_s) :
    (0 : R) < r / rho_s := by
  exact div_pos hr (lt_of_lt_of_le zero_lt_one hrhos)

/-- Global Morawetz interior rate: `dot E = 1 + f'(u) * (x . grad u) >= 1`. -/
theorem morawetz_interior_rate_ge_one {fp x_grad_u : R}
    (hfp : (0 : R) ≤ fp) (hx : (0 : R) ≤ x_grad_u) :
    (1 : R) ≤ 1 + fp * x_grad_u := by
  have hprod : (0 : R) ≤ fp * x_grad_u := OrderedField.mul_nonneg hfp hx
  have h1 := OrderedField.add_le_add_left (0 : R) (fp * x_grad_u) 1 hprod
  rwa [add_zero] at h1

/-- Transverse boundary reflection Morawetz jump: `2 * |xi_- . nu| * (x . nu) > 0`. -/
theorem morawetz_reflection_jump_pos {abs_in x_nu : R}
    (hin : (0 : R) < abs_in) (hx : (0 : R) < x_nu) :
    (0 : R) < ofNatF 2 * abs_in * x_nu := by
  have h2 : (0 : R) < ofNatF 2 := ofNatF_pos (by decide)
  exact mul_pos (mul_pos h2 hin) hx

/-- Exterior gliding Morawetz rate: `dot E = 1 + alpha * (x . nu) >= 1`. -/
theorem morawetz_gliding_rate_ge_one {alpha x_nu : R}
    (halpha : (0 : R) ≤ alpha) (hx : (0 : R) ≤ x_nu) :
    (1 : R) ≤ 1 + alpha * x_nu :=
  morawetz_interior_rate_ge_one halpha hx

/-- Canonical convexification slope `Lambda = (C2 + 1) / c1^2`. -/
def conformalLambda (c1 C2 : R) : R :=
  (C2 + 1) / (c1 * c1)

/-- Convexification slope is strictly positive when `c1 > 0` and `C2 >= 0`. -/
theorem conformalLambda_pos {c1 C2 : R} (hc1 : (0 : R) < c1) (hC2 : (0 : R) ≤ C2) :
    (0 : R) < conformalLambda c1 C2 := by
  unfold conformalLambda
  exact div_pos (add_pos_of_nonneg_of_pos hC2 zero_lt_one) (mul_pos hc1 hc1)

/-- Exact convexification identity: `Lambda * c1^2 - C2 = 1`. -/
theorem conformalLambda_exact_margin {c1 C2 : R} (hc1 : (0 : R) < c1) :
    conformalLambda c1 C2 * (c1 * c1) - C2 = 1 := by
  unfold conformalLambda
  have hc1sq_ne : c1 * c1 ≠ 0 := ne_zero_of_pos (mul_pos hc1 hc1)
  rw [div_mul_cancel (C2 + 1) (c1 * c1) hc1sq_ne, OrderedField.add_comm C2 1, add_sub_cancel]

/-- Strict geodesic convexity on `[1 + delta, 2]`:
    if `hess_dir >= -C2` and `grad_u_sq >= c1^2`, then
    `dot w = hess_dir + Lambda * grad_u_sq >= 1`. -/
theorem convex_shell_dot_w_ge_one {c1 C2 hess_dir grad_u_sq : R}
    (hc1 : (0 : R) < c1) (hC2 : (0 : R) ≤ C2)
    (hhess : -C2 ≤ hess_dir) (hgrad : c1 * c1 ≤ grad_u_sq) :
    (1 : R) ≤ hess_dir + conformalLambda c1 C2 * grad_u_sq := by
  have hLam_pos : (0 : R) < conformalLambda c1 C2 := conformalLambda_pos hc1 hC2
  have hmul : conformalLambda c1 C2 * (c1 * c1) ≤ conformalLambda c1 C2 * grad_u_sq :=
    mul_le_mul_of_nonneg_left hgrad (le_of_lt hLam_pos)
  have hsum : -C2 + conformalLambda c1 C2 * (c1 * c1) ≤ hess_dir + conformalLambda c1 C2 * grad_u_sq :=
    add_le_add hhess hmul
  have heq : -C2 + conformalLambda c1 C2 * (c1 * c1) = 1 := by
    rw [OrderedField.add_comm, ← sub_eq_add_neg, conformalLambda_exact_margin hc1]
  rwa [heq] at hsum

/-- Radial exterior zone `u >= 2`: if `hess_dir >= 0`, `fp >= 0`, `grad_u_sq >= 0`, then `dot w >= 0`. -/
theorem radial_exterior_dot_w_nonneg {hess_dir fp grad_u_sq : R}
    (hhess : (0 : R) ≤ hess_dir) (hfp : (0 : R) ≤ fp) (hgrad : (0 : R) ≤ grad_u_sq) :
    (0 : R) ≤ hess_dir + fp * grad_u_sq :=
  add_nonneg hhess (OrderedField.mul_nonneg hfp hgrad)

/-- Collar ODE escape bound:
    Let `C3_sq = e_sq * (2 * C2 + 1) / c1^2`. If `w1 >= c1 * v_nu` (with `c1 > 0`, `v_nu > 0`),
    `v_nu^2 > C3_sq * delta`, and the collar ODE gives `w_u_sq >= w1^2 - 2 * C2 * e_sq * delta`,
    then `w_u_sq > e_sq * delta > 0` across the entire collar `[1, 1 + delta]`. -/
theorem collar_ode_escape_strict_pos {c1 C2 e_sq delta v_nu w1 w_u_sq : R}
    (hc1 : (0 : R) < c1) (he : (0 : R) < e_sq) (hd : (0 : R) < delta)
    (hv : (0 : R) < v_nu)
    (hw1 : c1 * v_nu ≤ w1)
    (helev : (e_sq * (ofNatF 2 * C2 + 1) / (c1 * c1)) * delta < v_nu * v_nu)
    (hode : w1 * w1 - ofNatF 2 * C2 * e_sq * delta ≤ w_u_sq) :
    e_sq * delta < w_u_sq ∧ (0 : R) < w_u_sq := by
  have hc1sq_pos : (0 : R) < c1 * c1 := mul_pos hc1 hc1
  have hc1sq_ne : c1 * c1 ≠ 0 := ne_zero_of_pos hc1sq_pos
  have h1 : (c1 * v_nu) * (c1 * v_nu) ≤ w1 * w1 := by
    have hcv_nn : (0 : R) ≤ c1 * v_nu := le_of_lt (mul_pos hc1 hv)
    have hw1_nn : (0 : R) ≤ w1 := OrderedField.le_trans hcv_nn hw1
    exact OrderedField.le_trans (mul_le_mul_of_nonneg_left hw1 hcv_nn) (mul_le_mul_of_nonneg_right hw1 hw1_nn)
  have h2 : (c1 * c1) * (v_nu * v_nu) = (c1 * v_nu) * (c1 * v_nu) := by ac_rfl
  have h3 : (c1 * c1) * ((e_sq * (ofNatF 2 * C2 + 1) / (c1 * c1)) * delta) < (c1 * c1) * (v_nu * v_nu) :=
    mul_lt_mul_of_pos_left helev hc1sq_pos
  have h4 : (c1 * c1) * ((e_sq * (ofNatF 2 * C2 + 1) / (c1 * c1)) * delta)
      = e_sq * (ofNatF 2 * C2 + 1) * delta := by
    rw [← OrderedField.mul_assoc, OrderedField.mul_comm (c1 * c1), div_mul_cancel _ _ hc1sq_ne]
  rw [h4, h2] at h3
  have h5 : e_sq * (ofNatF 2 * C2 + 1) * delta < w1 * w1 := lt_of_lt_of_le h3 h1
  have h6 : e_sq * (ofNatF 2 * C2 + 1) * delta = ofNatF 2 * C2 * e_sq * delta + e_sq * delta := by
    rw [OrderedField.left_distrib, mul_one, right_distrib]
    have hl : e_sq * (ofNatF 2 * C2) * delta = ofNatF 2 * C2 * e_sq * delta := by
      rw [OrderedField.mul_comm e_sq (ofNatF 2 * C2)]
    rw [hl]
  rw [h6] at h5
  have h7 : e_sq * delta < w1 * w1 - ofNatF 2 * C2 * e_sq * delta := by
    have hsub := add_lt_add_right h5 (-(ofNatF 2 * C2 * e_sq * delta))
    rw [OrderedField.add_comm (ofNatF 2 * C2 * e_sq * delta) (e_sq * delta),
        OrderedField.add_assoc, add_right_neg, add_zero, ← sub_eq_add_neg] at hsub
    exact hsub
  have h8 : e_sq * delta < w_u_sq := lt_of_lt_of_le h7 hode
  exact ⟨h8, lt_trans (mul_pos he hd) h8⟩

/-- Exact rescaling cancellation for `W_d` and `B_d` under `g_tilde = s^{-2} g_0` (`s = exp(phi_inf) > 0`):
    `(Vol * s^{-n}) * (s * k)^n = Vol * k^n` for any natural power `n` (both `n = d` and `n = d - 1`). -/
theorem rescaling_exact_cancellation {s Vol k : R} (hs : s ≠ 0) (n : Nat) :
    (Vol / powF s n) * powF (s * k) n = Vol * powF k n := by
  have hsn_ne : powF s n ≠ 0 := by
    induction n with
    | zero => exact fun h => OrderedField.zero_ne_one h.symm
    | succ m ih =>
      rw [powF_succ]
      intro h
      have h1 := congrArg (fun x => x * OrderedField.inv s) h
      rw [OrderedField.mul_assoc, OrderedField.mul_inv_cancel s hs, mul_one, zero_mul] at h1
      exact ih h1
  rw [powF_mul_distrib s k n, div_eq_mul_inv, OrderedField.mul_assoc,
      ← OrderedField.mul_assoc (OrderedField.inv (powF s n)) (powF s n),
      inv_mul_cancel (powF s n) hsn_ne, OrderedField.one_mul]

/-- Bernoulli inequality in any `OrderedField R`: for `0 <= x <= 1` and `m : Nat`,
    `1 - m * x <= (1 - x)^m`. -/
theorem bernoulli_sub_le_powF {x : R} (_hx0 : (0 : R) ≤ x) (hx1 : x ≤ 1) (m : Nat) :
    1 - ofNatF m * x ≤ powF (1 - x) m := by
  induction m with
  | zero =>
    rw [powF_zero, ofNatF_zero, zero_mul, sub_eq_add_neg, neg_zero, add_zero]
    exact OrderedField.le_refl 1
  | succ k ih =>
    rw [powF_succ]
    have h1x : (0 : R) ≤ 1 - x := sub_nonneg_of_le hx1
    have hmul : (1 - ofNatF k * x) * (1 - x) ≤ powF (1 - x) k * (1 - x) :=
      mul_le_mul_of_nonneg_right ih h1x
    have hexp : (1 - ofNatF k * x) * (1 - x) = 1 - ofNatF (k + 1) * x + ofNatF k * (x * x) := by
      rw [right_distrib_sub, OrderedField.one_mul, left_distrib_sub, mul_one,
          OrderedField.mul_assoc (ofNatF k) x x]
      have hsucc : ofNatF (R := R) (k + 1) * x = ofNatF k * x + x := by
        rw [ofNatF_succ, right_distrib, OrderedField.one_mul]
      rw [hsucc]
      simp only [sub_eq_add_neg, neg_add, neg_neg]
      ac_rfl
    have hterm_nn : (0 : R) ≤ ofNatF k * (x * x) :=
      OrderedField.mul_nonneg (ofNatF_nonneg k) (sq_nonneg x)
    have hstep : 1 - ofNatF (k + 1) * x ≤ (1 - ofNatF k * x) * (1 - x) := by
      rw [hexp]
      have h0 := OrderedField.add_le_add_left (0 : R) (ofNatF k * (x * x)) (1 - ofNatF (k + 1) * x) hterm_nn
      rwa [add_zero] at h0
    exact OrderedField.le_trans hstep hmul

/-- Santalo near-grazing collar measure bound for odd dimensions `d = 2*m + 1` (`m >= 1`):
    `1 - (1 - tau^2)^m <= m * tau^2`. -/
theorem collar_measure_odd_dim_bound {tau_sq : R} (h0 : (0 : R) ≤ tau_sq) (h1 : tau_sq ≤ 1) (m : Nat) :
    1 - powF (1 - tau_sq) m ≤ ofNatF m * tau_sq := by
  have hb := bernoulli_sub_le_powF h0 h1 m
  have hneg := neg_le_neg hb
  have hadd := OrderedField.add_le_add_left _ _ (1 : R) hneg
  rw [← sub_eq_add_neg] at hadd
  have hrhs : 1 + -(1 - ofNatF m * tau_sq) = ofNatF m * tau_sq := by
    rw [neg_sub, sub_eq_add_neg, OrderedField.add_comm (ofNatF m * tau_sq),
        ← OrderedField.add_assoc, add_right_neg, OrderedField.zero_add]
  rwa [hrhs] at hadd

/-- Santalo near-grazing collar measure bound for `d = 2`:
    if `r >= 0` satisfies `r^2 = 1 - tau_sq` with `0 <= tau_sq`, then `1 - r <= tau_sq`. -/
theorem collar_measure_dim2_bound {tau_sq r : R}
    (h0 : (0 : R) ≤ tau_sq) (hr0 : (0 : R) ≤ r) (hrsq : r * r = 1 - tau_sq) :
    1 - r ≤ tau_sq := by
  have hident : (1 - r) * (1 + r) = tau_sq := by
    rw [right_distrib_sub, OrderedField.one_mul, OrderedField.left_distrib, mul_one]
    have hdiff : (1 + r) - (r + r * r) = 1 - r * r := by
      simp only [sub_eq_add_neg, neg_add]
      rw [OrderedField.add_assoc 1 r, ← OrderedField.add_assoc r (-r), add_right_neg, OrderedField.zero_add]
    rw [hdiff, hrsq, sub_eq_add_neg, neg_sub, sub_eq_add_neg, OrderedField.add_comm tau_sq (-1),
        ← OrderedField.add_assoc, add_right_neg, OrderedField.zero_add]
  have h1r : (1 : R) ≤ 1 + r := by
    have h0' := OrderedField.add_le_add_left (0 : R) r 1 hr0
    rwa [add_zero] at h0'
  have h1mr_nn : (0 : R) ≤ 1 - r := by
    have hrr : r * r ≤ 1 * 1 := by
      rw [mul_one, hrsq]
      have hneg := neg_le_neg h0
      rw [neg_zero] at hneg
      have hadd := OrderedField.add_le_add_left (-tau_sq) (0 : R) 1 hneg
      rwa [add_zero, ← sub_eq_add_neg] at hadd
    exact sub_nonneg_of_le (le_of_sq_le_sq hr0 (le_of_lt zero_lt_one) hrr)
  have hmul : (1 - r) * 1 ≤ (1 - r) * (1 + r) := mul_le_mul_of_nonneg_left h1r h1mr_nn
  rwa [mul_one, hident] at hmul

end ConformalGeometryCore

end PolyaStarShapedConformal
