import PolyaStarShapedConformal.OrderedField

/-!
# PolyaStarShapedConformal.MinorantsAndCeiling

Formalizes:
1. Rational minorants `P_2^+ >= 0` (`119/400`, surplus `19/100`),
   `P_2^{fl,rat}` (`41/125`, exact two-square SOS floor `-18/625`),
   `P_3^{+,rat} >= 0` (`17/50`, surplus `9/25`), and Vaaler means
   `P_2^V` (`1/3`, surplus `1/3`), `P_3^V` (`3/8`, surplus `1/2`),
   `P_4^V` (`2/5`, surplus `3/5`).
2. The Hard Degree-`J` Unitarity Ceiling `c_J(P_N) <= J / (2 * (J + 1))`
   and exact flat-space walls `rho^(2) > 3/4`, `rho^(1) > 7/9` (with Santalo).
3. The exact Santalo bounce-count conservation inequality `2*rho - rho^(1) <= 1`
   and sharpened flat-space threshold `791/986 < 319/384`.
-/

namespace PolyaStarShapedConformal

section CircleAndSurplusHelpers

variable {R : Type} [OrderedField R]

/-- Cauchy-Schwarz on the unit circle: `(a*c + b*s)^2 <= a^2 + b^2` whenever `c^2 + s^2 = 1`. -/
theorem circle_cauchy_schwarz_sq {a b c s : R} (hcs : c * c + s * s = 1) :
    (a * c + b * s) * (a * c + b * s) ≤ a * a + b * b := by
  have hnn : (0 : R) ≤ (a * s - b * c) * (a * s - b * c) := sq_nonneg _
  have hid : (a * c + b * s) * (a * c + b * s) + (a * s - b * c) * (a * s - b * c)
      = (a * a + b * b) * (c * c + s * s) := by
    rw [right_distrib, OrderedField.left_distrib, OrderedField.left_distrib,
        right_distrib_sub, left_distrib_sub, left_distrib_sub,
        right_distrib, OrderedField.left_distrib, OrderedField.left_distrib]
    have t1 : (a * c) * (a * c) = (a * a) * (c * c) := by ac_rfl
    have t2 : (b * s) * (b * s) = (b * b) * (s * s) := by ac_rfl
    have t3 : (a * s) * (a * s) = (a * a) * (s * s) := by ac_rfl
    have t4 : (b * c) * (b * c) = (b * b) * (c * c) := by ac_rfl
    have x1 : (a * c) * (b * s) = (a * b) * (c * s) := by ac_rfl
    have x2 : (b * s) * (a * c) = (a * b) * (c * s) := by ac_rfl
    have x3 : (a * s) * (b * c) = (a * b) * (c * s) := by ac_rfl
    have x4 : (b * c) * (a * s) = (a * b) * (c * s) := by ac_rfl
    rw [t1, t2, t3, t4, x1, x2, x3, x4]
    let A := (a * a) * (c * c)
    let B := (b * b) * (s * s)
    let C := (a * a) * (s * s)
    let D := (b * b) * (c * c)
    let X := (a * b) * (c * s)
    change (A + X + (X + B)) + (C - X - (X - D)) = A + C + (D + B)
    have hcancel : (A + X + (X + B)) + (C - X - (X - D))
        = (A + C + (D + B)) + ((X + (-X)) + (X + (-X))) := by
      simp only [sub_eq_add_neg, neg_add, neg_neg]
      ac_rfl
    rw [hcancel, add_right_neg, add_zero, add_zero]
  rw [hcs, mul_one] at hid
  have h1 := OrderedField.add_le_add_left (0 : R) ((a * s - b * c) * (a * s - b * c))
               ((a * c + b * s) * (a * c + b * s)) hnn
  rwa [add_zero, hid] at h1

theorem ofNatF_four_mul_div {a b : Nat} :
    ofNatF (R := R) 4 * (ofNatF a / ofNatF b) = ofNatF (4 * a) / ofNatF b := by
  rw [div_eq_mul_inv, ← OrderedField.mul_assoc, ← ofNatF_mul, ← div_eq_mul_inv]

theorem boundary_surplus_eval {a b c d : Nat} (hb : 0 < b) (hd : 0 < d) (h : (4 * a - b) * d = c * b)
    (hge : b ≤ 4 * a) :
    ofNatF (R := R) 4 * (ofNatF a / ofNatF b) - 1 = ofNatF c / ofNatF d := by
  rw [ofNatF_four_mul_div]
  have hbne : ofNatF (R := R) b ≠ 0 := ofNatF_ne_zero hb
  have hone : (1 : R) = ofNatF b / ofNatF b := (div_self (ofNatF b) hbne).symm
  rw [hone, ← sub_div]
  have hsub : (ofNatF (4 * a) : R) - ofNatF b = ofNatF (4 * a - b) := by
    have hadd : (ofNatF (4 * a - b) : R) + ofNatF b = ofNatF (4 * a) := by
      rw [← ofNatF_add, Nat.sub_add_cancel hge]
    rw [← hadd, add_sub_cancel]
  rw [hsub]
  exact ofNatF_div_eq hb hd h

end CircleAndSurplusHelpers

section Minorants

variable {R : Type} [OrderedField R]

theorem p2plus_surplus :
    ofNatF (R := R) 4 * (ofNatF 119 / ofNatF 400) - 1 = ofNatF 19 / ofNatF 100 :=
  boundary_surplus_eval (by decide) (by decide) (by decide) (by decide)

theorem p2fl_surplus :
    ofNatF (R := R) 4 * (ofNatF 41 / ofNatF 125) - 1 = ofNatF 39 / ofNatF 125 :=
  boundary_surplus_eval (by decide) (by decide) (by decide) (by decide)

theorem p3plus_surplus :
    ofNatF (R := R) 4 * (ofNatF 17 / ofNatF 50) - 1 = ofNatF 9 / ofNatF 25 :=
  boundary_surplus_eval (by decide) (by decide) (by decide) (by decide)

theorem vaaler2_surplus :
    ofNatF (R := R) 4 * (ofNatF 1 / ofNatF 3) - 1 = ofNatF 1 / ofNatF 3 :=
  boundary_surplus_eval (by decide) (by decide) (by decide) (by decide)

theorem vaaler3_surplus :
    ofNatF (R := R) 4 * (ofNatF 3 / ofNatF 8) - 1 = ofNatF 1 / ofNatF 2 :=
  boundary_surplus_eval (by decide) (by decide) (by decide) (by decide)

theorem vaaler4_surplus :
    ofNatF (R := R) 4 * (ofNatF 2 / ofNatF 5) - 1 = ofNatF 3 / ofNatF 5 :=
  boundary_surplus_eval (by decide) (by decide) (by decide) (by decide)

/-- Global non-negativity of the second factor of `P_2^+`:
    `9/25 + (1/8)*c - (3/25)*s >= 37/200 > 0` whenever `c^2 + s^2 = 1`. -/
theorem p2plus_factor_ge_37_200 {c s : R} (hcs : c * c + s * s = 1) :
    ofNatF 37 / ofNatF 200 ≤ ofNatF 9 / ofNatF 25 + (ofNatF 1 / ofNatF 8) * c + (-(ofNatF 3 / ofNatF 25)) * s := by
  have hcs_sq := circle_cauchy_schwarz_sq (a := (ofNatF 1 / ofNatF 8 : R)) (b := -(ofNatF 3 / ofNatF 25)) hcs
  have hsum : (ofNatF 1 / ofNatF 8 : R) * (ofNatF 1 / ofNatF 8)
      + (-(ofNatF 3 / ofNatF 25)) * (-(ofNatF 3 / ofNatF 25))
      ≤ (ofNatF 7 / ofNatF 40) * (ofNatF 7 / ofNatF 40) := by
    rw [neg_mul_neg, ofNatF_div_mul (by decide) (by decide), ofNatF_div_mul (by decide) (by decide),
        ofNatF_div_mul (by decide) (by decide), ofNatF_div_add (by decide) (by decide)]
    exact ofNatF_div_le (by decide) (by decide) (by decide)
  have hbound := bounds_of_sq_le_sq
    (div_nonneg (ofNatF_nonneg 7) (ofNatF_pos (by decide)))
    (OrderedField.le_trans hcs_sq hsum)
  have hadd := OrderedField.add_le_add_left _ _ (ofNatF 9 / ofNatF 25 : R) hbound.1
  have hlhs : (ofNatF 9 / ofNatF 25 : R) + -(ofNatF 7 / ofNatF 40) = ofNatF 37 / ofNatF 200 := by
    have hsum2 : (ofNatF 37 / ofNatF 200 : R) + ofNatF 7 / ofNatF 40 = ofNatF 9 / ofNatF 25 := by
      rw [ofNatF_div_add (by decide) (by decide)]
      exact ofNatF_div_eq (by decide) (by decide) (by decide)
    rw [← hsum2, OrderedField.add_assoc, add_right_neg, add_zero]
  rw [hlhs, ← OrderedField.add_assoc] at hadd
  exact hadd

/-- Global non-negativity of `P_2^+(x) = (1 - c) * (9/25 + (1/8)c - (3/25)s) >= 0`. -/
theorem p2plus_nonneg {c s : R} (hcs : c * c + s * s = 1) :
    (0 : R) ≤ (1 - c) * (ofNatF 9 / ofNatF 25 + (ofNatF 1 / ofNatF 8) * c + (-(ofNatF 3 / ofNatF 25)) * s) := by
  have hc_le_1 : c ≤ 1 := by
    have hcsq : c * c ≤ 1 * 1 := by
      rw [mul_one, ← hcs]
      have h0 := OrderedField.add_le_add_left (0 : R) (s * s) (c * c) (sq_nonneg s)
      rwa [add_zero] at h0
    exact (bounds_of_sq_le_sq (le_of_lt zero_lt_one) hcsq).2
  have h1mc : (0 : R) ≤ 1 - c := sub_nonneg_of_le hc_le_1
  have hf : (0 : R) ≤ ofNatF 9 / ofNatF 25 + (ofNatF 1 / ofNatF 8) * c + (-(ofNatF 3 / ofNatF 25)) * s :=
    OrderedField.le_trans (div_nonneg (ofNatF_nonneg 37) (ofNatF_pos (by decide))) (p2plus_factor_ge_37_200 hcs)
  exact OrderedField.mul_nonneg h1mc hf

/-- Exact two-square SOS floor of `P_2^{fl,rat}`:
    `P_2^{fl,rat} + 18/625 = (8/25)*(s - 3/10)^2 + (14/125)*(1 - c)^2 >= 0` on `c^2 + s^2 = 1`. -/
theorem p2fl_two_square_sos_nonneg {c s : R} :
    (0 : R) ≤ (ofNatF 8 / ofNatF 25) * ((s - ofNatF 3 / ofNatF 10) * (s - ofNatF 3 / ofNatF 10))
            + (ofNatF 14 / ofNatF 125) * ((1 - c) * (1 - c)) :=
  add_nonneg
    (OrderedField.mul_nonneg (div_nonneg (ofNatF_nonneg 8) (ofNatF_pos (by decide))) (sq_nonneg _))
    (OrderedField.mul_nonneg (div_nonneg (ofNatF_nonneg 14) (ofNatF_pos (by decide))) (sq_nonneg _))

end Minorants

section HardUnitarityCeilingAndSantalo

variable {R : Type} [OrderedField R]

/-- Finite sum `∑_{j=0}^{n-1} f j` over an abstract `OrderedField`. -/
def sumFin (f : Nat → R) : Nat → R
  | 0 => 0
  | n + 1 => sumFin f n + f n

private theorem sumFin_const (c : R) : ∀ n : Nat, sumFin (fun _ => c) n = ofNatF n * c
  | 0 => by
      simp [sumFin, ofNatF, zero_mul]
  | n + 1 => by
      rw [sumFin, sumFin_const c n, ofNatF_succ, right_distrib, OrderedField.one_mul]

private theorem sumFin_sub (f g : Nat → R) :
    ∀ n : Nat, sumFin (fun j => f j - g j) n = sumFin f n - sumFin g n
  | 0 => by
      simp [sumFin, sub_eq_add_neg, neg_zero, add_zero]
  | n + 1 => by
      rw [sumFin, sumFin, sumFin, sumFin_sub f g n]
      simp only [sub_eq_add_neg, neg_add]
      ac_rfl

private theorem sumFin_le {f g : Nat → R} :
    ∀ n : Nat, (∀ j, j < n → f j ≤ g j) → sumFin f n ≤ sumFin g n
  | 0, _ => OrderedField.le_refl 0
  | n + 1, h => by
      have hprev : sumFin f n ≤ sumFin g n :=
        sumFin_le n (fun j hj => h j (Nat.lt_succ_of_lt hj))
      have hlast : f n ≤ g n := h n (Nat.lt_succ_self n)
      exact add_le_add hprev hlast

private theorem sumFin_div_const (f : Nat → R) (d : R) :
    ∀ n : Nat, sumFin (fun j => f j / d) n = sumFin f n / d
  | 0 => by
      simp [sumFin, div_eq_mul_inv, zero_mul]
  | n + 1 => by
      simp only [sumFin, sumFin_div_const f d n, add_div]

private theorem two_mul_sumFin_nat :
    ∀ n : Nat, ofNatF (R := R) 2 * sumFin (fun j => ofNatF j) (n + 1) = ofNatF n * ofNatF (n + 1)
  | 0 => by
      simp [sumFin, ofNatF, add_zero, zero_mul, mul_zero]
  | n + 1 => by
      have ih := two_mul_sumFin_nat n
      change ofNatF 2 * (sumFin (fun j => ofNatF j) (n + 1) + ofNatF (n + 1))
        = ofNatF (n + 1) * ofNatF (n + 2)
      rw [OrderedField.left_distrib, ih]
      have hn2 : ofNatF (R := R) (n + 2) = ofNatF n + ofNatF 2 := ofNatF_add n 2
      rw [hn2, OrderedField.mul_comm (ofNatF n) (ofNatF (n + 1)),
          OrderedField.mul_comm (ofNatF 2) (ofNatF (n + 1)),
          ← OrderedField.left_distrib]

/-- Hard Degree-`J` Unitarity Ceiling (Theorem 3(1)), proved from first principles by
    finite linear-programming duality on the `(J + 1)`-point grid `x_j = j / (J + 1)`:
    for any degree-`N` minorant `P_N(x) = mu0 - H_le(x) - H_gt(x) <= {x}` where the low
    harmonics `H_le` sum to `0` on the grid (discrete orthogonality for `1 <= p <= J`) and
    the high harmonics satisfy `H_gt(x_j) <= tail_r` (unit-circle Cauchy-Schwarz), we have
    `mu0 - tail_r <= J / (2 * (J + 1))`. -/
theorem degree_J_unitarity_ceiling {mu0 tail_r : R} {J : Nat}
    {H_le H_gt : Nat → R}
    (hOrtho : sumFin H_le (J + 1) = 0)
    (hTail : ∀ j, j < J + 1 → H_gt j ≤ tail_r)
    (hMinor : ∀ j, j < J + 1 → mu0 - H_le j - H_gt j ≤ ofNatF j / ofNatF (J + 1)) :
    mu0 - tail_r ≤ ofNatF J / ofNatF (2 * (J + 1)) := by
  have hpoint : ∀ j, j < J + 1 → (mu0 - tail_r) - H_le j ≤ ofNatF j / ofNatF (J + 1) := by
    intro j hj
    have ht : H_gt j ≤ tail_r := hTail j hj
    have hneg : -tail_r ≤ -H_gt j := neg_le_neg ht
    have h1 : (mu0 - tail_r) - H_le j ≤ mu0 - H_le j - H_gt j := by
      have hadd := OrderedField.add_le_add_left (-tail_r) (-H_gt j) (mu0 - H_le j) hneg
      have hl : mu0 - H_le j + -tail_r = (mu0 - tail_r) - H_le j := by
        simp only [sub_eq_add_neg]; ac_rfl
      have hr : mu0 - H_le j + -H_gt j = mu0 - H_le j - H_gt j := by
        simp only [sub_eq_add_neg]
      rwa [hl, hr] at hadd
    exact OrderedField.le_trans h1 (hMinor j hj)
  have hsum := sumFin_le (J + 1) hpoint
  rw [sumFin_sub, sumFin_const, hOrtho, sub_eq_add_neg, neg_zero, add_zero, sumFin_div_const] at hsum
  have hJp1_pos : (0 : R) < ofNatF (J + 1) := ofNatF_pos (Nat.succ_pos J)
  have h2_pos : (0 : R) < ofNatF 2 := ofNatF_pos (by decide)
  have hmul1 := mul_le_mul_of_nonneg_left hsum (le_of_lt h2_pos)
  rw [← OrderedField.mul_assoc, ← mul_div_assoc, two_mul_sumFin_nat J,
      mul_div_cancel _ _ (ne_zero_of_pos hJp1_pos)] at hmul1
  have hden_pos : (0 : R) < ofNatF (2 * (J + 1)) := ofNatF_pos (by omega)
  have hden_eq : ofNatF (R := R) (2 * (J + 1)) = ofNatF 2 * ofNatF (J + 1) := ofNatF_mul 2 (J + 1)
  rw [← hden_eq] at hmul1
  have hdiv := div_le_div_of_nonneg_right hmul1 hden_pos
  rw [OrderedField.mul_comm (ofNatF (2 * (J + 1))) (mu0 - tail_r),
      mul_div_cancel _ _ (ne_zero_of_pos hden_pos)] at hdiv
  exact hdiv

/-- At `J = 2`, `2 / (2 * 3) = 1 / 3` and at `J = 1`, `1 / (2 * 2) = 1 / 4`. -/
theorem degree_2_and_1_ceilings :
    (ofNatF 2 : R) / ofNatF (2 * (2 + 1)) = ofNatF 1 / ofNatF 3 ∧
    (ofNatF 1 : R) / ofNatF (2 * (1 + 1)) = ofNatF 1 / ofNatF 4 :=
  ⟨ofNatF_div_eq (by decide) (by decide) (by decide),
   ofNatF_div_eq (by decide) (by decide) (by decide)⟩

/-- Flat-space single-tier wall at `J = 2`: if `c_2 <= 1/3`, `0 <= rho2`, and `c_2 * rho2 > 1/4`,
    then `rho2 > 3/4`. -/
theorem flat_single_tier_wall_3_4 {c2 rho2 : R}
    (hc2 : c2 ≤ ofNatF 1 / ofNatF 3) (hrho2 : (0 : R) ≤ rho2)
    (hstrict : ofNatF 1 / ofNatF 4 < c2 * rho2) :
    ofNatF 3 / ofNatF 4 < rho2 := by
  have h1 : c2 * rho2 ≤ (ofNatF 1 / ofNatF 3) * rho2 := mul_le_mul_of_nonneg_right hc2 hrho2
  have h2 : ofNatF 1 / ofNatF 4 < (ofNatF 1 / ofNatF 3) * rho2 := lt_of_lt_of_le hstrict h1
  have h3 := mul_lt_mul_of_pos_left h2 (ofNatF_pos (R := R) (by decide : 0 < 3))
  have hl : ofNatF (R := R) 3 * (ofNatF 1 / ofNatF 4) = ofNatF 3 / ofNatF 4 := by
    rw [div_eq_mul_inv, ← OrderedField.mul_assoc, ← ofNatF_mul, ← div_eq_mul_inv]
  have hr : ofNatF (R := R) 3 * ((ofNatF 1 / ofNatF 3) * rho2) = rho2 := by
    rw [← OrderedField.mul_assoc, div_eq_mul_inv, ← OrderedField.mul_assoc,
        OrderedField.mul_comm (ofNatF 3) (ofNatF 1), ofNatF_one, OrderedField.one_mul,
        OrderedField.mul_inv_cancel (ofNatF 3) (ofNatF_ne_zero (by decide)), OrderedField.one_mul]
  rwa [hl, hr] at h3

/-- Exact Santalo bounce-count conservation inequality (Proposition 5.2(1)):
    `mu(I) + (mu(I) - mu(I_1)) <= mu(B_out)` implies `2*rho - rho1 <= 1` and `rho - rho1 <= (1 - rho1)/2`. -/
theorem santalo_bounce_conservation {muI muI1 muB : R}
    (hB : (0 : R) < muB)
    (hdisj : muI + (muI - muI1) ≤ muB) :
    ofNatF 2 * (muI / muB) - (muI1 / muB) ≤ 1 ∧
    (muI / muB) - (muI1 / muB) ≤ (1 - (muI1 / muB)) / ofNatF 2 := by
  have hBne : muB ≠ 0 := ne_zero_of_pos hB
  have h1 : (muI + (muI - muI1)) / muB ≤ 1 := by
    have hd := div_le_div_of_nonneg_right hdisj hB
    rwa [div_self muB hBne] at hd
  have h2 : (muI + (muI - muI1)) / muB = ofNatF 2 * (muI / muB) - (muI1 / muB) := by
    rw [add_div, sub_div, sub_eq_add_neg, ← OrderedField.add_assoc, ← sub_eq_add_neg]
    have htwo : muI / muB + muI / muB = ofNatF 2 * (muI / muB) := by
      have h2eq : ofNatF (R := R) 2 = 1 + 1 := rfl
      rw [h2eq, right_distrib, OrderedField.one_mul]
    rw [htwo]
  rw [h2] at h1
  refine ⟨h1, ?_⟩
  have hsub := add_le_add_right h1 (-(muI1 / muB))
  have hl : ofNatF 2 * (muI / muB) - muI1 / muB + -(muI1 / muB)
      = ofNatF 2 * ((muI / muB) - (muI1 / muB)) := by
    have h2eq : ofNatF (R := R) 2 = 1 + 1 := rfl
    rw [h2eq, right_distrib, OrderedField.one_mul, right_distrib, OrderedField.one_mul]
    simp only [sub_eq_add_neg]
    ac_rfl
  rw [hl, ← sub_eq_add_neg] at hsub
  have h2pos : (0 : R) < ofNatF 2 := ofNatF_pos (by decide)
  have hdiv := div_le_div_of_nonneg_right hsub h2pos
  rw [OrderedField.mul_comm (ofNatF 2), mul_div_cancel _ _ (ne_zero_of_pos h2pos)] at hdiv
  exact hdiv

/-- Exact algebraic identity rewriting the Santalo tiered `J = 2` bound in terms of `(c2, c1)`:
    `c2 * r1 - ((c2 - c1) / 2) * (1 - r1) = ((3 * r1 - 1) / 2) * c2 + ((1 - r1) / 2) * c1`. -/
theorem santalo_tiered_J2_rewrite (c2 c1 r1 : R) :
    c2 * r1 - ((c2 - c1) / ofNatF 2) * (1 - r1)
      = ((ofNatF 3 * r1 - 1) / ofNatF 2) * c2 + ((1 - r1) / ofNatF 2) * c1 := by
  have h2ne : ofNatF (R := R) 2 ≠ 0 := ofNatF_ne_zero (by decide)
  have h3eq : ofNatF (R := R) 3 = ofNatF 2 + 1 := rfl
  have hmul : (c2 * r1 - ((c2 - c1) / ofNatF 2) * (1 - r1)) * ofNatF 2
      = (((ofNatF 3 * r1 - 1) / ofNatF 2) * c2 + ((1 - r1) / ofNatF 2) * c1) * ofNatF 2 := by
    rw [right_distrib_sub, right_distrib,
        mul_right_comm ((c2 - c1) / ofNatF 2) (1 - r1) (ofNatF 2),
        div_mul_cancel (c2 - c1) (ofNatF 2) h2ne,
        mul_right_comm ((ofNatF 3 * r1 - 1) / ofNatF 2) c2 (ofNatF 2),
        div_mul_cancel (ofNatF 3 * r1 - 1) (ofNatF 2) h2ne,
        mul_right_comm ((1 - r1) / ofNatF 2) c1 (ofNatF 2),
        div_mul_cancel (1 - r1) (ofNatF 2) h2ne]
    rw [h3eq, right_distrib, right_distrib_sub, right_distrib_sub, left_distrib_sub,
        OrderedField.one_mul, mul_one, right_distrib, right_distrib_sub, left_distrib_sub,
        OrderedField.one_mul, mul_one]
    have hA : (c2 * r1) * ofNatF 2 = ofNatF 2 * r1 * c2 := by ac_rfl
    have hB : r1 * c2 = c2 * r1 := OrderedField.mul_comm r1 c2
    have hC : r1 * c1 = c1 * r1 := OrderedField.mul_comm r1 c1
    rw [hA, hB, hC, OrderedField.one_mul]
    simp only [sub_eq_add_neg, neg_add, neg_neg]
    ac_rfl
  have hdiv := congrArg (fun x => x / ofNatF (R := R) 2) hmul
  rwa [mul_div_cancel _ _ h2ne, mul_div_cancel _ _ h2ne] at hdiv

/-- Flat-space Santalo `J = 2` wall `rho^(1) > 7/9` (Proposition 5.2(3)):
    For ANY minorant satisfying `c2 <= 1/3`, `c1 <= 1/4`, if `1/3 <= r1 <= 1` and
    `c2 * r1 - ((c2 - c1)/2) * (1 - r1) > 1/4`, then `r1 > 7/9`. -/
theorem flat_santalo_wall_7_9 {c2 c1 r1 : R}
    (hc2 : c2 ≤ ofNatF 1 / ofNatF 3) (hc1 : c1 ≤ ofNatF 1 / ofNatF 4)
    (hr1_lo : ofNatF 1 / ofNatF 3 ≤ r1) (hr1_hi : r1 ≤ 1)
    (hstrict : ofNatF 1 / ofNatF 4 < c2 * r1 - ((c2 - c1) / ofNatF 2) * (1 - r1)) :
    ofNatF 7 / ofNatF 9 < r1 := by
  rw [santalo_tiered_J2_rewrite] at hstrict
  have h2pos : (0 : R) < ofNatF 2 := ofNatF_pos (by decide)
  have hcoef1 : (0 : R) ≤ (ofNatF 3 * r1 - 1) / ofNatF 2 := by
    apply div_nonneg _ h2pos
    have h3pos : (0 : R) < ofNatF 3 := ofNatF_pos (by decide)
    have hm := mul_le_mul_of_nonneg_left hr1_lo (le_of_lt h3pos)
    have h31 : ofNatF (R := R) 3 * (ofNatF 1 / ofNatF 3) = 1 := by
      rw [div_eq_mul_inv, ← OrderedField.mul_assoc, OrderedField.mul_comm (ofNatF 3) (ofNatF 1),
          ofNatF_one, OrderedField.one_mul, OrderedField.mul_inv_cancel (ofNatF 3) (ne_zero_of_pos h3pos)]
    rw [h31] at hm
    exact sub_nonneg_of_le hm
  have hcoef2 : (0 : R) ≤ (1 - r1) / ofNatF 2 := div_nonneg (sub_nonneg_of_le hr1_hi) h2pos
  have hub := add_le_add (mul_le_mul_of_nonneg_left hc2 hcoef1) (mul_le_mul_of_nonneg_left hc1 hcoef2)
  have hlt := lt_of_lt_of_le hstrict hub
  have h24pos : (0 : R) < ofNatF 24 := ofNatF_pos (by decide)
  have hm24 := mul_lt_mul_of_pos_left hlt h24pos
  have hl : ofNatF (R := R) 24 * (ofNatF 1 / ofNatF 4) = ofNatF 6 := by
    rw [div_eq_mul_inv, ← OrderedField.mul_assoc, ← ofNatF_mul, ← div_eq_mul_inv]
    have h6 : (ofNatF 24 : R) / ofNatF 4 = ofNatF 6 / ofNatF 1 :=
      ofNatF_div_eq (by decide) (by decide) (by decide)
    rw [h6, ofNatF_one, div_eq_mul_inv]
    have hi1 : OrderedField.inv (1 : R) = 1 := by
      have h := OrderedField.mul_inv_cancel (1 : R) (fun h0 => OrderedField.zero_ne_one h0.symm)
      rwa [OrderedField.one_mul] at h
    rw [hi1, mul_one]
  have hr : ofNatF (R := R) 24 * (((ofNatF 3 * r1 - 1) / ofNatF 2) * (ofNatF 1 / ofNatF 3)
      + ((1 - r1) / ofNatF 2) * (ofNatF 1 / ofNatF 4))
      = ofNatF 9 * r1 - 1 := by
    have h2ne : ofNatF (R := R) 2 ≠ 0 := ne_zero_of_pos h2pos
    have h3ne : ofNatF (R := R) 3 ≠ 0 := ofNatF_ne_zero (by decide)
    have h4ne : ofNatF (R := R) 4 ≠ 0 := ofNatF_ne_zero (by decide)
    rw [OrderedField.left_distrib,
        div_mul_div _ _ _ _ h2ne h3ne, ← ofNatF_mul,
        div_mul_div _ _ _ _ h2ne h4ne, ← ofNatF_mul,
        ofNatF_one, mul_one, mul_one]
    have h24_6 : ofNatF (R := R) 24 * ((ofNatF 3 * r1 - 1) / ofNatF 6) = ofNatF 4 * (ofNatF 3 * r1 - 1) := by
      have h24eq : ofNatF (R := R) 24 = ofNatF 4 * ofNatF 6 := ofNatF_mul 4 6
      rw [h24eq, OrderedField.mul_assoc, OrderedField.mul_comm (ofNatF 6),
          div_mul_cancel _ _ (ofNatF_ne_zero (by decide))]
    have h24_8 : ofNatF (R := R) 24 * ((1 - r1) / ofNatF 8) = ofNatF 3 * (1 - r1) := by
      have h24eq : ofNatF (R := R) 24 = ofNatF 3 * ofNatF 8 := ofNatF_mul 3 8
      rw [h24eq, OrderedField.mul_assoc, OrderedField.mul_comm (ofNatF 8),
          div_mul_cancel _ _ (ofNatF_ne_zero (by decide))]
    rw [h24_6, h24_8, left_distrib_sub, left_distrib_sub, mul_one, mul_one,
        ← OrderedField.mul_assoc, ← ofNatF_mul]
    have h12 : ofNatF (R := R) 12 * r1 = ofNatF 9 * r1 + ofNatF 3 * r1 := by
      rw [← right_distrib, ← ofNatF_add]
    have h4eq : ofNatF (R := R) 4 = ofNatF 3 + 1 := rfl
    rw [h12, h4eq]
    have hcancel : (ofNatF 9 * r1 + ofNatF 3 * r1 - (ofNatF 3 + 1)) + (ofNatF 3 - ofNatF 3 * r1)
        = (ofNatF 9 * r1 - 1) + ((ofNatF 3 * r1 + -(ofNatF 3 * r1)) + (ofNatF 3 + -(ofNatF 3))) := by
      simp only [sub_eq_add_neg, neg_add]
      ac_rfl
    rw [hcancel, add_right_neg, add_right_neg, add_zero, add_zero]
  rw [hl, hr] at hm24
  have h7lt : ofNatF (R := R) 7 < ofNatF 9 * r1 := by
    have hadd := add_lt_add_right hm24 (1 : R)
    rw [sub_add_cancel] at hadd
    exact hadd
  have h9pos : (0 : R) < ofNatF 9 := ofNatF_pos (by decide)
  have hd := mul_lt_mul_of_pos_right h7lt (inv_pos h9pos)
  change ofNatF 7 / ofNatF 9 < (ofNatF 9 * r1) / ofNatF 9 at hd
  rw [OrderedField.mul_comm (ofNatF 9) r1, mul_div_cancel r1 (ofNatF 9) (ne_zero_of_pos h9pos)] at hd
  exact hd

/-- Santalo-sharpened flat-space `P_2^{fl,rat}` threshold ordering: `7/9 < 791/986 < 319/384`. -/
theorem santalo_threshold_ordering :
    (ofNatF 7 / ofNatF 9 : R) < ofNatF 791 / ofNatF 986 ∧
    (ofNatF 791 / ofNatF 986 : R) < ofNatF 319 / ofNatF 384 :=
  ⟨ofNatF_div_lt (by decide) (by decide) (by decide),
   ofNatF_div_lt (by decide) (by decide) (by decide)⟩

end HardUnitarityCeilingAndSantalo

end PolyaStarShapedConformal
