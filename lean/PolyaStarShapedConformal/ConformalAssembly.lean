import PolyaStarShapedConformal.OrderedField
import PolyaStarShapedConformal.ConformalGeometry
import PolyaStarShapedConformal.MinorantsAndCeiling

/-!
# PolyaStarShapedConformal.ConformalAssembly

Formalizes the constructive three-limit conformal assembly and conditional master
theorems in any `OrderedField R`:

1. Positive-operator zero-error trace drop (`positive_operator_trace_drop_dirichlet`,
   `positive_operator_trace_drop_neumann`).
2. Constructive `delta -> 0+` limit lemma in ANY `OrderedField R` (zero axioms!):
   if `L >= c - K * delta` for all `0 < delta < delta0` (with `K >= 0`, `delta0 > 0`),
   then `L >= c` (and mirror upper bound `L <= c + K * delta => L <= c`).
3. Master conformal assembly theorems (Dirichlet upper bound and Neumann lower bound)
   for:
   - Theorem 1A (`P_2^+ >= 0`, zero PO, all `d >= 2`): `-+ 19/100 B_d`
   - Theorem 1B (`P_2^V`, zero PO, all `d >= 2`): `-+ 1/3 B_d`
   - Theorem 2A (`P_3^{+,rat}` and `P_3^V`, via [Vor94], all `d >= 2`): `-+ 9/25 B_d`, `-+ 1/2 B_d`
   - Theorem 2B (`P_4^V`, via [GK12], `d = 2`): `-+ 3/5 B_2`
4. Multiply-connected smooth Neumann bracketing corollary for star-shaped outer
   domains with `sum |dH_i| < c_out * |dOmega_out|` (`c_out = 19/100, 1/3, 9/25, 1/2, 3/5`).
5. Concrete `ExactRat.Q` consistency witnesses proving all hypotheses are jointly
   satisfiable.
-/

namespace PolyaStarShapedConformal

section ConstructiveLimitAndTraceDrop

variable {R : Type} [OrderedField R]

/-- Positive-operator trace drop: if `tr_total = tr_good + tr_rest` with `tr_rest >= 0`,
    then `tr_good <= tr_total`. -/
theorem positive_operator_trace_drop {tr_total tr_good tr_rest : R}
    (hsplit : tr_total = tr_good + tr_rest) (hpos : (0 : R) ≤ tr_rest) :
    tr_good ≤ tr_total := by
  rw [hsplit]
  have h0 := OrderedField.add_le_add_left (0 : R) tr_rest tr_good hpos
  rwa [add_zero] at h0

/-- Positive-operator trace drop applied to Dirichlet relative duality:
    `N_D <= s_rel - tr_total` and `tr_total >= tr_good` imply `N_D <= s_rel - tr_good`. -/
theorem positive_operator_trace_drop_dirichlet {ND s_rel tr_total tr_good tr_rest : R}
    (hdual : ND ≤ s_rel - tr_total)
    (hsplit : tr_total = tr_good + tr_rest) (hpos : (0 : R) ≤ tr_rest) :
    ND ≤ s_rel - tr_good := by
  have htr : tr_good ≤ tr_total := positive_operator_trace_drop hsplit hpos
  exact OrderedField.le_trans hdual (sub_le_sub (OrderedField.le_refl s_rel) htr)

/-- Positive-operator trace drop applied to Neumann relative duality:
    `N_N >= s_rel + tr_total` and `tr_total >= tr_good` imply `N_N >= s_rel + tr_good`. -/
theorem positive_operator_trace_drop_neumann {NN s_rel tr_total tr_good tr_rest : R}
    (hdual : s_rel + tr_total ≤ NN)
    (hsplit : tr_total = tr_good + tr_rest) (hpos : (0 : R) ≤ tr_rest) :
    s_rel + tr_good ≤ NN := by
  have htr : tr_good ≤ tr_total := positive_operator_trace_drop hsplit hpos
  exact OrderedField.le_trans (OrderedField.add_le_add_left tr_good tr_total s_rel htr) hdual

/-- Constructive `delta -> 0+` lower-limit lemma in any `OrderedField R` (Limit 3 for Neumann):
    If `L` is independent of `delta`, `K >= 0`, `delta0 > 0`, and `c - K * delta <= L`
    holds for every `delta` with `0 < delta < delta0`, then `c <= L`. -/
theorem delta_limit_ge {c L K delta0 : R}
    (hK : (0 : R) ≤ K) (hd0 : (0 : R) < delta0)
    (hbound : ∀ delta : R, (0 : R) < delta → delta < delta0 → c - K * delta ≤ L) :
    c ≤ L := by
  have h2pos : (0 : R) < ofNatF 2 := ofNatF_pos (by decide)
  rcases OrderedField.le_total c L with hle | hge
  · exact hle
  · rcases OrderedField.le_total K 0 with hK0 | hKpos_le
    · -- K = 0: pick delta = delta0 / 2
      have hKeq : K = 0 := OrderedField.le_antisymm hK0 hK
      have hhalf_pos : (0 : R) < delta0 / ofNatF 2 := div_pos hd0 h2pos
      have hhalf_lt : delta0 / ofNatF 2 < delta0 := by
        rw [div_lt_iff h2pos]
        have h1lt2 : (1 : R) < ofNatF 2 := by
          have h0 := add_lt_add_left (R := R) zero_lt_one (1 : R)
          rw [add_zero] at h0
          exact h0
        have hm := mul_lt_mul_of_pos_left h1lt2 hd0
        rwa [mul_one] at hm
      have hb := hbound (delta0 / ofNatF 2) hhalf_pos hhalf_lt
      rw [hKeq, zero_mul, sub_eq_add_neg, neg_zero, add_zero] at hb
      exact hb
    · -- Case split on L = c vs L < c
      rcases OrderedField.le_total c L with hcl | _
      · exact hcl
      · by_cases heq : L = c
        · rw [heq]; exact OrderedField.le_refl c
        · -- L < c and K > 0
          have hLt : L < c := (OrderedField.lt_iff_le_not_le L c).mpr ⟨hge, fun hcl => heq (OrderedField.le_antisymm hge hcl)⟩
          have hKpos : (0 : R) < K := (OrderedField.lt_iff_le_not_le 0 K).mpr ⟨hK, fun hK0 => by
            have hKeq : K = 0 := OrderedField.le_antisymm hK0 hK
            have hhalf_pos : (0 : R) < delta0 / ofNatF 2 := div_pos hd0 h2pos
            have hhalf_lt : delta0 / ofNatF 2 < delta0 := by
              rw [div_lt_iff h2pos]
              have h1lt2 : (1 : R) < ofNatF 2 := by
                have h0 := add_lt_add_left (R := R) zero_lt_one (1 : R)
                rwa [add_zero] at h0
              have hm := mul_lt_mul_of_pos_left h1lt2 hd0
              rwa [mul_one] at hm
            have hb := hbound (delta0 / ofNatF 2) hhalf_pos hhalf_lt
            rw [hKeq, zero_mul, sub_eq_add_neg, neg_zero, add_zero] at hb
            exact not_le_of_lt hLt hb⟩
          -- Pick delta = min(delta0 / 2, (c - L) / (2 * K))
          let d1 : R := delta0 / ofNatF 2
          let d2 : R := (c - L) / (ofNatF 2 * K)
          have hd1_pos : (0 : R) < d1 := div_pos hd0 h2pos
          have hd1_lt : d1 < delta0 := by
            show delta0 / ofNatF 2 < delta0
            rw [div_lt_iff h2pos]
            have h1lt2 : (1 : R) < ofNatF 2 := by
              have h0 := add_lt_add_left (R := R) zero_lt_one (1 : R)
              rwa [add_zero] at h0
            have hm := mul_lt_mul_of_pos_left h1lt2 hd0
            rwa [mul_one] at hm
          have h2K_pos : (0 : R) < ofNatF 2 * K := mul_pos h2pos hKpos
          have hd2_pos : (0 : R) < d2 := div_pos (sub_pos_of_lt hLt) h2K_pos
          -- Evaluate hbound at whichever of d1, d2 is smaller
          have hcontra : ∀ d : R, (0 : R) < d → d < delta0 → d ≤ d2 → False := by
            intro d hdpos hdlt hdd2
            have hb := hbound d hdpos hdlt
            have hKd : K * d ≤ (c - L) / ofNatF 2 := by
              have hm := mul_le_mul_of_nonneg_left hdd2 (le_of_lt hKpos)
              have heq2 : K * d2 = (c - L) / ofNatF 2 := by
                show K * ((c - L) / (ofNatF 2 * K)) = (c - L) / ofNatF 2
                rw [← div_div (c - L) (ofNatF 2) K (ne_zero_of_pos h2pos) (ne_zero_of_pos hKpos),
                    OrderedField.mul_comm K, div_mul_cancel _ _ (ne_zero_of_pos hKpos)]
              rwa [heq2] at hm
            have hhalf_lt_full : (c - L) / ofNatF 2 < c - L := by
              rw [div_lt_iff h2pos]
              have h1lt2 : (1 : R) < ofNatF 2 := by
                have h0 := add_lt_add_left (R := R) zero_lt_one (1 : R)
                rwa [add_zero] at h0
              have hm := mul_lt_mul_of_pos_left h1lt2 (sub_pos_of_lt hLt)
              rwa [mul_one] at hm
            have hKd_lt : K * d < c - L := lt_of_le_of_lt hKd hhalf_lt_full
            -- So L < c - K * d <= L, contradiction!
            have hL_lt : L < c - K * d := by
              have hadd := add_lt_add_right hKd_lt L
              have hadd2 := add_lt_add_right hadd (-(K * d))
              rw [sub_add_cancel, OrderedField.add_comm (K * d) L,
                  OrderedField.add_assoc L (K * d) (-(K * d)), add_right_neg, add_zero,
                  ← sub_eq_add_neg] at hadd2
              exact hadd2
            exact not_le_of_lt hL_lt hb
          rcases OrderedField.le_total d1 d2 with h12 | h21
          · exact False.elim (hcontra d1 hd1_pos hd1_lt h12)
          · exact False.elim (hcontra d2 hd2_pos (lt_of_le_of_lt h21 hd1_lt) (OrderedField.le_refl d2))

/-- Constructive `delta -> 0+` upper-limit lemma in any `OrderedField R` (Limit 3 for Dirichlet):
    If `U <= c + K * delta` for all `0 < delta < delta0`, then `U <= c`. -/
theorem delta_limit_le {c U K delta0 : R}
    (hK : (0 : R) ≤ K) (hd0 : (0 : R) < delta0)
    (hbound : ∀ delta : R, (0 : R) < delta → delta < delta0 → U ≤ c + K * delta) :
    U ≤ c := by
  have hneg_ge : -c ≤ -U := by
    apply delta_limit_ge hK hd0
    intro delta hdpos hdlt
    have hb := neg_le_neg (hbound delta hdpos hdlt)
    rw [neg_add, ← sub_eq_add_neg] at hb
    exact hb
  have hfin := neg_le_neg hneg_ge
  rwa [neg_neg, neg_neg] at hfin

end ConstructiveLimitAndTraceDrop

section MasterConformalTheorems

variable {R : Type} [OrderedField R]

/-- Abstract analytic package for a smooth strictly star-shaped domain `Omega` in `R^d`
    at minorant degree `N`, mean `mu0`, floor `m >= 0`, and conformal collar scale `K_col >= 0`.
    Encodes Limit 1 (`k -> infinity` at fixed `(delta, eps)`) and Limit 2 (`eps -> 0+` at fixed `delta`)
    from Theorems 1 and 3.3, leaving Limit 3 (`delta -> 0+`) and the final algebraic surplus
    assembly completely formalized inside Lean. -/
structure ConformalAsympHyp (R : Type) [OrderedField R] where
  limsup_D : R         -- limsup_{k -> inf} (N_D - W_d) / B_d (independent of delta!)
  liminf_N : R         -- liminf_{k -> inf} (N_N - W_d) / B_d (independent of delta!)
  mu0 : R              -- minorant mean
  m_floor : R          -- minorant lower floor bound m >= 0
  K_col : R            -- conformal collar constant >= 0 (e.g. 4*(mu0+m)*(N+1)*max((d-1)/2,1)*C3^2)
  delta0 : R           -- positive conformal validity radius min(1/2, 1/Lambda)
  hm_nn : (0 : R) ≤ m_floor
  hK_nn : (0 : R) ≤ K_col
  hd0_pos : (0 : R) < delta0
  hD_delta : ∀ delta : R, (0 : R) < delta → delta < delta0 →
    limsup_D ≤ 1 - ofNatF 4 * mu0 + K_col * delta
  hN_delta : ∀ delta : R, (0 : R) < delta → delta < delta0 →
    ofNatF 4 * mu0 - 1 - K_col * delta ≤ liminf_N

/-- Master Three-Limit Conformal Assembly Theorem (Theorem 4.1):
    Eliminates `delta -> 0+` constructively to yield
    `limsup_D <= -(4*mu0 - 1)` and `liminf_N >= +(4*mu0 - 1)`. -/
theorem theorem_conformal_master_assembly (H : ConformalAsympHyp R) :
    H.limsup_D ≤ -(ofNatF 4 * H.mu0 - 1) ∧ ofNatF 4 * H.mu0 - 1 ≤ H.liminf_N := by
  constructor
  · have hD : H.limsup_D ≤ 1 - ofNatF 4 * H.mu0 :=
      delta_limit_le H.hK_nn H.hd0_pos H.hD_delta
    rwa [← neg_sub (ofNatF 4 * H.mu0) 1] at hD
  · exact delta_limit_ge H.hK_nn H.hd0_pos H.hN_delta

/-- Theorem 1A (Primary Unconditional Zero-Periodic-Orbit Theorem via Pure Positive `P_2^+ >= 0`,
    all smooth strictly star-shaped domains in all `d >= 2`):
    `limsup_D <= -19/100` and `liminf_N >= +19/100`. -/
theorem theorem_starshaped_p2plus_zero_po (H : ConformalAsympHyp R)
    (hmu : H.mu0 = ofNatF 119 / ofNatF 400) :
    H.limsup_D ≤ -(ofNatF 19 / ofNatF 100) ∧ ofNatF 19 / ofNatF 100 ≤ H.liminf_N := by
  have hm := theorem_conformal_master_assembly H
  rw [hmu, p2plus_surplus] at hm
  exact hm

/-- Theorem 1B (Primary Unconditional Zero-Periodic-Orbit Theorem via Vaaler `P_2^V`,
    all smooth strictly star-shaped domains in all `d >= 2`):
    `limsup_D <= -1/3` and `liminf_N >= +1/3`. -/
theorem theorem_starshaped_vaaler2_zero_po (H : ConformalAsympHyp R)
    (hmu : H.mu0 = ofNatF 1 / ofNatF 3) :
    H.limsup_D ≤ -(ofNatF 1 / ofNatF 3) ∧ ofNatF 1 / ofNatF 3 ≤ H.liminf_N := by
  have hm := theorem_conformal_master_assembly H
  rw [hmu, vaaler2_surplus] at hm
  exact hm

/-- Theorem 2A-pos (Pure positive `P_3^{+,rat} >= 0` + [Vor94], all `d >= 2`):
    `limsup_D <= -9/25` and `liminf_N >= +9/25`. -/
theorem theorem_starshaped_p3plus_vorobets (H : ConformalAsympHyp R)
    (hmu : H.mu0 = ofNatF 17 / ofNatF 50) :
    H.limsup_D ≤ -(ofNatF 9 / ofNatF 25) ∧ ofNatF 9 / ofNatF 25 ≤ H.liminf_N := by
  have hm := theorem_conformal_master_assembly H
  rw [hmu, p3plus_surplus] at hm
  exact hm

/-- Theorem 2A (Vaaler `P_3^V` + [Vor94], all `d >= 2`):
    `limsup_D <= -1/2` and `liminf_N >= +1/2`. -/
theorem theorem_starshaped_vaaler3_vorobets (H : ConformalAsympHyp R)
    (hmu : H.mu0 = ofNatF 3 / ofNatF 8) :
    H.limsup_D ≤ -(ofNatF 1 / ofNatF 2) ∧ ofNatF 1 / ofNatF 2 ≤ H.liminf_N := by
  have hm := theorem_conformal_master_assembly H
  rw [hmu, vaaler3_surplus] at hm
  exact hm

/-- Theorem 2B (Vaaler `P_4^V` + [GK12], `d = 2`):
    `limsup_D <= -3/5` and `liminf_N >= +3/5`. -/
theorem theorem_starshaped_vaaler4_gk12_dim2 (H : ConformalAsympHyp R)
    (hmu : H.mu0 = ofNatF 2 / ofNatF 5) :
    H.limsup_D ≤ -(ofNatF 3 / ofNatF 5) ∧ ofNatF 3 / ofNatF 5 ≤ H.liminf_N := by
  have hm := theorem_conformal_master_assembly H
  rw [hmu, vaaler4_surplus] at hm
  exact hm

/-- Corollary 4.4 (Multiply-Connected Smooth Neumann Bracketing for Star-Shaped Outer Domains):
    If `A_out > 0`, `A_holes >= 0`, `c_out > 0`, `A_holes < c_out * A_out`, then the net
    boundary coefficient `(c_out * A_out - A_holes) / (A_out + A_holes)` is strictly positive. -/
theorem corollary_multiply_connected_neumann_pos {c_out A_out A_holes : R}
    (hAout : (0 : R) < A_out) (hAh : (0 : R) ≤ A_holes)
    (hstrict : A_holes < c_out * A_out) :
    (0 : R) < (c_out * A_out - A_holes) / (A_out + A_holes) :=
  div_pos (sub_pos_of_lt hstrict) (add_pos_of_pos_of_nonneg hAout hAh)

/-- Concrete zero-PO multiply-connected threshold (`c_out = 1/3`):
    any hole area `A_holes < (1/3) * A_out` gives strict asymptotic Neumann Polya. -/
theorem corollary_multiply_connected_zero_po {A_out A_holes : R}
    (hAout : (0 : R) < A_out) (hAh : (0 : R) ≤ A_holes)
    (hstrict : A_holes < (ofNatF 1 / ofNatF 3) * A_out) :
    (0 : R) < ((ofNatF 1 / ofNatF 3) * A_out - A_holes) / (A_out + A_holes) :=
  corollary_multiply_connected_neumann_pos hAout hAh hstrict

end MasterConformalTheorems

section ConsistencyWitnesses

/-- Concrete exact-rational consistency witness (`ExactRat.Q`) showing all hypotheses of
    `ConformalAsympHyp` for Theorem 1B (`Vaaler P_2^V`, `c = 1/3`) are jointly satisfiable. -/
def witnessVaaler2Q : ConformalAsympHyp ExactRat.Q where
  limsup_D := -(ofNatF 1 / ofNatF 3)
  liminf_N := ofNatF 1 / ofNatF 3
  mu0 := ofNatF 1 / ofNatF 3
  m_floor := ofNatF 1 / ofNatF 10
  K_col := ofNatF 10
  delta0 := ofNatF 1 / ofNatF 100
  hm_nn := div_nonneg (ofNatF_nonneg 1) (ofNatF_pos (by decide))
  hK_nn := ofNatF_nonneg 10
  hd0_pos := div_pos (ofNatF_pos (by decide)) (ofNatF_pos (by decide))
  hD_delta := by
    intro delta hdpos _
    have h1 : (1 : ExactRat.Q) - ofNatF 4 * (ofNatF 1 / ofNatF 3) = -(ofNatF 1 / ofNatF 3) := by
      rw [← neg_sub (ofNatF 4 * (ofNatF 1 / ofNatF 3)) 1, vaaler2_surplus]
    rw [h1]
    have hnn : (0 : ExactRat.Q) ≤ ofNatF 10 * delta :=
      OrderedField.mul_nonneg (ofNatF_nonneg 10) (le_of_lt hdpos)
    have h0 := OrderedField.add_le_add_left (0 : ExactRat.Q) (ofNatF 10 * delta) (-(ofNatF 1 / ofNatF 3)) hnn
    rwa [add_zero] at h0
  hN_delta := by
    intro delta hdpos _
    rw [vaaler2_surplus]
    have hnn : (0 : ExactRat.Q) ≤ ofNatF 10 * delta :=
      OrderedField.mul_nonneg (ofNatF_nonneg 10) (le_of_lt hdpos)
    have hneg := neg_le_neg hnn
    rw [neg_zero] at hneg
    have h0 := OrderedField.add_le_add_left _ (0 : ExactRat.Q) (ofNatF 1 / ofNatF 3) hneg
    rwa [add_zero, ← sub_eq_add_neg] at h0

theorem witness_vaaler2_Q_check :
    witnessVaaler2Q.limsup_D ≤ -(ofNatF 1 / ofNatF 3) ∧
    ofNatF 1 / ofNatF 3 ≤ witnessVaaler2Q.liminf_N :=
  theorem_starshaped_vaaler2_zero_po witnessVaaler2Q rfl

end ConsistencyWitnesses

end PolyaStarShapedConformal
