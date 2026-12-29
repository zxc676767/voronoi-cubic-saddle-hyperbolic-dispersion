import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-
Paper 9, Module 3 (`GoldbachZfcReduction/Paper9TanhTriplePhaseAndEnvelopeGradient.lean`):
Standalone Lean 4 v4.15.0 + Mathlib4 v4.15.0 formalization of Theorem 1.5 (Hyperbolic Tangent
Zero-Sum Triple-Product Identity `t1 + t2 + t3 = -t1 * t2 * t3`, Full `S_3`-Symmetric Equivalence,
Non-Vanishing Critical Saddle Phase `Ψ(h1, h2, h3) = -2 * λ* * t1 * t2 * t3 ≠ 0` on Distinct Twists,
Antipodal Saddle-Phase Skew-Symmetry & Unit Maslov Index Product, Positive-Branch Strict Positivity
`Ψ > 0`, and Hyperbolic Tangent Ordering on `0 < h1 < h2 < h3`) and Theorem 1.6 (Envelope-Theorem
Exact Critical Saddle Gradient `g_j = -2 * λ* * t_j / h_j`, Euler Homogeneous Degree-`(-1)` Identity
`∑ h_j * g_j = -Ψ`, Full-Cone Opposite-Sign Transverse Strict Negativity `g1 - g3 < 0`, Projective
Non-Radiality & Transverse Shear `g3 - g1 > 0`, Concrete Rational Envelope Witness, and Dual-
Frontier Van der Corput `B`-Process Sweet-Spot Window `Y ≪ Λ_anc ≪ Y^2` + Smooth-Anchor Savings).

Contains 16 machine-checked ZFC theorem declarations with zero custom axioms.
-/

namespace GoldbachZfcReduction

-- ============================================================================
-- Section 1.5: Theorem 1.5 -- Zero-Sum Tanh Triple-Product Critical Phase
-- ============================================================================

/-- Theorem 1.5(1): Hyperbolic tangent zero-sum triple-product identity:
for any `t1, t2 : ℝ` with `1 + t1 * t2 ≠ 0`, putting `t3 := -(t1 + t2) / (1 + t1 * t2)` yields
`t1 + t2 + t3 = (t1 * t2 * (t1 + t2)) / (1 + t1 * t2) = -(t1 * t2 * t3)`. -/
theorem paper9_thm1_5_hyperbolic_tangent_zero_sum_triple_product_identity
    (t1 t2 : ℝ) (hden : 1 + t1 * t2 ≠ 0) :
    let t3 := -(t1 + t2) / (1 + t1 * t2)
    (t1 + t2 + t3 = (t1 * t2 * (t1 + t2)) / (1 + t1 * t2)) ∧
    (t1 + t2 + t3 = -(t1 * t2 * t3)) := by
  dsimp only
  have hc : (-(t1 + t2) / (1 + t1 * t2)) * (1 + t1 * t2) = -(t1 + t2) :=
    div_mul_cancel₀ (-(t1 + t2)) hden
  have h1 :
      t1 + t2 + (-(t1 + t2) / (1 + t1 * t2)) =
        (t1 * t2 * (t1 + t2)) / (1 + t1 * t2) := by
    apply (eq_div_iff hden).mpr
    calc (t1 + t2 + (-(t1 + t2) / (1 + t1 * t2))) * (1 + t1 * t2)
        = (t1 + t2) * (1 + t1 * t2) + (-(t1 + t2) / (1 + t1 * t2)) * (1 + t1 * t2) := by ring
      _ = (t1 + t2) * (1 + t1 * t2) + (-(t1 + t2)) := by rw [hc]
      _ = t1 * t2 * (t1 + t2) := by ring
  refine ⟨h1, ?_⟩
  rw [h1]
  ring

/-- Theorem 1.5(2): Full `S_3`-symmetric equivalence of the closed-triangle hyperbolic tangent locus
over any field `F`: whenever `1 + t1 * t2 ≠ 0`,
`t3 = -(t1 + t2) / (1 + t1 * t2) ↔ t1 + t2 + t3 + t1 * t2 * t3 = 0`. -/
theorem paper9_thm1_5_symmetric_zero_sum_tanh_equivalence
    {F : Type*} [Field F] (t1 t2 t3 : F) (hden : 1 + t1 * t2 ≠ 0) :
    (t3 = -(t1 + t2) / (1 + t1 * t2)) ↔ (t1 + t2 + t3 + t1 * t2 * t3 = 0) := by
  rw [eq_div_iff hden]
  constructor
  · intro h
    calc t1 + t2 + t3 + t1 * t2 * t3
        = (t1 + t2) + t3 * (1 + t1 * t2) := by ring
      _ = (t1 + t2) + (-(t1 + t2)) := by rw [h]
      _ = 0 := by ring
  · intro h
    calc t3 * (1 + t1 * t2)
        = (t1 + t2 + t3 + t1 * t2 * t3) - (t1 + t2) := by ring
      _ = 0 - (t1 + t2) := by rw [h]
      _ = -(t1 + t2) := by ring

/-- Theorem 1.5(3): Closed-triangle critical saddle value reduction to the triple-product formula:
when stationary edge ratios satisfy `2 * s_j / h_j = 2 * lam * t_j` (`j = 1, 2, 3`) and
`t3 = -(t1 + t2) / (1 + t1 * t2)`, the critical saddle phase `∑ (2 * s_j / h_j)` equals
`2 * lam * (t1 + t2 + t3) = -2 * lam * t1 * t2 * t3`. -/
theorem paper9_thm1_5_critical_saddle_phase_triple_product_formula
    (h1 h2 h3 s1 s2 s3 lam t1 t2 t3 : ℝ)
    (hh1 : h1 ≠ 0) (hh2 : h2 ≠ 0) (hh3 : h3 ≠ 0)
    (hs1 : s1 = lam * h1 * t1) (hs2 : s2 = lam * h2 * t2) (hs3 : s3 = lam * h3 * t3)
    (hden : 1 + t1 * t2 ≠ 0)
    (ht3 : t3 = -(t1 + t2) / (1 + t1 * t2)) :
    (2 * s1 / h1 + 2 * s2 / h2 + 2 * s3 / h3 = 2 * lam * (t1 + t2 + t3)) ∧
    (2 * s1 / h1 + 2 * s2 / h2 + 2 * s3 / h3 = -2 * lam * t1 * t2 * t3) := by
  have hsum : 2 * s1 / h1 + 2 * s2 / h2 + 2 * s3 / h3 = 2 * lam * (t1 + t2 + t3) := by
    rw [hs1, hs2, hs3]
    field_simp [hh1, hh2, hh3]
    ring
  have htrip := (paper9_thm1_5_hyperbolic_tangent_zero_sum_triple_product_identity t1 t2 hden).2
  refine ⟨hsum, ?_⟩
  rw [hsum, ht3, htrip]
  ring

/-- Theorem 1.5(4): Strict non-vanishing of the critical saddle phase on distinct twists:
whenever `lam ≠ 0`, `1 + t1 * t2 ≠ 0`, `t1 ≠ 0`, `t2 ≠ 0`, and `t1 + t2 ≠ 0`, putting
`t3 := -(t1 + t2) / (1 + t1 * t2)` yields `t3 ≠ 0` and `-2 * lam * t1 * t2 * t3 ≠ 0`. -/
theorem paper9_thm1_5_nonvanishing_critical_saddle_phase_on_distinct_twists
    (lam t1 t2 : ℝ)
    (hlam : lam ≠ 0) (hden : 1 + t1 * t2 ≠ 0)
    (ht1 : t1 ≠ 0) (ht2 : t2 ≠ 0) (hsum : t1 + t2 ≠ 0) :
    let t3 := -(t1 + t2) / (1 + t1 * t2)
    (t3 ≠ 0) ∧
    (2 * lam * (t1 + t2 + t3) = -2 * lam * t1 * t2 * t3) ∧
    (-2 * lam * t1 * t2 * t3 ≠ 0) := by
  dsimp only
  have ht3 : -(t1 + t2) / (1 + t1 * t2) ≠ 0 := div_ne_zero (neg_ne_zero.mpr hsum) hden
  have htrip := (paper9_thm1_5_hyperbolic_tangent_zero_sum_triple_product_identity t1 t2 hden).2
  have heq : 2 * lam * (t1 + t2 + -(t1 + t2) / (1 + t1 * t2)) =
      -2 * lam * t1 * t2 * (-(t1 + t2) / (1 + t1 * t2)) := by
    rw [htrip]
    ring
  have hprod : -2 * lam * t1 * t2 * (-(t1 + t2) / (1 + t1 * t2)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hlam) ht1) ht2) ht3
  exact ⟨ht3, heq, hprod⟩

/-- Theorem 1.5(5): Antipodal saddle-phase skew-symmetry under `(t1, t2, t3) ↦ (-t1, -t2, -t3)` and
unit Maslov conjugate signature cancellation `(a + i b)(a - i b) = a^2 + b^2 = 1` (because every
2D hyperbolic saddle with `det Hess < 0` has signature `(1, 1)` and Maslov phase `e^{i(π/4 - π/4)} = 1`). -/
theorem paper9_thm1_5_antipodal_saddle_phase_skew_symmetry_and_maslov_product
    (lam t1 t2 t3 a b : ℝ) (hunit : a ^ 2 + b ^ 2 = 1) :
    (-2 * lam * (-t1) * (-t2) * (-t3) = -(-2 * lam * t1 * t2 * t3)) ∧
    (2 * lam * ((-t1) + (-t2) + (-t3)) = -(2 * lam * (t1 + t2 + t3))) ∧
    (a * a - b * (-b) = 1 ∧ a * (-b) + b * a = 0) := by
  refine ⟨by ring, by ring, ⟨?_, by ring⟩⟩
  calc a * a - b * (-b) = a ^ 2 + b ^ 2 := by ring
    _ = 1 := hunit

/-- Theorem 1.5(6): Positive-branch strict positivity and upper envelope bounds:
for `lam > 0`, `0 < t1 < 1`, and `0 < t2 < 1` with `t3 := -(t1 + t2) / (1 + t1 * t2)`, one has
`-1 < t3 < 0` and `0 < Ψ := -2 * lam * t1 * t2 * t3 < 2 * lam * t1 * t2 < 2 * lam`. -/
theorem paper9_thm1_5_positive_branch_strict_positivity_and_bounds
    (lam t1 t2 : ℝ)
    (hlam : 0 < lam)
    (ht1_lo : 0 < t1) (ht1_hi : t1 < 1)
    (ht2_lo : 0 < t2) (ht2_hi : t2 < 1) :
    let t3 := -(t1 + t2) / (1 + t1 * t2)
    let Psi := -2 * lam * t1 * t2 * t3
    (-1 < t3 ∧ t3 < 0) ∧
    (Psi = 2 * lam * t1 * t2 * (-t3)) ∧
    (0 < Psi ∧ Psi < 2 * lam * t1 * t2 ∧ 2 * lam * t1 * t2 < 2 * lam) := by
  dsimp only
  have hden : 0 < 1 + t1 * t2 := by nlinarith
  have ht3_neg : -(t1 + t2) / (1 + t1 * t2) < 0 :=
    div_neg_of_neg_of_pos (by linarith) hden
  have hp2 : 0 < (1 - t1) * (1 - t2) := mul_pos (by linarith) (by linarith)
  have ht3_gt : -1 < -(t1 + t2) / (1 + t1 * t2) := by
    rw [lt_div_iff₀ hden]
    linarith
  have hnt3_pos : 0 < -(-(t1 + t2) / (1 + t1 * t2)) := by linarith
  have hnt3_lt1 : -(-(t1 + t2) / (1 + t1 * t2)) < 1 := by linarith
  have hbase_pos : 0 < 2 * lam * t1 * t2 :=
    mul_pos (mul_pos (mul_pos (by norm_num) hlam) ht1_lo) ht2_lo
  have hpsi_eq :
      -2 * lam * t1 * t2 * (-(t1 + t2) / (1 + t1 * t2)) =
        (2 * lam * t1 * t2) * (-(-(t1 + t2) / (1 + t1 * t2))) := by ring
  have hpsi_pos : 0 < (2 * lam * t1 * t2) * (-(-(t1 + t2) / (1 + t1 * t2))) :=
    mul_pos hbase_pos hnt3_pos
  have hpsi_lt : (2 * lam * t1 * t2) * (-(-(t1 + t2) / (1 + t1 * t2))) < 2 * lam * t1 * t2 := by
    have hm := mul_lt_mul_of_pos_left hnt3_lt1 hbase_pos
    linarith
  have hprod_lt1 : t1 * t2 < 1 := by nlinarith
  have htop_lt : 2 * lam * t1 * t2 < 2 * lam := by nlinarith
  rw [hpsi_eq]
  exact ⟨⟨ht3_gt, ht3_neg⟩, by ring, ⟨hpsi_pos, hpsi_lt, htop_lt⟩⟩

/-- Theorem 1.5(7): Hyperbolic tangent ordering on distinct ordered twists `0 < h1 < h2 < h3`:
whenever `1 < c1 < c2` and `t1, t2 > 0` satisfy `c1^2 * (1 - t1^2) = 1` and `c2^2 * (1 - t2^2) = 1`,
putting `t3 := -(t1 + t2) / (1 + t1 * t2)` yields `0 < t1 < t2 < -t3 < 1`. -/
theorem paper9_thm1_5_tanh_ordering_from_cosh_squared_ordering
    (c1 c2 t1 t2 : ℝ)
    (hc1 : 1 < c1) (hc12 : c1 < c2)
    (ht1_pos : 0 < t1) (ht2_pos : 0 < t2)
    (hid1 : c1 ^ 2 * (1 - t1 ^ 2) = 1)
    (hid2 : c2 ^ 2 * (1 - t2 ^ 2) = 1) :
    let t3 := -(t1 + t2) / (1 + t1 * t2)
    0 < t1 ∧ t1 < t2 ∧ t2 < -t3 ∧ -t3 < 1 := by
  dsimp only
  have hc1_pos : 0 < c1 := by linarith
  have hc2_pos : 0 < c2 := by linarith
  have h1mt1_pos : 0 < 1 - t1 ^ 2 := by
    by_contra hle
    push_neg at hle
    have hnp : c1 ^ 2 * (1 - t1 ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg c1) hle
    linarith
  have h1mt2_pos : 0 < 1 - t2 ^ 2 := by
    by_contra hle
    push_neg at hle
    have hnp : c2 ^ 2 * (1 - t2 ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg c2) hle
    linarith
  have ht1_lt1 : t1 < 1 := by nlinarith
  have ht2_lt1 : t2 < 1 := by nlinarith
  have hc12_sq : c1 ^ 2 < c2 ^ 2 := by nlinarith
  have hdiff_t : 0 < t2 ^ 2 - t1 ^ 2 := by
    have hmul_eq : c1 ^ 2 * (1 - t1 ^ 2) = c2 ^ 2 * (1 - t2 ^ 2) := by linarith
    nlinarith [hmul_eq, hc12_sq, h1mt1_pos, h1mt2_pos]
  have ht12 : t1 < t2 := by nlinarith
  have hden : 0 < 1 + t1 * t2 := by nlinarith
  have hgap : -(-(t1 + t2) / (1 + t1 * t2)) - t2 = (t1 * (1 - t2 ^ 2)) / (1 + t1 * t2) := by
    field_simp [ne_of_gt hden]
    ring
  have hgap_pos : 0 < (t1 * (1 - t2 ^ 2)) / (1 + t1 * t2) :=
    div_pos (mul_pos ht1_pos h1mt2_pos) hden
  have hp2 : 0 < (1 - t1) * (1 - t2) := mul_pos (by linarith) (by linarith)
  have hnt3_lt1 : -(-(t1 + t2) / (1 + t1 * t2)) < 1 := by
    have hrew : -(-(t1 + t2) / (1 + t1 * t2)) = (t1 + t2) / (1 + t1 * t2) := by ring
    rw [hrew, div_lt_iff₀ hden]
    linarith
  exact ⟨ht1_pos, ht12, by linarith, hnt3_lt1⟩

/-- Theorem 1.5(8): Concrete rational zero-sum hyperbolic tangent triple-product witness at
`(t1, t2) = (1 / 4, 1 / 3)`: `t3 = -7 / 13`, `t1 + t2 + t3 = 7 / 156 = -t1 * t2 * t3`, and
`Ψ = 7 * lam / 78`. -/
theorem paper9_thm1_5_concrete_rational_triple_product_phase_witness (lam : ℝ) :
    (-((1 : ℝ) / 4 + 1 / 3) / (1 + (1 / 4) * (1 / 3)) = -7 / 13) ∧
    ((1 : ℝ) / 4 + 1 / 3 + (-7 / 13) = 7 / 156 ∧
      -(((1 : ℝ) / 4) * (1 / 3) * (-7 / 13)) = 7 / 156) ∧
    (-2 * lam * ((1 : ℝ) / 4) * (1 / 3) * (-7 / 13) = (7 / 78) * lam) := by
  exact ⟨by norm_num, ⟨by norm_num, by norm_num⟩, by ring⟩

-- ============================================================================
-- Section 1.6: Theorem 1.6 -- Envelope Gradient & B-Process Sweet-Spot Window
-- ============================================================================

/-- Theorem 1.6(1): Envelope-theorem exact critical saddle gradient `g_j = -2 * lam * t_j / h_j`
(matching `-2 * s_j / h_j^2` at `s_j = lam * h_j * t_j`) and Euler homogeneous degree-`(-1)`
identity `h1 * g1 + h2 * g2 + h3 * g3 = -2 * lam * (t1 + t2 + t3) = -Ψ`. -/
theorem paper9_thm1_6_envelope_gradient_and_euler_degree_minus_one_homogeneity
    (h1 h2 h3 s1 lam t1 t2 t3 : ℝ)
    (hh1 : h1 ≠ 0) (hh2 : h2 ≠ 0) (hh3 : h3 ≠ 0)
    (hs1 : s1 = lam * h1 * t1)
    (hden : 1 + t1 * t2 ≠ 0)
    (ht3 : t3 = -(t1 + t2) / (1 + t1 * t2)) :
    let Psi := -2 * lam * t1 * t2 * t3
    let g1 := -2 * lam * t1 / h1
    let g2 := -2 * lam * t2 / h2
    let g3 := -2 * lam * t3 / h3
    (-(2 * s1) / h1 ^ 2 = g1) ∧
    (h1 * g1 + h2 * g2 + h3 * g3 = -2 * lam * (t1 + t2 + t3)) ∧
    (h1 * g1 + h2 * g2 + h3 * g3 = -Psi) := by
  dsimp only
  have henv1 : -(2 * s1) / h1 ^ 2 = -2 * lam * t1 / h1 := by
    rw [hs1]
    field_simp [hh1]
    try ring
  have htrip := (paper9_thm1_5_hyperbolic_tangent_zero_sum_triple_product_identity t1 t2 hden).2
  have hsum : h1 * (-2 * lam * t1 / h1) + h2 * (-2 * lam * t2 / h2) + h3 * (-2 * lam * t3 / h3) =
      -2 * lam * (t1 + t2 + t3) := by
    rw [mul_div_cancel₀ (-2 * lam * t1) hh1,
        mul_div_cancel₀ (-2 * lam * t2) hh2,
        mul_div_cancel₀ (-2 * lam * t3) hh3]
    ring
  refine ⟨henv1, hsum, ?_⟩
  rw [hsum, ht3, htrip]
  ring

/-- Theorem 1.6(2): Full-cone opposite-sign partial derivatives (`g1 < 0, g2 < 0, g3 > 0`),
transverse strict negativity `g1 - g3 < 0`, sum-preserving transverse shear strict positivity
`g3 - g1 = 2 * lam * (t1 / h1 + (-t3) / h3) > 0`, and projective non-radiality
`¬ ∃ alpha, g1 = alpha * h1 ∧ g3 = alpha * h3`. -/
theorem paper9_thm1_6_opposite_sign_transverse_negativity_and_nonradiality
    (h1 h2 h3 lam t1 t2 t3 : ℝ)
    (hh1 : 0 < h1) (hh2 : 0 < h2) (hh3 : 0 < h3) (hlam : 0 < lam)
    (ht1 : 0 < t1) (ht2 : 0 < t2) (ht3 : t3 < 0) :
    let g1 := -2 * lam * t1 / h1
    let g2 := -2 * lam * t2 / h2
    let g3 := -2 * lam * t3 / h3
    (g1 < 0 ∧ g2 < 0 ∧ 0 < g3) ∧
    (g1 - g3 < 0 ∧ g3 - g1 = 2 * lam * (t1 / h1 + (-t3) / h3) ∧ 0 < g3 - g1) ∧
    ¬ (∃ alpha : ℝ, g1 = alpha * h1 ∧ g3 = alpha * h3) := by
  dsimp only
  have hnum1 : -2 * lam * t1 < 0 := by
    have hp : 0 < 2 * lam * t1 := mul_pos (mul_pos (by norm_num) hlam) ht1
    linarith
  have hnum2 : -2 * lam * t2 < 0 := by
    have hp : 0 < 2 * lam * t2 := mul_pos (mul_pos (by norm_num) hlam) ht2
    linarith
  have hnum3 : 0 < -2 * lam * t3 := by
    have hp : 0 < (2 * lam) * (-t3) := mul_pos (mul_pos (by norm_num) hlam) (by linarith)
    linarith
  have hg1 : -2 * lam * t1 / h1 < 0 := div_neg_of_neg_of_pos hnum1 hh1
  have hg2 : -2 * lam * t2 / h2 < 0 := div_neg_of_neg_of_pos hnum2 hh2
  have hg3 : 0 < -2 * lam * t3 / h3 := div_pos hnum3 hh3
  have hshear_eq : (-2 * lam * t3 / h3) - (-2 * lam * t1 / h1) =
      2 * lam * (t1 / h1 + (-t3) / h3) := by ring
  refine ⟨⟨hg1, hg2, hg3⟩, ⟨by linarith, hshear_eq, by linarith⟩, ?_⟩
  rintro ⟨alpha, ha1, ha3⟩
  have halpha_neg : alpha < 0 := by
    by_contra hge
    push_neg at hge
    have hnn : 0 ≤ alpha * h1 := mul_nonneg hge (le_of_lt hh1)
    linarith
  have hneg3 : alpha * h3 < 0 := mul_neg_of_neg_of_pos halpha_neg hh3
  linarith

/-- Theorem 1.6(3): Quantitative transverse plane directional derivative bound (`g1 - g3 ≤ -(a + b) < 0`
and `g3 - g1 ≥ a + b > 0`) and van der Corput `B`-process square-root dual-phase twist gradient
non-vanishing `(k_X / sqrt_term) * g1 < 0 < (k_X / sqrt_term) * g3`. -/
theorem paper9_thm1_6_transverse_directional_bound_and_dual_phase_gradient
    (k_X sqrt_term g1 g3 a b : ℝ)
    (hk : 0 < k_X) (hsq : 0 < sqrt_term)
    (ha : 0 < a) (hb : 0 < b)
    (hg1 : g1 ≤ -a) (hg3 : b ≤ g3) :
    (g1 - g3 ≤ -(a + b) ∧ a + b ≤ g3 - g1) ∧
    ((k_X / sqrt_term) * g1 < 0 ∧ 0 < (k_X / sqrt_term) * g3 ∧
      (k_X / sqrt_term) * g1 - (k_X / sqrt_term) * g3 < 0) := by
  have hc : 0 < k_X / sqrt_term := div_pos hk hsq
  have h1 : (k_X / sqrt_term) * g1 < 0 := mul_neg_of_pos_of_neg hc (by linarith)
  have h3 : 0 < (k_X / sqrt_term) * g3 := mul_pos hc (by linarith)
  exact ⟨⟨by linarith, by linarith⟩, ⟨h1, h3, by linarith⟩⟩

/-- Theorem 1.6(4): Concrete rational envelope-gradient, Euler degree-`(-1)` homogeneity, and
transverse shear witness at `(h1, h2, h3) = (9, 10, 11)`, `(t1, t2, t3) = (1/4, 1/3, -7/13)`, `lam = 1`. -/
theorem paper9_thm1_6_concrete_rational_envelope_gradient_witness :
    let g1 : ℝ := -2 * 1 * (1 / 4) / 9
    let g2 : ℝ := -2 * 1 * (1 / 3) / 10
    let g3 : ℝ := -2 * 1 * (-7 / 13) / 11
    let Psi : ℝ := -2 * 1 * (1 / 4) * (1 / 3) * (-7 / 13)
    (g1 = -1 / 18 ∧ g2 = -1 / 15 ∧ g3 = 14 / 143) ∧
    (9 * g1 + 10 * g2 + 11 * g3 = -7 / 78 ∧ -Psi = -7 / 78) ∧
    (g3 - g1 = 395 / 2574 ∧ (0 : ℝ) < 395 / 2574) := by
  dsimp only
  exact ⟨⟨by norm_num, by norm_num, by norm_num⟩,
         ⟨by norm_num, by norm_num⟩,
         ⟨by norm_num, by norm_num⟩⟩

/-- Theorem 1.6(5): Row 3 frontier global van der Corput `B`-process sweet-spot window `Y ≪ Λ_anc ≪ Y^2`
(`+0.082800` lower margin and `+0.206500` upper margin globally; `+0.111000` and `+0.289000` at
the symmetric benchmark `(sig, eta3) = (0.5110, 0.6000)`). -/
theorem paper9_thm1_6_row3_vdc_b_process_sweet_spot_window
    (sig eta3 : ℝ)
    (hsig_lo : 5103 / 10000 ≤ sig) (hsig_hi : sig ≤ 5110 / 10000)
    (heta_lo : 5725 / 10000 ≤ eta3) (heta_hi : eta3 ≤ 64125 / 100000) :
    (1 - (1 - eta3) - (eta3 - sig) = sig) ∧
    (828 / 10000 ≤ sig - (1 - eta3) ∧ 2065 / 10000 ≤ 2 * (1 - eta3) - sig) ∧
    ((5110 : ℝ) / 10000 - (1 - 6000 / 10000) = 111 / 1000 ∧
      2 * (1 - (6000 : ℝ) / 10000) - 5110 / 10000 = 289 / 1000) := by
  exact ⟨by ring, ⟨by linarith, by linarith⟩, ⟨by norm_num, by norm_num⟩⟩

/-- Theorem 1.6(6): `shared-r` global van der Corput `B`-process sweet-spot window `Y ≪ Λ_anc ≪ Y^2`
(`+0.016054` lower margin and `+0.281602` upper margin across `100%` of `shared-r`). -/
theorem paper9_thm1_6_shared_r_vdc_b_process_sweet_spot_window
    (sigp xr h_exp : ℝ)
    (hsigp_lo : 570182 / 1000000 ≤ sigp) (hsigp_hi : sigp ≤ 570288 / 1000000)
    (hxr_lo : 120002 / 1000000 ≤ xr) (hxr_hi : xr ≤ 120004 / 1000000)
    (hh_lo : 352478 / 1000000 ≤ h_exp) (hh_hi : h_exp ≤ 364314 / 1000000) :
    (1 - (1 - sigp - xr) - h_exp = sigp + xr - h_exp) ∧
    (16054 / 1000000 ≤ (sigp + xr - h_exp) - (1 - sigp - xr)) ∧
    (281602 / 1000000 ≤ 2 * (1 - sigp - xr) - (sigp + xr - h_exp)) := by
  exact ⟨by ring, by linarith, by linarith⟩

/-- Theorem 1.6(7): Exact reciprocal anchor phase stationary-point inversion `C_phase / y^2 = k ↔
y^2 = C_phase / k` over any field `F` (`y, k ≠ 0`) and strict dual-frequency length contraction
`0 < k_exp := lam_exp - y_exp ≤ y_exp - d2 < y_exp`. -/
theorem paper9_thm1_6_reciprocal_stationary_inversion_and_dual_length_contraction
    {F : Type*} [Field F] (C_phase y k : F) (hy : y ≠ 0) (hk : k ≠ 0)
    (y_exp lam_exp d1 d2 : ℝ)
    (hd1 : 0 < d1) (hd2 : 0 < d2)
    (hlo : d1 ≤ lam_exp - y_exp) (hhi : d2 ≤ 2 * y_exp - lam_exp) :
    ((C_phase / y ^ 2 = k) ↔ (y ^ 2 = C_phase / k)) ∧
    (0 < lam_exp - y_exp ∧ lam_exp - y_exp ≤ y_exp - d2 ∧ lam_exp - y_exp < y_exp) := by
  have hy2 : y ^ 2 ≠ 0 := pow_ne_zero 2 hy
  refine ⟨?_, ⟨by linarith, by linarith, by linarith⟩⟩
  rw [div_eq_iff hy2, eq_div_iff hk, mul_comm]
  exact eq_comm

/-- Theorem 1.6(8): Dual-frontier van der Corput `B`-process smooth-anchor contraction saving
exponents: `(sig / 2) - (1 - eta3) ≤ -10325 / 100000 = -0.103250 < 0` on Row 3 frontier (`-0.144500`
at `(0.5110, 0.6000)`) and `≤ -140801 / 1000000 = -0.140801 < 0` on `shared-r`. -/
theorem paper9_thm1_6_dual_frontier_b_process_smooth_anchor_saving_exponents
    (sig eta3 sigp xr h_exp : ℝ)
    (hsig : sig ≤ 5110 / 10000) (heta : eta3 ≤ 64125 / 100000)
    (hsigp : sigp ≤ 570288 / 1000000) (hxr : xr ≤ 120004 / 1000000)
    (hh : 352478 / 1000000 ≤ h_exp) :
    ((sig / 2) - (1 - eta3) ≤ -10325 / 100000) ∧
    (((5110 : ℝ) / 10000) / 2 - (1 - 6000 / 10000) = -1445 / 10000) ∧
    (((sigp + xr - h_exp) / 2) - (1 - sigp - xr) ≤ -140801 / 1000000) := by
  exact ⟨by linarith, by norm_num, by linarith⟩

end GoldbachZfcReduction
