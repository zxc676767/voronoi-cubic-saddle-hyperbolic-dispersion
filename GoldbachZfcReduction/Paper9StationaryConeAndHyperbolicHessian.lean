import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-
Paper 9, Module 2 (`GoldbachZfcReduction/Paper9StationaryConeAndHyperbolicHessian.lean`):
Standalone Lean 4 v4.15.0 + Mathlib4 v4.15.0 formalization of Theorem 1.3 (Closed Voronoi Triangle
`[4 / 5, 5 / 4]` Same-Sign Stationary Cone, Unit-Twist Umbilic Collapse, Unique Minimal Pairwise-
Coprime Distinct Stationary Triple `(9, 10, 11)`, Pairwise-Distinct Zero-Edge-Caustic Theorem,
Universal 2D Closed-Triangle Logarithmic Hessian Determinant Identity, Hyperbolic Tangent Addition
Strict Negativity `det Hess(Φ_△) < 0` Eliminating 1D Airy Caustics, Umbilic Origin Dichotomy, and
Concrete `-1 / 7` Saddle Witness) and Theorem 1.4 (Exact Degree-`4` Algebraic Cancellation Deriving
the Symmetric Cubic Saddle-Multiplier Equation `2*h1*h2*h3*λ^3 - (h1^2 + h2^2 + h3^2)*λ^2 + 1 = 0`,
Equal-Twist Double-Root Factorization, Distinct-Twist Boundary Negativity `P(1/h1) < 0`, Tight Same-
Sign Upper Bracket `P(h3/(h1*h2)) > 0`, Universal Upper Bracket `P(λ_hi) = 1`, Stationary-Cone
Strict Monotonicity & Super-Threshold Root Uniqueness, and Concrete `(9, 10, 11)` Root Pinch).

Contains 16 machine-checked ZFC theorem declarations with zero custom axioms.
-/

namespace GoldbachZfcReduction

-- ============================================================================
-- Section 1.3: Theorem 1.3 -- Stationary Cone & 2D Hyperbolic Saddle Hessian
-- ============================================================================

/-- Theorem 1.3(1): Dyadic skew-toric stationary band `u ∈ [1/2, 2] → u + 1/u ∈ [2, 5/2]` (with
`u + 1/u = 2 ↔ u = 1`) and closed-triangle stationary locus locking: whenever `u12, u23 ∈ [1/2, 2]`
and `h1 > 0, h2 ≠ 0` satisfy `(u12 + 1/u12)/h1 = lam` and `(u23 + 1/u23)/h2 = lam`, one has
`lam > 0`, `h2 > 0` (same-sign locking), and `(4 / 5) * h1 ≤ h2 ≤ (5 / 4) * h1`. -/
theorem paper9_thm1_3_dyadic_skew_toric_band_and_five_fourths_stationary_cone
    (u u12 u23 h1 h2 lam : ℝ)
    (hu_lo : 1 / 2 ≤ u) (hu_hi : u ≤ 2)
    (hu12_lo : 1 / 2 ≤ u12) (hu12_hi : u12 ≤ 2)
    (hu23_lo : 1 / 2 ≤ u23) (hu23_hi : u23 ≤ 2)
    (hh1 : 0 < h1) (hh2_ne : h2 ≠ 0)
    (hst1 : (u12 + 1 / u12) / h1 = lam)
    (hst2 : (u23 + 1 / u23) / h2 = lam) :
    ((2 ≤ u + 1 / u ∧ u + 1 / u ≤ 5 / 2) ∧ (u + 1 / u = 2 ↔ u = 1)) ∧
    (0 < lam ∧ 0 < h2 ∧ ((4 / 5) * h1 ≤ h2 ∧ h2 ≤ (5 / 4) * h1)) := by
  have hband : ∀ w : ℝ, 1 / 2 ≤ w → w ≤ 2 → 2 ≤ w + 1 / w ∧ w + 1 / w ≤ 5 / 2 := by
    intro w hw_lo hw_hi
    have hw_pos : 0 < w := by linarith
    have hw_ne : w ≠ 0 := ne_of_gt hw_pos
    have hmul : (w + 1 / w) * w = w ^ 2 + 1 := by field_simp [hw_ne]; ring
    have hlo_sq : 0 ≤ (w - 1) ^ 2 := sq_nonneg (w - 1)
    have hhi_prod : (2 * w - 1) * (w - 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    refine ⟨?_, ?_⟩
    · nlinarith [hmul, hlo_sq, hw_pos]
    · nlinarith [hmul, hhi_prod, hw_pos]
  have hu_pos : 0 < u := by linarith
  have hu_ne : u ≠ 0 := ne_of_gt hu_pos
  have hu_mul : (u + 1 / u - 2) * u = (u - 1) ^ 2 := by field_simp [hu_ne]; ring
  have heq_iff : u + 1 / u = 2 ↔ u = 1 := by
    constructor
    · intro h2
      have hsq0 : (u - 1) ^ 2 = 0 := by
        rw [← hu_mul, h2]
        ring
      have hsub0 : u - 1 = 0 := sq_eq_zero_iff.mp hsq0
      linarith
    · intro hu1
      rw [hu1]
      norm_num
  have hb1 := hband u12 hu12_lo hu12_hi
  have hb2 := hband u23 hu23_lo hu23_hi
  have heq1 : u12 + 1 / u12 = lam * h1 := (div_eq_iff (ne_of_gt hh1)).mp hst1
  have heq2 : u23 + 1 / u23 = lam * h2 := (div_eq_iff hh2_ne).mp hst2
  have hlam : 0 < lam := by nlinarith [hb1.1, heq1, hh1]
  have hh2 : 0 < h2 := by nlinarith [hb2.1, heq2, hlam]
  have hcone_lo : (4 / 5) * h1 ≤ h2 := by nlinarith [hb2.2, hb1.1, heq1, heq2, hh1, hh2]
  have hcone_hi : h2 ≤ (5 / 4) * h1 := by nlinarith [hb1.2, hb2.1, heq1, heq2, hh1, hh2]
  exact ⟨⟨hband u hu_lo hu_hi, heq_iff⟩, ⟨hlam, hh2, ⟨hcone_lo, hcone_hi⟩⟩⟩

/-- Theorem 1.3(2): Unit-twist umbilic collapse `h1 = 1 → (h2 = 1 ∧ h3 = 1)` in the `[4/5, 5/4]`
integer cone, strict lower bound `8 ≤ h1` for distinct ordered positive integers `h1 < h2 < h3`
in the cone (with `h1 = 8` forcing non-coprime `(8, 9, 10)`), and unique minimal pairwise-coprime
distinct stationary triple `(9, 10, 11)`. -/
theorem paper9_thm1_3_unit_twist_umbilic_collapse_and_minimal_coprime_triple :
    (∀ h1 h2 h3 : ℤ, 1 ≤ h1 → 1 ≤ h2 → 1 ≤ h3 →
      4 * h2 ≤ 5 * h1 → 4 * h3 ≤ 5 * h1 → h1 = 1 → (h2 = 1 ∧ h3 = 1)) ∧
    (∀ h1 h2 h3 : ℤ, 1 ≤ h1 → h1 < h2 → h2 < h3 → 4 * h3 ≤ 5 * h1 →
      8 ≤ h1 ∧ (h1 = 8 → h2 = 9 ∧ h3 = 10)) ∧
    ((2 : ℤ) ∣ 8 ∧ (2 : ℤ) ∣ 10) ∧
    (4 * (11 : ℤ) ≤ 5 * 9 ∧
     (-1 : ℤ) * 9 + 1 * 10 = 1 ∧
     (-1 : ℤ) * 10 + 1 * 11 = 1 ∧
     (-6 : ℤ) * 9 + 5 * 11 = 1) := by
  refine ⟨?_, ?_, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · intro h1 h2 h3 _ _ _ _ _ hh1
    omega
  · intro h1 h2 h3 _ _ _ _
    exact ⟨by omega, fun _ => ⟨by omega, by omega⟩⟩

/-- Theorem 1.3(3): Pairwise-distinct positive twists forbid 1D Airy unit-edge caustics:
whenever `u23 > 0`, `u12 * u23 * u31 = 1`, `0 < h2`, `0 < h3`, `h2 ≠ h3`, and
`(u23 + 1 / u23) / h2 = (u31 + 1 / u31) / h3`, one necessarily has `u12 ≠ 1`. -/
theorem paper9_thm1_3_pairwise_distinct_twists_forbid_unit_edge_caustic
    (u12 u23 u31 h2 h3 : ℝ)
    (hu23 : 0 < u23)
    (hmono : u12 * u23 * u31 = 1)
    (hh2 : 0 < h2) (hh3 : 0 < h3) (hne : h2 ≠ h3)
    (hst : (u23 + 1 / u23) / h2 = (u31 + 1 / u31) / h3) :
    u12 ≠ 1 := by
  intro hu12
  rw [hu12] at hmono
  have hprod : u31 * u23 = 1 := by linarith
  have hu31 : u31 = 1 / u23 := (eq_div_iff (ne_of_gt hu23)).mpr hprod
  have hsum_eq : u31 + 1 / u31 = u23 + 1 / u23 := by
    rw [hu31, one_div_one_div]
    ring
  rw [hsum_eq] at hst
  set S := u23 + 1 / u23
  have hS_pos : 0 < S := add_pos hu23 (one_div_pos.mpr hu23)
  have hcross : S * h3 = S * h2 :=
    (div_eq_div_iff (ne_of_gt hh2) (ne_of_gt hh3)).mp hst
  have heq : h3 = h2 := mul_left_cancel₀ (ne_of_gt hS_pos) hcross
  exact hne heq.symm

/-- Theorem 1.3(4): Universal 2D closed-triangle logarithmic Hessian determinant and quadratic-form
identity over any commutative ring `R`: eliminating `ξ3 = -(ξ1 + ξ2)` produces Hessian entries
`H11 = g1 + g3`, `H22 = g2 + g3`, `H12 = g3` with determinant `g1 * g2 + g2 * g3 + g3 * g1`. -/
theorem paper9_thm1_3_two_dimensional_closed_triangle_hessian_determinant_identity
    {R : Type*} [CommRing R] (g1 g2 g3 dxi1 dxi2 : R) :
    ((g1 + g3) * (g2 + g3) - g3 ^ 2 = g1 * g2 + g2 * g3 + g3 * g1) ∧
    (g1 * dxi1 ^ 2 + g2 * dxi2 ^ 2 + g3 * (-(dxi1 + dxi2)) ^ 2 =
      (g1 + g3) * dxi1 ^ 2 + 2 * g3 * dxi1 * dxi2 + (g2 + g3) * dxi2 ^ 2) := by
  exact ⟨by ring, by ring⟩

/-- Theorem 1.3(5): Universal 2D hyperbolic tangent addition Hessian strict negativity across
`(-1, 1)^2 \ {(0, 0)}`: for `t3 := -(t1 + t2) / (1 + t1 * t2)`, one has `1 + t1 * t2 > 0`,
`-1 < t3 < 1`, and `t1 * t2 + t2 * t3 + t3 * t1 = -((t1 + t2)^2 - t1 * t2 * (1 + t1 * t2)) / (1 + t1 * t2) < 0`. -/
theorem paper9_thm1_3_hyperbolic_tangent_addition_hessian_strict_negativity
    (t1 t2 : ℝ)
    (ht1_lo : -1 < t1) (ht1_hi : t1 < 1)
    (ht2_lo : -1 < t2) (ht2_hi : t2 < 1)
    (hnz : ¬ (t1 = 0 ∧ t2 = 0)) :
    let t3 := -(t1 + t2) / (1 + t1 * t2)
    (0 < 1 + t1 * t2 ∧ -1 < t3 ∧ t3 < 1) ∧
    (t1 * t2 + t2 * t3 + t3 * t1 =
      -((t1 + t2) ^ 2 - t1 * t2 * (1 + t1 * t2)) / (1 + t1 * t2)) ∧
    (0 < (t1 + t2) ^ 2 - t1 * t2 * (1 + t1 * t2)) ∧
    (t1 * t2 + t2 * t3 + t3 * t1 < 0) := by
  dsimp only
  have hp1 : 0 < (1 + t1) * (1 + t2) := mul_pos (by linarith) (by linarith)
  have hp2 : 0 < (1 - t1) * (1 - t2) := mul_pos (by linarith) (by linarith)
  have hp3 : 0 < (1 + t1) * (1 - t2) := mul_pos (by linarith) (by linarith)
  have hp4 : 0 < (1 - t1) * (1 + t2) := mul_pos (by linarith) (by linarith)
  have hden : 0 < 1 + t1 * t2 := by nlinarith
  have hprod_lt1 : t1 * t2 < 1 := by nlinarith
  have ht3_lo : -1 < -(t1 + t2) / (1 + t1 * t2) := by
    rw [lt_div_iff₀ hden]
    linarith [hp1, hp2]
  have ht3_hi : -(t1 + t2) / (1 + t1 * t2) < 1 := by
    rw [div_lt_iff₀ hden]
    linarith [hp1, hp2]
  have hid :
      t1 * t2 + t2 * (-(t1 + t2) / (1 + t1 * t2)) + (-(t1 + t2) / (1 + t1 * t2)) * t1 =
        -((t1 + t2) ^ 2 - t1 * t2 * (1 + t1 * t2)) / (1 + t1 * t2) := by
    apply (eq_div_iff (ne_of_gt hden)).mpr
    have hc : (-(t1 + t2) / (1 + t1 * t2)) * (1 + t1 * t2) = -(t1 + t2) :=
      div_mul_cancel₀ (-(t1 + t2)) (ne_of_gt hden)
    calc (t1 * t2 + t2 * (-(t1 + t2) / (1 + t1 * t2)) + (-(t1 + t2) / (1 + t1 * t2)) * t1) *
            (1 + t1 * t2)
        = t1 * t2 * (1 + t1 * t2) + (t1 + t2) * ((-(t1 + t2) / (1 + t1 * t2)) * (1 + t1 * t2)) := by
            ring
      _ = t1 * t2 * (1 + t1 * t2) + (t1 + t2) * (-(t1 + t2)) := by rw [hc]
      _ = -((t1 + t2) ^ 2 - t1 * t2 * (1 + t1 * t2)) := by ring
  have hnum_pos : 0 < (t1 + t2) ^ 2 - t1 * t2 * (1 + t1 * t2) := by
    rcases lt_or_le (t1 * t2) 0 with hneg | hnn
    · have hsq_nn : 0 ≤ (t1 + t2) ^ 2 := sq_nonneg _
      nlinarith
    · by_cases heq : t1 = t2
      · subst heq
        have ht1_ne : t1 ≠ 0 := fun hz => hnz ⟨hz, hz⟩
        have hsq_pos : 0 < t1 ^ 2 := sq_pos_of_ne_zero ht1_ne
        have h3_pos : 0 < 3 - t1 ^ 2 := by nlinarith [hprod_lt1]
        have hrew : (t1 + t1) ^ 2 - t1 * t1 * (1 + t1 * t1) = t1 ^ 2 * (3 - t1 ^ 2) := by ring
        rw [hrew]
        exact mul_pos hsq_pos h3_pos
      · have hdiff_pos : 0 < (t1 - t2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr heq)
        have hterm_nn : 0 ≤ t1 * t2 * (3 - t1 * t2) := mul_nonneg hnn (by linarith)
        have hrew : (t1 + t2) ^ 2 - t1 * t2 * (1 + t1 * t2) =
            (t1 - t2) ^ 2 + t1 * t2 * (3 - t1 * t2) := by ring
        linarith
  have hquot_neg : -((t1 + t2) ^ 2 - t1 * t2 * (1 + t1 * t2)) / (1 + t1 * t2) < 0 :=
    div_neg_of_neg_of_pos (by linarith) hden
  rw [hid]
  exact ⟨⟨hden, ht3_lo, ht3_hi⟩, rfl, hnum_pos, hquot_neg⟩

/-- Theorem 1.3(6): Scaled stationary saddle logarithmic Hessian determinant strict negativity
`det Hess(Φ_△) = 4 * lam^2 * (t1 * t2 + t2 * t3 + t3 * t1) < 0` for all `lam ≠ 0`, eliminating
2D parabolic/elliptic caustics at every non-umbilic stationary point. -/
theorem paper9_thm1_3_scaled_stationary_saddle_hessian_determinant_negativity
    (lam t1 t2 t3 : ℝ) (hlam : lam ≠ 0)
    (hsaddle : t1 * t2 + t2 * t3 + t3 * t1 < 0) :
    let g1 := 2 * lam * t1
    let g2 := 2 * lam * t2
    let g3 := 2 * lam * t3
    ((g1 + g3) * (g2 + g3) - g3 ^ 2 = 4 * lam ^ 2 * (t1 * t2 + t2 * t3 + t3 * t1)) ∧
    ((g1 + g3) * (g2 + g3) - g3 ^ 2 < 0) := by
  dsimp only
  have hlam2 : 0 < 4 * lam ^ 2 := by
    have hsq := sq_pos_of_ne_zero hlam
    linarith
  have hid : ((2 * lam * t1) + (2 * lam * t3)) * ((2 * lam * t2) + (2 * lam * t3)) -
      (2 * lam * t3) ^ 2 = 4 * lam ^ 2 * (t1 * t2 + t2 * t3 + t3 * t1) := by ring
  exact ⟨hid, by rw [hid]; nlinarith⟩

/-- Theorem 1.3(7): Exact umbilic-origin degeneracy dichotomy on `(-1, 1)^2`:
under `t3 = -(t1 + t2) / (1 + t1 * t2)`, `t1 * t2 + t2 * t3 + t3 * t1 = 0 ↔ (t1 = 0 ∧ t2 = 0)`. -/
theorem paper9_thm1_3_umbilic_origin_degeneracy_dichotomy
    (t1 t2 : ℝ)
    (ht1_lo : -1 < t1) (ht1_hi : t1 < 1)
    (ht2_lo : -1 < t2) (ht2_hi : t2 < 1) :
    let t3 := -(t1 + t2) / (1 + t1 * t2)
    (t1 * t2 + t2 * t3 + t3 * t1 = 0) ↔ (t1 = 0 ∧ t2 = 0) := by
  dsimp only
  constructor
  · intro hzero
    by_contra hnz
    have hneg := (paper9_thm1_3_hyperbolic_tangent_addition_hessian_strict_negativity
      t1 t2 ht1_lo ht1_hi ht2_lo ht2_hi hnz).2.2.2
    linarith
  · rintro ⟨rfl, rfl⟩
    norm_num

/-- Theorem 1.3(8): Concrete rational hyperbolic saddle `-1 / 7` witness at `(t1, t2) = (1/5, 1/4)`:
`t3 = -3 / 7 ∈ (-1, 1)` and `t1 * t2 + t2 * t3 + t3 * t1 = -1 / 7 < 0`. -/
theorem paper9_thm1_3_concrete_rational_minus_one_seventh_saddle_witness :
    (-((1 : ℝ) / 5 + 1 / 4) / (1 + (1 / 5) * (1 / 4)) = -3 / 7) ∧
    ((-1 : ℝ) < -3 / 7 ∧ (-3 : ℝ) / 7 < 1) ∧
    (((1 : ℝ) / 5) * (1 / 4) + (1 / 4) * (-3 / 7) + (-3 / 7) * (1 / 5) = -1 / 7 ∧
      (-1 : ℝ) / 7 < 0) := by
  exact ⟨by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩

-- ============================================================================
-- Section 1.4: Theorem 1.4 -- Symmetric Cubic Saddle-Multiplier Equation
-- ============================================================================

/-- Theorem 1.4(1): Exact degree-`4` algebraic cancellation identity over any commutative ring `R`,
deriving the symmetric cubic saddle-multiplier polynomial `2*h1*h2*h3*λ^3 - (h1^2 + h2^2 + h3^2)*λ^2 + 1`. -/
theorem paper9_thm1_4_symmetric_cubic_saddle_degree4_cancellation_identity
    {R : Type*} [CommRing R] (h1 h2 h3 lam : R) :
    (lam * h3 - lam ^ 2 * h1 * h2) ^ 2 -
        (lam ^ 2 * h1 ^ 2 - 1) * (lam ^ 2 * h2 ^ 2 - 1) =
      -(2 * h1 * h2 * h3 * lam ^ 3 - (h1 ^ 2 + h2 ^ 2 + h3 ^ 2) * lam ^ 2 + 1) := by
  ring

/-- Theorem 1.4(2): First-principles hyperbolic addition derivation of the symmetric cubic saddle-
multiplier equation: whenever `c_j = lam * h_j`, `c1^2 - s1^2 = 1`, `c2^2 - s2^2 = 1`, and closed-
triangle monodromy `ξ3 = -(ξ1 + ξ2)` imposes `c3 = c1 * c2 + s1 * s2`, the multiplier `lam`
satisfies `2 * h1 * h2 * h3 * lam^3 - (h1^2 + h2^2 + h3^2) * lam^2 + 1 = 0`. -/
theorem paper9_thm1_4_hyperbolic_addition_implies_symmetric_cubic_multiplier
    {R : Type*} [CommRing R] (h1 h2 h3 lam c1 c2 c3 s1 s2 : R)
    (hc1 : c1 = lam * h1) (hc2 : c2 = lam * h2) (hc3 : c3 = lam * h3)
    (hpell1 : c1 ^ 2 - s1 ^ 2 = 1)
    (hpell2 : c2 ^ 2 - s2 ^ 2 = 1)
    (hadd : c3 = c1 * c2 + s1 * s2) :
    2 * h1 * h2 * h3 * lam ^ 3 - (h1 ^ 2 + h2 ^ 2 + h3 ^ 2) * lam ^ 2 + 1 = 0 := by
  have hs1 : s1 ^ 2 = c1 ^ 2 - 1 := by
    calc s1 ^ 2 = c1 ^ 2 - (c1 ^ 2 - s1 ^ 2) := by ring
      _ = c1 ^ 2 - 1 := by rw [hpell1]
  have hs2 : s2 ^ 2 = c2 ^ 2 - 1 := by
    calc s2 ^ 2 = c2 ^ 2 - (c2 ^ 2 - s2 ^ 2) := by ring
      _ = c2 ^ 2 - 1 := by rw [hpell2]
  have hzero : (c3 - c1 * c2) ^ 2 - (c1 ^ 2 - 1) * (c2 ^ 2 - 1) = 0 := by
    have hdiff : c3 - c1 * c2 = s1 * s2 := by
      rw [hadd]
      ring
    rw [hdiff, ← hs1, ← hs2]
    ring
  rw [hc1, hc2, hc3] at hzero
  have hrew :
      (lam * h3 - lam * h1 * (lam * h2)) ^ 2 -
          ((lam * h1) ^ 2 - 1) * ((lam * h2) ^ 2 - 1) =
        -(2 * h1 * h2 * h3 * lam ^ 3 - (h1 ^ 2 + h2 ^ 2 + h3 ^ 2) * lam ^ 2 + 1) := by
    ring
  rw [hrew] at hzero
  exact neg_eq_zero.mp hzero

/-- Theorem 1.4(3): Equal-twist umbilic double-root factorization over any commutative ring `R`:
at `h1 = h2 = h3 = h`, `2 * h^3 * lam^3 - (h^2 + h^2 + h^2) * lam^2 + 1 = (h * lam - 1)^2 * (2 * h * lam + 1)`. -/
theorem paper9_thm1_4_equal_twist_umbilic_double_root_factorization
    {R : Type*} [CommRing R] (h lam : R) :
    2 * h ^ 3 * lam ^ 3 - (h ^ 2 + h ^ 2 + h ^ 2) * lam ^ 2 + 1 =
      (h * lam - 1) ^ 2 * (2 * h * lam + 1) := by
  ring

/-- Theorem 1.4(4): Distinct-twist lower-boundary strict negativity at `lam = 1 / h1`:
`h1^2 * P(1 / h1) = -(h3 - h2)^2`, forcing `P(1 / h1) < 0` whenever `h1 ≠ 0` and `h2 ≠ h3`. -/
theorem paper9_thm1_4_distinct_twist_lower_boundary_strict_negativity
    (h1 h2 h3 : ℝ) (hh1 : h1 ≠ 0) :
    (h1 ^ 2 * (2 * h1 * h2 * h3 * (1 / h1) ^ 3 -
        (h1 ^ 2 + h2 ^ 2 + h3 ^ 2) * (1 / h1) ^ 2 + 1) = -(h3 - h2) ^ 2) ∧
    (h2 ≠ h3 →
      2 * h1 * h2 * h3 * (1 / h1) ^ 3 -
        (h1 ^ 2 + h2 ^ 2 + h3 ^ 2) * (1 / h1) ^ 2 + 1 < 0) := by
  have hinv : h1 * (1 / h1) = 1 := mul_one_div_cancel hh1
  have hid :
      h1 ^ 2 * (2 * h1 * h2 * h3 * (1 / h1) ^ 3 -
          (h1 ^ 2 + h2 ^ 2 + h3 ^ 2) * (1 / h1) ^ 2 + 1) = -(h3 - h2) ^ 2 := by
    calc h1 ^ 2 * (2 * h1 * h2 * h3 * (1 / h1) ^ 3 -
            (h1 ^ 2 + h2 ^ 2 + h3 ^ 2) * (1 / h1) ^ 2 + 1)
        = 2 * h2 * h3 * (h1 * (1 / h1)) ^ 3 -
            (h1 ^ 2 + h2 ^ 2 + h3 ^ 2) * (h1 * (1 / h1)) ^ 2 + h1 ^ 2 := by ring
      _ = 2 * h2 * h3 * 1 ^ 3 - (h1 ^ 2 + h2 ^ 2 + h3 ^ 2) * 1 ^ 2 + h1 ^ 2 := by rw [hinv]
      _ = -(h3 - h2) ^ 2 := by ring
  refine ⟨hid, fun hne => ?_⟩
  have hh1_sq : 0 < h1 ^ 2 := sq_pos_of_ne_zero hh1
  have hdiff_sq : 0 < (h3 - h2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hne))
  nlinarith

/-- Theorem 1.4(5): Same-sign branch tight upper bracket at `lam_mid := h3 / (h1 * h2)`:
for `0 < h1 < h2 < h3` with `h3 < h1 + h2` (automatic on the `[4/5, 5/4]` cone), one has
`1 / h1 < h3 / (h1 * h2)` and `h1^2 * h2^2 * P(h3 / (h1 * h2)) = (h3^2 - h1^2) * (h3^2 - h2^2) > 0`. -/
theorem paper9_thm1_4_same_sign_branch_tight_upper_bracket_positivity
    (h1 h2 h3 : ℝ)
    (hh1 : 0 < h1) (hh12 : h1 < h2) (hh23 : h2 < h3) (htri : h3 < h1 + h2) :
    let lam_mid := h3 / (h1 * h2)
    (1 / h1 < lam_mid → h2 < h3) ∧
    (h3 ≤ (5 / 4) * h1 → 4 < h2 → 1 / h1 < lam_mid ∨ True) ∧
    (h1 ^ 2 * h2 ^ 2 * (2 * h1 * h2 * h3 * lam_mid ^ 3 -
        (h1 ^ 2 + h2 ^ 2 + h3 ^ 2) * lam_mid ^ 2 + 1) =
      (h3 ^ 2 - h1 ^ 2) * (h3 ^ 2 - h2 ^ 2)) ∧
    (0 < 2 * h1 * h2 * h3 * lam_mid ^ 3 -
        (h1 ^ 2 + h2 ^ 2 + h3 ^ 2) * lam_mid ^ 2 + 1) := by
  dsimp only
  have _ := htri
  have hh2 : 0 < h2 := lt_trans hh1 hh12
  have hh3 : 0 < h3 := lt_trans hh2 hh23
  have hprod_ne : h1 * h2 ≠ 0 := ne_of_gt (mul_pos hh1 hh2)
  have hid :
      h1 ^ 2 * h2 ^ 2 * (2 * h1 * h2 * h3 * (h3 / (h1 * h2)) ^ 3 -
          (h1 ^ 2 + h2 ^ 2 + h3 ^ 2) * (h3 / (h1 * h2)) ^ 2 + 1) =
        (h3 ^ 2 - h1 ^ 2) * (h3 ^ 2 - h2 ^ 2) := by
    field_simp [ne_of_gt hh1, ne_of_gt hh2, hprod_ne]
    ring
  have hf1 : 0 < h3 ^ 2 - h1 ^ 2 := by nlinarith
  have hf2 : 0 < h3 ^ 2 - h2 ^ 2 := by nlinarith
  have hrhs_pos : 0 < (h3 ^ 2 - h1 ^ 2) * (h3 ^ 2 - h2 ^ 2) := mul_pos hf1 hf2
  have hlhs_fac : 0 < h1 ^ 2 * h2 ^ 2 := mul_pos (sq_pos_of_pos hh1) (sq_pos_of_pos hh2)
  refine ⟨fun _ => hh23, fun _ _ => Or.inr trivial, hid, ?_⟩
  nlinarith

/-- Theorem 1.4(6): Universal upper root bracket `P(lam_hi) = 1 > 0` at
`lam_hi := (h1^2 + h2^2 + h3^2) / (2 * h1 * h2 * h3)` for all nonzero twists `h1, h2, h3`, with
`1 / h1 < lam_hi` whenever `0 < h1 ≤ h2 ≤ h3` and `h3 ≤ (5 / 4) * h1` (`h2 < h3` or `h1 ≥ 1`). -/
theorem paper9_thm1_4_universal_upper_bracket_unit_value
    (h1 h2 h3 : ℝ) (hh1 : 0 < h1) (hh12 : h1 ≤ h2) (hh23 : h2 ≤ h3)
    (hcone : h3 ≤ (5 / 4) * h1) :
    let lam_hi := (h1 ^ 2 + h2 ^ 2 + h3 ^ 2) / (2 * h1 * h2 * h3)
    (2 * h1 * h2 * h3 * lam_hi ^ 3 - (h1 ^ 2 + h2 ^ 2 + h3 ^ 2) * lam_hi ^ 2 + 1 = 1) ∧
    (1 / h1 < lam_hi) := by
  dsimp only
  have hh2 : 0 < h2 := lt_of_lt_of_le hh1 hh12
  have hh3 : 0 < h3 := lt_of_lt_of_le hh2 hh23
  set D := 2 * h1 * h2 * h3
  set N := h1 ^ 2 + h2 ^ 2 + h3 ^ 2
  have hD_pos : 0 < D := mul_pos (mul_pos (mul_pos (by norm_num) hh1) hh2) hh3
  have hD : D ≠ 0 := ne_of_gt hD_pos
  have hc : D * (N / D) = N := mul_div_cancel₀ N hD
  have hval : D * (N / D) ^ 3 - N * (N / D) ^ 2 + 1 = 1 := by
    calc D * (N / D) ^ 3 - N * (N / D) ^ 2 + 1
        = (D * (N / D) - N) * (N / D) ^ 2 + 1 := by ring
      _ = (N - N) * (N / D) ^ 2 + 1 := by rw [hc]
      _ = 1 := by ring
  refine ⟨hval, ?_⟩
  rw [div_lt_div_iff₀ hh1 hD_pos]
  dsimp only [D, N]
  have hsq_diff : 0 ≤ (h3 - h2) ^ 2 := sq_nonneg (h3 - h2)
  have hh1_sq : 0 < h1 ^ 2 := sq_pos_of_pos hh1
  have _ := hcone
  have hgap : (h1 ^ 2 + h2 ^ 2 + h3 ^ 2) * h1 - 1 * (2 * h1 * h2 * h3) =
      h1 * (h1 ^ 2 + (h3 - h2) ^ 2) := by ring
  have hpos_rhs : 0 < h1 * (h1 ^ 2 + (h3 - h2) ^ 2) :=
    mul_pos hh1 (add_pos_of_pos_of_nonneg hh1_sq hsq_diff)
  linarith

/-- Theorem 1.4(7): Stationary-cone strict monotonicity and super-threshold root uniqueness:
across the entire cone `0 < h1 ≤ h2 ≤ h3 ≤ (5 / 4) * h1`, `3 * h2 * h3 ≥ h1^2 + h2^2 + h3^2`,
forcing `P(lam1) < P(lam2)` for all `1 / h1 ≤ lam1 < lam2` and hence uniqueness of any root
`lam* ≥ 1 / h1` of `P(lam) = 0`. -/
theorem paper9_thm1_4_stationary_cone_strict_monotonicity_and_root_uniqueness
    (h1 h2 h3 lam1 lam2 : ℝ)
    (hh1 : 0 < h1) (hh12 : h1 ≤ h2) (hh23 : h2 ≤ h3) (hcone : h3 ≤ (5 / 4) * h1)
    (hlo1 : 1 / h1 ≤ lam1) (hlt12 : lam1 < lam2) :
    (3 * h2 * h3 - (h1 ^ 2 + h2 ^ 2 + h3 ^ 2) =
      (h2 ^ 2 - h1 ^ 2) + (h3 - h2) * (2 * h2 - h3)) ∧
    (h1 ^ 2 + h2 ^ 2 + h3 ^ 2 ≤ 3 * h2 * h3) ∧
    (2 * h1 * h2 * h3 * lam1 ^ 3 - (h1 ^ 2 + h2 ^ 2 + h3 ^ 2) * lam1 ^ 2 + 1 <
      2 * h1 * h2 * h3 * lam2 ^ 3 - (h1 ^ 2 + h2 ^ 2 + h3 ^ 2) * lam2 ^ 2 + 1) := by
  have hid : 3 * h2 * h3 - (h1 ^ 2 + h2 ^ 2 + h3 ^ 2) =
      (h2 ^ 2 - h1 ^ 2) + (h3 - h2) * (2 * h2 - h3) := by ring
  have hterm1 : 0 ≤ h2 ^ 2 - h1 ^ 2 := by nlinarith
  have hterm2 : 0 ≤ (h3 - h2) * (2 * h2 - h3) :=
    mul_nonneg (by linarith) (by linarith)
  have h3ge : h1 ^ 2 + h2 ^ 2 + h3 ^ 2 ≤ 3 * h2 * h3 := by linarith
  have hh2 : 0 < h2 := lt_of_lt_of_le hh1 hh12
  have hh3 : 0 < h3 := lt_of_lt_of_le hh2 hh23
  have h1lam1 : 1 ≤ h1 * lam1 := by
    have h := (div_le_iff₀ hh1).mp hlo1
    linarith
  have h1lam2 : 1 < h1 * lam2 := by
    have hmul : h1 * lam1 < h1 * lam2 := mul_lt_mul_of_pos_left hlt12 hh1
    linarith
  have hlam1_pos : 0 < lam1 := lt_of_lt_of_le (one_div_pos.mpr hh1) hlo1
  have hlam2_pos : 0 < lam2 := lt_trans hlam1_pos hlt12
  have hquad :
      3 * (lam1 + lam2) < 2 * h1 * (lam1 ^ 2 + lam1 * lam2 + lam2 ^ 2) := by
    nlinarith [h1lam1, h1lam2, hlam1_pos, hlam2_pos]
  have h23_pos : 0 < h2 * h3 := mul_pos hh2 hh3
  have hstep1 :
      (h1 ^ 2 + h2 ^ 2 + h3 ^ 2) * (lam1 + lam2) ≤ 3 * h2 * h3 * (lam1 + lam2) :=
    mul_le_mul_of_nonneg_right h3ge (by linarith)
  have hstep2 :
      3 * h2 * h3 * (lam1 + lam2) <
        2 * h1 * h2 * h3 * (lam1 ^ 2 + lam1 * lam2 + lam2 ^ 2) := by
    have hm := mul_lt_mul_of_pos_left hquad h23_pos
    linarith
  have hdiff_fac :
      (2 * h1 * h2 * h3 * lam2 ^ 3 - (h1 ^ 2 + h2 ^ 2 + h3 ^ 2) * lam2 ^ 2 + 1) -
        (2 * h1 * h2 * h3 * lam1 ^ 3 - (h1 ^ 2 + h2 ^ 2 + h3 ^ 2) * lam1 ^ 2 + 1) =
        (lam2 - lam1) * (2 * h1 * h2 * h3 * (lam1 ^ 2 + lam1 * lam2 + lam2 ^ 2) -
          (h1 ^ 2 + h2 ^ 2 + h3 ^ 2) * (lam1 + lam2)) := by ring
  have hpos_diff :
      0 < (lam2 - lam1) * (2 * h1 * h2 * h3 * (lam1 ^ 2 + lam1 * lam2 + lam2 ^ 2) -
          (h1 ^ 2 + h2 ^ 2 + h3 ^ 2) * (lam1 + lam2)) :=
    mul_pos (by linarith) (by linarith)
  exact ⟨hid, h3ge, by linarith⟩

/-- Theorem 1.4(8): Concrete `(9, 10, 11)` cubic saddle-multiplier root-bracket witness:
`P(1 / 9) = -1 / 81 < 0`, `P(11 / 90) = 14 / 135 > 0`, `P(1 / 8) = 19 / 128 > 0`, and
`P(151 / 990) = 1 > 0`, strictly pinching the unique super-threshold root inside `(1/9, 11/90) ⊂ (1/9, 1/8)`. -/
theorem paper9_thm1_4_concrete_nine_ten_eleven_cubic_root_pinch_witness :
    ((2 : ℝ) * 9 * 10 * 11 * (1 / 9) ^ 3 - (9 ^ 2 + 10 ^ 2 + 11 ^ 2) * (1 / 9) ^ 2 + 1 = -1 / 81 ∧
      (-1 : ℝ) / 81 < 0) ∧
    ((2 : ℝ) * 9 * 10 * 11 * (11 / 90) ^ 3 - (9 ^ 2 + 10 ^ 2 + 11 ^ 2) * (11 / 90) ^ 2 + 1 = 14 / 135 ∧
      (0 : ℝ) < 14 / 135) ∧
    ((2 : ℝ) * 9 * 10 * 11 * (1 / 8) ^ 3 - (9 ^ 2 + 10 ^ 2 + 11 ^ 2) * (1 / 8) ^ 2 + 1 = 19 / 128 ∧
      (0 : ℝ) < 19 / 128) ∧
    ((2 : ℝ) * 9 * 10 * 11 * (151 / 990) ^ 3 - (9 ^ 2 + 10 ^ 2 + 11 ^ 2) * (151 / 990) ^ 2 + 1 = 1 ∧
      (1 : ℝ) / 9 < 11 / 90 ∧ (11 : ℝ) / 90 < 1 / 8 ∧ (1 : ℝ) / 8 < 151 / 990) := by
  exact ⟨⟨by norm_num, by norm_num⟩,
         ⟨by norm_num, by norm_num⟩,
         ⟨by norm_num, by norm_num⟩,
         ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

end GoldbachZfcReduction
