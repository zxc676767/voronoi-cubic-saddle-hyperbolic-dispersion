import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped BigOperators

/-
Paper 9, Module 4 (`GoldbachZfcReduction/Paper9PlaquetteDoubleConjugateAndInteriorDispersion.lean`):
Standalone Lean 4 v4.15.0 + Mathlib4 v4.15.0 formalization of Theorem 1.7 (Remainder-Free Double-
Conjugate `(k, h_trans)`-Plaquette Second-Difference Factorization, Two-Sided Quantitative Increment
Sandwich, Mixed Frequency-Twist Jacobian Strict Positivity, Transverse Shift Invariance of Outer
Twist Sum, Oscillatory Geometric-Series Telescoping `(1 - z) * ∑_{n < N} z^n = 1 - z^N`, Sub-Fifth
& Sub-Half `B`-Process Dual Thresholds, Umbilic / Pinned-Ray / 2D-Hyperplane Clearances, Exact
Parameter-Canceling Plaquette Diagonal & Complete 1D Semi-Diagonal Simultaneous Annihilation,
Complete 4-Way Boundary-to-Interior Dichotomy, and Pure 4-Corner Interior Kusmin--Landau Phase-
Separation Floor with `24 / 5 ≤ 8` Witness).

Contains 16 machine-checked ZFC theorem declarations with zero custom axioms.
-/

namespace GoldbachZfcReduction

-- ============================================================================
-- Section 1.7: Theorem 1.7 -- Double-Conjugate Plaquette Interior Dispersion
-- ============================================================================

/-- Theorem 1.7(1): Exact remainder-free double-conjugate `(k, h_trans)`-plaquette second-difference
factorization `(sk1 * sa - sk1 * sb) - (sk2 * sa - sk2 * sb) = ((k1 - k2) * (A - B)) / ((sk1 + sk2) * (sa + sb))`
for `sk1^2 = k1`, `sk2^2 = k2`, `sa^2 = A`, `sb^2 = B` (`> 0`), strictly positive when `k2 < k1` and `B < A`. -/
theorem paper9_thm1_7_double_conjugate_plaquette_second_difference_identity
    (sk1 sk2 sa sb k1 k2 A B : ℝ)
    (hsk1_pos : 0 < sk1) (hsk2_pos : 0 < sk2)
    (hsa_pos : 0 < sa) (hsb_pos : 0 < sb)
    (hk1 : sk1 ^ 2 = k1) (hk2 : sk2 ^ 2 = k2)
    (hA : sa ^ 2 = A) (hB : sb ^ 2 = B) :
    ((sk1 * sa - sk1 * sb) - (sk2 * sa - sk2 * sb) =
      ((k1 - k2) * (A - B)) / ((sk1 + sk2) * (sa + sb))) ∧
    (k2 < k1 → B < A → 0 < (sk1 * sa - sk1 * sb) - (sk2 * sa - sk2 * sb)) := by
  have hden : (sk1 + sk2) * (sa + sb) ≠ 0 :=
    ne_of_gt (mul_pos (by linarith) (by linarith))
  have hid : (sk1 * sa - sk1 * sb) - (sk2 * sa - sk2 * sb) =
      ((k1 - k2) * (A - B)) / ((sk1 + sk2) * (sa + sb)) := by
    apply (eq_div_iff hden).mpr
    calc ((sk1 * sa - sk1 * sb) - (sk2 * sa - sk2 * sb)) * ((sk1 + sk2) * (sa + sb))
        = (sk1 ^ 2 - sk2 ^ 2) * (sa ^ 2 - sb ^ 2) := by ring
      _ = (k1 - k2) * (A - B) := by rw [hk1, hk2, hA, hB]
  refine ⟨hid, ?_⟩
  intro hk hAB
  rw [hid]
  exact div_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))

/-- Theorem 1.7(2): Quantitative two-sided plaquette phase-increment sandwich pinching
`num / ((sk1 + sk2) * (sa + sb))` between `num / (4 * sK_hi * sP_hi)` and `num / (4 * sK_lo * sP_lo)`. -/
theorem paper9_thm1_7_plaquette_increment_two_sided_quantitative_sandwich
    (sk1 sk2 sa sb sK_lo sK_hi sP_lo sP_hi num : ℝ)
    (hK_lo : 0 < sK_lo) (hP_lo : 0 < sP_lo)
    (hsk2 : sK_lo ≤ sk2) (hsk1 : sk1 ≤ sK_hi) (hsk_lt : sk2 < sk1)
    (hsb : sP_lo ≤ sb) (hsa : sa ≤ sP_hi) (hsa_lt : sb < sa)
    (hnum : 0 ≤ num) :
    (num / (4 * sK_hi * sP_hi) ≤ num / ((sk1 + sk2) * (sa + sb))) ∧
    (num / ((sk1 + sk2) * (sa + sb)) ≤ num / (4 * sK_lo * sP_lo)) := by
  have hd_lo_pos : 0 < 4 * sK_lo * sP_lo := mul_pos (mul_pos (by norm_num) hK_lo) hP_lo
  have hd_mid_pos : 0 < (sk1 + sk2) * (sa + sb) :=
    mul_pos (by linarith) (by linarith)
  have hle1 : 4 * sK_lo * sP_lo ≤ (sk1 + sk2) * (sa + sb) := by
    have h1 : 2 * sK_lo ≤ sk1 + sk2 := by linarith
    have h2 : 2 * sP_lo ≤ sa + sb := by linarith
    calc 4 * sK_lo * sP_lo = (2 * sK_lo) * (2 * sP_lo) := by ring
      _ ≤ (sk1 + sk2) * (sa + sb) := mul_le_mul h1 h2 (by linarith) (by linarith)
  have hle2 : (sk1 + sk2) * (sa + sb) ≤ 4 * sK_hi * sP_hi := by
    have h1 : sk1 + sk2 ≤ 2 * sK_hi := by linarith
    have h2 : sa + sb ≤ 2 * sP_hi := by linarith
    calc (sk1 + sk2) * (sa + sb) ≤ (2 * sK_hi) * (2 * sP_hi) :=
          mul_le_mul h1 h2 (by linarith) (by linarith)
      _ = 4 * sK_hi * sP_hi := by ring
  exact ⟨div_le_div_of_nonneg_left hnum hd_mid_pos hle2,
         div_le_div_of_nonneg_left hnum hd_lo_pos hle1⟩

/-- Theorem 1.7(3): Strict positivity of the mixed `(k, h_trans)` bilinear dispersion cross-derivative
`(sqrt_X / (2 * sk * sPsi)) * dPsi_trans > 0` for `sqrt_X, sk, sPsi, dPsi_trans > 0`. -/
theorem paper9_thm1_7_mixed_frequency_transverse_twist_jacobian_positivity
    (sqrt_X sk sPsi dPsi_trans : ℝ)
    (hX : 0 < sqrt_X) (hsk : 0 < sk) (hsP : 0 < sPsi) (hdP : 0 < dPsi_trans) :
    0 < (sqrt_X / (2 * sk * sPsi)) * dPsi_trans :=
  mul_pos (div_pos hX (mul_pos (mul_pos (by norm_num) hsk) hsP)) hdP

/-- Theorem 1.7(4): Sum-preserving transverse twist shift invariance `(h1 - d) + h2 + (h3 + d) =
h1 + h2 + h3` with strict gap expansion `(h3 + d) - (h1 - d) = (h3 - h1) + 2 * d > h3 - h1` (`d > 0`). -/
theorem paper9_thm1_7_transverse_shift_invariance_of_outer_twist_sum
    (h1 h2 h3 d : ℝ) (hd : 0 < d) :
    ((h1 - d) + h2 + (h3 + d) = h1 + h2 + h3) ∧
    ((h3 + d) - (h1 - d) = (h3 - h1) + 2 * d ∧ h3 - h1 < (h3 + d) - (h1 - d)) := by
  exact ⟨by ring, ⟨by ring, by linarith⟩⟩

/-- Theorem 1.7(5): Universal commutative-ring oscillatory geometric-series telescoping cancellation
`(1 - z) * ∑_{n < N} z^n = 1 - z^N` underlying Kuzmin--Landau / Weyl exponential differencing. -/
theorem paper9_thm1_7_abel_geometric_oscillatory_telescoping_identity
    {R : Type*} [CommRing R] (z : R) (N : ℕ) :
    (1 - z) * (∑ n ∈ Finset.range N, z ^ n) = 1 - z ^ N := by
  induction N with
  | zero =>
      rw [Finset.range_zero, Finset.sum_empty, mul_zero, pow_zero, sub_self]
  | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring

/-- Theorem 1.7(6): Row 3 frontier sub-fifth (`22 / 111 < 1 / 5` at `(0.5110, 0.6000)`) and global
sub-half (`55 / 207 < 27 / 100 < 1 / 2`) van der Corput `B`-process dual-frequency saving thresholds. -/
theorem paper9_thm1_7_row3_subfifth_and_subhalf_b_process_thresholds
    (sig eta3 theta_B : ℝ)
    (hsig_lo : 5103 / 10000 ≤ sig) (hsig_hi : sig ≤ 5110 / 10000)
    (heta : 5725 / 10000 ≤ eta3)
    (hth : 55 / 207 < theta_B) :
    ((11 : ℝ) / 111 < 1 / 10 ∧ (22 : ℝ) / 111 < 1 / 5 ∧
      (55 : ℝ) / 207 < 27 / 100 ∧ (27 : ℝ) / 100 < 1 / 2) ∧
    ((sig - 1 / 2) - (theta_B / 2) * (sig + eta3 - 1) < 0) := by
  have hk_lo : 828 / 10000 ≤ sig + eta3 - 1 := by linarith
  have h1 : (55 / 207 / 2) * (828 / 10000) < (theta_B / 2) * (828 / 10000) :=
    mul_lt_mul_of_pos_right (by linarith) (by norm_num)
  have h2 : (theta_B / 2) * (828 / 10000) ≤ (theta_B / 2) * (sig + eta3 - 1) :=
    mul_le_mul_of_nonneg_left hk_lo (by linarith)
  have hval : ((55 : ℝ) / 207 / 2) * (828 / 10000) = 110 / 10000 := by norm_num
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ?_⟩
  linarith

/-- Theorem 1.7(7): `shared-r` minimal-cutoff (`h_exp = 0.352478`) sub-half direct `B`-process
saving threshold `10287 / 28102 < 10287 / 27890 < 37 / 100 < 1 / 2`. -/
theorem paper9_thm1_7_shared_r_minimal_cutoff_subhalf_b_process_threshold
    (sigp xr : ℝ)
    (hsigp : 570182 / 1000000 ≤ sigp)
    (hxr : 120002 / 1000000 ≤ xr) :
    (27890 / 1000000 ≤ 2 * sigp + 2 * xr - 1 - 352478 / 1000000) ∧
    ((10287 : ℝ) / 28102 < 10287 / 27890 ∧
      (10287 : ℝ) / 27890 < 37 / 100 ∧ (37 : ℝ) / 100 < 1 / 2) := by
  exact ⟨by linarith, ⟨by norm_num, by norm_num, by norm_num⟩⟩

/-- Theorem 1.7(8): Dual-frontier single-point unit-umbilic twist triple `(1, 1, 1)` clearances
(`≤ -0.777902 < 0` on `shared-r`; `≤ -0.118500 < 0` flat and `≤ -9715 / 60000 < 0` cubic-umbilic
on Row 3 frontier). -/
theorem paper9_thm1_7_dual_frontier_unit_umbilic_triple_clearances
    (sigp xr h_exp sig eta3 : ℝ)
    (hsigp : sigp ≤ 570288 / 1000000) (hxr : 120002 / 1000000 ≤ xr) (hh : 352478 / 1000000 ≤ h_exp)
    (hsig : sig ≤ 5110 / 10000) (heta : 5725 / 10000 ≤ eta3) :
    (3 * (2 * sigp - 1 - xr) - 3 * h_exp + (sigp - h_exp) ≤ -777902 / 1000000) ∧
    (3 * (2 * sig - 1) - 3 * (eta3 - sig) ≤ -1185 / 10000) ∧
    (3 * (2 * sig - 1) - 3 * (eta3 - sig) + sig / 3 - (1 - eta3) / 2 ≤ -9715 / 60000) := by
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Theorem 1.7(9): Dual-frontier 1D pinned-ray proportional twist locus `(c * a1, c * a2, c * a3)`
clearances (`≤ -1143730 / 2000000 = -0.571865 < 0` on `shared-r` and `≤ -57 / 1000 = -0.057000 < 0`
across `100%` of Row 3 frontier even with zero modular square-root saving). -/
theorem paper9_thm1_7_dual_frontier_pinned_ray_twist_locus_clearances
    (sigp xr h_exp sig eta3 : ℝ)
    (hsigp : sigp ≤ 570288 / 1000000) (hxr : 120002 / 1000000 ≤ xr) (hh : 352478 / 1000000 ≤ h_exp)
    (hsig : sig ≤ 5110 / 10000) (heta : 5725 / 10000 ≤ eta3) :
    ((11 / 2) * sigp - 3 - (3 / 2) * xr - (3 / 2) * h_exp ≤ -1143730 / 2000000) ∧
    (3 * (2 * sig - 1) - 2 * (eta3 - sig) = 8 * sig - 3 - 2 * eta3 ∧
      8 * sig - 3 - 2 * eta3 ≤ -57 / 1000) := by
  exact ⟨by linarith, ⟨by ring, by linarith⟩⟩

/-- Theorem 1.7(10): Dual-frontier 2D linear twist hyperplane `a1 * h1 + a2 * h2 + a3 * h3 = c`
clearances (`≤ -438774 / 2000000 = -0.219387 < 0` on `shared-r`, `< -40 / 1000 = -0.040000 < 0`
zero-modular across Row 3 frontier Zone II, and `≤ -2625 / 100000 = -0.026250 < 0` 1-modular across
`100%` of Row 3 frontier). -/
theorem paper9_thm1_7_dual_frontier_2d_twist_hyperplane_clearances
    (sigp xr h_exp sig u eta3_z2 eta3_all : ℝ)
    (hsigp : sigp ≤ 570288 / 1000000) (hxr : 120002 / 1000000 ≤ xr) (hh : 352478 / 1000000 ≤ h_exp)
    (hsig : sig ≤ 5110 / 10000) (hu : 840 / 10000 ≤ u)
    (hz2 : 3 * sig + u - 1 < eta3_z2) (hall : 5725 / 10000 ≤ eta3_all) :
    ((11 / 2) * sigp - 3 - (3 / 2) * xr - (1 / 2) * h_exp ≤ -438774 / 2000000) ∧
    (3 * (2 * sig - 1) - (eta3_z2 - sig) < -40 / 1000) ∧
    (3 * (2 * sig - 1) - (3 / 2) * (eta3_all - sig) ≤ -2625 / 100000) := by
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Theorem 1.7(11): Exact parameter-canceling 2D `(k, h_trans)`-plaquette full diagonal (`k1 = k2`
and `h'* = h*`) annihilation across `100%` of both frontiers:
`sig - eta3 ≤ -615 / 10000 = -0.061500 < 0` (Row 3 frontier) and
`-(3 / 2) * xr ≤ -180003 / 1000000 = -0.180003 < 0` (`shared-r`). -/
theorem paper9_thm1_7_dual_frontier_plaquette_diagonal_exact_annihilation
    (sig eta3 sigp xr h_exp : ℝ)
    (hsig : sig ≤ 5110 / 10000) (heta : 5725 / 10000 ≤ eta3)
    (hxr : 120002 / 1000000 ≤ xr) :
    ((sig - 1 / 2) - ((sig + eta3 - 1) + (eta3 - sig)) / 2 = sig - eta3 ∧
      sig - eta3 ≤ -615 / 10000) ∧
    ((sigp - 1 / 2 - xr / 2) - ((2 * sigp + 2 * xr - 1 - h_exp) + h_exp) / 2 = -(3 / 2) * xr ∧
      -(3 / 2) * xr ≤ -180003 / 1000000) := by
  exact ⟨⟨by ring, by linarith⟩, ⟨by ring, by linarith⟩⟩

/-- Theorem 1.7(12): Complete 1D semi-diagonal simultaneous annihilation across `100%` of Row 3 frontier
Row 3: `h'* = h*` yields `(3 * sig - 1 - eta3) / 2 ≤ -79 / 4000 = -0.019750 < 0` and `k1 = k2`
yields `(sig - eta3) / 2 ≤ -123 / 4000 = -0.030750 < 0`. -/
theorem paper9_thm1_7_row3_both_plaquette_semidiagonals_annihilation
    (sig eta3 : ℝ)
    (hsig : sig ≤ 5110 / 10000) (heta : 5725 / 10000 ≤ eta3) :
    (((sig - 1 / 2) - (eta3 - sig) / 2 = (3 * sig - 1 - eta3) / 2) ∧
      (3 * sig - 1 - eta3) / 2 ≤ -79 / 4000) ∧
    (((sig - 1 / 2) - (sig + eta3 - 1) / 2 = (sig - eta3) / 2) ∧
      (sig - eta3) / 2 ≤ -123 / 4000) := by
  exact ⟨⟨by ring, by linarith⟩, ⟨by ring, by linarith⟩⟩

/-- Theorem 1.7(13): Complete 1D semi-diagonal simultaneous annihilation across `100%` of `shared-r`
(at minimal dual cutoff `h_exp = 0.352478`): `h'* = h*` yields `≤ -165952 / 1000000 = -0.165952 < 0`
and `k1 = k2` cancels `sigp` identically to `(0.352478 - 3 * xr) / 2 ≤ -3764 / 1000000 = -0.003764 < 0`. -/
theorem paper9_thm1_7_shared_r_both_plaquette_semidiagonals_annihilation
    (sigp xr : ℝ)
    (hsigp : sigp ≤ 570288 / 1000000) (hxr : 120002 / 1000000 ≤ xr) :
    ((sigp - 1 / 2 - xr / 2) - (352478 / 1000000) / 2 ≤ -165952 / 1000000) ∧
    (((sigp - 1 / 2 - xr / 2) - (2 * sigp + 2 * xr - 1 - 352478 / 1000000) / 2 =
        (352478 / 1000000 - 3 * xr) / 2) ∧
      (352478 / 1000000 - 3 * xr) / 2 ≤ -3764 / 1000000) := by
  exact ⟨by linarith, ⟨by ring, by linarith⟩⟩

/-- Theorem 1.7(14): Complete 4-way plaquette boundary-to-interior dichotomy: every pair of 2D
plaquette coordinates `(k1, h1)` and `(k2, h2)` lies either on the full diagonal (`k1 = k2 ∧ h1 = h2`),
one of the two 1D semi-diagonals (`h1 = h2 ∧ k1 ≠ k2` or `k1 = k2 ∧ h1 ≠ h2`), or in the pure
4-corner interior (`k1 ≠ k2 ∧ h1 ≠ h2`). -/
theorem paper9_thm1_7_complete_four_way_plaquette_boundary_to_interior_dichotomy
    {α β : Type*} [DecidableEq α] [DecidableEq β] (k1 k2 : α) (h1 h2 : β) :
    (k1 = k2 ∧ h1 = h2) ∨ (h1 = h2 ∧ k1 ≠ k2) ∨ (k1 = k2 ∧ h1 ≠ h2) ∨ (k1 ≠ k2 ∧ h1 ≠ h2) := by
  by_cases hk : k1 = k2
  · by_cases hh : h1 = h2
    · exact Or.inl ⟨hk, hh⟩
    · exact Or.inr (Or.inr (Or.inl ⟨hk, hh⟩))
  · by_cases hh : h1 = h2
    · exact Or.inr (Or.inl ⟨hh, hk⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨hk, hh⟩))

/-- Theorem 1.7(15): Pure 4-corner interior plaquette Kusmin--Landau quantitative phase-separation
floor: for `0 < sk2 < sk1 ≤ SK` and `0 < sp1 < sp2 ≤ SP`, the doubled second difference
`d2 := 2 * ((sk1 * sp2 - sk1 * sp1) - (sk2 * sp2 - sk2 * sp1))` satisfies `0 < d2` and
`((sk1^2 - sk2^2) * (sp2^2 - sp1^2)) / (2 * SK * SP) ≤ d2`. -/
theorem paper9_thm1_7_interior_plaquette_kusmin_landau_separation_floor
    (sk1 sk2 sp1 sp2 SK SP : ℝ)
    (hsk2 : 0 < sk2) (hsk12 : sk2 < sk1) (hSK : sk1 ≤ SK)
    (hsp1 : 0 < sp1) (hsp12 : sp1 < sp2) (hSP : sp2 ≤ SP) :
    let k1 := sk1 ^ 2
    let k2 := sk2 ^ 2
    let P1 := sp1 ^ 2
    let P2 := sp2 ^ 2
    let d2 := 2 * ((sk1 * sp2 - sk1 * sp1) - (sk2 * sp2 - sk2 * sp1))
    0 < d2 ∧ ((k1 - k2) * (P2 - P1)) / (2 * SK * SP) ≤ d2 := by
  dsimp only
  have hSK_pos : 0 < SK := lt_of_lt_of_le (lt_trans hsk2 hsk12) hSK
  have hSP_pos : 0 < SP := lt_of_lt_of_le (lt_trans hsp1 hsp12) hSP
  have hd2_fac : 2 * ((sk1 * sp2 - sk1 * sp1) - (sk2 * sp2 - sk2 * sp1)) =
      2 * (sk1 - sk2) * (sp2 - sp1) := by ring
  have hd2_pos : 0 < 2 * ((sk1 * sp2 - sk1 * sp1) - (sk2 * sp2 - sk2 * sp1)) := by
    rw [hd2_fac]
    exact mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
  refine ⟨hd2_pos, ?_⟩
  have hden_pos : 0 < 2 * SK * SP := mul_pos (mul_pos (by norm_num) hSK_pos) hSP_pos
  apply (div_le_iff₀ hden_pos).mpr
  have hsum_k : sk1 + sk2 ≤ 2 * SK := by linarith
  have hsum_p : sp2 + sp1 ≤ 2 * SP := by linarith
  have hprod_sum : (sk1 + sk2) * (sp2 + sp1) ≤ (2 * SK) * (2 * SP) :=
    mul_le_mul hsum_k hsum_p (by linarith) (by linarith)
  have hpos_diff : 0 ≤ (sk1 - sk2) * (sp2 - sp1) :=
    mul_nonneg (by linarith) (by linarith)
  have hmul : ((sk1 - sk2) * (sp2 - sp1)) * ((sk1 + sk2) * (sp2 + sp1)) ≤
      ((sk1 - sk2) * (sp2 - sp1)) * ((2 * SK) * (2 * SP)) :=
    mul_le_mul_of_nonneg_left hprod_sum hpos_diff
  linarith [show (sk1 ^ 2 - sk2 ^ 2) * (sp2 ^ 2 - sp1 ^ 2) =
              ((sk1 - sk2) * (sp2 - sp1)) * ((sk1 + sk2) * (sp2 + sp1)) by ring,
            show (2 * ((sk1 * sp2 - sk1 * sp1) - (sk2 * sp2 - sk2 * sp1))) * (2 * SK * SP) =
              ((sk1 - sk2) * (sp2 - sp1)) * ((2 * SK) * (2 * SP)) by ring]

/-- Theorem 1.7(16): Concrete rational 4-corner interior plaquette double-conjugate (`4 = 4`) and
Kusmin--Landau separation floor (`24 / 5 ≤ 8`) witness at `(sk1, sk2) = (5, 3)` (`k1 = 25, k2 = 9`)
and `(sp2, sp1) = (4, 2)` (`P2 = 16, P1 = 4`). -/
theorem paper9_thm1_7_concrete_interior_plaquette_kusmin_landau_witness :
    let diff1 : ℝ := ((5 : ℝ) * 4 - 5 * 2) - (3 * 4 - 3 * 2)
    let d2 : ℝ := 2 * diff1
    (diff1 = 4 ∧ (((25 : ℝ) - 9) * (16 - 4)) / ((5 + 3) * (4 + 2)) = 4) ∧
    (d2 = 8 ∧ (((25 : ℝ) - 9) * (16 - 4)) / (2 * 5 * 4) = 24 / 5 ∧ (24 : ℝ) / 5 ≤ d2) := by
  dsimp only
  exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num⟩⟩

end GoldbachZfcReduction
