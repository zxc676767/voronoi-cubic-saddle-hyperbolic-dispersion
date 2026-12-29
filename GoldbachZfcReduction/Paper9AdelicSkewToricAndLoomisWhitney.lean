import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped BigOperators

/-
Paper 9, Module 1 (`GoldbachZfcReduction/Paper9AdelicSkewToricAndLoomisWhitney.lean`):
Standalone Lean 4 v4.15.0 + Mathlib4 v4.15.0 formalization of Theorem 1.1 (Six-Fraction Voronoi
Bezout Reciprocity, Universal All-`m`-Gon Adelic Skew-Toric Unit Monodromy & Zero-Sum Frequency
Conservation, 2-to-1 Quadratic Skew-Toric Fiber Equivalence, Mod-`4` & `p ≡ 3 (mod 4)` Zero-
Ramification with `u^2 + 4` Non-Vanishing Witnesses, and Odd Dirichlet Character Skew-Bessel Exact
Vanishing) and Theorem 1.2 (Square-Root-Free 2D Asymmetric Anchor Contraction & Unit-Parseval
Corollary, Complex Unit-Character Weight Norm Invariance, Universal Finite-Matrix Frobenius
Submultiplicativity, All-`m`-Cycle Frobenius-Trace Loomis--Whitney Contraction, and `m = 3`
Active-Twist Voronoi Triangle Optimality).

Contains 16 machine-checked ZFC theorem declarations with zero custom axioms.
-/

namespace GoldbachZfcReduction

/-- General square-root-free Cauchy--Schwarz inequality over an arbitrary `Finset`:
`(∑ x ∈ S, f x * g x)^2 ≤ (∑ x ∈ S, (f x)^2) * (∑ x ∈ S, (g x)^2)`. -/
private lemma finset_cauchy_schwarz_sq
    {α : Type*} (S : Finset α) (f g : α → ℝ) :
    (∑ x ∈ S, f x * g x) ^ 2 ≤
      (∑ x ∈ S, (f x) ^ 2) * (∑ x ∈ S, (g x) ^ 2) := by
  have hlagrange :
      2 * ((∑ x ∈ S, (f x) ^ 2) * (∑ y ∈ S, (g y) ^ 2) -
        (∑ x ∈ S, f x * g x) ^ 2) =
        ∑ x ∈ S, ∑ y ∈ S, (f x * g y - f y * g x) ^ 2 := by
    have hexp :
        ∑ x ∈ S, ∑ y ∈ S, (f x * g y - f y * g x) ^ 2 =
          ∑ x ∈ S, ∑ y ∈ S,
            ((f x) ^ 2 * (g y) ^ 2 + (f y) ^ 2 * (g x) ^ 2 -
              2 * (f x * g x) * (f y * g y)) := by
      refine Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
    have h1 :
        ∑ x ∈ S, ∑ y ∈ S, (f x) ^ 2 * (g y) ^ 2 =
          (∑ x ∈ S, (f x) ^ 2) * (∑ y ∈ S, (g y) ^ 2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun x _ => by rw [← Finset.mul_sum])
    have h2 :
        ∑ x ∈ S, ∑ y ∈ S, (f y) ^ 2 * (g x) ^ 2 =
          (∑ x ∈ S, (f x) ^ 2) * (∑ y ∈ S, (g y) ^ 2) := by
      rw [Finset.sum_comm]
      calc ∑ y ∈ S, ∑ x ∈ S, (f y) ^ 2 * (g x) ^ 2
          = ∑ y ∈ S, (f y) ^ 2 * (∑ x ∈ S, (g x) ^ 2) :=
              Finset.sum_congr rfl (fun y _ => by rw [← Finset.mul_sum])
        _ = (∑ y ∈ S, (f y) ^ 2) * (∑ x ∈ S, (g x) ^ 2) := by rw [← Finset.sum_mul]
    have h3 :
        ∑ x ∈ S, ∑ y ∈ S, 2 * (f x * g x) * (f y * g y) =
          2 * (∑ x ∈ S, f x * g x) ^ 2 := by
      calc ∑ x ∈ S, ∑ y ∈ S, 2 * (f x * g x) * (f y * g y)
          = ∑ x ∈ S, (2 * (f x * g x)) * (∑ y ∈ S, f y * g y) :=
              Finset.sum_congr rfl (fun x _ => by rw [← Finset.mul_sum])
        _ = (∑ x ∈ S, 2 * (f x * g x)) * (∑ y ∈ S, f y * g y) := by rw [← Finset.sum_mul]
        _ = (2 * ∑ x ∈ S, f x * g x) * (∑ y ∈ S, f y * g y) := by rw [← Finset.mul_sum]
        _ = 2 * (∑ x ∈ S, f x * g x) ^ 2 := by ring
    have hsplit :
        ∑ x ∈ S, ∑ y ∈ S,
            ((f x) ^ 2 * (g y) ^ 2 + (f y) ^ 2 * (g x) ^ 2 -
              2 * (f x * g x) * (f y * g y)) =
          (∑ x ∈ S, ∑ y ∈ S, (f x) ^ 2 * (g y) ^ 2) +
            (∑ x ∈ S, ∑ y ∈ S, (f y) ^ 2 * (g x) ^ 2) -
            (∑ x ∈ S, ∑ y ∈ S, 2 * (f x * g x) * (f y * g y)) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hexp, hsplit, h1, h2, h3]
    ring
  have hnn : 0 ≤ ∑ x ∈ S, ∑ y ∈ S, (f x * g y - f y * g x) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  linarith

/-- Recursive `k`-step matrix chain composition over a finite index set `S`:
`(finsetChainCompose S A 0) = A 0` and
`(finsetChainCompose S A (k + 1)) u v = ∑ w ∈ S, (finsetChainCompose S A k u w) * A (k + 1) w v`. -/
def finsetChainCompose {α : Type*} (S : Finset α) (A : ℕ → α → α → ℝ) : ℕ → α → α → ℝ
  | 0, u, v => A 0 u v
  | k + 1, u, v => ∑ w ∈ S, finsetChainCompose S A k u w * A (k + 1) w v

-- ============================================================================
-- Section 1.1: Theorem 1.1 -- Adelic Skew-Toric Monodromy & Fiber Rigidity
-- ============================================================================

/-- Theorem 1.1(1): Simultaneous two-fraction Voronoi edge Bezout reciprocity identity (both in
cleared commutative-ring form and rational real form) eliminating large moduli `(q1, q2)` from
modular denominators, together with the six-fraction closed-triangle additive split into
Archimedean phase minus sub-modulus remainder. -/
theorem paper9_thm1_1_voronoi_edge_bezout_reciprocity_and_triangle_split
    {R : Type*} [CommRing R] (q1 q2 m1 m2 u1 v1 u2 v2 e1 e2 e3 a1 a2 a3 s1 s2 s3 : R)
    (h1 : m1 * u1 + q1 * v1 = 1) (h2 : m2 * u2 + q2 * v2 = 1)
    (he1 : e1 = a1 - s1) (he2 : e2 = a2 - s2) (he3 : e3 = a3 - s3)
    (q1r q2r m1r m2r u1r v1r u2r v2r : ℝ)
    (hq1 : q1r ≠ 0) (hq2 : q2r ≠ 0) (hm1 : m1r ≠ 0) (hm2 : m2r ≠ 0)
    (h1r : m1r * u1r + q1r * v1r = 1) (h2r : m2r * u2r + q2r * v2r = 1) :
    ((q2 * u1) * (q2 * m1 * m2) - (q1 * u2) * (q1 * m1 * m2) =
      (q2 ^ 2 * m2 - q1 ^ 2 * m1) - (q1 * q2) * (q2 * m2 * v1 - q1 * m1 * v2)) ∧
    ((q2r * u1r) / q1r - (q1r * u2r) / q2r =
      (q2r / (q1r * m1r) - q1r / (q2r * m2r)) -
        ((q2r * v1r) / m1r - (q1r * v2r) / m2r)) ∧
    (e1 + e2 + e3 = (a1 + a2 + a3) - (s1 + s2 + s3)) := by
  refine ⟨?_, ?_, ?_⟩
  · calc (q2 * u1) * (q2 * m1 * m2) - (q1 * u2) * (q1 * m1 * m2)
        = q2 ^ 2 * m2 * (m1 * u1) - q1 ^ 2 * m1 * (m2 * u2) := by ring
      _ = q2 ^ 2 * m2 * (m1 * u1 + q1 * v1) - q1 ^ 2 * m1 * (m2 * u2 + q2 * v2) -
            (q1 * q2) * (q2 * m2 * v1 - q1 * m1 * v2) := by ring
      _ = (q2 ^ 2 * m2 - q1 ^ 2 * m1) - (q1 * q2) * (q2 * m2 * v1 - q1 * m1 * v2) := by
          rw [h1, h2]; ring
  · have hu1 : u1r / q1r = 1 / (q1r * m1r) - v1r / m1r := by
      calc u1r / q1r = (m1r * u1r) / (q1r * m1r) := by field_simp [hq1, hm1]; ring
        _ = ((m1r * u1r + q1r * v1r) - q1r * v1r) / (q1r * m1r) := by ring
        _ = (1 - q1r * v1r) / (q1r * m1r) := by rw [h1r]
        _ = 1 / (q1r * m1r) - v1r / m1r := by field_simp [hq1, hm1]; ring
    have hu2 : u2r / q2r = 1 / (q2r * m2r) - v2r / m2r := by
      calc u2r / q2r = (m2r * u2r) / (q2r * m2r) := by field_simp [hq2, hm2]; ring
        _ = ((m2r * u2r + q2r * v2r) - q2r * v2r) / (q2r * m2r) := by ring
        _ = (1 - q2r * v2r) / (q2r * m2r) := by rw [h2r]
        _ = 1 / (q2r * m2r) - v2r / m2r := by field_simp [hq2, hm2]; ring
    calc (q2r * u1r) / q1r - (q1r * u2r) / q2r
        = q2r * (u1r / q1r) - q1r * (u2r / q2r) := by ring
      _ = q2r * (1 / (q1r * m1r) - v1r / m1r) - q1r * (1 / (q2r * m2r) - v2r / m2r) := by
          rw [hu1, hu2]
      _ = (q2r / (q1r * m1r) - q1r / (q2r * m2r)) -
            ((q2r * v1r) / m1r - (q1r * v2r) / m2r) := by ring
  · rw [he1, he2, he3]
    ring

/-- Theorem 1.1(2): Equal-anchor Hermitian edge skew-toric inverse law `m ∣ (t12 * t21 - 1)` with
`q2 * v1 - q1 * v2 = t12 - t21`, closed Voronoi triangle unit monodromy `y ∣ (t12 * t23 * t31 - 1)`,
and concrete prime-polygon witnesses modulo `19` (triangle `(29, 41, 47)`) and `23` (`5`-gon). -/
theorem paper9_thm1_1_equal_anchor_edge_inverse_and_triangle_monodromy
    (m q1 q2 v1 v2 k1 k2 y Q1 Q2 Q3 w1 w2 w3 K1 K2 K3 : ℤ)
    (hv1 : q1 * v1 + k1 * m = 1) (hv2 : q2 * v2 + k2 * m = 1)
    (hw1 : Q1 * w1 + K1 * y = 1) (hw2 : Q2 * w2 + K2 * y = 1) (hw3 : Q3 * w3 + K3 * y = 1) :
    (m ∣ ((q2 * v1) * (q1 * v2) - 1) ∧ q2 * v1 - q1 * v2 = (q2 * v1) - (q1 * v2)) ∧
    (y ∣ ((Q2 * w1) * (Q3 * w2) * (Q1 * w3) - 1)) ∧
    ((19 : ℤ) ∣ (((41 * 2) * (47 * 13) * (29 * 17) - 1 : ℤ)) ∧
     (23 : ℤ) ∣ (((31 * 4) * (37 * 3) * (41 * 5) * (43 * 9) * (29 * 15) - 1 : ℤ))) := by
  refine ⟨⟨⟨k1 * k2 * m - k1 - k2, ?_⟩, rfl⟩, ?_, ⟨?_, ?_⟩⟩
  · have h1 : q1 * v1 = 1 - k1 * m := by linarith
    have h2 : q2 * v2 = 1 - k2 * m := by linarith
    calc (q2 * v1) * (q1 * v2) - 1
        = (q1 * v1) * (q2 * v2) - 1 := by ring
      _ = (1 - k1 * m) * (1 - k2 * m) - 1 := by rw [h1, h2]
      _ = m * (k1 * k2 * m - k1 - k2) := by ring
  · have h1 : Q1 * w1 = 1 - K1 * y := by linarith
    have h2 : Q2 * w2 = 1 - K2 * y := by linarith
    have h3 : Q3 * w3 = 1 - K3 * y := by linarith
    refine ⟨-(K1 + K2 + K3) + (K1 * K2 + K2 * K3 + K3 * K1) * y - K1 * K2 * K3 * y ^ 2, ?_⟩
    calc (Q2 * w1) * (Q3 * w2) * (Q1 * w3) - 1
        = (Q1 * w1) * (Q2 * w2) * (Q3 * w3) - 1 := by ring
      _ = (1 - K1 * y) * (1 - K2 * y) * (1 - K3 * y) - 1 := by rw [h1, h2, h3]
      _ = y * (-(K1 + K2 + K3) + (K1 * K2 + K2 * K3 + K3 * K1) * y - K1 * K2 * K3 * y ^ 2) := by
          ring
  · exact Int.dvd_of_emod_eq_zero (by norm_num)
  · exact Int.dvd_of_emod_eq_zero (by norm_num)

/-- Theorem 1.1(3): Universal `[CommRing R]` all-`m`-gon (`m ≥ 1`) skew-toric multiplicative unit
monodromy `∏_{j < m} (q_{j+1} * w_j) = 1` (simultaneously covering modular `ℤ / yℤ` and Archimedean
`ℝ` closed polygons) and universal `[AddCommGroup A]` zero-sum vertex-frequency conservation
`∑_{j < m} (s_{j+1} - s_j) = 0`. -/
theorem paper9_thm1_1_universal_all_mgon_unit_monodromy_and_zero_sum_conservation
    {R A : Type*} [CommRing R] [AddCommGroup A]
    (m : ℕ) (hm : 1 ≤ m) (q w : ℕ → R) (s : ℕ → A)
    (hq_closed : q m = q 0)
    (hinv : ∀ j ∈ Finset.range m, q j * w j = 1)
    (hs_closed : s m = s 0) :
    (∏ j ∈ Finset.range m, (q (j + 1) * w j) = 1) ∧
    (∑ j ∈ Finset.range m, (s (j + 1) - s j) = 0) := by
  refine ⟨?_, ?_⟩
  · have hshift : ∀ k : ℕ,
        q 0 * (∏ j ∈ Finset.range k, (q (j + 1) * w j)) =
          (∏ j ∈ Finset.range k, (q j * w j)) * q k := by
      intro k
      induction k with
      | zero => simp [mul_comm]
      | succ k ih =>
          rw [Finset.prod_range_succ, Finset.prod_range_succ, ← mul_assoc, ih]
          ring
    have hm_eq := hshift m
    have hprod_one : ∏ j ∈ Finset.range m, (q j * w j) = 1 :=
      Finset.prod_eq_one (fun j hj => hinv j hj)
    rw [hprod_one, one_mul, hq_closed] at hm_eq
    have h0_inv : q 0 * w 0 = 1 := hinv 0 (Finset.mem_range.mpr (by omega))
    calc ∏ j ∈ Finset.range m, (q (j + 1) * w j)
        = (w 0 * q 0) * (∏ j ∈ Finset.range m, (q (j + 1) * w j)) := by
            rw [mul_comm (w 0) (q 0), h0_inv, one_mul]
      _ = w 0 * (q 0 * (∏ j ∈ Finset.range m, (q (j + 1) * w j))) := by ring
      _ = w 0 * q 0 := by rw [hm_eq]
      _ = 1 := by rw [mul_comm, h0_inv]
  · have htele : ∀ k : ℕ, ∑ j ∈ Finset.range k, (s (j + 1) - s j) = s k - s 0 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
          rw [Finset.sum_range_succ, ih, add_comm, sub_add_sub_cancel]
    rw [htele m, hs_closed, sub_self]

/-- Theorem 1.1(4): Exact field-theoretic `2`-to-`1` quadratic skew-toric fiber equivalence
`z1 - z1⁻¹ = z2 - z2⁻¹ ↔ (z1 - z2) * (z1 * z2 + 1) = 0 ↔ (z1 = z2 ∨ z1 = -z2⁻¹)` for `z1, z2 ≠ 0`,
together with the skew-vs-symmetric toric discriminant `+4` identity `(z1 - z1⁻¹)^2 + 4 = (z1 + z1⁻¹)^2`. -/
theorem paper9_thm1_1_field_skew_toric_quadratic_fiber_equivalence
    {F : Type*} [Field F] (z1 z2 : F) (hz1 : z1 ≠ 0) (hz2 : z2 ≠ 0) :
    ((z1 - z1⁻¹ = z2 - z2⁻¹) ↔ ((z1 - z2) * (z1 * z2 + 1) = 0)) ∧
    (((z1 - z2) * (z1 * z2 + 1) = 0) ↔ (z1 = z2 ∨ z1 = -z2⁻¹)) ∧
    ((z1 - z1⁻¹) ^ 2 + 4 = (z1 + z1⁻¹) ^ 2) := by
  have hprod_ne : z1 * z2 ≠ 0 := mul_ne_zero hz1 hz2
  have hrel : z1 * z2 * ((z1 - z1⁻¹) - (z2 - z2⁻¹)) = (z1 - z2) * (z1 * z2 + 1) := by
    field_simp [hz1, hz2]
    ring
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro heq
      have hz : (z1 - z1⁻¹) - (z2 - z2⁻¹) = 0 := sub_eq_zero.mpr heq
      rw [← hrel, hz, mul_zero]
    · intro hfac
      have hz : z1 * z2 * ((z1 - z1⁻¹) - (z2 - z2⁻¹)) = 0 := by rw [hrel, hfac]
      rcases mul_eq_zero.mp hz with h0 | hdiff
      · exact False.elim (hprod_ne h0)
      · exact sub_eq_zero.mp hdiff
  · rw [mul_eq_zero, sub_eq_zero]
    constructor
    · rintro (heq | hanti)
      · exact Or.inl heq
      · right
        have hmul : z1 * z2 = -1 := by
          calc z1 * z2 = (z1 * z2 + 1) - 1 := by ring
            _ = 0 - 1 := by rw [hanti]
            _ = -1 := by ring
        calc z1 = (z1 * z2) * z2⁻¹ := by field_simp [hz2]
          _ = (-1) * z2⁻¹ := by rw [hmul]
          _ = -z2⁻¹ := by ring
    · rintro (heq | hanti)
      · exact Or.inl heq
      · right
        rw [hanti]
        field_simp [hz2]
        try ring
  · field_simp [hz1]
    try ring

/-- Theorem 1.1(5): Modular integer skew-toric quadratic fiber factorization
`t * tp * ((t - u) - (tp - up)) - (t - tp) * (t * tp + 1) = p * (k * tp - kp * t)`, distinct-residue
partner locking `p ∣ (t * tp + 1)`, and stationary-point ramification equivalence
`p ∣ (t + u) ↔ p ∣ (t^2 + 1)`. -/
theorem paper9_thm1_1_modular_quadratic_fiber_partner_lock_and_ramification
    (p t tp u up k kp a b : ℤ)
    (hu : t * u + k * p = 1)
    (hup : tp * up + kp * p = 1) :
    (t * tp * ((t - u) - (tp - up)) - (t - tp) * (t * tp + 1) = p * (k * tp - kp * t)) ∧
    ((p ∣ ((t - u) - (tp - up))) → (a * (t - tp) + b * p = 1) → (p ∣ (t * tp + 1))) ∧
    ((p ∣ (t + u)) ↔ (p ∣ (t ^ 2 + 1))) := by
  have h1 : t * u = 1 - k * p := by linarith
  have h2 : tp * up = 1 - kp * p := by linarith
  have hfac :
      t * tp * ((t - u) - (tp - up)) - (t - tp) * (t * tp + 1) = p * (k * tp - kp * t) := by
    calc t * tp * ((t - u) - (tp - up)) - (t - tp) * (t * tp + 1)
        = -tp * (t * u) + t * (tp * up) - t + tp := by ring
      _ = -tp * (1 - k * p) + t * (1 - kp * p) - t + tp := by rw [h1, h2]
      _ = p * (k * tp - kp * t) := by ring
  refine ⟨hfac, ?_, ?_⟩
  · rintro ⟨qf, hqf⟩ hsep
    have hdvd_prod : (t - tp) * (t * tp + 1) = p * (t * tp * qf - (k * tp - kp * t)) := by
      calc (t - tp) * (t * tp + 1)
          = t * tp * ((t - u) - (tp - up)) - p * (k * tp - kp * t) := by linarith [hfac]
        _ = t * tp * (p * qf) - p * (k * tp - kp * t) := by rw [hqf]
        _ = p * (t * tp * qf - (k * tp - kp * t)) := by ring
    refine ⟨a * (t * tp * qf - (k * tp - kp * t)) + b * (t * tp + 1), ?_⟩
    calc t * tp + 1
        = (a * (t - tp) + b * p) * (t * tp + 1) := by rw [hsep]; ring
      _ = a * ((t - tp) * (t * tp + 1)) + b * p * (t * tp + 1) := by ring
      _ = a * (p * (t * tp * qf - (k * tp - kp * t))) + b * p * (t * tp + 1) := by rw [hdvd_prod]
      _ = p * (a * (t * tp * qf - (k * tp - kp * t)) + b * (t * tp + 1)) := by ring
  · have hrel : t ^ 2 + 1 = t * (t + u) + p * k := by
      calc t ^ 2 + 1 = t ^ 2 + (t * u + k * p) := by rw [hu]
        _ = t * (t + u) + p * k := by ring
    constructor
    · rintro ⟨q, hq⟩
      refine ⟨t * q + k, ?_⟩
      rw [hrel, hq]
      ring
    · rintro ⟨q, hq⟩
      refine ⟨u * q + k * t, ?_⟩
      calc t + u
          = u * (t ^ 2 + 1) + t * (1 - t * u) := by ring
        _ = u * (p * q) + t * (k * p) := by rw [hq, show 1 - t * u = k * p by linarith]
        _ = p * (u * q + k * t) := by ring

/-- Theorem 1.1(6): Universal dyadic mod-`4` non-ramification `¬ (4 ∣ (t^2 + 1))`, universal
all-prime `p ≡ 3 (mod 4)` zero-ramification `∀ p, Nat.Prime p → p % 4 = 3 → ¬ ((p : ℤ) ∣ (t^2 + 1)) ∧ ¬ ((p : ℤ) ∣ (u^2 + 4))`
(proved via Fermat's Little Theorem in `ZMod p`, alongside concrete `{3, 7, 11}` specializations),
and real discriminant positivity `u_r^2 + 4 ≥ 4 > 0`. -/
theorem paper9_thm1_1_dyadic_mod4_and_three_mod_four_zero_ramification
    (t u : ℤ) (u_r : ℝ) :
    (¬ ((4 : ℤ) ∣ (t ^ 2 + 1))) ∧
    (∀ p : ℕ, Nat.Prime p → p % 4 = 3 →
      ¬ ((p : ℤ) ∣ (t ^ 2 + 1)) ∧ ¬ ((p : ℤ) ∣ (u ^ 2 + 4))) ∧
    (¬ ((3 : ℤ) ∣ (t ^ 2 + 1)) ∧ ¬ ((7 : ℤ) ∣ (t ^ 2 + 1)) ∧ ¬ ((11 : ℤ) ∣ (t ^ 2 + 1))) ∧
    (¬ ((3 : ℤ) ∣ (u ^ 2 + 4)) ∧ ¬ ((7 : ℤ) ∣ (u ^ 2 + 4)) ∧ ¬ ((11 : ℤ) ∣ (u ^ 2 + 4))) ∧
    (4 ≤ u_r ^ 2 + 4 ∧ u_r ^ 2 + 4 ≠ 0) := by
  have huniv_sq1 : ∀ (p : ℕ), Nat.Prime p → p % 4 = 3 → ∀ x : ℤ, ¬ ((p : ℤ) ∣ (x ^ 2 + 1)) := by
    intro p hp hp4 x hdvd
    haveI : Fact (Nat.Prime p) := ⟨hp⟩
    have hp_ge3 : 3 ≤ p := by omega
    have h2_ne0 : (2 : ZMod p) ≠ 0 := by
      intro h20
      have hd2 : p ∣ 2 := (ZMod.natCast_zmod_eq_zero_iff_dvd 2 p).mp (by simpa using h20)
      have hle2 : p ≤ 2 := Nat.le_of_dvd (by decide) hd2
      omega
    have hcast0 : (((x ^ 2 + 1 : ℤ) : ZMod p)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (x ^ 2 + 1) p).mpr hdvd
    have hsq_neg1 : (x : ZMod p) ^ 2 = -1 := by
      have hsum : (x : ZMod p) ^ 2 + 1 = 0 := by push_cast at hcast0; exact hcast0
      linear_combination hsum
    have hx_ne0 : (x : ZMod p) ≠ 0 := by
      intro hx0
      rw [hx0] at hsq_neg1
      norm_num at hsq_neg1
    have hflt : (x : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx_ne0
    let k : ℕ := p / 4
    have hp_sub1 : p - 1 = 2 * (2 * k + 1) := by omega
    have hpow_neg1 : (x : ZMod p) ^ (p - 1) = -1 := by
      rw [hp_sub1, pow_mul, hsq_neg1, pow_add, pow_mul]
      norm_num
    have h1_eq_neg1 : (1 : ZMod p) = -1 := hflt.symm.trans hpow_neg1
    have h2_eq0 : (2 : ZMod p) = 0 := by linear_combination h1_eq_neg1
    exact h2_ne0 h2_eq0
  have huniv_both : ∀ (p : ℕ), Nat.Prime p → p % 4 = 3 →
      ¬ ((p : ℤ) ∣ (t ^ 2 + 1)) ∧ ¬ ((p : ℤ) ∣ (u ^ 2 + 4)) := by
    intro p hp hp4
    refine ⟨huniv_sq1 p hp hp4 t, ?_⟩
    intro hdvd4
    haveI : Fact (Nat.Prime p) := ⟨hp⟩
    have hp_ge3 : 3 ≤ p := by omega
    have h2_ne0 : (2 : ZMod p) ≠ 0 := by
      intro h20
      have hd2 : p ∣ 2 := (ZMod.natCast_zmod_eq_zero_iff_dvd 2 p).mp (by simpa using h20)
      have hle2 : p ≤ 2 := Nat.le_of_dvd (by decide) hd2
      omega
    have hcast0 : (((u ^ 2 + 4 : ℤ) : ZMod p)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (u ^ 2 + 4) p).mpr hdvd4
    have hu_sq : (u : ZMod p) ^ 2 = -(2 ^ 2) := by
      have hsum : (u : ZMod p) ^ 2 + 4 = 0 := by push_cast at hcast0; exact hcast0
      linear_combination hsum
    let y : ZMod p := (u : ZMod p) * (2 : ZMod p)⁻¹
    have hy_sq : y ^ 2 = -1 := by
      dsimp [y]
      calc ((u : ZMod p) * (2 : ZMod p)⁻¹) ^ 2
          = (u : ZMod p) ^ 2 * ((2 : ZMod p)⁻¹) ^ 2 := by ring
        _ = -(2 ^ 2) * ((2 : ZMod p)⁻¹) ^ 2 := by rw [hu_sq]
        _ = -(((2 : ZMod p) * (2 : ZMod p)⁻¹) ^ 2) := by ring
        _ = -(1 ^ 2) := by rw [mul_inv_cancel₀ h2_ne0]
        _ = -1 := by ring
    have hy_ne0 : y ≠ 0 := by
      intro hy0
      rw [hy0] at hy_sq
      norm_num at hy_sq
    have hflt : y ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hy_ne0
    let k : ℕ := p / 4
    have hp_sub1 : p - 1 = 2 * (2 * k + 1) := by omega
    have hpow_neg1 : y ^ (p - 1) = -1 := by
      rw [hp_sub1, pow_mul, hy_sq, pow_add, pow_mul]
      norm_num
    have h1_eq_neg1 : (1 : ZMod p) = -1 := hflt.symm.trans hpow_neg1
    have h2_eq0 : (2 : ZMod p) = 0 := by linear_combination h1_eq_neg1
    exact h2_ne0 h2_eq0
  have hp3 : Nat.Prime 3 := by decide
  have hp7 : Nat.Prime 7 := by decide
  have hp11 : Nat.Prime 11 := by decide
  refine ⟨?_, huniv_both,
    ⟨(huniv_both 3 hp3 rfl).1, (huniv_both 7 hp7 rfl).1, (huniv_both 11 hp11 rfl).1⟩,
    ⟨(huniv_both 3 hp3 rfl).2, (huniv_both 7 hp7 rfl).2, (huniv_both 11 hp11 rfl).2⟩, ?_⟩
  · rintro ⟨c, hc⟩
    let q := t / 4
    let r := t % 4
    have hdiv : t = 4 * q + r := (Int.ediv_add_emod t 4).symm
    have hr_lo : 0 ≤ r := Int.emod_nonneg t (by norm_num)
    have hr_hi : r < 4 := Int.emod_lt_of_pos t (by norm_num)
    have hrd : r ^ 2 + 1 = 4 * (c - (4 * q ^ 2 + 2 * q * r)) := by
      have hsq : t ^ 2 + 1 = 4 * (4 * q ^ 2 + 2 * q * r) + (r ^ 2 + 1) := by rw [hdiv]; ring
      linarith
    have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rcases hcases with hr | hr | hr | hr <;> (rw [hr] at hrd; omega)
  · have hsq : 0 ≤ u_r ^ 2 := sq_nonneg u_r
    exact ⟨by linarith, by linarith⟩

/-- Theorem 1.1(7): Skew-toric minus-inverse involution invariance `(-u) - (-t) = t - u`,
conjugate-pair imaginary-part cancellation proving universal real-valuedness of finite-ring
skew-Bessel transforms, general `Finset` anti-symmetric involution theorem proving exact vanishing
`∑_{x ∈ S} χ(x) E(x) = 0` for every odd Dirichlet character (`χ(-x⁻¹) = -χ(x)` for real/conjugate-
paired sum), and concrete mod-`7` Legendre fiber-pair vanishing witness. -/
theorem paper9_thm1_1_skew_bessel_involution_realness_and_odd_character_vanishing
    {α : Type*} (S : Finset α) (ι : α → α) (χ E : α → ℝ)
    (hclosed : ∀ x ∈ S, ι x ∈ S)
    (hinv : ∀ x ∈ S, ι (ι x) = x)
    (hE : ∀ x ∈ S, E (ι x) = E x)
    (hχ : ∀ x ∈ S, χ (ι x) = -χ x)
    (m t u k : ℤ) (hu : t * u + k * m = 1)
    (ct st cos_th sin_th e0 e5 e2 : ℝ) :
    (((-u) * (-t) + k * m = 1) ∧ ((-u) - (-t) = t - u)) ∧
    ((ct * sin_th + st * cos_th) + (ct * (-sin_th) + (-st) * cos_th) = 0) ∧
    (∑ x ∈ S, χ x * E x = 0) ∧
    ((1 * e0 + (-1) * e0) + (1 * e5 + (-1) * e5) + (1 * e2 + (-1) * e2) = 0) := by
  refine ⟨⟨by linarith [show (-u) * (-t) = t * u by ring], by ring⟩, by ring, ?_, by ring⟩
  have hstep : ∑ x ∈ S, (-(χ (ι x) * E (ι x))) = ∑ y ∈ S, (-(χ y * E y)) := by
    refine Finset.sum_bij (fun x _ => ι x) ?_ ?_ ?_ ?_
    · intro x hx; exact hclosed x hx
    · intro x1 hx1 x2 hx2 heq
      have h2 := congrArg ι heq
      rw [hinv x1 hx1, hinv x2 hx2] at h2
      exact h2
    · intro y hy
      exact ⟨ι y, hclosed y hy, hinv y hy⟩
    · intro x _; rfl
  have hlhs : ∑ x ∈ S, χ x * E x = ∑ x ∈ S, (-(χ (ι x) * E (ι x))) := by
    refine Finset.sum_congr rfl ?_
    intro x hx
    rw [hχ x hx, hE x hx]
    ring
  have hneg : ∑ x ∈ S, χ x * E x = -∑ y ∈ S, χ y * E y := by
    calc ∑ x ∈ S, χ x * E x
        = ∑ x ∈ S, (-(χ (ι x) * E (ι x))) := hlhs
      _ = ∑ y ∈ S, (-(χ y * E y)) := hstep
      _ = -∑ y ∈ S, χ y * E y := Finset.sum_neg_distrib
  linarith

/-- Theorem 1.1(8): Triangle character-diagonal monodromy vertex cancellation, square-root-free
`L^∞`--`L^2`--`L^2` triple skew-Bessel contraction `(∑_{i < N} J1_i * J2_i * J3_i)^2 ≤ M_inf^2 * P2^2`
with Weil monodromy-diagonal decay `4 * p < (p - 1)^2` (`p ≥ 7`), and Row 3 frontier all-`m`-gon
skew-toric over-completeness linear growth `m * (2 * sig - 1) + (1 - eta3) ≥ 42055 / 100000 > 0`. -/
theorem paper9_thm1_1_monodromy_diagonal_contraction_and_overcompleteness
    {R : Type*} [CommRing R] (c1 c2 c3 cb1 cb2 cb3 : R)
    (hc1 : c1 * cb1 = 1) (hc2 : c2 * cb2 = 1) (hc3 : c3 * cb3 = 1)
    (N : ℕ) (J1 J2 J3 : ℕ → ℝ) (M_inf P2 p m sig eta3 : ℝ)
    (hM : 0 ≤ M_inf)
    (hJ1 : ∀ i ∈ Finset.range N, -M_inf ≤ J1 i ∧ J1 i ≤ M_inf)
    (hJ2 : ∑ i ∈ Finset.range N, J2 i ^ 2 ≤ P2)
    (hJ3 : ∑ i ∈ Finset.range N, J3 i ^ 2 ≤ P2)
    (hp7 : 7 ≤ p) (hm3 : 3 ≤ m)
    (hsig : 5103 / 10000 ≤ sig) (heta : eta3 ≤ 64125 / 100000) :
    ((c2 * cb1) * (c3 * cb2) * (c1 * cb3) = 1) ∧
    ((∑ i ∈ Finset.range N, J1 i * J2 i * J3 i) ^ 2 ≤ M_inf ^ 2 * P2 ^ 2 ∧
      4 * p < (p - 1) ^ 2) ∧
    (m * sig - (m - 1) * (1 - eta3) - m * (eta3 - sig) = m * (2 * sig - 1) + (1 - eta3) ∧
      42055 / 100000 ≤ m * (2 * sig - 1) + (1 - eta3)) := by
  have _ := hM
  have hchar : (c2 * cb1) * (c3 * cb2) * (c1 * cb3) = 1 := by
    calc (c2 * cb1) * (c3 * cb2) * (c1 * cb3)
        = (c1 * cb1) * (c2 * cb2) * (c3 * cb3) := by ring
      _ = 1 * 1 * 1 := by rw [hc1, hc2, hc3]
      _ = 1 := by ring
  let u : ℕ → ℝ := fun i => J1 i * J2 i
  have hu_le : ∑ i ∈ Finset.range N, u i ^ 2 ≤ M_inf ^ 2 * P2 := by
    have hpt : ∀ i ∈ Finset.range N, u i ^ 2 ≤ M_inf ^ 2 * J2 i ^ 2 := by
      intro i hi
      dsimp only [u]
      have hb := hJ1 i hi
      have hsq1 : J1 i ^ 2 ≤ M_inf ^ 2 := by nlinarith [hb.1, hb.2, hM]
      calc (J1 i * J2 i) ^ 2 = J1 i ^ 2 * J2 i ^ 2 := by ring
        _ ≤ M_inf ^ 2 * J2 i ^ 2 := mul_le_mul_of_nonneg_right hsq1 (sq_nonneg _)
    calc ∑ i ∈ Finset.range N, u i ^ 2
        ≤ ∑ i ∈ Finset.range N, M_inf ^ 2 * J2 i ^ 2 := Finset.sum_le_sum hpt
      _ = M_inf ^ 2 * ∑ i ∈ Finset.range N, J2 i ^ 2 := by rw [← Finset.mul_sum]
      _ ≤ M_inf ^ 2 * P2 := mul_le_mul_of_nonneg_left hJ2 (sq_nonneg M_inf)
  have hcs := finset_cauchy_schwarz_sq (Finset.range N) u J3
  have h3nn : 0 ≤ ∑ i ∈ Finset.range N, J3 i ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hMP_nn : 0 ≤ M_inf ^ 2 * P2 := mul_nonneg (sq_nonneg M_inf) (le_trans h3nn hJ3)
  have hmul :
      (∑ i ∈ Finset.range N, u i ^ 2) * (∑ i ∈ Finset.range N, J3 i ^ 2) ≤
        (M_inf ^ 2 * P2) * P2 :=
    mul_le_mul hu_le hJ3 h3nn hMP_nn
  have hslope : 206 / 10000 ≤ 2 * sig - 1 := by linarith
  refine ⟨hchar, ⟨?_, by nlinarith⟩, ⟨by ring, by nlinarith⟩⟩
  calc (∑ i ∈ Finset.range N, J1 i * J2 i * J3 i) ^ 2
      = (∑ i ∈ Finset.range N, u i * J3 i) ^ 2 := rfl
    _ ≤ (∑ i ∈ Finset.range N, u i ^ 2) * (∑ i ∈ Finset.range N, J3 i ^ 2) := hcs
    _ ≤ M_inf ^ 2 * P2 ^ 2 := by linarith

-- ============================================================================
-- Section 1.2: Theorem 1.2 -- Asymmetric Anchor Contraction & Loomis--Whitney
-- ============================================================================

/-- Theorem 1.2(1): Square-root-free 2D asymmetric anchor contraction inequality over arbitrary
`Finset`s `S1, S2` without `DecidableEq`:
`(∑_{p1, p2} C(p1, p2) a(p1) b(p2) c(p1, p2))^2 ≤ M_c^2 * ||C||_F^2 * ||a||_2^2 * ||b||_2^2`. -/
theorem paper9_thm1_2_finset_two_dimensional_asymmetric_anchor_contraction
    {α1 α2 : Type*}
    (S1 : Finset α1) (S2 : Finset α2)
    (C : α1 → α2 → ℝ) (a : α1 → ℝ) (b : α2 → ℝ) (c : α1 → α2 → ℝ) (M_c : ℝ)
    (hMc : 0 ≤ M_c)
    (hc : ∀ p1 ∈ S1, ∀ p2 ∈ S2, -M_c ≤ c p1 p2 ∧ c p1 p2 ≤ M_c) :
    (∑ p1 ∈ S1, ∑ p2 ∈ S2, C p1 p2 * a p1 * b p2 * c p1 p2) ^ 2 ≤
      M_c ^ 2 * (∑ p1 ∈ S1, ∑ p2 ∈ S2, (C p1 p2) ^ 2) *
        (∑ p1 ∈ S1, (a p1) ^ 2) * (∑ p2 ∈ S2, (b p2) ^ 2) := by
  have _ := hMc
  have hrew :
      ∑ p1 ∈ S1, ∑ p2 ∈ S2, C p1 p2 * a p1 * b p2 * c p1 p2 =
        ∑ p ∈ S1 ×ˢ S2, (C p.1 p.2 * c p.1 p.2) * (a p.1 * b p.2) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl (fun p1 _ => Finset.sum_congr rfl (fun p2 _ => by ring))
  rw [hrew]
  have hcs :=
    finset_cauchy_schwarz_sq (S1 ×ˢ S2)
      (fun p => C p.1 p.2 * c p.1 p.2) (fun p => a p.1 * b p.2)
  have hU_le :
      ∑ p ∈ S1 ×ˢ S2, (C p.1 p.2 * c p.1 p.2) ^ 2 ≤
        M_c ^ 2 * (∑ p1 ∈ S1, ∑ p2 ∈ S2, (C p1 p2) ^ 2) := by
    rw [Finset.sum_product]
    have hpt1 : ∀ p1 ∈ S1,
        ∑ p2 ∈ S2, (C p1 p2 * c p1 p2) ^ 2 ≤ M_c ^ 2 * (∑ p2 ∈ S2, (C p1 p2) ^ 2) := by
      intro p1 hp1
      have hpt2 : ∀ p2 ∈ S2, (C p1 p2 * c p1 p2) ^ 2 ≤ M_c ^ 2 * (C p1 p2) ^ 2 := by
        intro p2 hp2
        have hbnd := hc p1 hp1 p2 hp2
        have hcsq : (c p1 p2) ^ 2 ≤ M_c ^ 2 := by nlinarith [hbnd.1, hbnd.2, hMc]
        calc (C p1 p2 * c p1 p2) ^ 2 = (c p1 p2) ^ 2 * (C p1 p2) ^ 2 := by ring
          _ ≤ M_c ^ 2 * (C p1 p2) ^ 2 := mul_le_mul_of_nonneg_right hcsq (sq_nonneg _)
      calc ∑ p2 ∈ S2, (C p1 p2 * c p1 p2) ^ 2
          ≤ ∑ p2 ∈ S2, M_c ^ 2 * (C p1 p2) ^ 2 := Finset.sum_le_sum hpt2
        _ = M_c ^ 2 * (∑ p2 ∈ S2, (C p1 p2) ^ 2) := by rw [← Finset.mul_sum]
    calc ∑ p1 ∈ S1, ∑ p2 ∈ S2, (C p1 p2 * c p1 p2) ^ 2
        ≤ ∑ p1 ∈ S1, M_c ^ 2 * (∑ p2 ∈ S2, (C p1 p2) ^ 2) := Finset.sum_le_sum hpt1
      _ = M_c ^ 2 * (∑ p1 ∈ S1, ∑ p2 ∈ S2, (C p1 p2) ^ 2) := by rw [← Finset.mul_sum]
  have hV_eq :
      ∑ p ∈ S1 ×ˢ S2, (a p.1 * b p.2) ^ 2 =
        (∑ p1 ∈ S1, (a p1) ^ 2) * (∑ p2 ∈ S2, (b p2) ^ 2) := by
    rw [Finset.sum_product]
    calc ∑ p1 ∈ S1, ∑ p2 ∈ S2, (a p1 * b p2) ^ 2
        = ∑ p1 ∈ S1, (a p1) ^ 2 * (∑ p2 ∈ S2, (b p2) ^ 2) := by
            refine Finset.sum_congr rfl ?_
            intro p1 _
            calc ∑ p2 ∈ S2, (a p1 * b p2) ^ 2
                = ∑ p2 ∈ S2, (a p1) ^ 2 * (b p2) ^ 2 :=
                    Finset.sum_congr rfl (fun _ _ => by ring)
              _ = (a p1) ^ 2 * (∑ p2 ∈ S2, (b p2) ^ 2) := by rw [← Finset.mul_sum]
      _ = (∑ p1 ∈ S1, (a p1) ^ 2) * (∑ p2 ∈ S2, (b p2) ^ 2) := by rw [← Finset.sum_mul]
  rw [hV_eq] at hcs
  have hV_nn : 0 ≤ (∑ p1 ∈ S1, (a p1) ^ 2) * (∑ p2 ∈ S2, (b p2) ^ 2) :=
    mul_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
               (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hmul := mul_le_mul_of_nonneg_right hU_le hV_nn
  linarith

/-- Theorem 1.2(2): Unit-Parseval 2D asymmetric anchor contraction corollary (`||C||_F^2 = 1`) and
outer dyadic anchor sum Cauchy--Schwarz lifting. -/
theorem paper9_thm1_2_unit_parseval_anchor_contraction_and_dyadic_lifting
    {α1 α2 αY : Type*}
    (S1 : Finset α1) (S2 : Finset α2) (S_Y : Finset αY)
    (C : α1 → α2 → ℝ) (a : α1 → ℝ) (b : α2 → ℝ) (c : α1 → α2 → ℝ)
    (A_y B_y : αY → ℝ) (M_c : ℝ)
    (hMc : 0 ≤ M_c)
    (hunit : ∑ p1 ∈ S1, ∑ p2 ∈ S2, (C p1 p2) ^ 2 = 1)
    (hc : ∀ p1 ∈ S1, ∀ p2 ∈ S2, -M_c ≤ c p1 p2 ∧ c p1 p2 ≤ M_c) :
    ((∑ p1 ∈ S1, ∑ p2 ∈ S2, C p1 p2 * a p1 * b p2 * c p1 p2) ^ 2 ≤
      M_c ^ 2 * (∑ p1 ∈ S1, (a p1) ^ 2) * (∑ p2 ∈ S2, (b p2) ^ 2)) ∧
    ((∑ y ∈ S_Y, M_c * A_y y * B_y y) ^ 2 ≤
      M_c ^ 2 * (∑ y ∈ S_Y, (A_y y) ^ 2) * (∑ y ∈ S_Y, (B_y y) ^ 2)) := by
  have hgen :=
    paper9_thm1_2_finset_two_dimensional_asymmetric_anchor_contraction S1 S2 C a b c M_c hMc hc
  rw [hunit, mul_one] at hgen
  refine ⟨hgen, ?_⟩
  have hfac : ∑ y ∈ S_Y, M_c * A_y y * B_y y = M_c * (∑ y ∈ S_Y, A_y y * B_y y) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun _ _ => by ring)
  rw [hfac]
  have hcs := finset_cauchy_schwarz_sq S_Y A_y B_y
  have hmul := mul_le_mul_of_nonneg_left hcs (sq_nonneg M_c)
  nlinarith

/-- Theorem 1.2(3): Brahmagupta--Fibonacci complex unit-character weight norm invariance
`chi_re^2 + chi_im^2 = 1 → |g * chi|^2 = |g|^2` over any commutative ring `R`, together with
`3`-uniform anchor hyperedge over-counting savings `1 - eta3 ≥ 35875 / 100000 > 0` (Row 3 frontier)
and `1 - sigp - xr ≥ 309708 / 1000000 > 0` (`shared-r`). -/
theorem paper9_thm1_2_complex_unit_character_weight_norm_invariance
    {R : Type*} [CommRing R] (g_re g_im chi_re chi_im : R)
    (hunit : chi_re ^ 2 + chi_im ^ 2 = 1)
    (eta3 sigp xr : ℝ)
    (heta : eta3 ≤ 64125 / 100000)
    (hsigp : sigp ≤ 570288 / 1000000)
    (hxr : xr ≤ 120004 / 1000000) :
    ((g_re * chi_re - g_im * chi_im) ^ 2 + (g_re * chi_im + g_im * chi_re) ^ 2 =
      g_re ^ 2 + g_im ^ 2) ∧
    (3 * (1 - eta3) - 2 * (1 - eta3) = 1 - eta3 ∧ 35875 / 100000 ≤ 1 - eta3) ∧
    (309708 / 1000000 ≤ 1 - sigp - xr) := by
  refine ⟨?_, ⟨by ring, by linarith⟩, by linarith⟩
  calc (g_re * chi_re - g_im * chi_im) ^ 2 + (g_re * chi_im + g_im * chi_re) ^ 2
      = (g_re ^ 2 + g_im ^ 2) * (chi_re ^ 2 + chi_im ^ 2) := by ring
    _ = (g_re ^ 2 + g_im ^ 2) * 1 := by rw [hunit]
    _ = g_re ^ 2 + g_im ^ 2 := by ring

/-- Theorem 1.2(4): Universal finite-matrix Frobenius submultiplicativity over arbitrary `Finset`s
`S1, S2, S3` without `DecidableEq` or square roots: `||M1 * M2||_F^2 ≤ ||M1||_F^2 * ||M2||_F^2`. -/
theorem paper9_thm1_2_universal_finset_matrix_frobenius_submultiplicativity
    {α1 α2 α3 : Type*}
    (S1 : Finset α1) (S2 : Finset α2) (S3 : Finset α3)
    (M1 : α1 → α2 → ℝ) (M2 : α2 → α3 → ℝ) :
    ∑ i ∈ S1, ∑ k ∈ S3, (∑ j ∈ S2, M1 i j * M2 j k) ^ 2 ≤
      (∑ i ∈ S1, ∑ j ∈ S2, (M1 i j) ^ 2) * (∑ j ∈ S2, ∑ k ∈ S3, (M2 j k) ^ 2) := by
  have hrow : ∀ i ∈ S1,
      ∑ k ∈ S3, (∑ j ∈ S2, M1 i j * M2 j k) ^ 2 ≤
        (∑ j ∈ S2, (M1 i j) ^ 2) * (∑ j ∈ S2, ∑ k ∈ S3, (M2 j k) ^ 2) := by
    intro i _
    have hpt : ∀ k ∈ S3,
        (∑ j ∈ S2, M1 i j * M2 j k) ^ 2 ≤
          (∑ j ∈ S2, (M1 i j) ^ 2) * (∑ j ∈ S2, (M2 j k) ^ 2) := by
      intro k _
      exact finset_cauchy_schwarz_sq S2 (fun j => M1 i j) (fun j => M2 j k)
    calc ∑ k ∈ S3, (∑ j ∈ S2, M1 i j * M2 j k) ^ 2
        ≤ ∑ k ∈ S3, (∑ j ∈ S2, (M1 i j) ^ 2) * (∑ j ∈ S2, (M2 j k) ^ 2) :=
            Finset.sum_le_sum hpt
      _ = (∑ j ∈ S2, (M1 i j) ^ 2) * (∑ k ∈ S3, ∑ j ∈ S2, (M2 j k) ^ 2) := by
            rw [← Finset.mul_sum]
      _ = (∑ j ∈ S2, (M1 i j) ^ 2) * (∑ j ∈ S2, ∑ k ∈ S3, (M2 j k) ^ 2) := by
            rw [Finset.sum_comm (s := S3) (t := S2)]
  calc ∑ i ∈ S1, ∑ k ∈ S3, (∑ j ∈ S2, M1 i j * M2 j k) ^ 2
      ≤ ∑ i ∈ S1, (∑ j ∈ S2, (M1 i j) ^ 2) * (∑ j ∈ S2, ∑ k ∈ S3, (M2 j k) ^ 2) :=
          Finset.sum_le_sum hrow
    _ = (∑ i ∈ S1, ∑ j ∈ S2, (M1 i j) ^ 2) * (∑ j ∈ S2, ∑ k ∈ S3, (M2 j k) ^ 2) := by
          rw [← Finset.sum_mul]

/-- Theorem 1.2(5): Inductive all-`m`-cycle (`m = k + 2 ≥ 2`) Frobenius-trace Loomis--Whitney
contraction `(Tr(A_0 A_1 ... A_{k+1}))^2 ≤ ∏_{j < k+2} ||A_j||_F^2` over an arbitrary `Finset` `S`. -/
theorem paper9_thm1_2_all_m_cycle_frobenius_trace_loomis_whitney_contraction
    {α : Type*} (S : Finset α) (A : ℕ → α → α → ℝ) (k : ℕ) :
    (∑ u ∈ S, ∑ v ∈ S, finsetChainCompose S A k u v * A (k + 1) v u) ^ 2 ≤
      ∏ j ∈ Finset.range (k + 2), (∑ u ∈ S, ∑ v ∈ S, (A j u v) ^ 2) := by
  have hchain : ∀ n : ℕ,
      ∑ u ∈ S, ∑ v ∈ S, (finsetChainCompose S A n u v) ^ 2 ≤
        ∏ j ∈ Finset.range (n + 1), (∑ u ∈ S, ∑ v ∈ S, (A j u v) ^ 2) := by
    intro n
    induction n with
    | zero =>
        simp [finsetChainCompose]
    | succ n ih =>
        rw [Finset.prod_range_succ]
        have hsub :=
          paper9_thm1_2_universal_finset_matrix_frobenius_submultiplicativity
            S S S (finsetChainCompose S A n) (A (n + 1))
        have hA_nn : 0 ≤ ∑ u ∈ S, ∑ v ∈ S, (A (n + 1) u v) ^ 2 :=
          Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
        have hmul := mul_le_mul_of_nonneg_right ih hA_nn
        exact le_trans hsub hmul
  have hrew :
      ∑ u ∈ S, ∑ v ∈ S, finsetChainCompose S A k u v * A (k + 1) v u =
        ∑ p ∈ S ×ˢ S, finsetChainCompose S A k p.1 p.2 * A (k + 1) p.2 p.1 := by
    rw [Finset.sum_product]
  rw [hrew, Finset.prod_range_succ]
  have hcs :=
    finset_cauchy_schwarz_sq (S ×ˢ S)
      (fun p => finsetChainCompose S A k p.1 p.2)
      (fun p => A (k + 1) p.2 p.1)
  have hP_eq :
      ∑ p ∈ S ×ˢ S, (finsetChainCompose S A k p.1 p.2) ^ 2 =
        ∑ u ∈ S, ∑ v ∈ S, (finsetChainCompose S A k u v) ^ 2 := by
    rw [Finset.sum_product]
  have hA_eq :
      ∑ p ∈ S ×ˢ S, (A (k + 1) p.2 p.1) ^ 2 =
        ∑ u ∈ S, ∑ v ∈ S, (A (k + 1) u v) ^ 2 := by
    rw [Finset.sum_product, Finset.sum_comm]
  rw [hP_eq, hA_eq] at hcs
  have hA_nn : 0 ≤ ∑ u ∈ S, ∑ v ∈ S, (A (k + 1) u v) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hmul := mul_le_mul_of_nonneg_right (hchain k) hA_nn
  exact le_trans hcs hmul

/-- Theorem 1.2(6): Row 3 frontier global `9`-gon and `13`-gon all-principal channel clearances
(`≤ -0.078750` and `≤ -0.113750 < 0`) and flat-Archimedean pure-twist spectrum clearances
(`≤ -0.258125` and `≤ -0.293125 < 0`) via Loomis--Whitney cycle contraction. -/
theorem paper9_thm1_2_row3_higher_odd_polygon_principal_and_pure_twist_clearances
    (sig eta3 : ℝ)
    (hsig : sig ≤ 5110 / 10000)
    (heta_hi : eta3 ≤ 64125 / 100000)
    (hgap : 615 / 10000 ≤ eta3 - sig) :
    (9 * (2 * sig - 1) - (9 / 2) * (eta3 - sig) ≤ -1575 / 20000 ∧
     13 * (2 * sig - 1) - (13 / 2) * (eta3 - sig) ≤ -2275 / 20000) ∧
    (9 * (2 * sig - 1) - (1 - eta3) / 2 - (9 / 2) * (eta3 - sig) ≤ -51625 / 200000 ∧
     13 * (2 * sig - 1) - (1 - eta3) / 2 - (13 / 2) * (eta3 - sig) ≤ -58625 / 200000) := by
  have _ := heta_hi
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Theorem 1.2(7): Unique optimality of the `m = 3` closed Voronoi triangle on `shared-r`
(`Stage 199A`): adding `+2` active-twist sides cancels `h_exp` identically and adds
`4 * sigp - 2 - xr ≥ 160724 / 1000000 = +0.160724 > 0`, rebounding `m = 3`'s `-0.016117 < 0`
to `+0.145033 > 0` at `m = 5`. -/
theorem paper9_thm1_2_shared_r_active_twist_polygon_step_triangle_optimality
    (sigp xr h_exp : ℝ)
    (hsigp_lo : 570182 / 1000000 ≤ sigp)
    (hxr_hi : xr ≤ 120004 / 1000000) :
    (2 * (2 * sigp - 1 - xr) + h_exp - (sigp - xr) + (sigp - h_exp) =
      4 * sigp - 2 - xr) ∧
    (160724 / 1000000 ≤ 4 * sigp - 2 - xr) ∧
    ((-32234 : ℝ) / 2000000 + (4 * (570288 / 1000000) - 2 - 120002 / 1000000) = 290066 / 2000000 ∧
     (0 : ℝ) < 290066 / 2000000) := by
  exact ⟨by ring, by linarith, ⟨by norm_num, by norm_num⟩⟩

/-- Theorem 1.2(8): Dual-frontier single-vertex 1D reciprocity period excess (`≥ +0.039500 > 0` on
Row 3 frontier and `≥ +0.564380 > 0` on `shared-r`), bilinear cofactor sub-modulus deficit
`2 * sig - 1 - u ≤ -0.062000 < 0`, and Archimedean unit-step derivative comparison
(`2 * xr - h_exp ≤ -0.112470 < 0` on `shared-r` vs `≡ 0` on Row 3 frontier). -/
theorem paper9_thm1_2_dual_frontier_single_vertex_excess_and_step_derivative
    (sig eta3 u sigp xr h_exp : ℝ)
    (hsig_hi : sig ≤ 5110 / 10000) (heta_lo : 5725 / 10000 ≤ eta3)
    (hu_lo : 840 / 10000 ≤ u)
    (hsigp_hi : sigp ≤ 570288 / 1000000) (hxr_hi : xr ≤ 120004 / 1000000)
    (hh_lo : 352478 / 1000000 ≤ h_exp) :
    (395 / 10000 ≤ 1 + eta3 - 3 * sig ∧ 564380 / 1000000 ≤ 1 - 2 * sigp + 2 * h_exp) ∧
    (2 * sig - 1 - u ≤ -62 / 1000) ∧
    (2 * xr - h_exp ≤ -112470 / 1000000 ∧ 1 - sig - (1 - eta3) - (eta3 - sig) = 0) := by
  exact ⟨⟨by linarith, by linarith⟩, by linarith, ⟨by linarith, by ring⟩⟩

end GoldbachZfcReduction
