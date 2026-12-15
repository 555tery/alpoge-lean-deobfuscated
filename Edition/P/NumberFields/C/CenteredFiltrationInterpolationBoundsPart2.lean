/- Reading edition
Derives distance and centered norm bounds for interpolated filtrations, compares Gram
pairings under reduction and constructs graded approximations to scaled filtrations.
-/

import P.NumberFields.B.BoundedSlopeProofDependencies
import P.NumberFields.A.AdjacentLevelWeightAveragingLemmasPart2
import P.Auxiliary.F.FiltrationTruncationAndDefectBounds
import P.Auxiliary.G.GenericFiberReductionAtIntegralNodes

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone CompleteCATZeroSpace
open ArithmeticCore.NumberFields.SlopeEstimates.AdjacentLevelShearLift NumberField HeightElimination

namespace CutParameterBounds
section Pair
variable {A : LocalExpansionData} {P : A.pairConsistencyIndicator} {K : ℕ} {N : Fin (K + 2) → ℤ} {t : ResidueClosureWittVectors P.1} {u y z : Fin (K + 2) → (A.upper_companion P).M.F}
  {x z' : (A.upper_companion P).M.F} {e : ℝ} (hd : ∀ v, dist (y v) (z v) ≤ e) (hu : ∀ v, dist (u v) (exists_rounded_average v • y v) ≤ 2)
  (hx : dist x (perfectFieldFiltration P.1 (fun v => residueProjectivePoint (N v : ZMod P.1)) u (wittResiduePoint t)) ≤ 1)
include hd hu hx

theorem dist_le_of_exact_fiber_bound {b : ℝ} (inj : Function.Injective fun v => (N v : ZMod P.1))
    (exact : dist (perfectFieldFiltration P.1 (fun v => residueProjectivePoint (N v : ZMod P.1)) (fun v => exists_rounded_average v • z v) (wittResiduePoint t))
      ((∑ v : Fin (K + 2), exists_rounded_average v) • z') ≤ b) :
    dist x ((∑ v : Fin (K + 2), exists_rounded_average v) • z') ≤ (2 + K / 2) * e + (1 + 2 * (K + 2) + b) := by
  have hMass := (dist_and_norm_charPGlued_le (A.upper_companion P).mass P.1 (N := fun v => residueProjectivePoint (N v : ZMod P.1)) (ClassWordReduction.residue_point_injective.comp inj) u
    (fun v => exists_rounded_average v • z v) (wittResiduePoint t)).1
  have sum : ∑ v, dist (u v) (exists_rounded_average v • z v) ≤ (2 + K / 2) * e + 2 * (K + 2) := by
    refine (Finset.sum_le_sum (g := fun v : Fin (K + 2) => (exists_rounded_average v : ℝ) * e + 2) fun v _ => ?_).trans_eq ?_
    · have hDistTriangle := dist_triangle (u v) (exists_rounded_average v • y v) (exists_rounded_average v • z v)
      rw [MetricCone.dist_smul_smul] at hDistTriangle
      linarith [hu v, mul_le_mul_of_nonneg_left (hd v) (exists_rounded_average v).coe_nonneg]
    · rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_weights_eq_two_add_half]
      simp
      ring
  exact (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add hx (hMass.trans sum)) exact).trans_eq (by ring))

theorem centered_norm_lower_of_gram_bound (cellsFromWires : midpointContractionStatement) {r ρ μ : ℝ} (hLowerPos : 0 < r) (he : 2 * e ≤ r) (hy : ∀ v, norm2 (y v) = ρ)
    (hz : ∀ v, norm2 (z v) = r) (hr : norm2 z' = r) (mean : z'.mean2 = 0)
    (saturated_of_lift_base : ∑ v, r * (r - dist (u v) (z v)) - μ ≤ pairing2 (perfectFieldFiltration P.1 (fun v => residueProjectivePoint (N v : ZMod P.1)) u (wittResiduePoint t)) z') :
    r * ((2 + K / 2) * ρ - 2 * (K + 2) - 4 * e - 1) - K * e ^ 2 - μ ≤ norm2 x.center2 * r := by
  have hm : AuxiliaryTheory.mass2 ((A.upper_companion P).M.Sub Unit) = 1 := (A.upper_companion P).mass
  have hAux := averaged_midpoint_lower_bound cellsFromWires hLowerPos he hz hy hd hu
  have controlled_approx_of_same_point := inner_sub_le_norm_mul_dist z' (perfectFieldFiltration P.1 (fun v => residueProjectivePoint (N v : ZMod P.1)) u (wittResiduePoint t)) x
  have cs := (abs_le.1 (abs_inner_le_norm_mul_norm x.center2 z'.center2)).2
  have c₂ := mul_le_mul_of_nonneg_left ((Filtration2.norm_truncation_le hm _).trans_eq hr) (normOf_nonneg x.center2)
  rw [Filtration2.inner_truncation hm, mean, mul_zero, sub_zero, inner_comm] at cs
  rw [hr, dist_comm, inner_comm] at controlled_approx_of_same_point
  linarith [mul_le_mul_of_nonneg_left hx hLowerPos.le]
end Pair

variable {A : LocalExpansionData}
theorem reduce_centered (P : A.pairConsistencyIndicator) (y : A.M.F) : A.restrictValue P y.center2 = (A.restrictValue P y).center2 := by
  rw [Filtration2.center2, Filtration2.center2, LocalExpansionData.degree_reduce, LocalExpansionData.reduce_translate]

theorem centered_gram_le_of_reduction_dist (P : A.pairConsistencyIndicator) {y y' : A.M.F} {z z' : (A.upper_companion P).M.F} {e : ℝ} (h : dist (A.restrictValue P y) z ≤ e)
    (h' : dist (A.restrictValue P y') z' ≤ e) (mean : z.mean2 = 0) : pairing2 y.center2 y'.center2 ≤ pairing2 z' z + (norm2 y.center2 + norm2 z') * e := by
  have hm : AuxiliaryTheory.mass2 ((A.upper_companion P).M.Sub Unit) = 1 := (A.upper_companion P).mass
  have red := LocalExpansionData.inner_le_inner_reduce P y.center2 y'.center2
  have a := inner_sub_le_norm_mul_dist (A.restrictValue P y.center2) (A.restrictValue P y'.center2) z'.center2
  have b := inner_sub_le_norm_mul_dist z'.center2 (A.restrictValue P y.center2) z.center2
  rw [LocalExpansionData.norm_reduce, inner_comm _ z'.center2] at a
  rw [Filtration2.inner_truncation hm z' z, mean, mul_zero, sub_zero] at b
  have a' := mul_le_mul_of_nonneg_left ((Filtration2.dist_truncation_le hm _ _).trans h') (normOf_nonneg y.center2)
  have b' := mul_le_mul (Filtration2.norm_truncation_le hm z') ((Filtration2.dist_truncation_le hm _ _).trans h) dist_nonneg (normOf_nonneg z')
  rw [← reduce_centered] at a' b'
  linarith

theorem exists_graded_approx_scaled_filtration {y : A.M.F} {ρ : ℕ} (fin : A.isFiniteBasic y) (component2 : LocalModels.IsIntegerStep y ρ) (hρ : 4 ≤ ρ) {K : ℕ} (v : Fin (K + 2)) :
    ∃ y', A.AdmissibleData ρ (exists_rounded_average v * A.D y) y' ∧ dist y' (exists_rounded_average v • y) ≤ 2 := by
  unfold exists_rounded_average
  split_ifs
  · exact ⟨y, ⟨fin, component2, by simp⟩, by simp⟩
  · obtain ⟨y', f, l, d, controlled_approx_of_same_point⟩ := A.exists_scaled_step_approx fin component2.bounded2 2⁻¹
    refine ⟨y', ⟨f, l.mono (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.ceil_le.2 ?_) (Nat.sub_one_lt (n := ρ) (by omega)))),
      d⟩, controlled_approx_of_same_point⟩
    have : (4 : ℝ) ≤ ρ := by exact_mod_cast hρ
    rw [Nat.cast_sub (by omega)]
    push_cast
    linarith

theorem exists_power_between_double_bounds {q a b : ℝ} (hq : 1 < q) (hab : a ≤ b) (hb : 1 ≤ b) :
    ∃ m : ℕ, 0 < m ∧ 2 * a ≤ q ^ m ∧ q ^ m ≤ 2 * (q * b) := by
  obtain ⟨m, lo, hi⟩ := exists_nat_pow_near (show 1 ≤ 2 * b by linarith) hq
  refine ⟨m + 1, m.succ_pos, by linarith, ?_⟩
  rw [pow_succ]
  linarith [mul_le_mul_of_nonneg_right lo (zero_le_one.trans hq.le)]

theorem neg_succ_cast_zmod_injective {k p : ℕ} (h : k < p) : Function.Injective fun v : Fin k => ((-(((v : ℕ) : ℤ) + 1) : ℤ) : ZMod p) :=
  fun v v' e => by
  have dvd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e
  have h₁ := v.2
  have h₂ := v'.2
  have := Int.eq_zero_of_abs_lt_dvd dvd (abs_lt.2 ⟨by omega, by omega⟩)
  exact Fin.ext (by omega)

theorem ne_int_mul_of_house_bound {s : A.CoordPolynomial} {Q : ℕ} {N : ℤ} (hQ : 0 < Q) (hN : N ≠ 0) (h : 2 * house (s : A.F) ≤ Q) : s ≠ N * Q := by
  rintro rfl
  have e : (((N : A.CoordPolynomial) * (Q : A.CoordPolynomial) : A.CoordPolynomial) : A.F) = ((N * Q : ℤ) : A.F) := by push_cast; rfl
  rw [e, house_intCast] at h
  have h' : 2 * |N * Q| ≤ Q := by exact_mod_cast h
  rw [abs_mul, Nat.abs_cast] at h'
  nlinarith [Int.one_le_abs hN]
end CutParameterBounds

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
