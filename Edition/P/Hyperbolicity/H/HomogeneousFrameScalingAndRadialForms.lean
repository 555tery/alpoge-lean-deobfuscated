/- Reading edition
Establishes scaling and continuity laws for polynomial row combinations and value frames,
and shows that the metric expression vanishes on radial vectors.
-/

import P.Hyperbolicity.P.ProofStepInterfaceProps

noncomputable section

open Metric Set Filter Topology Complex
open scoped ContDiff

namespace ArithmeticCore.Hyperbolic2.Log2.ComplexBranchEstimates.AdmissibleWeightStabilityStep.FrameScaling

open ArithmeticCore.Hyperbolic2.Log2

variable {N n : ℕ}

lemma eval_smul_of_isHomogeneous {p : MvPolynomial (Fin N) ℂ} {d : ℕ} (hp : p.IsHomogeneous d)
    (a : ℂ) (y : ComplexVec N) : MvPolynomial.eval (a • y) p = a ^ d * MvPolynomial.eval y p := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hd := hp (MvPolynomial.mem_support_iff.mp hm)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← hd, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp only [Pi.one_apply, smul_eq_mul, mul_one]
  rw [Finset.sum_subset (Finset.subset_univ m.support) (fun i _ hi => by simpa using hi)]
  ring

lemma shiftedDetExpansion_smul2 {R P : ℕ} (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (y : ComplexVec N) (a : ℂ)
    (c : ComplexVec R) : evalFieldCombination σ y (a • c) = a • evalFieldCombination σ y c := by
  funext l
  simp only [evalFieldCombination, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma eval_combination_sum {R P : ℕ} (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (y : ComplexVec N) {ι : Type}
    (s : Finset ι) (c : ι → ComplexVec R) : evalFieldCombination σ y (∑ i ∈ s, c i) = ∑ i ∈ s, evalFieldCombination σ y (c i) := by
  funext l
  simp only [evalFieldCombination, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

lemma eval_combination_smul_point {R P d : ℕ} {σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ}
    (hσ : ∀ i l, (σ i l).IsHomogeneous d) (a : ℂ) (y : ComplexVec N) (c : ComplexVec R) :
    evalFieldCombination σ (a • y) c = a ^ d • evalFieldCombination σ y c := by
  funext l
  simp only [evalFieldCombination, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, eval_smul_of_isHomogeneous (hσ _ l)]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma field_combination_rescale (C : Pair N n) {a : ℂ} (ha : a ≠ 0) (y : ComplexVec N) (c : ComplexVec C.R) :
    evalFieldCombination C.field (a • y) (a ^ ((1 : ℤ) - C.e) • c) = a • evalFieldCombination C.field y c := by
  rw [shiftedDetExpansion_smul2, eval_combination_smul_point C.degrees.1, smul_smul]
  congr 1
  rw [← zpow_natCast, ← zpow_add₀ ha]
  simp

lemma weierstrassCoords_smul (C : Pair N n) {a : ℂ} (ha : a ≠ 0) (y : ComplexVec N) (c : Fin n → ComplexVec C.R) :
    C.valueFrame (a • y) (fun j => a ^ ((1 : ℤ) - C.e) • c j) = a ^ (C.k + 1) • C.valueFrame y c := by
  have hScaling : ∀ d, evalFieldCombination C.value (a • y) (a ^ ((1 : ℤ) - C.e) • d) = a ^ (C.k + 1) • evalFieldCombination C.value y d := by
    intro d
    rw [shiftedDetExpansion_smul2, eval_combination_smul_point C.degrees.2.1, smul_smul]
    congr 1
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ ha]
    congr 1
    push_cast
    ring
  funext a' l
  refine Fin.cases ?_ (fun j => ?_) a'
  · simp [Pair.valueFrame, eval_smul_of_isHomogeneous (C.degrees.2.2 l)]
  · simp only [Pair.valueFrame, Fin.cons_succ, Pi.smul_apply]
    rw [hScaling]
    rfl

lemma frame_condition_rescale (hC : ConeGeometry3) {C : Pair N n} {y : ComplexVec N}
    {c : Fin n → ComplexVec C.R} {a : ℂ} (ha : a ≠ 0) (h : C.IsPolyBasis y c) :
    C.IsPolyBasis (a • y) (fun j => a ^ ((1 : ℤ) - C.e) • c j) := by
  refine ⟨((hC N n C.toCone).2.2 y h.1).1 a ha |>.1, ?_⟩
  rw [weierstrassCoords_smul C ha]
  exact h.2.units_smul (fun _ => Units.mk0 _ (pow_ne_zero _ ha))

lemma continuous_shiftedDetExpansion2 {R P : ℕ} (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (b : ComplexVec R) :
    Continuous fun z : ComplexVec N => evalFieldCombination σ z b := by
  refine continuous_pi fun l => ?_
  simp only [evalFieldCombination]
  exact continuous_finsetSum _ fun i _ => continuous_const.mul (MvPolynomial.continuous_eval _)

lemma continuous_weierstrassCoords (C : Pair N n) (c : Fin n → ComplexVec C.R) :
    Continuous fun z : ComplexVec N => C.valueFrame z c := by
  unfold Pair.valueFrame
  exact Continuous.finCons (continuous_pi fun a => (MvPolynomial.continuous_eval _))
    (continuous_pi fun j => continuous_shiftedDetExpansion2 _ _)

lemma tripleForm_smul (hF : FormRepresentationInput) {C : MetricCone3 N n} {δ : ℝ} {φ : ComplexVec N → ℝ}
    (hφ : isScaleInvariantSmooth φ) {y : ComplexVec N} (hy : y ∈ C.periodPoints2) (a : ℂ) (V : ComplexVec N) :
    C.tripleForm δ φ y (a • V) = ‖a‖ ^ 2 * C.tripleForm δ φ y V := by
  obtain ⟨H, -, hH⟩ := (hF N n C δ φ hφ).1
  rw [(hH y hy).2, (hH y hy).2]
  simp only [realQuadraticForm, Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [← mul_assoc, RCLike.star_def, Complex.mul_conj']
  have : ((‖a‖ : ℂ) ^ 2) = ((‖a‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [this, Complex.re_ofReal_mul]

lemma tripleForm_radial_eq_zero (hF : FormRepresentationInput) {C : MetricCone3 N n} {δ : ℝ} {φ : ComplexVec N → ℝ}
    (hφ : isScaleInvariantSmooth φ) {y : ComplexVec N} (hy : y ∈ C.periodPoints2) (a : ℂ) : C.tripleForm δ φ y (a • y) = 0 := by
  obtain ⟨b, hb⟩ := (hF N n C δ φ hφ).2.1
  have h := ((hb y hy).2 0).2.2 1 a one_ne_zero
  simp only [one_smul, smul_zero, zero_add] at h
  rw [h]
  simpa using tripleForm_smul hF (δ := δ) hφ hy 0 0

end ArithmeticCore.Hyperbolic2.Log2.ComplexBranchEstimates.AdmissibleWeightStabilityStep.FrameScaling
