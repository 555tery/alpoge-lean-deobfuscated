/- Reading edition
Proves weight reduction under factor removal and Frobenius relation membership, then
combines Taylor estimates and degree bounds to obtain the beta weight discount.
-/

import P.NumberFields.W.WittGraphMembershipCriteria
import P.NumberFields.W.WittCofactorWeightEstimates

noncomputable section
namespace ArithmeticCore.NumberFields.CoordDual.MonicPolynomialData
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.HeightElimination ArithmeticCore.NumberFields

namespace WeightBoundAfterFactorRemoval

abbrev baseIndex8 (r m : ℕ) (y : Constraint r) : CoordIndex (auxVarDepth r m) := ⟨(y, 0), Nat.succ_pos m⟩

theorem lifted_variable_eq_zero_coord_pow (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (y : Constraint r) :
    liftedVariable p K r m y = X (baseIndex8 r m y) ^ p ^ m := by
  simp [liftedVariable, wittFrobeniusSubstitution, wittVariables, auxVarDepth, baseIndex8]

theorem lifted_variable_pow_eq_monomial (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (y : Constraint r)
    (N : ℕ) :
    liftedVariable p K r m y ^ N = monomial (Finsupp.single (baseIndex8 r m y) (p ^ m * N)) 1 := by
  rw [lifted_variable_eq_zero_coord_pow, ← pow_mul, X_pow_eq_monomial]

theorem indexWeight_single_base (p : ℕ) [Fact p.Prime] (r m : ℕ) (y : Constraint r) (N : ℕ)
    (ω : Constraint r → ℝ) :
    indexWeight p ω (Finsupp.single (baseIndex8 r m y) (p ^ m * N)) = N * ω y := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [indexWeight, Finsupp.weight_single, nsmul_eq_mul]
  simp only [coordWeight, auxVarDepth]
  push_cast
  field_simp
  ring

end WeightBoundAfterFactorRemoval

open WeightBoundAfterFactorRemoval in
theorem weight_bound_after_factor_removal : WeightBoundAfterFactorRemoval := by
  intro p _ K _ r m y N Q R ω γ hQ hmem
  rw [weightAtMost, mem_restrictSupport_iff] at hmem ⊢
  intro a ha
  have hs : Finsupp.single (baseIndex8 r m y) (p ^ m * N) + a ∈ Q.support := by
    rw [mem_support_iff, hQ, lifted_variable_pow_eq_monomial, coeff_monomial_mul, one_mul]
    exact mem_support_iff.mp (Finset.mem_coe.mp ha)
  have hIndexWeightEq : indexWeight p ω (Finsupp.single (baseIndex8 r m y) (p ^ m * N) + a) ≤ γ :=
      hmem (Finset.mem_coe.mpr hs)
  rw [multiIndexWeight_add, indexWeight_single_base] at hIndexWeightEq
  show indexWeight p ω a ≤ γ - N * ω y
  linarith

end ArithmeticCore.NumberFields.CoordDual.MonicPolynomialData

end

noncomputable section
namespace ArithmeticCore.NumberFields.CoordDual.MonicPolynomialData
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.HeightElimination ArithmeticCore.NumberFields
open ArithmeticCore.SquarefreeHomogeneousForm.MonicPolynomialData (frobeniusRootMatrix)

namespace frobeniusRelationsMembership

theorem frobenius_lift_map_eq_coeff_zero_pow (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (r m : ℕ)
    (f : MvPolynomial (Constraint r) (WittVector p K)) :
    wittFrobeniusSubstitution p (auxVarDepth r m) K (map (frobeniusRootMatrix p K m) f) =
      (eval₂ (WittVector.map (C : K →+* CoordPolynomial K (auxVarDepth r m))) (wittVariables p (auxVarDepth r m) K) f).coeff
          0 ^ p ^ m := by
  have : CharP (CoordPolynomial K (auxVarDepth r m)) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ K) p
  have : ExpChar (CoordPolynomial K (auxVarDepth r m)) p := ExpChar.prime (Fact.out : p.Prime)
  have h : (wittFrobeniusSubstitution p (auxVarDepth r m) K).toRingHom.comp (map (frobeniusRootMatrix p K m)) =
      (iterateFrobenius (CoordPolynomial K (auxVarDepth r m)) p m).comp
        ((WittVector.constantCoeff (p := p)).comp
          (eval₂Hom (WittVector.map (C : K →+* CoordPolynomial K (auxVarDepth r m))) (wittVariables p (auxVarDepth r m) K))) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun y => ?_)
    · simp [frobeniusRootMatrix, iterateFrobenius_def, WittVector.constantCoeff_apply, WittVector.map_coeff,
        MvPolynomial.algebraMap_eq]
    · simp [wittFrobeniusSubstitution, iterateFrobenius_def, WittVector.constantCoeff_apply, auxVarDepth]
  have := RingHom.congr_fun h f
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      coe_eval₂Hom,
    iterateFrobenius_def, WittVector.constantCoeff_apply] at this
  exact this

theorem indexWeight_single_base (p : ℕ) [Fact p.Prime] {ι : Type} (m : ℕ) (v : CoordIndex (fun _ : ι => m + 1))
    (hWitness : v.1.2 = 0) : indexWeight p (1 : ι → ℝ) (Finsupp.single v (p ^ m)) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [indexWeight, Finsupp.weight_apply, Pi.one_apply, one_mul]
  rw [Finsupp.sum_single_index (by simp)]
  simp only [coordWeight, nsmul_eq_mul, Nat.cast_pow, hWitness, zero_add]
  field_simp
  ring

end frobeniusRelationsMembership

open frobeniusRelationsMembership in
theorem frobenius_relations_membership : frobeniusRelationsMembership := by
  intro p _ K _ _ r m k ρ j hk
  let v : CoordIndex (fun _ : Fin 5 => m + 1) := ⟨(j, 0), Nat.succ_pos m⟩
  have hsupp : (X v ^ p ^ m : CoordPolynomial K (fun _ : Fin 5 => m + 1)).support =
      {Finsupp.single v (p ^ m)} := by
    classical
    rw [X_pow_eq_monomial]
    simp [support_monomial]
  have hIndexWeightEq := indexWeight_single_base p m v rfl
  refine Submodule.mem_map.2 ⟨X v ^ p ^ m, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine (mem_weightedDegGeOne (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    exact hIndexWeightEq.ge
  · refine (mem_weightAtMost_iff (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    rw [hIndexWeightEq]
    exact_mod_cast hk
  · rw [frobenius_lift_map_eq_coeff_zero_pow]
    simp only [AlgHom.toLinearMap_apply, map_pow, ev_X]
    rfl

end ArithmeticCore.NumberFields.CoordDual.MonicPolynomialData

end

noncomputable section
namespace ArithmeticCore.NumberFields.CoordDual.MonicPolynomialData
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.HeightElimination ArithmeticCore.NumberFields
open ArithmeticCore.SquarefreeHomogeneousForm (rootConstraintSpace initialNumeratorDegree betaWeightDiscount initialVanishingOrder numeratorPower auxiliaryDegreeAllowance annihilatingPolynomialDegreeBound depthScaledWeightBound stageVanishingOrder
  movingDerivativeSupportSpace HomogeneousFactorDecomposition)
open ArithmeticCore.SquarefreeHomogeneousForm.MonicPolynomialData (BoundedWittInverseNumerator WittArithmeticWeightBounds LowWeightTaylorWeightBound wittDegreeWeight stageDegreeBound lowWeightTaylorSum frobeniusRootMatrix)

namespace BetaDiscountedApproximation
open RootTaylorWeightBounds

section Misc
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

theorem indexWeight_constantDepth (a : WittMultiIndex (constantDepth 2 (m + 1))) :
    indexWeight p 1 a = (Finsupp.weight (wittDegreeWeight p (constantDepth 2 (m + 1))) a : ℝ) / p ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [indexWeight, Finsupp.weight_apply, Finsupp.sum, wittDegreeWeight, coordWeight, Pi.one_apply, one_mul,
      smul_eq_mul]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [constantDepth]
  rw [pow_succ, pow_succ, mul_div_mul_right _ _ hp]
  ring

theorem weighted_homogeneous_weight_bounds {P : CoordPolynomial K (constantDepth 2 (m + 1))} {N₀ : ℕ}
    (hP : P.IsWeightedHomogeneous (wittDegreeWeight p (constantDepth 2 (m + 1))) N₀) :
    P ∈ weightAtMost p _ K 1 ((N₀ : ℝ) / p ^ m) ∧
      ∀ D : ℕ, P ≠ 0 → P ∈ weightAtMost p _ K 1 (D : ℝ) → N₀ ≤ p ^ m * D := by
  have hp0 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have hIndexWeightEq : ∀ a ∈ P.support, indexWeight p 1 a = (N₀ : ℝ) / p ^ m := fun a ha => by
    rw [indexWeight_constantDepth, hP (mem_support_iff.1 ha)]
  refine ⟨mem_weightAtMost_iff.2 fun a ha => (hIndexWeightEq a ha).le, fun D hDInput hD => ?_⟩
  obtain ⟨a, ha⟩ : P.support.Nonempty :=
      Finset.nonempty_iff_ne_empty.2 fun h => hDInput (support_eq_empty.1 h)
  have h := mem_weightAtMost_iff.1 hD a ha
  rw [hIndexWeightEq a ha, div_le_iff₀ hp0] at h
  exact_mod_cast (by linarith : (N₀ : ℝ) ≤ (p : ℝ) ^ m * D)

theorem lifted_variable_mem_weightAtMost (ω : Constraint r → ℝ) (y : Constraint r) :
    liftedVariable p K r m y ∈ weightAtMost p (auxVarDepth r m) K ω (ω y) := by
  have h := WeightBoundAfterFactorRemoval.lifted_variable_pow_eq_monomial p K r m y 1
  rw [pow_one] at h
  rw [h]
  refine mem_weightAtMost_iff.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), WeightBoundAfterFactorRemoval.indexWeight_single_base]
  simp

theorem binary_lift_mem_weightAtMost {q : ℕ} {τ : Constraint r → ℝ} {h : MvPolynomial (Fin 2) K} {n : ℕ}
    (hh : h.IsHomogeneous n) :
    wittFrobeniusSubstitution p (auxVarDepth r m) K (aeval ![X Constraint.denominatorVar, X Constraint.numeratorVar] h) ∈
      weightAtMost p (auxVarDepth r m) K τ (n * binaryWeightBound q r τ) := by
  rw [h.as_sum, map_sum, map_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  have hw : d 0 + d 1 = n := by
    have := hh (mem_support_iff.1 hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
  rw [aeval_monomial, map_mul, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two,
    AlgHom.commutes, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, map_pow]
  refine mem_weight_le_of_le (mul_mem_weightAtMost (pow_mem_weight_le (lifted_variable_mem_weightAtMost τ Constraint.denominatorVar) (d 0))
    (pow_mem_weight_le (lifted_variable_mem_weightAtMost τ Constraint.numeratorVar) (d 1))) ?_
  rw [← hw]
  push_cast
  nlinarith [first_weight_le_binary_bound (q := q) (τ := τ), second_weight_le_binary_bound (q := q) (τ := τ),
    (Nat.cast_nonneg (d 0) : (0 : ℝ) ≤ d 0), (Nat.cast_nonneg (d 1) : (0 : ℝ) ≤ d 1)]

theorem mul_mem_submodule_weight_sum {I : Submodule K (CoordPolynomial K (auxVarDepth r m))} {a b : ℝ} {x H : CoordPolynomial K (auxVarDepth r m)}
    (hx : x ∈ I * weightAtMost p (auxVarDepth r m) K 1 a) (hH : H ∈ weightAtMost p (auxVarDepth r m) K 1 b) :
    H * x ∈ I * weightAtMost p (auxVarDepth r m) K 1 (a + b) := by
  refine Submodule.mul_induction_on hx (fun i hi n hn => ?_) (fun x y hx hy => ?_)
  · rw [mul_left_comm]
    exact Submodule.mul_mem_mul hi (by rw [add_comm]; exact mul_mem_weightAtMost hH hn)
  · rw [mul_add]
    exact add_mem hx hy

end Misc

section BoundLemmas

theorem scaled_weight_le_initial_degree {q s l m : ℕ} (hl : 5 * s + 2 ≤ l) : q * depthScaledWeightBound s l m ≤ initialNumeratorDegree q s l m := by
  unfold depthScaledWeightBound auxiliaryDegreeAllowance initialNumeratorDegree numeratorPower initialVanishingOrder
  have h : 2 * (l + s) ≤ 4 * (l - (2 * s + 1)) := by omega
  calc q * ((m + 1) * (2 * baseMultiplicity m * (l + s))) = q * (m + 1) * baseMultiplicity m * (2 * (l + s)) := by ring
    _ ≤ q * (m + 1) * baseMultiplicity m * (4 * (l - (2 * s + 1))) := Nat.mul_le_mul_left _ h
    _ = 4 * q * (m + 1) * (baseMultiplicity m * (l - (2 * s + 1))) := by ring

theorem beta_discount_le_vanishing_bound {r s l m : ℕ} (hr : 2 ≤ r) (hl : 5 * s + 2 ≤ l) :
    (betaWeightDiscount r s l m : ℝ) ≤
      ((8 * (m + 1) ^ 2 : ℕ) : ℝ) * (((r : ℝ) - 1) * l - s * r) - (r + m + 1) := by
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 2 := ⟨r - 2, by omega⟩
  have h1 : (s + 1) * (r + 2) ≤ (r + 2 - 1) * l := by
    rw [show r + 2 - 1 = r + 1 by omega]
    nlinarith
  unfold betaWeightDiscount baseMultiplicity
  rw [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_mul, Nat.cast_mul, show r + 2 - 1 = r + 1 by omega]
  push_cast
  have key : (r : ℝ) + 2 + m + 1 ≤ 8 * ((m : ℝ) + 1) ^ 2 * ((r : ℝ) + 2) := by
    nlinarith [mul_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) (Nat.cast_nonneg r : (0 : ℝ) ≤ r),
      sq_nonneg (m : ℝ), mul_nonneg (sq_nonneg (m : ℝ)) (Nat.cast_nonneg r : (0 : ℝ) ≤ r),
      (Nat.cast_nonneg m : (0 : ℝ) ≤ m), (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  linarith [key]

theorem binary_weight_one_le_succ {q r : ℕ} (hq : 1 ≤ q) : binaryWeightBound q r 1 ≤ r + 1 := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have h0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  unfold binaryWeightBound
  simp only [Pi.one_apply, mul_one]
  refine max_le (by linarith) (max_le (by linarith) ?_)
  exact div_le_self (by linarith) hq'

theorem scaled_degree_sum_le_stage_bound {q r s l m κ : ℕ} (hr : 2 ≤ r) :
    3 * q * (r + 1) * (depthScaledWeightBound s l m + initialNumeratorDegree q s l m) ≤ stageDegreeBound q r s l m κ := by
  unfold stageDegreeBound
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  have h4 : 48 * (r + 1) ≤ 100 * r ^ 4 := by nlinarith [pow_le_pow_left₀ (Nat.zero_le 2) hr 3]
  unfold annihilatingPolynomialDegreeBound
  have hle : depthScaledWeightBound s l m + initialNumeratorDegree q s l m ≤
      numeratorPower q m + depthScaledWeightBound s l m + initialNumeratorDegree q s l m + stageVanishingOrder 1 q s l m κ (1 + 1) := by omega
  calc 3 * q * (r + 1) * (depthScaledWeightBound s l m + initialNumeratorDegree q s l m) * 16
      = q * (48 * (r + 1)) * (depthScaledWeightBound s l m + initialNumeratorDegree q s l m) := by ring
    _ ≤ q * (100 * r ^ 4) * (numeratorPower q m + depthScaledWeightBound s l m + initialNumeratorDegree q s l m + stageVanishingOrder 1 q s l m κ
        (1 + 1)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ h4) hle
    _ = 100 * 1 * q * r ^ 4 * (numeratorPower q m + depthScaledWeightBound s l m + initialNumeratorDegree q s l m + stageVanishingOrder 1 q s l m κ
        (1 + 1)) := by
      ring

end BoundLemmas

section Auxiliary10

theorem stageDegreeBound_ge_components {q r s l m κ : ℕ} (hq : 1 ≤ q) (hr : 2 ≤ r) :
    (((m + 1) * ((q : ℝ) - 1) + 1) * binaryWeightBound q r 1 + m * (((q : ℝ) - 1) * binaryWeightBound q r 1) +
        (m + 1) * q) *
          (auxiliaryDegreeAllowance s l m : ℝ) +
        ((initialNumeratorDegree q s l m - (q - 1) * depthScaledWeightBound s l m : ℕ) : ℝ) * binaryWeightBound q r 1 ≤
            stageDegreeBound q r s l m κ ∧
      (initialNumeratorDegree q s l m + auxiliaryDegreeAllowance s l m : ℝ) * binaryWeightBound q r 1 ≤ stageDegreeBound q r s l m κ := by
  have hχ : binaryWeightBound q r 1 ≤ r + 1 := binary_weight_one_le_succ hq
  have hWeightOneNonneg : 0 ≤ binaryWeightBound q r 1 := binary_weight_bound_nonneg fun _ => zero_le_one
  have hcap : ((3 * q * (r + 1) * (depthScaledWeightBound s l m + initialNumeratorDegree q s l m) : ℕ) : ℝ) ≤
      stageDegreeBound q r s l m κ := by
    exact_mod_cast scaled_degree_sum_le_stage_bound hr
  have hK : ((initialNumeratorDegree q s l m - (q - 1) * depthScaledWeightBound s l m : ℕ) : ℝ) ≤ initialNumeratorDegree q s l m := by
    exact_mod_cast Nat.sub_le _ _
  have hC : (depthScaledWeightBound s l m : ℝ) = (m + 1) * auxiliaryDegreeAllowance s l m := by
    unfold depthScaledWeightBound
    push_cast
    ring
  push_cast at hcap
  rw [hC] at hcap
  have hqLower : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hD0 : (0 : ℝ) ≤ auxiliaryDegreeAllowance s l m := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ initialNumeratorDegree q s l m := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hX : (0 : ℝ) ≤ (m + 1) * q * (r + 1) := by positivity
  have e1 : ((m + 1) * ((q : ℝ) - 1) + 1) * binaryWeightBound q r 1 ≤ (m + 1) * q * (r + 1) := by
    have h : (m + 1) * ((q : ℝ) - 1) + 1 ≤ (m + 1) * q := by nlinarith
    calc _ ≤ ((m + 1) * q) * binaryWeightBound q r 1 := mul_le_mul_of_nonneg_right h hWeightOneNonneg
      _ ≤ (m + 1) * q * (r + 1) := mul_le_mul_of_nonneg_left hχ (by positivity)
  have e2 : m * (((q : ℝ) - 1) * binaryWeightBound q r 1) ≤ (m + 1) * q * (r + 1) := by
    have h : ((q : ℝ) - 1) * binaryWeightBound q r 1 ≤ q * (r + 1) := by nlinarith
    nlinarith
  have hMulLeMulSucc : ((m : ℝ) + 1) * q ≤ (m + 1) * q * (r + 1) := by nlinarith
  have hEstimate12 : ((initialNumeratorDegree q s l m - (q - 1) * depthScaledWeightBound s l m : ℕ) : ℝ) * binaryWeightBound q r 1 ≤
      initialNumeratorDegree q s l m * (r + 1) :=
    mul_le_mul hK hχ hWeightOneNonneg hK0
  constructor
  · calc _ ≤ (3 * ((m + 1) * q * (r + 1))) * (auxiliaryDegreeAllowance s l m : ℝ) + initialNumeratorDegree q s l m * (r + 1) :=
          add_le_add (mul_le_mul_of_nonneg_right (by linarith) hD0) hEstimate12
      _ ≤ 3 * q * (r + 1) * ((m + 1) * auxiliaryDegreeAllowance s l m + initialNumeratorDegree q s l m) := by
          nlinarith [mul_nonneg (mul_nonneg hK0 (by linarith : (0 : ℝ) ≤ r + 1))
              (by linarith : (0 : ℝ) ≤ 3 * q - 1)]
      _ ≤ stageDegreeBound q r s l m κ := hcap
  · calc (initialNumeratorDegree q s l m + auxiliaryDegreeAllowance s l m : ℝ) * binaryWeightBound q r 1 ≤
          (initialNumeratorDegree q s l m + auxiliaryDegreeAllowance s l m) * (r + 1) :=
          mul_le_mul_of_nonneg_left hχ (by positivity)
      _ ≤ 3 * q * (r + 1) * ((m + 1) * auxiliaryDegreeAllowance s l m + initialNumeratorDegree q s l m) := by
          nlinarith [mul_nonneg (mul_nonneg hK0 (by linarith : (0 : ℝ) ≤ r + 1))
              (by linarith : (0 : ℝ) ≤ 3 * q - 1),
            mul_nonneg (mul_nonneg hD0 (by linarith : (0 : ℝ) ≤ r + 1)) hm0,
            mul_nonneg (mul_nonneg hD0 (by linarith : (0 : ℝ) ≤ r + 1))
                (by linarith : (0 : ℝ) ≤ 3 * q - 1),
            mul_nonneg (mul_nonneg (mul_nonneg hD0 (by linarith : (0 : ℝ) ≤ r + 1)) hm0)
              (by linarith : (0 : ℝ) ≤ 3 * q - 1)]
      _ ≤ stageDegreeBound q r s l m κ := hcap

theorem model_degree_le_relation_bound {q r s l m κ k : ℕ} (hq : 1 ≤ q) (hr : 2 ≤ r)
    (hk : annihilatingPolynomialDegreeBound 1 q r s l m κ ≤ k) :
    auxiliaryDegreeAllowance s l m ≤ k := by
  have h1 := scaled_degree_sum_le_stage_bound (q := q) (s := s) (l := l) (m := m) (κ := κ) hr
  have h2 : stageDegreeBound q r s l m κ ≤ annihilatingPolynomialDegreeBound 1 q r s l m κ := Nat.div_le_self _ _
  have h3 : auxiliaryDegreeAllowance s l m ≤ depthScaledWeightBound s l m := Nat.le_mul_of_pos_left _ (Nat.succ_pos m)
  have h4 : depthScaledWeightBound s l m + initialNumeratorDegree q s l m ≤ 3 * q * (r + 1) * (depthScaledWeightBound s l m + initialNumeratorDegree q s l m) :=
    Nat.le_mul_of_pos_left _ (by positivity)
  omega

end Auxiliary10

end BetaDiscountedApproximation

open BetaDiscountedApproximation RootTaylorWeightBounds in
theorem beta_discounted_approximation : BetaDiscountedApproximation := by
  intro hInv hW hRoot hSetAux hWeightInput hWeightAux12 hPAux2 q s l m κ r k hq hr hl hk p _ K _ _ g₀ θ s₀ n₀ M hg₀ hθ hs₀
      hn₀ hM P N₀
    hP hhom
  classical
  by_cases hP0 : P = 0
  · refine ⟨0, ?_, zero_mem _, fun τ _ => zero_mem _⟩
    simp [hP0]
  have hPdeg : P ∈ weightAtMost p _ K 1 ((auxiliaryDegreeAllowance s l m : ℕ) : ℝ) := by
    have h := (Submodule.mem_inf.1 hP).1
    have he : (2 * (((8 * (m + 1) ^ 2 : ℕ) : ℝ) * ((l : ℝ) + s))) = ((auxiliaryDegreeAllowance s l m : ℕ) : ℝ) := by
      unfold auxiliaryDegreeAllowance baseMultiplicity
      push_cast
      ring
    rwa [he] at h
  have hframe : ∀ v, P ∈ movingDerivativeSupportSpace p K m (θ v) r
      (((8 * (m + 1) ^ 2 : ℕ) : ℝ) * (((r : ℝ) - 1) * l - s * r)) := by
    intro v
    have h := (Submodule.mem_inf.1 hP).2
    simp only [Submodule.mem_iInf] at h
    exact h v r (by omega) (by nlinarith)
  obtain ⟨hHomogeneousAux, hDegreeBound⟩ := weighted_homogeneous_weight_bounds hhom
  have hN : N₀ ≤ p ^ m * auxiliaryDegreeAllowance s l m := hDegreeBound _ hP0 hPdeg
  obtain ⟨c', hc'⟩ : ∃ c' : WittVector p K, c' * s₀ ^ r = 1 :=
    ⟨(↑hs₀.unit⁻¹ : WittVector p K) ^ r, by rw [← mul_pow, IsUnit.val_inv_mul, one_pow]⟩
  obtain ⟨Y, hY⟩ : ∃ Y : WittVector p (CoordPolynomial K (auxVarDepth r m)),
      Y = WittVector.map C c' * wittVariables p (auxVarDepth r m) K Constraint.beta ^ r * wittVariables p
          (auxVarDepth r m) K Constraint.middleVar := ⟨_, rfl⟩
  have hYBound11 : ∀ τ : Constraint r → ℝ, (∀ x, 0 ≤ τ x) → CoeffWeightBounded3 p K r m τ (q * binaryWeightBound q r τ) Y :=
      fun τ hτ => by
    rw [hY]
    exact scaled_beta_term_coeff_height_bound hW hτ hq c'
  have hsplit : evalAuxiliaryBinaryForm p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) =
      WittVector.map C c' * evaluatedRelations p K r m
          (splitGraphRelations p K r (numeratorPower q m) g₀ θ s₀ n₀ M) 0 + Y := by
    have h1 : WittVector.map (C : K →+* CoordPolynomial K (auxVarDepth r m)) c' * WittVector.map C s₀ ^ r = 1 := by
      rw [← map_pow, ← map_mul, hc', map_one]
    rw [eval_split_graph_relation_zero, hY]
    linear_combination (-evalAuxiliaryBinaryForm p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0))) * h1
  choose w hw1 hWeightAux4 hwSpec9 using fun v => exists_stage_representative_of_log (r := r) (m := m) hInv
      (rootCofactor p K r m g₀ θ v)
  have hVectorMem : ∀ v, rootCofactor p K r m g₀ θ v ∈ wittVectorsAvoidingBetaZero p K r m := fun v =>
    Subring.mul_mem _ (map_const_mem_avoiding_beta_zero g₀) (Subring.prod_mem _ fun u _ => Subring.sub_mem _
      (witt_var_mem_avoiding_beta_zero (by simp)) (Subring.mul_mem _ (map_const_mem_avoiding_beta_zero _) (witt_var_mem_avoiding_beta_zero (by simp))))
  have hDivEq2 : ∀ v, ∃ R, lowWeightTaylorSum p K m P
      ![WittVector.teichmuller p ((rootCofactor p K r m g₀ θ v).coeff 0 ^ (m + 1)) * wittVariables p
          (auxVarDepth r m) K Constraint.denominatorVar,
        WittVector.map C (θ v) * (WittVector.teichmuller p
            ((rootCofactor p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
          wittVariables p (auxVarDepth r m) K Constraint.denominatorVar) + Y * w v]
      ![0, WittVector.map C c' * evaluatedRelations p K r m
          (splitGraphRelations p K r (numeratorPower q m) g₀ θ s₀ n₀ M) 0 * w v] =
        liftedVariable p K r m Constraint.beta ^ betaWeightDiscount r s l m * R := by
    intro v
    have hYMulWeight : Y * w v = wittVariables p (auxVarDepth r m) K Constraint.beta ^ r *
        (WittVector.map C c' * wittVariables p (auxVarDepth r m) K Constraint.middleVar * w v) := by
      rw [hY]
      ring
    rw [hYMulWeight]
    have hc : (rootCofactor p K r m g₀ θ v).coeff 0 ^ (m + 1) ∈
        supported K {x : CoordIndex (auxVarDepth r m) | x ≠ betaZeroCoord r m} :=
      Subalgebra.pow_mem _ (mem_avoiding_beta_zero_iff.1 (hVectorMem v) 0) _
    have hL := Subring.mul_mem _ (teichmuller_mem_avoiding_beta_zero hc)
        (witt_var_mem_avoiding_beta_zero (p := p) (K := K) (r := r) (m := m)
      (l := Constraint.denominatorVar) (by simp))
    have hU := Subring.mul_mem _ (Subring.mul_mem _ (map_const_mem_avoiding_beta_zero c')
        (witt_var_mem_avoiding_beta_zero (p := p) (K := K)
      (r := r) (m := m) (l := Constraint.middleVar) (by simp))) (hwSpec9 v (hVectorMem v))
    exact hSetAux p K r m (θ v) r _ P Constraint.beta _ _ _ (betaWeightDiscount r s l m) (hframe v) (beta_discount_le_vanishing_bound hr hl)
      fun j _ => ⟨beta_zero_not_mem_coeff_vars hL j, beta_zero_not_mem_coeff_vars hU j⟩
  choose R hR using hDivEq2
  have hqLower : (0 : ℝ) ≤ (q : ℝ) - 1 := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hNonnegTauAtVertex : ∀ τ : Constraint r → ℝ, (∀ x, 0 ≤ τ x) → ∀ v,
      ((rootCofactor p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * auxiliaryDegreeAllowance s l m - N₀) * R v ∈
        weightAtMost p (auxVarDepth r m) K τ ((((q : ℝ) - 1) *
                ((m + 1) * (auxiliaryDegreeAllowance s l m : ℝ)) + auxiliaryDegreeAllowance s l m) *
          binaryWeightBound q r τ - betaWeightDiscount r s l m * τ Constraint.beta) := by
    intro τ hτ v
    have hy := root_cofactor_coeff_height_bound (m := m) hW hτ hq g₀ θ v
    have hIndexWeightEq := scaled_root_taylor_sum_weight_bound hW hWeightInput hτ hq (θ v) hy
      (hWeightAux4 v τ _ (mul_nonneg hqLower (binary_weight_bound_nonneg hτ)) hτ hy)
      (hYBound11 τ hτ) (scaled_relation_zero_height_bound hW hτ hq (numeratorPower q m) c' g₀ θ s₀ n₀ M)
      P N₀ (auxiliaryDegreeAllowance s l m) hHomogeneousAux hN
    refine hWeightAux12 p K r m Constraint.beta (betaWeightDiscount r s l m) _ _ τ _ ?_ hIndexWeightEq
    rw [hR v]
    ring
  have hg' : frobeniusRootMatrix p K m g₀ ≠ 0 := (hg₀.map (frobeniusRootMatrix p K m)).ne_zero
  have hInt2 : Function.Injective fun v => frobeniusRootMatrix p K m (θ v) :=
      fun a b h => hθ (iterateFrobenius_inj K p m h)
  obtain ⟨hh, hSummandBound, hsum⟩ := hPAux2 K q (depthScaledWeightBound s l m) (initialNumeratorDegree q s l m) (frobeniusRootMatrix p K m g₀)
    (fun v => frobeniusRootMatrix p K m (θ v)) hq hg' hInt2 (scaled_weight_le_initial_degree hl) (X 0 ^ initialNumeratorDegree q s l m)
        (isHomogeneous_X_pow _ _)
  have hNumeratorPowSum : liftedVariable p K r m Constraint.denominatorVar ^ initialNumeratorDegree q s l m = ∑ v, wittFrobeniusSubstitution p (auxVarDepth r m) K
      (aeval ![X Constraint.denominatorVar, X Constraint.numeratorVar] (hh v)) *
        (rootCofactor p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * auxiliaryDegreeAllowance s l m)) := by
    have h := congrArg (fun f => wittFrobeniusSubstitution p (auxVarDepth r m) K
        (aeval ![X Constraint.denominatorVar, X Constraint.numeratorVar] f)) hsum
    simp only [map_pow, map_sum, map_mul, aeval_X, Matrix.cons_val_zero, frobenius_lift_root_cofactor] at h
    rw [liftedVariable, h]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← pow_mul, depthScaledWeightBound]
  obtain ⟨hDegreeBudgetLower, hDegreeBudgetUpper⟩ := stageDegreeBound_ge_components (s := s) (l := l) (m := m) (κ := κ) hq hr
  have hKC : (q - 1) * depthScaledWeightBound s l m ≤ initialNumeratorDegree q s l m :=
    (Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans (scaled_weight_le_initial_degree hl)
  have hDegreeSubCast : ((initialNumeratorDegree q s l m - (q - 1) * depthScaledWeightBound s l m : ℕ) : ℝ) =
      initialNumeratorDegree q s l m - ((q : ℝ) - 1) * ((m + 1) * auxiliaryDegreeAllowance s l m) := by
    rw [Nat.cast_sub hKC, Nat.cast_mul, Nat.cast_sub hq]
    unfold depthScaledWeightBound
    push_cast
    ring
  have hNonnegTauBound : ∀ τ : Constraint r → ℝ, (∀ x, 0 ≤ τ x) →
      ∑ v, wittFrobeniusSubstitution p (auxVarDepth r m) K (aeval ![X Constraint.denominatorVar, X Constraint.numeratorVar] (hh v)) *
          (((rootCofactor p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * auxiliaryDegreeAllowance s l
              m - N₀) * R v) ∈
        weightAtMost p (auxVarDepth r m) K τ ((initialNumeratorDegree q s l m + auxiliaryDegreeAllowance s l m) * binaryWeightBound q r τ -
          betaWeightDiscount r s l m * τ Constraint.beta) := by
    intro τ hτ
    refine Submodule.sum_mem _ fun v _ =>
        mem_weight_le_of_le (mul_mem_weightAtMost (binary_lift_mem_weightAtMost (q := q) (hSummandBound v)) (hNonnegTauAtVertex τ hτ v)) ?_
    rw [hDegreeSubCast]
    nlinarith
  refine ⟨_, ?_, mem_weight_le_of_le (hNonnegTauBound 1 fun _ => zero_le_one) ?_, hNonnegTauBound⟩
  · rw [hNumeratorPowSum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun v _ => ?_
    have hτ1 : ∀ l : Constraint r, (0 : ℝ) ≤ (1 : Constraint r → ℝ) l := fun _ => zero_le_one
    have hy := root_cofactor_coeff_height_bound (m := m) hW hτ1 hq g₀ θ v
    have hw := hWeightAux4 v 1 _ (mul_nonneg hqLower (binary_weight_bound_nonneg hτ1)) hτ1 hy
    obtain ⟨-, hL, hx1, -⟩ := root_taylor_input_weight_bounds hW hτ1 hq (θ v) hy hw (hYBound11 1 hτ1)
      (scaled_relation_zero_height_bound hW hτ1 hq (numeratorPower q m) c' g₀ θ s₀ n₀ M)
    have h1 := hRoot p K r m k q g₀ θ v (splitGraphRelations p K r (numeratorPower q m) g₀ θ s₀ n₀ M) 0 c' Y
        (w v) P N₀
      (auxiliaryDegreeAllowance s l m) _ _ (hw1 v) hsplit hhom hN (by exact_mod_cast model_degree_le_relation_bound hq hr hk)
      (mul_nonneg (by nlinarith) (binary_weight_bound_nonneg hτ1)) (mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg hqLower (binary_weight_bound_nonneg hτ1))) hL hx1 hw
    have h2 := mul_mem_submodule_weight_sum h1 (binary_lift_mem_weightAtMost (q := q) (τ := 1) (hSummandBound v))
    have h3 : wittFrobeniusSubstitution p (auxVarDepth r m) K (aeval ![X Constraint.denominatorVar, X Constraint.numeratorVar] (hh v)) *
        (rootCofactor p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * auxiliaryDegreeAllowance s l m)) *
          ev K (constantDepth 2 (m + 1)) (binaryWittVariables p K r m) P -
        liftedVariable p K r m Constraint.beta ^ betaWeightDiscount r s l m *
          (wittFrobeniusSubstitution p (auxVarDepth r m) K (aeval ![X Constraint.denominatorVar, X Constraint.numeratorVar] (hh v)) *
            (((rootCofactor p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * auxiliaryDegreeAllowance s l
                m - N₀) * R v)) =
        wittFrobeniusSubstitution p (auxVarDepth r m) K (aeval ![X Constraint.denominatorVar, X Constraint.numeratorVar] (hh v)) *
          ((rootCofactor p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * auxiliaryDegreeAllowance s l m)) *
            ev K (constantDepth 2 (m + 1)) (binaryWittVariables p K r m) P -
          ((rootCofactor p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * auxiliaryDegreeAllowance s l m - N₀) *
            lowWeightTaylorSum p K m P
              ![WittVector.teichmuller p ((rootCofactor p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
                  wittVariables p (auxVarDepth r m) K Constraint.denominatorVar,
                WittVector.map C (θ v) *
                    (WittVector.teichmuller p ((rootCofactor p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
                  wittVariables p (auxVarDepth r m) K Constraint.denominatorVar) + Y * w v]
              ![0, WittVector.map C c' * evaluatedRelations p K r m
                  (splitGraphRelations p K r (numeratorPower q m) g₀ θ s₀ n₀ M) 0 *
                w v]) := by
      rw [hR v]
      ring
    rw [h3]
    refine SetLike.le_def.1 (mul_le_mul' le_rfl ?_) h2
    exact fun x hx => mem_weight_le_of_le hx hDegreeBudgetLower
  · simp only [Pi.one_apply, mul_one]
    have : (0 : ℝ) ≤ betaWeightDiscount r s l m := Nat.cast_nonneg _
    linarith

end ArithmeticCore.NumberFields.CoordDual.MonicPolynomialData

end
