/- Reading edition
Transfers a bounded monomial decomposition by renaming variables and combines first-stage
membership with numerator power and weight estimates to establish second-stage membership.
-/

import P.NumberFields.W.WittGraphMembershipCriteria
import P.Arithmetic.W.WittInverseAndStageFiltrationBounds
import P.Arithmetic.M.MonomialDecompositionAndRootGrading
import P.NumberFields.B.BetaDiscountedWittApproximation
import P.NumberFields.R.ReducedProductWittDivisibility
import P.NumberFields.L.LeadPowerWittDecomposition

noncomputable section
namespace ArithmeticCore.NumberFields.CoordDual.MonicPolynomialData
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.HeightElimination ArithmeticCore.NumberFields ArithmeticCore.NumberFields.CoordDual
open ArithmeticCore.SquarefreeHomogeneousForm (rootAuxiliaryProductSpace initialNumeratorDegree betaWeightDiscount auxiliaryDegreeAllowance initialVanishingOrder numeratorPower annihilatingPolynomialDegreeBound stageWeightBound)
open ArithmeticCore.SquarefreeHomogeneousForm.MonicPolynomialData (stageDegreeBound)
open ArithmeticCore.SquarefreeHomogeneousForm.MonicPolynomialData.FirstStageImplication (mem_weight_at_most_of_le23 mem_submodule_mul_of_le5 mem_weight_le_of_le frobenius_lift_X_mem_weight_at_most_one5
  mem_null_succ3 degree_parameter_bounds2)

private theorem stage_weight_zero_eq_discounted (q r s l m κ : ℕ) (τ : Constraint r → ℝ) :
    stageWeightBound 1 q r s l m κ (τ ∘ embedSquarefreeConstraint r) 0 =
      (initialNumeratorDegree q s l m + auxiliaryDegreeAllowance s l m) * binaryWeightBound q r τ - betaWeightDiscount r s l m * τ Constraint.beta := by
  simp only [stageWeightBound, ArithmeticCore.SquarefreeHomogeneousForm.binaryWeightBound, binaryWeightBound, Function.comp_apply, Nat.cast_one,
      one_mul]
  rfl

theorem first_stage_membership2 : MainMembershipStatement2 := by
  intro hSat2 hSecondInput hEvalEq13 hLiftAux22 hAux10 q s l m κ r k hq hr hl hk p _ _ g₀ θ s₀ n₀ M hg₀ hθ hs₀ hn₀ hM h δ
      hh hδ hFrob τ hτ
  obtain ⟨-, hS2, -⟩ := degree_parameter_bounds2 (d := 1) (s := s) (l := l) (m := m) (κ := κ) le_rfl hq hr
  obtain ⟨n, CoordinateFamily, A, h1, h2⟩ := hAux10 hSat2 hSecondInput hEvalEq13 hLiftAux22 q s l m κ r k hq hr hl hk p
      (PrimeCoordinates.PrimeFieldClosure p) g₀ θ s₀ n₀ M
    hg₀ hθ hs₀ hn₀ hM h δ hh hδ hFrob
  have hc : 16 * stageDegreeBound q r s l m κ ≤ annihilatingPolynomialDegreeBound 1 q r s l m κ := by unfold stageDegreeBound; omega
  have hFourLeK : (4 * stageDegreeBound q r s l m κ : ℝ) ≤ k := by
    exact_mod_cast (show 4 * stageDegreeBound q r s l m κ ≤ k by omega)
  have hN : (2 * stageDegreeBound q r s l m κ : ℝ) + betaWeightDiscount r s l m + κ ≤
      ((annihilatingPolynomialDegreeBound 1 q r s l m κ / 2 : ℕ) : ℝ) := by
    exact_mod_cast (show 2 * stageDegreeBound q r s l m κ + betaWeightDiscount r s l m + κ ≤
        annihilatingPolynomialDegreeBound 1 q r s l m κ / 2 by omega)
  have hMemSet : ∀ j, CoordinateFamily j ∈ stageSubmodule3 p q s l m κ r k g₀ θ s₀ n₀ M τ 1 := fun j => by
    obtain ⟨-, hd, hCoeff, hlead⟩ := h2 j
    refine mem_null_succ3 (j := 0) (γ := stageWeightBound 1 q r s l m κ (τ ∘ embedSquarefreeConstraint r))
      (mem_weight_at_most_of_le23 hd (by linarith)) ?_ fun _ => mem_submodule_mul_of_le5 le_sup_left (mem_weight_le_of_le hFourLeK) hlead
    rw [stage_weight_zero_eq_discounted]
    exact hCoeff τ hτ
  have hy : wittFrobeniusSubstitution p (auxVarDepth r m) (PrimeCoordinates.PrimeFieldClosure p) (X Constraint.denominatorVar ^ initialNumeratorDegree q s l m *
        aeval ![X Constraint.denominatorVar, X Constraint.numeratorVar] h) =
      liftedVariable p (PrimeCoordinates.PrimeFieldClosure p) r m Constraint.denominatorVar ^ initialNumeratorDegree q s l m *
        wittFrobeniusSubstitution p (auxVarDepth r m) (PrimeCoordinates.PrimeFieldClosure p) (aeval ![X Constraint.denominatorVar, X Constraint.numeratorVar] h) := by
    rw [map_mul, map_pow]; rfl
  rw [hy, ← sub_add_cancel (_ * _)
    (∑ j, liftedVariable p (PrimeCoordinates.PrimeFieldClosure p) r m Constraint.beta ^ betaWeightDiscount r s l m * CoordinateFamily j * A j)]
  refine add_mem (mem_submodule_mul_of_le5 le_sup_right (mem_weight_le_of_le (by linarith)) h1)
      (Submodule.sum_mem _ fun j _ => ?_)
  rw [show liftedVariable p (PrimeCoordinates.PrimeFieldClosure p) r m Constraint.beta ^ betaWeightDiscount r s l m * CoordinateFamily j * A j =
    CoordinateFamily j * (liftedVariable p (PrimeCoordinates.PrimeFieldClosure p) r m Constraint.beta ^ betaWeightDiscount r s l m * A j) by ring]
  refine Submodule.mul_mem_mul (Submodule.mem_sup_left (hMemSet j))
    (mem_weight_at_most_of_le23 (mul_mem_weightAtMost (pow_mem_weight_le (frobenius_lift_X_mem_weight_at_most_one5 m Constraint.beta) _) (h2 j).1) ?_)
  simp only [mul_one]
  linarith

end ArithmeticCore.NumberFields.CoordDual.MonicPolynomialData

end

noncomputable section
namespace ArithmeticCore.NumberFields.CoordDual.MonicPolynomialData
open MvPolynomial ArithmeticCore.NumberFields.CoordDual

namespace BoundedMonomialDecomposition

theorem rename_aeval {σ τ ι K : Type} [Field K] (f : σ → τ) (g : ι → MvPolynomial σ K)
    (h : MvPolynomial ι K) : rename f (aeval g h) = aeval (fun i => rename f (g i)) h := by
  induction h using MvPolynomial.induction_on with
  | C a => rw [aeval_C, aeval_C, algebraMap_eq, rename_C, algebraMap_eq]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p i hp => rw [map_mul, map_mul, hp, aeval_X, map_mul, aeval_X]

theorem constraint_embedding_first (r : ℕ) : embedSquarefreeConstraint r SquarefreeHomogeneousForm.Constraint.denominatorVar = Constraint.denominatorVar := rfl

theorem constraint_embedding_second (r : ℕ) : embedSquarefreeConstraint r SquarefreeHomogeneousForm.Constraint.numeratorVar = Constraint.numeratorVar := rfl

theorem constraint_embedding_bezout_first (r : ℕ) : embedSquarefreeConstraint r SquarefreeHomogeneousForm.Constraint.bezoutFirst = Constraint.bezoutFirst := rfl

theorem constraint_embedding_bezout_second (r : ℕ) : embedSquarefreeConstraint r SquarefreeHomogeneousForm.Constraint.bezoutSecond = Constraint.bezoutSecond := rfl

end BoundedMonomialDecomposition

open BoundedMonomialDecomposition in
theorem bounded_monomial_decomposition2 : BoundedMonomialDecomposition := by
  intro K _ r h δ G c h0 hh hc
  obtain ⟨Q₁, Q₂, Q₃, h₁, h₂, h₃, hQ⟩ :=
    ArithmeticCore.SquarefreeHomogeneousForm.MonicPolynomialData.bounded_monomial_decomposition K 1 r (fun _ => h) (fun _ => δ) G c 0 h0 hh hc
  refine ⟨rename (fun y => embedSquarefreeConstraint r y.1) Q₁, rename (fun y => embedSquarefreeConstraint r y.1) Q₂,
    rename (fun y => embedSquarefreeConstraint r y.1) Q₃, (totalDegree_rename_le _ _).trans h₁,
    (totalDegree_rename_le _ _).trans h₂, (totalDegree_rename_le _ _).trans h₃, ?_⟩
  have hR := congrArg (rename (fun y : SquarefreeHomogeneousForm.Constraint r × Fin 1 => embedSquarefreeConstraint r y.1)) hQ
  simp only [ArithmeticCore.SquarefreeHomogeneousForm.MonicPolynomialData.evalCopyForm, ArithmeticCore.SquarefreeHomogeneousForm.MonicPolynomialData.copiedBezoutRelation, map_add, map_mul, map_sub,
      map_pow,
    rename_X, rename_C, rename_aeval, constraint_embedding_first, constraint_embedding_second, constraint_embedding_bezout_first,
    constraint_embedding_bezout_second] at hR
  have hRenameEq : (fun i => rename (fun y : SquarefreeHomogeneousForm.Constraint r × Fin 1 => embedSquarefreeConstraint r y.1)
      (![X (SquarefreeHomogeneousForm.Constraint.denominatorVar, 0), X (SquarefreeHomogeneousForm.Constraint.numeratorVar, 0)] i)) =
      ![(X Constraint.denominatorVar : MvPolynomial (Constraint r) K), X Constraint.numeratorVar] := by
    funext i
    fin_cases i <;> simp [constraint_embedding_first, constraint_embedding_second]
  rw [hRenameEq] at hR
  exact hR

end ArithmeticCore.NumberFields.CoordDual.MonicPolynomialData

end

noncomputable section
namespace ArithmeticCore.NumberFields.CoordDual.MonicPolynomialData
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.HeightElimination ArithmeticCore.NumberFields ArithmeticCore.NumberFields.CoordDual
open ArithmeticCore.SquarefreeHomogeneousForm (initialNumeratorDegree annihilatingPolynomialDegreeBound stageVanishingOrder successorOrderBase numeratorPower)
open ArithmeticCore.SquarefreeHomogeneousForm.MonicPolynomialData (frobeniusRootMatrix)

namespace NumeratorPowerMembership

theorem frobeniusLift_mem_weight_of_totalDegree_le2 {p : ℕ} [Fact p.Prime] {r m : ℕ} {K : Type} [Field K]
    (f : MvPolynomial (Constraint r) K) {n : ℕ}
    (hf : f.totalDegree ≤ n) : wittFrobeniusSubstitution p (auxVarDepth r m) K f ∈ weightAtMost p (auxVarDepth r m) K 1 (n : ℝ) := by
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  refine mem_weightAtMost_iff.2 fun b hb => ?_
  rw [mem_exactWeight_iff.1 (homogeneous_lift_exactWeight (p := p) (fun _ => Nat.succ_pos m)
      (isHomogeneous_monomial _ rfl)) b hb]
  exact Nat.cast_le.2 ((le_totalDegree ha).trans hf)

theorem frobenius_lift_mul_mem_weight_product {p : ℕ} [Fact p.Prime] {r m : ℕ} {K : Type} [Field K]
    {S : Submodule K (CoordPolynomial K (auxVarDepth r m))}
    {x f : MvPolynomial (Constraint r) K} {n : ℕ} (hx : wittFrobeniusSubstitution p (auxVarDepth r m) K x ∈ S)
    (hf : f.totalDegree ≤ n) :
    wittFrobeniusSubstitution p (auxVarDepth r m) K (x * f) ∈ S * weightAtMost p (auxVarDepth r m) K 1 (n : ℝ) := by
  rw [map_mul]
  exact Submodule.mul_mem_mul hx (frobeniusLift_mem_weight_of_totalDegree_le2 f hf)

theorem total_degree_mul_le_add2 {σ K : Type} [Field K] {x y : MvPolynomial σ K} {m n : ℕ}
    (hx : x.totalDegree ≤ m)
    (hy : y.totalDegree ≤ n) : (x * y).totalDegree ≤ m + n :=
  (totalDegree_mul x y).trans (add_le_add hx hy)

theorem degree_parameter_bounds2 (q s l m κ r : ℕ) (hq : 1 ≤ q) (hr : 2 ≤ r) :
    stageOrder q s l m κ 1 = 8 * successorOrderBase q s l m κ ∧ 24 * successorOrderBase q s l m κ ≤
        annihilatingPolynomialDegreeBound 1 q r s l m κ / 2 := by
  refine ⟨by simp [stageOrder, stageVanishingOrder], ?_⟩
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  have h4 : 1 ≤ r ^ 4 := Nat.one_le_pow _ _ (by omega)
  have hqr : 1 ≤ q * r ^ 4 := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  unfold annihilatingPolynomialDegreeBound
  simp only [stageVanishingOrder]
  set T := numeratorPower q m + SquarefreeHomogeneousForm.depthScaledWeightBound s l m + initialNumeratorDegree q s l m
  set S := successorOrderBase q s l m κ
  calc 24 * S * 2 ≤ 1 * (100 * (T + 64 * S)) := by omega
    _ ≤ q * r ^ 4 * (100 * (T + 64 * S)) := Nat.mul_le_mul_right _ hqr
    _ = _ := by ring

end NumeratorPowerMembership

open NumeratorPowerMembership in
theorem numerator_power_membership : NumeratorPowerMembership := by
  intro hFirst hSecond q s l m κ r k hq hr hk p _ _ g₀ θ s₀ n₀ M hM h δ h0 hh hδ
  obtain ⟨hG, hN⟩ := degree_parameter_bounds2 q s l m κ r hq hr
  set PrimeFieldClosure := PrimeCoordinates.PrimeFieldClosure p
  set paramA := initialNumeratorDegree q s l m with hBDef7
  set B := successorOrderBase q s l m κ with hB
  set G := stageOrder q s l m κ 1
  set N := annihilatingPolynomialDegreeBound 1 q r s l m κ / 2
  set c := frobeniusRootMatrix p PrimeFieldClosure m M
  have hc : c ≠ 0 := (hM.map (frobeniusRootMatrix p PrimeFieldClosure m)).ne_zero
  obtain ⟨Q₁, Q₂, Q₃, h1, h2, h3, hE⟩ := hSecond PrimeFieldClosure r h δ G c h0 hh hc
  set a := (X Constraint.denominatorVar : MvPolynomial (Constraint r) PrimeFieldClosure)
  set u := (C c⁻¹ ^ G : MvPolynomial (Constraint r) PrimeFieldClosure) with hu
  have hu1 : u * C c ^ G = 1 := by
    rw [hu, ← mul_pow, ← C_mul, inv_mul_cancel₀ hc, C_1, one_pow]
  have key : a ^ (paramA + δ) = a ^ paramA * aeval ![a, X Constraint.numeratorVar] h * (u * Q₁) + a ^ G *
      (u * a ^ paramA * Q₂) +
      (X Constraint.bezoutFirst * a + X Constraint.bezoutSecond * X Constraint.numeratorVar - C c) * (u * a ^ paramA * Q₃) := by
    rw [pow_add]
    linear_combination (u * a ^ paramA) * hE - (a ^ δ * a ^ paramA) * hu1
  have hB1 : paramA + κ + 1 ≤ B := by rw [hBDef7, hB, successorOrderBase]
  have hkBound5 : 1 ≤ k := by omega
  have hBezout : wittFrobeniusSubstitution p (auxVarDepth r m) PrimeFieldClosure (X Constraint.bezoutFirst * a + X Constraint.bezoutSecond * X
      Constraint.numeratorVar - C c) ∈
      auxiliaryRelationSpace p PrimeFieldClosure r m k (splitGraphRelations p PrimeFieldClosure r (numeratorPower q m) g₀ θ s₀ n₀ M) := by
    have e : (X Constraint.bezoutFirst * a + X Constraint.bezoutSecond * X Constraint.numeratorVar - C c :
        MvPolynomial (Constraint r) PrimeFieldClosure) =
        map (frobeniusRootMatrix p PrimeFieldClosure m) (splitGraphRelations p PrimeFieldClosure r (numeratorPower q m) g₀ θ s₀ n₀ M 4) := by
      simp [a, c, splitGraphRelations, auxiliaryPolynomialSystem]
    rw [e]
    exact hFirst p PrimeFieldClosure r m k _ 4 hkBound5
  have hu0 : u.totalDegree ≤ 0 := by rw [hu, ← map_pow, totalDegree_C]
  have haK : (a ^ paramA).totalDegree ≤ paramA := (totalDegree_X_pow _ _).le
  rw [key, map_add, map_add]
  refine add_mem (add_mem (frobenius_lift_mul_mem_weight_product ?_ ?_) (frobenius_lift_mul_mem_weight_product ?_ ?_)) (frobenius_lift_mul_mem_weight_product ?_ ?_)
  · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  · have := total_degree_mul_le_add2 hu0 h1
    omega
  · refine Submodule.mem_sup_left (Submodule.mem_sup_left ?_)
    rw [map_pow]
    exact Submodule.mem_span_singleton_self _
  · have := total_degree_mul_le_add2 (total_degree_mul_le_add2 hu0 haK) h2
    omega
  · exact Submodule.mem_sup_left (Submodule.mem_sup_right hBezout)
  · have := total_degree_mul_le_add2 (total_degree_mul_le_add2 hu0 haK) h3
    omega

end ArithmeticCore.NumberFields.CoordDual.MonicPolynomialData

end

noncomputable section
namespace ArithmeticCore.NumberFields.CoordDual.MonicPolynomialData
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.HeightElimination ArithmeticCore.NumberFields ArithmeticCore.NumberFields.CoordDual
open ArithmeticCore.SquarefreeHomogeneousForm (initialNumeratorDegree annihilatingPolynomialDegreeBound stageWeightBound)

namespace NumeratorPowerWeightBounds

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

private abbrev baseIndex7 (r m : ℕ) (y : Constraint r) : CoordIndex (auxVarDepth r m) := ⟨(y, 0), Nat.succ_pos m⟩

omit [Fact p.Prime] in
private theorem frobenius_lift_var_pow_eq_monomial (y : Constraint r) (N : ℕ) :
    wittFrobeniusSubstitution p (auxVarDepth r m) K (X y ^ N) = monomial (Finsupp.single (baseIndex7 r m y) (p ^ m * N)) 1 := by
  rw [map_pow, ← X_pow_eq_monomial]
  simp [wittFrobeniusSubstitution, wittVariables, auxVarDepth, baseIndex7, ← pow_mul]

private theorem indexWeight_single_base2 (y : Constraint r) (N : ℕ) (ω : Constraint r → ℝ) :
    indexWeight p ω (Finsupp.single (baseIndex7 r m y) (p ^ m * N)) = N * ω y := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [indexWeight, Finsupp.weight_single, nsmul_eq_mul]
  simp only [coordWeight, auxVarDepth]
  push_cast
  field_simp
  ring

private theorem frobenius_lift_var_pow_mem_weight (y : Constraint r) (N : ℕ) {ω : Constraint r → ℝ} {γ : ℝ} (h : N * ω y ≤ γ) :
    wittFrobeniusSubstitution p (auxVarDepth r m) K (X y ^ N) ∈ weightAtMost p (auxVarDepth r m) K ω γ := by
  rw [frobenius_lift_var_pow_eq_monomial]
  refine mem_weightAtMost_iff.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), indexWeight_single_base2]
  exact h

private theorem initial_degree_add_kappa_le_size {q s l m κ r : ℕ} (hq : 1 ≤ q) (hr : 2 ≤ r) :
    initialNumeratorDegree q s l m + κ ≤ annihilatingPolynomialDegreeBound 1 q r s l m κ := by
  unfold annihilatingPolynomialDegreeBound
  have hRPowFourPos : 0 < r ^ 4 := by positivity
  have hst : initialNumeratorDegree q s l m + κ ≤ ArithmeticCore.SquarefreeHomogeneousForm.stageVanishingOrder 1 q s l m κ (1 + 1) := by
    simp only [ArithmeticCore.SquarefreeHomogeneousForm.stageVanishingOrder, ArithmeticCore.SquarefreeHomogeneousForm.successorOrderBase]
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hc : 0 < 100 * 1 * q * r ^ 4 := Nat.mul_pos (Nat.mul_pos (by norm_num) hq) hRPowFourPos
  exact le_trans (by omega) (Nat.le_mul_of_pos_left _ hc)

end NumeratorPowerWeightBounds

open NumeratorPowerWeightBounds in
theorem numerator_power_weight_bounds : NumeratorPowerWeightBounds := by
  intro q s l m κ r hq hr p _ K _ δ hδ τ hτ
  have hN : initialNumeratorDegree q s l m + δ ≤ initialNumeratorDegree q s l m + κ := by omega
  have hS := initial_degree_add_kappa_le_size (s := s) (l := l) (m := m) (κ := κ) hq hr
  refine ⟨frobenius_lift_var_pow_mem_weight _ _ ?_, frobenius_lift_var_pow_mem_weight _ _ ?_⟩
  · simp only [Pi.one_apply, mul_one]
    exact_mod_cast hN.trans hS
  · have hw : τ Constraint.denominatorVar ≤ ArithmeticCore.SquarefreeHomogeneousForm.binaryWeightBound q r (τ ∘ embedSquarefreeConstraint r) := le_max_left _ _
    have h0 : 0 ≤ τ Constraint.denominatorVar := hτ _
    have hN' : ((initialNumeratorDegree q s l m + δ : ℕ) : ℝ) ≤ (initialNumeratorDegree q s l m : ℝ) + κ := by exact_mod_cast hN
    simp only [stageWeightBound, Nat.cast_one, one_mul, sub_self, zero_mul, add_zero]
    exact (mul_le_mul_of_nonneg_right hN' h0).trans (mul_le_mul_of_nonneg_left hw (by positivity))

end ArithmeticCore.NumberFields.CoordDual.MonicPolynomialData

end

namespace ArithmeticCore.NumberFields.CoordDual.MonicPolynomialData

theorem second_stage_membership2 : FrobeniusPowerInWittNullSpace :=
  second_stage_membership_of_inputs ArithmeticCore.SquarefreeHomogeneousForm.MonicPolynomialData.moving_derivative_support_graded beta_discounted_approximation reduced_product_membership frobenius_relations_membership lead_power_decomposition first_stage_membership2
      bounded_monomial_decomposition2
    numerator_power_membership numerator_power_weight_bounds

end ArithmeticCore.NumberFields.CoordDual.MonicPolynomialData
