/- Reading edition
Constructs an auxiliary Galois number field containing the required frame data and proves
descent of polynomial sums over nonzero subgroup points.
-/

import Mathlib
import P.AdditionalResults.L.LegendreArithmeticReductionStatements
import P.AdditionalResults.L.LegendreFrameCoordinateEquivalence
import P.AdditionalResults.L.LegendrePointFieldEmbedding
import P.AdditionalResults.G.GaloisDescentForSubgroupPolynomials

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.F.AuxiliaryGaloisDescent

open CyclicIsogenyBounds CyclicIsogenyBounds.F Polynomial WeierstrassCurve.Affine

noncomputable section

set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [NumberField K] {W : WeierstrassCurve K}

local notation "baseFieldClosure" => AlgebraicClosure K
local notation "φ" => algebraMap K (AlgebraicClosure K)

theorem closure_algebraic_over_rat : @Algebra.IsAlgebraic ℚ baseFieldClosure _ _ DivisionRing.toRatAlgebra := by
  have h := Algebra.IsAlgebraic.trans ℚ K baseFieldClosure
  convert h

theorem closure_is_alg_closure_rat : @IsAlgClosure ℚ baseFieldClosure _ _ DivisionRing.toRatAlgebra _ := ⟨inferInstance, closure_algebraic_over_rat⟩

theorem normal_closure_normal_over_rat (X : IntermediateField ℚ baseFieldClosure) :
    Normal ℚ (IntermediateField.normalClosure ℚ X baseFieldClosure) := by
  have := closure_is_alg_closure_rat (K := K)
  have hN : @Normal ℚ baseFieldClosure _ _ DivisionRing.toRatAlgebra := IsAlgClosure.normal _ _
  exact normalClosure.normal ℚ X baseFieldClosure

theorem normal_closure_galois_over_rat (X : IntermediateField ℚ baseFieldClosure) :
    IsGalois ℚ (IntermediateField.normalClosure ℚ X baseFieldClosure) := by
  have := closure_is_alg_closure_rat (K := K)
  have hS : @Algebra.IsSeparable ℚ baseFieldClosure _ _ DivisionRing.toRatAlgebra := IsAlgClosure.separable _ _
  have := Algebra.isSeparable_tower_bot_of_isSeparable ℚ (IntermediateField.normalClosure ℚ X baseFieldClosure) baseFieldClosure
  have := normal_closure_normal_over_rat X
  exact IsGalois.mk

theorem finite_dimensional_adjoin_two_sets (S S' : Set baseFieldClosure) (hS : S.Finite) (hS' : S'.Finite) :
    FiniteDimensional ℚ (IntermediateField.adjoin ℚ (Set.range (algebraMap K baseFieldClosure) ∪ S ∪ S')) := by
  have := closure_algebraic_over_rat (K := K)
  have : Finite S := hS
  have : Finite S' := hS'
  rw [IntermediateField.adjoin_union, IntermediateField.adjoin_union]
  have h1 : FiniteDimensional ℚ (IntermediateField.adjoin ℚ S) :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral)
  have hAdjoinFiniteDimensional : FiniteDimensional ℚ (IntermediateField.adjoin ℚ S') :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral)
  have h2 : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (Set.range (algebraMap K baseFieldClosure))) := by
    have e : IntermediateField.adjoin ℚ (Set.range (algebraMap K baseFieldClosure)) =
        (algebraMap K baseFieldClosure).toRatAlgHom.fieldRange := by
      apply le_antisymm
      · rw [IntermediateField.adjoin_le_iff]
        rintro _ ⟨a, rfl⟩
        exact ⟨a, rfl⟩
      · rintro _ ⟨a, rfl⟩
        exact IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩
    rw [e]
    exact LinearEquiv.finiteDimensional (AlgEquiv.ofInjectiveField _).toLinearEquiv
  infer_instance

theorem mem_galoisLift (fr : Frame W) (T : CoordinateFamily W) {x : baseFieldClosure}
    (hx : x ∈ Set.range (algebraMap K baseFieldClosure) ∪ Set.range fr.e ∪ {fr.s, fr.swapFirstTwo.s, fr.swapLastTwo.s,
      pointX2 (fr.point2 T), hInvLogMulLe (fr.point2 T), pointX2 (fr.swapFirstTwo.point2 T), hInvLogMulLe (fr.swapFirstTwo.point2 T), pointX2 (fr.swapLastTwo.point2 T),
      hInvLogMulLe (fr.swapLastTwo.point2 T)}) : x ∈ HasCompatibleGaloisLift fr T :=
  IntermediateField.le_normalClosure _ (IntermediateField.subset_adjoin _ _ hx)

theorem finiteDimensional_galoisLift (fr : Frame W) (T : CoordinateFamily W) : FiniteDimensional ℚ (HasCompatibleGaloisLift fr T) := by
  have := finite_dimensional_adjoin_two_sets (Set.range fr.e) ({fr.s, fr.swapFirstTwo.s, fr.swapLastTwo.s, pointX2 (fr.point2 T), hInvLogMulLe (fr.point2 T),
    pointX2 (fr.swapFirstTwo.point2 T), hInvLogMulLe (fr.swapFirstTwo.point2 T), pointX2 (fr.swapLastTwo.point2 T), hInvLogMulLe (fr.swapLastTwo.point2 T)} : Set baseFieldClosure)
    (Set.finite_range _) (Set.toFinite _)
  unfold HasCompatibleGaloisLift
  infer_instance

theorem auxiliary_field_number_field (fr : Frame W) (T : CoordinateFamily W) : NumberField (HasCompatibleGaloisLift fr T) :=
  { to_charZero := charZero_of_injective_algebraMap (algebraMap ℚ (HasCompatibleGaloisLift fr T)).injective
    to_finiteDimensional := finiteDimensional_galoisLift fr T }

theorem auxiliary_field_galois (fr : Frame W) (T : CoordinateFamily W) : IsGalois ℚ (HasCompatibleGaloisLift fr T) := by
  unfold HasCompatibleGaloisLift
  exact normal_closure_galois_over_rat _

theorem exists_eq_root (fr : Frame W) (y : baseFieldClosure)
    (hy : y ∈ W.twoTorsionPolynomial.toPoly.rootSet baseFieldClosure) : ∃ i, y = fr.e i := by
  have h := ((mem_rootSet).1 hy).2
  simp only [Cubic.toPoly, WeierstrassCurve.twoTorsionPolynomial, map_add, map_mul, map_pow, aeval_C,
    aeval_X, map_ofNat] at h
  have hb2 : φ W.b₂ = φ W.a₁ ^ 2 + 4 * φ W.a₂ := by
    simp only [WeierstrassCurve.b₂, map_add, map_mul, map_pow, map_ofNat]
  have hMapBFour : φ W.b₄ = 2 * φ W.a₄ + φ W.a₁ * φ W.a₃ := by
    simp only [WeierstrassCurve.b₄, map_add, map_mul, map_ofNat]
  have hMapBSix : φ W.b₆ = φ W.a₃ ^ 2 + 4 * φ W.a₆ := by
    simp only [WeierstrassCurve.b₆, map_add, map_mul, map_pow, map_ofNat]
  obtain ⟨v2, hBFourEq, v6⟩ := CyclicIsogenyBounds.C.CoordinateMaps2.coefficients_eq_root_expressions fr
  rw [hb2, hMapBFour, hMapBSix, v2, hBFourEq, v6] at h
  have h3 : 4 * ((y - fr.e 0) * ((y - fr.e 1) * (y - fr.e 2))) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h3 with h4 | h4
  · norm_num at h4
  rcases mul_eq_zero.1 h4 with h5 | h5
  · exact ⟨0, sub_eq_zero.1 h5⟩
  rcases mul_eq_zero.1 h5 with hFactorZero | hFactorZero
  · exact ⟨1, sub_eq_zero.1 hFactorZero⟩
  · exact ⟨2, sub_eq_zero.1 hFactorZero⟩

theorem mem_auxiliary_field_of_mem_base (fr : Frame W) (T : CoordinateFamily W) (x : baseFieldClosure) (hx : x ∈ PrimeFieldClosure2 W) : x ∈ HasCompatibleGaloisLift fr T := by
  let X := IntermediateField.adjoin ℚ (Set.range (algebraMap K baseFieldClosure) ∪ Set.range fr.e ∪
    {fr.s, fr.swapFirstTwo.s, fr.swapLastTwo.s, pointX2 (fr.point2 T), hInvLogMulLe (fr.point2 T), pointX2 (fr.swapFirstTwo.point2 T), hInvLogMulLe (fr.swapFirstTwo.point2 T),
      pointX2 (fr.swapLastTwo.point2 T), hInvLogMulLe (fr.swapLastTwo.point2 T)})
  let X' : IntermediateField K baseFieldClosure := X.toSubfield.toIntermediateField
    (fun r => IntermediateField.subset_adjoin _ _ (Or.inl (Or.inl ⟨r, rfl⟩)))
  have h1 : ∀ y, y ∈ X → y ∈ X' := fun y h => h
  have h2 : ∀ y, y ∈ X' → y ∈ X := fun y h => h
  have hle : PrimeFieldClosure2 W ≤ X' := by
    unfold PrimeFieldClosure2
    rw [IntermediateField.adjoin_le_iff]
    intro y hy
    obtain ⟨i, rfl⟩ := exists_eq_root fr y hy
    exact h1 _ (IntermediateField.subset_adjoin ℚ _ (Or.inl (Or.inr ⟨i, rfl⟩)))
  exact IntermediateField.le_normalClosure X (h2 _ (hle hx))

theorem descend_model_point_preserving_order [W.IsElliptic] (E : IntermediateField ℚ baseFieldClosure) (fr' : Frame W) (T : CoordinateFamily W)
    (hl : fr'.lam ∈ E) (hx : pointX2 (fr'.point2 T) ∈ E) (hy : hInvLogMulLe (fr'.point2 T) ∈ E) :
    ∃ torsionPoint3 : (legendreCurveAt (⟨fr'.lam, hl⟩ : E)).toAffine.Point, addOrderOf torsionPoint3 = addOrderOf T ∧
      ((pointX2 torsionPoint3 : E) : baseFieldClosure) = pointX2 (fr'.point2 T) ∧ ((hInvLogMulLe torsionPoint3 : E) : baseFieldClosure) = hInvLogMulLe (fr'.point2 T) := by
  classical
  obtain ⟨_, logHeight_add_le_add, hbij⟩ := CyclicIsogenyBounds.C.frame_model_additive_bijection K W fr'
  have hAddOrderEq : addOrderOf (fr'.point2 T) = addOrderOf T :=
    addOrderOf_injective (AddMonoidHom.mk' fr'.point2 logHeight_add_le_add) hbij.1 T
  obtain ⟨m, hm, hms⟩ := CyclicIsogenyBounds.C.exists_injective_legendre_point_map E baseFieldClosure (algebraMap E baseFieldClosure) ⟨fr'.lam, hl⟩
  rw [← hAddOrderEq]
  generalize fr'.point2 T = P at hx hy ⊢
  cases P with
  | zero =>
    refine ⟨0, ?_, rfl, rfl⟩
    show addOrderOf (0 : (legendreCurveAt (⟨fr'.lam, hl⟩ : E)).toAffine.Point) = addOrderOf (0 : (legendreCurveAt fr'.lam).toAffine.Point)
    simp
  | some x y h =>
    have hW : (legendreCurveAt (⟨fr'.lam, hl⟩ : E)).toAffine.map (algebraMap E baseFieldClosure) = (legendreCurveAt fr'.lam).toAffine := by
      ext <;> simp [legendreCurveAt, legendreA2Coeff]
    have h' : (legendreCurveAt (⟨fr'.lam, hl⟩ : E)).toAffine.Nonsingular ⟨x, hx⟩ ⟨y, hy⟩ := by
      refine ((legendreCurveAt (⟨fr'.lam, hl⟩ : E)).toAffine.map_nonsingular (algebraMap E baseFieldClosure).injective
        ⟨x, hx⟩ ⟨y, hy⟩).1 ?_
      rw [hW]
      exact h
    refine ⟨.some ⟨x, hx⟩ ⟨y, hy⟩ h', ?_, rfl, rfl⟩
    obtain ⟨_, he⟩ := hms ⟨x, hx⟩ ⟨y, hy⟩ h'
    rw [← addOrderOf_injective m hm, he]
    rfl

end

end CyclicIsogenyBounds.F.AuxiliaryGaloisDescent

namespace CyclicIsogenyBounds.F

open CyclicIsogenyBounds.F.AuxiliaryGaloisDescent

theorem auxiliary_galois_field_properties : AuxiliaryGaloisFieldProperties := by
  intro K _ _ W _ N T hS fr
  refine ⟨auxiliary_field_number_field fr T, auxiliary_field_galois fr T, fun x hx => mem_auxiliary_field_of_mem_base fr T x hx, ?_⟩
  intro fr' hFrameCondition
  have he : ∀ j, fr.e j ∈ HasCompatibleGaloisLift fr T := fun j => mem_galoisLift fr T (Or.inl (Or.inr ⟨j, rfl⟩))
  have key : ∀ fr' : Frame W, (∀ j, fr'.e j ∈ HasCompatibleGaloisLift fr T) → pointX2 (fr'.point2 T) ∈ HasCompatibleGaloisLift fr T →
      hInvLogMulLe (fr'.point2 T) ∈ HasCompatibleGaloisLift fr T →
      ∃ (hl : fr'.lam ∈ HasCompatibleGaloisLift fr T) (torsionPoint3 : (legendreCurveAt (⟨fr'.lam, hl⟩ : HasCompatibleGaloisLift fr T)).toAffine.Point),
        addOrderOf torsionPoint3 = N ∧ ((pointX2 torsionPoint3 : HasCompatibleGaloisLift fr T) : AlgebraicClosure K) = pointX2 (fr'.point2 T) ∧
          ((hInvLogMulLe torsionPoint3 : HasCompatibleGaloisLift fr T) : AlgebraicClosure K) = hInvLogMulLe (fr'.point2 T) := by
    intro fr' hRootsMem hx hy
    have hl : fr'.lam ∈ HasCompatibleGaloisLift fr T := div_mem (sub_mem (hRootsMem 2) (hRootsMem 0)) (sub_mem (hRootsMem 1) (hRootsMem 0))
    obtain ⟨torsionPoint3, h1, h2, h3⟩ := descend_model_point_preserving_order (HasCompatibleGaloisLift fr T) fr' T hl hx hy
    exact ⟨hl, torsionPoint3, h1.trans hS.2.1, h2, h3⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hFrameCondition
  rcases hFrameCondition with rfl | rfl | rfl
  · exact key _ he (mem_galoisLift _ T (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      (mem_galoisLift _ T (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
  · exact key _ (fun j => he _) (mem_galoisLift _ T (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      (mem_galoisLift _ T (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
  · exact key _ (fun j => he _)
      (mem_galoisLift _ T (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      (mem_galoisLift _ T (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))))

theorem subgroup_polynomial_sum_descent : SubgroupPolynomialSumDescent := by
  intro K _ _ W _ N T hS fr n hn g hg
  have logHeight_add_le_add : CyclicIsogenyBounds.F.SubgroupDescent.FrameModelAdditivity := fun K _ _ W _ fr => (CyclicIsogenyBounds.C.frame_model_additive_bijection K W fr).2.1
  rw [← InfiniteGalois.fixedField_fixingSubgroup (PrimeFieldClosure2 W), IntermediateField.mem_fixedField_iff]
  intro σ hσ
  rw [IntermediateField.mem_fixingSubgroup_iff] at hσ
  have he : ∀ j, σ (fr.e j) = fr.e j := fun j => hσ _ (fr.e_mem_splittingField j)
  have hMapGEq : g.map (σ : AlgebraicClosure K →+* AlgebraicClosure K) = g := by
    ext i
    rw [Polynomial.coeff_map]
    exact hσ _ (hg i)
  have key : ∀ a, σ (g.eval a) = g.eval (σ a) := fun a => by
    conv_rhs => rw [← hMapGEq]
    rw [Polynomial.eval_map]
    exact (Polynomial.eval₂_at_apply (p := g) (σ : AlgebraicClosure K →+* AlgebraicClosure K) a).symm
  have e1 := AddEquiv.map_finsum_mem σ.toRingEquiv.toAddEquiv (fun Q => g.eval (pointX2 Q))
    (CyclicIsogenyBounds.F.SubgroupDescent.finite_nonzero_subgroup_points logHeight_add_le_add hS fr hn)
  change σ.toRingEquiv.toAddEquiv (∑ᶠ S ∈ nonzeroSubgroupPoints fr.lam (fr.natSmulCancels N T n), g.eval (pointX2 S)) = _
  rw [e1]
  apply finsum_mem_eq_of_bijOn (CyclicIsogenyBounds.F.SubgroupDescent.conj σ (CyclicIsogenyBounds.F.SubgroupDescent.fixes_lambda_of_fixes_roots fr σ he))
    (CyclicIsogenyBounds.F.SubgroupDescent.conj_bij_on_nonzero_subgroup logHeight_add_le_add hS fr n σ he)
  intro Q _
  rw [CyclicIsogenyBounds.F.SubgroupDescent.point_coordinate_conj]
  exact key _

end CyclicIsogenyBounds.F
