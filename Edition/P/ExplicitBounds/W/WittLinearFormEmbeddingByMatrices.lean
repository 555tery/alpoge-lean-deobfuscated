/- Reading edition
Constructs an injective substitution from an invertible Witt matrix that preserves exact
weights and carries first-variable ideals into the corresponding linear form ideals.
-/

import P.ExplicitBounds.W.WittIndexCountingAndEmbeddingCriteria

section

noncomputable section
namespace ArithBounds.RothTheorem2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

section Grading
variable (p : ℕ) [Fact p.Prime] (n : ℕ)

omit [Fact p.Prime] in
def wittCoordWeight2 (v : CoordIndex (constDepth n)) : ℤ := (p : ℤ) ^ v.1.2

def weightedHomogeneousFiltration3 : WittAuxiliary.Filtration2 (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p)
    (constDepth n)) where
  F N := (weightedHomogeneousSubmodule (PrimeCoordinates.PrimeFieldClosure p) (wittCoordWeight2 p n) N).toAddSubgroup
  one := show IsWeightedHomogeneous (wittCoordWeight2 p n) (1 : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p)
      (constDepth n)) 0 from
    isWeightedHomogeneous_one _ _
  mul := fun {_ _ _ _} ha hb => show IsWeightedHomogeneous _ _ _ from
      IsWeightedHomogeneous.mul ha hb

theorem mem_filtration_iff_weighted_homogeneous2 {P : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (constDepth n)} {N : ℤ} :
    P ∈ (weightedHomogeneousFiltration3 p n).F N ↔ IsWeightedHomogeneous (wittCoordWeight2 p n) P N := Iff.rfl

omit [Fact p.Prime] in
theorem index_weight_eq_scaled_weight (a : WittMultiIndex (constDepth n)) :
    indexWeight p 1 a = (Finsupp.weight (wittCoordWeight2 p n) a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by
  rw [indexWeight, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Int.cast_sum,
      Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only
      [coordWeight, wittCoordWeight2, Pi.one_apply, one_mul, nsmul_eq_mul, smul_eq_mul, Int.cast_mul,
      Int.cast_pow,
    Int.cast_natCast, constDepth]
  ring

theorem mem_exact_weight_of_mem_filtration {P : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (constDepth n)} {N : ℤ}
    (hP : P ∈ (weightedHomogeneousFiltration3 p n).F N) :
    P ∈ exactWeight p (constDepth n) (PrimeCoordinates.PrimeFieldClosure p) 1 ((N : ℝ) * ((p : ℝ) / (p : ℝ) ^ n)) := by
  show P ∈ restrictSupport (PrimeCoordinates.PrimeFieldClosure p) {a | indexWeight p 1 a = _}
  rw [mem_restrictSupport_iff]
  intro a ha
  show indexWeight p 1 a = _
  rw [index_weight_eq_scaled_weight, (mem_filtration_iff_weighted_homogeneous2 p n).1 hP (mem_support_iff.1 ha)]

theorem algebra_map_mem_filtration_zero (c : PrimeCoordinates.PrimeFieldClosure p) :
    algebraMap (PrimeCoordinates.PrimeFieldClosure p) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p)
        (constDepth n)) c ∈ (weightedHomogeneousFiltration3 p n).F 0 := by
  rw [mem_filtration_iff_weighted_homogeneous2, MvPolynomial.algebraMap_eq]
  exact isWeightedHomogeneous_C _ _

theorem witt_variables_degree_bound4 (l : Fin 2) (m : ℕ) :
    WittAuxiliary.HasWittDegreeBound (weightedHomogeneousFiltration3 p n) 1 m (wittVariables p (constDepth n)
        (PrimeCoordinates.PrimeFieldClosure p) l) := fun j _ => by
  by_cases h : j < n
  · have e : (wittVariables p (constDepth n) (PrimeCoordinates.PrimeFieldClosure p) l).coeff j = X ⟨(l, j), h⟩ := by
      simp only [wittVariables, WittVector.coeff_mk]; exact dif_pos h
    rw [e, one_mul]
    exact (mem_filtration_iff_weighted_homogeneous2 p n).2 (isWeightedHomogeneous_X _ _ _)
  · have e : (wittVariables p (constDepth n) (PrimeCoordinates.PrimeFieldClosure p) l).coeff j = 0 := by
      simp only [wittVariables, WittVector.coeff_mk]; exact dif_neg h
    rw [e]; exact zero_mem _

end Grading

section Substitution
variable (p : ℕ) [Fact p.Prime] (n : ℕ)

def matrixPullback (B : Matrix (Fin 2) (Fin 2) (WittVector p (PrimeCoordinates.PrimeFieldClosure p))) :
    CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (constDepth n) →ₐ[PrimeCoordinates.PrimeFieldClosure
        p] CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (constDepth n) :=
  aeval fun v => (WittAuxiliary.act2 B (wittVariables p (constDepth n) (PrimeCoordinates.PrimeFieldClosure p)) v.1.1).coeff v.1.2

variable {p n}

theorem matrix_pullback_X (B : Matrix (Fin 2) (Fin 2) (WittVector p (PrimeCoordinates.PrimeFieldClosure p)))
    (v : CoordIndex (constDepth n)) :
    matrixPullback p n B (X v) = (WittAuxiliary.act2 B (wittVariables p (constDepth n)
        (PrimeCoordinates.PrimeFieldClosure p)) v.1.1).coeff v.1.2 := by
  rw [matrixPullback, aeval_X]

theorem witt_variables_coeff_of_lt (l : Fin 2) {j : ℕ} (h : j < n) :
    (wittVariables p (constDepth n) (PrimeCoordinates.PrimeFieldClosure p) l).coeff j = X ⟨(l, j), h⟩ := by
  simp only [wittVariables, WittVector.coeff_mk]; exact dif_pos h

theorem matrix_pullback_comp (B C : Matrix (Fin 2) (Fin 2) (WittVector p (PrimeCoordinates.PrimeFieldClosure p))) :
    (matrixPullback p n B).comp (matrixPullback p n C) = matrixPullback p n (C * B) := by
  refine MvPolynomial.algHom_ext fun v => ?_
  rw [AlgHom.comp_apply, matrix_pullback_X, matrix_pullback_X, ← WittAuxiliary.arithmeticAction_comp_apply]
  have hActionCoeffEq : matrixPullback p n B ((WittAuxiliary.act2 C (wittVariables p (constDepth n)
      (PrimeCoordinates.PrimeFieldClosure p)) v.1.1).coeff v.1.2) =
      (WittVector.map
          (matrixPullback p n B : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p)
              (constDepth n) →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (constDepth n))
        (WittAuxiliary.act2 C (wittVariables p (constDepth n) (PrimeCoordinates.PrimeFieldClosure p)) v.1.1)).coeff v.1.2 := by
    rw [WittVector.map_coeff]; rfl
  rw [hActionCoeffEq, WittAuxiliary.map_arithmeticAction]
  have ht : ∀ i, WittVector.truncate n
      (WittVector.map
          (matrixPullback p n B : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p)
              (constDepth n) →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (constDepth n))
        (wittVariables p (constDepth n) (PrimeCoordinates.PrimeFieldClosure p) i)) =
      WittVector.truncate n (WittAuxiliary.act2 B (wittVariables p (constDepth n)
          (PrimeCoordinates.PrimeFieldClosure p)) i) := fun i => by
    refine TruncatedWittVector.ext fun j => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff,
        witt_variables_coeff_of_lt i j.2]
    exact matrix_pullback_X B _
  have h := congrArg (TruncatedWittVector.coeff (⟨v.1.2, v.2⟩ : Fin n))
      (WittAuxiliary.truncate_arithmeticAction_congr C ht v.1.1)
  rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at h

theorem matrix_pullback_one : matrixPullback p n (1 : Matrix (Fin 2) (Fin 2) (WittVector p (PrimeCoordinates.PrimeFieldClosure p))) =
    AlgHom.id (PrimeCoordinates.PrimeFieldClosure p) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (constDepth n)) := by
  refine MvPolynomial.algHom_ext fun v => ?_
  rw [matrix_pullback_X, WittAuxiliary.arithmeticAction_one_apply, AlgHom.id_apply, witt_variables_coeff_of_lt v.1.1 v.2]
  rfl

theorem matrix_pullback_injective_of_is_unit_det {B : Matrix (Fin 2) (Fin 2) (WittVector p (PrimeCoordinates.PrimeFieldClosure p))}
    (hB : IsUnit B.det) :
    Function.Injective (matrixPullback p n B) := by
  have h : (matrixPullback p n B⁻¹).comp (matrixPullback p n B) =
      AlgHom.id (PrimeCoordinates.PrimeFieldClosure p) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (constDepth n)) := by
    rw [matrix_pullback_comp, Matrix.mul_nonsing_inv _ hB, matrix_pullback_one]
  exact Function.LeftInverse.injective (g := matrixPullback p n B⁻¹) fun Q => by
    simpa using DFunLike.congr_fun h Q

theorem arithmetic_action_coeff_mem_filtration (B : Matrix (Fin 2) (Fin 2) (WittVector p (PrimeCoordinates.PrimeFieldClosure p)))
    (v : CoordIndex (constDepth n)) :
    (WittAuxiliary.act2 B (wittVariables p (constDepth n) (PrimeCoordinates.PrimeFieldClosure p)) v.1.1).coeff v.1.2 ∈
      (weightedHomogeneousFiltration3 p n).F (wittCoordWeight2 p n v) := by
  have h := WittAuxiliary.HasWittDegreeBound.act2 (algebra_map_mem_filtration_zero p n) B
    (fun i => witt_variables_degree_bound4 p n i v.1.2) v.1.1 v.1.2 le_rfl
  rw [one_mul] at h
  exact h

theorem is_weighted_homogeneous_pullback_monomial
    (B : Matrix (Fin 2) (Fin 2) (WittVector p (PrimeCoordinates.PrimeFieldClosure p)))
    (a : WittMultiIndex (constDepth n)) (c : PrimeCoordinates.PrimeFieldClosure p) :
    IsWeightedHomogeneous (wittCoordWeight2 p n) (matrixPullback p n B (monomial a c))
      (Finsupp.weight (wittCoordWeight2 p n) a) := by
  have hProdWeightedHomogeneous := IsWeightedHomogeneous.prod a.support
    (fun v => (WittAuxiliary.act2 B (wittVariables p (constDepth n) (PrimeCoordinates.PrimeFieldClosure p)) v.1.1).coeff v.1.2 ^ a v)
    (fun v => a v • wittCoordWeight2 p n v)
    fun v _ => ((mem_filtration_iff_weighted_homogeneous2 p n).1 (arithmetic_action_coeff_mem_filtration B v)).pow (a v)
  have h := (isWeightedHomogeneous_C (wittCoordWeight2 p n) c).mul hProdWeightedHomogeneous
  rw [zero_add] at h
  rw [matrixPullback, aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.weight_apply]
  exact h

theorem matrix_pullback_mem_exact_weight (B : Matrix (Fin 2) (Fin 2) (WittVector p (PrimeCoordinates.PrimeFieldClosure p))) {γ : ℝ}
    {Q : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (constDepth n)} (hQ : Q ∈ exactWeight p (constDepth n)
        (PrimeCoordinates.PrimeFieldClosure p) 1 γ) :
    matrixPullback p n B Q ∈ exactWeight p (constDepth n) (PrimeCoordinates.PrimeFieldClosure p) 1 γ := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hIndexWeightEq : indexWeight p 1 a = γ := ((mem_restrictSupport_iff _).1 hQ) ha
  have h := mem_exact_weight_of_mem_filtration p n
    ((mem_filtration_iff_weighted_homogeneous2 p n).2 (is_weighted_homogeneous_pullback_monomial B a (Q.coeff a)))
  rwa [← index_weight_eq_scaled_weight, hIndexWeightEq] at h

theorem matrix_pullback_comp_ev_first (B : Matrix (Fin 2) (Fin 2) (WittVector p (PrimeCoordinates.PrimeFieldClosure p))) :
    (matrixPullback p n B).comp
        (ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Unit => n) (fun _ => wittVariables p (constDepth n)
            (PrimeCoordinates.PrimeFieldClosure p) 0)) =
      ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Unit => n)
          (fun _ => WittAuxiliary.act2 B (wittVariables p (constDepth n) (PrimeCoordinates.PrimeFieldClosure p)) 0) := by
  refine MvPolynomial.algHom_ext fun w => ?_
  simp only [AlgHom.comp_apply, ev, aeval_X]
  rw [witt_variables_coeff_of_lt 0 w.2]
  exact matrix_pullback_X B _

theorem arithmetic_action_zero_eq_linear_form (B : Matrix (Fin 2) (Fin 2) (WittVector p (PrimeCoordinates.PrimeFieldClosure p))) :
    WittAuxiliary.act2 B (wittVariables p (constDepth n) (PrimeCoordinates.PrimeFieldClosure p)) 0 =
        linearWittForm p n (B 0 0) (B 0 1) := by
  simp only [WittAuxiliary.act2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
      WittAuxiliary.constantLift, linearWittForm]

theorem matrix_pullback_mem_linear_form_filtration (B : Matrix (Fin 2) (Fin 2) (WittVector p
    (PrimeCoordinates.PrimeFieldClosure p))) {t : ℝ}
    {Q : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (constDepth n)}
    (hQ : Q ∈ approximationIdeal p (PrimeCoordinates.PrimeFieldClosure p) (constDepth n) n (wittVariables p
        (constDepth n) (PrimeCoordinates.PrimeFieldClosure p) 0) t) :
    matrixPullback p n B Q ∈ approximationIdeal p (PrimeCoordinates.PrimeFieldClosure p) (constDepth n) n
        (linearWittForm p n (B 0 0) (B 0 1)) t := by
  have hle : approximationIdeal p (PrimeCoordinates.PrimeFieldClosure p) (constDepth n) n (wittVariables p
      (constDepth n) (PrimeCoordinates.PrimeFieldClosure p) 0) t ≤
      (approximationIdeal p (PrimeCoordinates.PrimeFieldClosure p) (constDepth n) n (linearWittForm p n (B 0 0) (B 0 1)) t).comap
          (matrixPullback p n B) := by
    refine Ideal.span_le.2 fun g hg => ?_
    obtain ⟨P, hP, rfl⟩ := hg
    rw [SetLike.mem_coe, Ideal.mem_comap]
    refine Ideal.subset_span (Submodule.mem_map.2 ⟨P, hP, ?_⟩)
    have e := DFunLike.congr_fun (matrix_pullback_comp_ev_first (n := n) B) P
    rw [AlgHom.comp_apply, arithmetic_action_zero_eq_linear_form] at e
    simpa using e.symm
  exact hle hQ

end Substitution

theorem exists_injective_coordinate_change : InjectiveCoordinateChange := by
  intro p _ n α β h
  obtain ⟨B, hB, h0, h1⟩ : ∃ B : Matrix (Fin 2) (Fin 2) (WittVector p (PrimeCoordinates.PrimeFieldClosure p)),
      IsUnit B.det ∧ B 0 0 = α ∧ B 0 1 = β := by
    rcases h with hα | hβ
    · refine ⟨!![α, β; 0, 1], ?_, rfl, rfl⟩
      rw [Matrix.det_fin_two_of, mul_one, mul_zero, sub_zero]
      exact WittVector.isUnit_of_coeff_zero_ne_zero α hα
    · refine ⟨!![α, β; 1, 0], ?_, rfl, rfl⟩
      rw [Matrix.det_fin_two_of, mul_zero, mul_one, zero_sub]
      exact (WittVector.isUnit_of_coeff_zero_ne_zero β hβ).neg
  subst h0 h1
  exact ⟨matrixPullback p n B, matrix_pullback_injective_of_is_unit_det hB, fun γ Q hQ => matrix_pullback_mem_exact_weight B hQ,
    fun t Q hQ => matrix_pullback_mem_linear_form_filtration B hQ⟩

end ArithBounds.RothTheorem2
