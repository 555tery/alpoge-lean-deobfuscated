/- Reading edition
Defines the p-power weight filtration on two-variable Witt coordinate polynomials and the
algebra map induced by a 2×2 Witt matrix, showing it preserves exact weights and
transports vanishing ideals to linear forms.
-/

module
public import P.Roth.W.WittIndexSetsAndWeightPreservation

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

section Grading
variable (p : ℕ) [Fact p.Prime] (n : ℕ)

omit [Fact p.Prime] in
def wittCoordWeight2 (v : CoordIndex (binaryDepth n)) : ℤ := (p : ℤ) ^ v.1.2

def degreeFiltration : WittAuxiliary.Filtration2 (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n)) where
  F N := (weightedHomogeneousSubmodule (PrimeCoordinates.PrimeFieldClosure p) (wittCoordWeight2 p n) N).toAddSubgroup
  one := show IsWeightedHomogeneous (wittCoordWeight2 p n) (1 : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p)
      (binaryDepth n)) 0 from
    isWeightedHomogeneous_one _ _
  mul := fun {_ _ _ _} ha hb => show IsWeightedHomogeneous _ _ _ from IsWeightedHomogeneous.mul ha hb

theorem mem_filtration_iff {P : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n)} {N : ℤ} :
    P ∈ (degreeFiltration p n).F N ↔ IsWeightedHomogeneous (wittCoordWeight2 p n) P N := Iff.rfl

omit [Fact p.Prime] in
theorem index_weight_eq_scaled_weight (a : WittMultiIndex (binaryDepth n)) :
    indexWeight p 1 a = (Finsupp.weight (wittCoordWeight2 p n) a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by
  rw [indexWeight, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Int.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [coordWeight, wittCoordWeight2, Pi.one_apply, one_mul, nsmul_eq_mul, smul_eq_mul, Int.cast_mul, Int.cast_pow,
    Int.cast_natCast, binaryDepth]
  ring

theorem totalDegree_le_of_mem_filtration {P : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n)} {N : ℤ}
    (hP : P ∈ (degreeFiltration p n).F N) :
    P ∈ exactWeight p (binaryDepth n) (PrimeCoordinates.PrimeFieldClosure p) 1 ((N : ℝ) * ((p : ℝ) / (p : ℝ) ^ n)) := by
  show P ∈ restrictSupport (PrimeCoordinates.PrimeFieldClosure p) {a | indexWeight p 1 a = _}
  rw [mem_restrictSupport_iff]
  intro a ha
  show indexWeight p 1 a = _
  rw [index_weight_eq_scaled_weight, (mem_filtration_iff p n).1 hP (mem_support_iff.1 ha)]

theorem algebraMap_mem_filtration_zero2 (c : PrimeCoordinates.PrimeFieldClosure p) :
    algebraMap (PrimeCoordinates.PrimeFieldClosure p) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p)
        (binaryDepth n)) c ∈ (degreeFiltration p n).F 0 := by
  rw [mem_filtration_iff, MvPolynomial.algebraMap_eq]
  exact isWeightedHomogeneous_C _ _

theorem witt_variables_degree_bound4 (l : Fin 2) (m : ℕ) :
    WittAuxiliary.HasWittDegreeBound (degreeFiltration p n) 1 m (wittVariables p (binaryDepth n)
        (PrimeCoordinates.PrimeFieldClosure p) l) := fun j _ => by
  by_cases h : j < n
  · have e : (wittVariables p (binaryDepth n) (PrimeCoordinates.PrimeFieldClosure p) l).coeff j = X ⟨(l, j), h⟩ := by
      simp only [wittVariables, WittVector.coeff_mk]; exact dif_pos h
    rw [e, one_mul]
    exact (mem_filtration_iff p n).2 (isWeightedHomogeneous_X _ _ _)
  · have e : (wittVariables p (binaryDepth n) (PrimeCoordinates.PrimeFieldClosure p) l).coeff j = 0 := by
      simp only [wittVariables, WittVector.coeff_mk]; exact dif_neg h
    rw [e]; exact zero_mem _

end Grading

section Substitution
variable (p : ℕ) [Fact p.Prime] (n : ℕ)

def matrixAction (B : Matrix (Fin 2) (Fin 2) (WittVector p (PrimeCoordinates.PrimeFieldClosure p))) :
    CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n) →ₐ[PrimeCoordinates.PrimeFieldClosure
        p] CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n) :=
  aeval fun v => (WittAuxiliary.act2 B (wittVariables p (binaryDepth n) (PrimeCoordinates.PrimeFieldClosure p)) v.1.1).coeff v.1.2

variable {p n}

theorem matrixAction_apply (B : Matrix (Fin 2) (Fin 2) (WittVector p (PrimeCoordinates.PrimeFieldClosure p)))
    (v : CoordIndex (binaryDepth n)) :
    matrixAction p n B (X v) = (WittAuxiliary.act2 B (wittVariables p (binaryDepth n)
        (PrimeCoordinates.PrimeFieldClosure p)) v.1.1).coeff v.1.2 := by
  rw [matrixAction, aeval_X]

theorem binary_witt_variables_coeff_of_lt (l : Fin 2) {j : ℕ} (h : j < n) :
    (wittVariables p (binaryDepth n) (PrimeCoordinates.PrimeFieldClosure p) l).coeff j = X ⟨(l, j), h⟩ := by
  simp only [wittVariables, WittVector.coeff_mk]; exact dif_pos h

theorem matrix_action_mul (B C : Matrix (Fin 2) (Fin 2) (WittVector p (PrimeCoordinates.PrimeFieldClosure p))) :
    (matrixAction p n B).comp (matrixAction p n C) = matrixAction p n (C * B) := by
  refine MvPolynomial.algHom_ext fun v => ?_
  rw [AlgHom.comp_apply, matrixAction_apply, matrixAction_apply, ← WittAuxiliary.arithmeticAction_comp_apply]
  have hActionCoeffEq : matrixAction p n B ((WittAuxiliary.act2 C (wittVariables p (binaryDepth n)
      (PrimeCoordinates.PrimeFieldClosure p)) v.1.1).coeff v.1.2) =
      (WittVector.map (matrixAction p n B : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p)
          (binaryDepth n) →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n))
        (WittAuxiliary.act2 C (wittVariables p (binaryDepth n) (PrimeCoordinates.PrimeFieldClosure p)) v.1.1)).coeff v.1.2 := by
    rw [WittVector.map_coeff]; rfl
  rw [hActionCoeffEq, WittAuxiliary.map_arithmeticAction]
  have ht : ∀ i, WittVector.truncate n
      (WittVector.map (matrixAction p n B : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p)
          (binaryDepth n) →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n))
        (wittVariables p (binaryDepth n) (PrimeCoordinates.PrimeFieldClosure p) i)) =
      WittVector.truncate n (WittAuxiliary.act2 B (wittVariables p (binaryDepth n)
          (PrimeCoordinates.PrimeFieldClosure p)) i) := fun i => by
    refine TruncatedWittVector.ext fun j => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff, binary_witt_variables_coeff_of_lt i j.2]
    exact matrixAction_apply B _
  have h := congrArg (TruncatedWittVector.coeff (⟨v.1.2, v.2⟩ : Fin n)) (WittAuxiliary.truncate_arithmeticAction_congr C ht v.1.1)
  rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at h

theorem matrix_action_one : matrixAction p n (1 : Matrix (Fin 2) (Fin 2) (WittVector p (PrimeCoordinates.PrimeFieldClosure p))) =
    AlgHom.id (PrimeCoordinates.PrimeFieldClosure p) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n)) := by
  refine MvPolynomial.algHom_ext fun v => ?_
  rw [matrixAction_apply, WittAuxiliary.arithmeticAction_one_apply, AlgHom.id_apply, binary_witt_variables_coeff_of_lt v.1.1 v.2]
  rfl

theorem matrix_action_of_isUnit_det {B : Matrix (Fin 2) (Fin 2) (WittVector p (PrimeCoordinates.PrimeFieldClosure p))}
    (hB : IsUnit B.det) :
    Function.Injective (matrixAction p n B) := by
  have h : (matrixAction p n B⁻¹).comp (matrixAction p n B) =
      AlgHom.id (PrimeCoordinates.PrimeFieldClosure p) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n)) := by
    rw [matrix_action_mul, Matrix.mul_nonsing_inv _ hB, matrix_action_one]
  exact Function.LeftInverse.injective (g := matrixAction p n B⁻¹) fun Q => by
    simpa using DFunLike.congr_fun h Q

theorem matrix_action_coord_homogeneous (B : Matrix (Fin 2) (Fin 2) (WittVector p (PrimeCoordinates.PrimeFieldClosure p)))
    (v : CoordIndex (binaryDepth n)) :
    (WittAuxiliary.act2 B (wittVariables p (binaryDepth n) (PrimeCoordinates.PrimeFieldClosure p)) v.1.1).coeff v.1.2 ∈
      (degreeFiltration p n).F (wittCoordWeight2 p n v) := by
  have h := WittAuxiliary.HasWittDegreeBound.act2 (algebraMap_mem_filtration_zero2 p n) B
    (fun i => witt_variables_degree_bound4 p n i v.1.2) v.1.1 v.1.2 le_rfl
  rw [one_mul] at h
  exact h

theorem matrix_action_monomial_bound (B : Matrix (Fin 2) (Fin 2) (WittVector p (PrimeCoordinates.PrimeFieldClosure p)))
    (a : WittMultiIndex (binaryDepth n)) (c : PrimeCoordinates.PrimeFieldClosure p) :
    IsWeightedHomogeneous (wittCoordWeight2 p n) (matrixAction p n B (monomial a c))
      (Finsupp.weight (wittCoordWeight2 p n) a) := by
  have hProdWeightedHomogeneous := IsWeightedHomogeneous.prod a.support
    (fun v => (WittAuxiliary.act2 B (wittVariables p (binaryDepth n) (PrimeCoordinates.PrimeFieldClosure p)) v.1.1).coeff v.1.2 ^ a v)
    (fun v => a v • wittCoordWeight2 p n v)
    fun v _ => ((mem_filtration_iff p n).1 (matrix_action_coord_homogeneous B v)).pow (a v)
  have h := (isWeightedHomogeneous_C (wittCoordWeight2 p n) c).mul hProdWeightedHomogeneous
  rw [zero_add] at h
  rw [matrixAction, aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.weight_apply]
  exact h

theorem matrix_action_preserves_weight (B : Matrix (Fin 2) (Fin 2) (WittVector p (PrimeCoordinates.PrimeFieldClosure p))) {γ : ℝ}
    {Q : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n)} (hQ : Q ∈ exactWeight p (binaryDepth n)
        (PrimeCoordinates.PrimeFieldClosure p) 1 γ) :
    matrixAction p n B Q ∈ exactWeight p (binaryDepth n) (PrimeCoordinates.PrimeFieldClosure p) 1 γ := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hIndexWeightEq : indexWeight p 1 a = γ := ((mem_restrictSupport_iff _).1 hQ) ha
  have h := totalDegree_le_of_mem_filtration p n
    ((mem_filtration_iff p n).2 (matrix_action_monomial_bound B a (Q.coeff a)))
  rwa [← index_weight_eq_scaled_weight, hIndexWeightEq] at h

theorem matrixAction_comp (B : Matrix (Fin 2) (Fin 2) (WittVector p (PrimeCoordinates.PrimeFieldClosure p))) :
    (matrixAction p n B).comp (ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Unit => n) (fun _ =>
        wittVariables p (binaryDepth n) (PrimeCoordinates.PrimeFieldClosure p) 0)) =
      ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Unit => n) (fun _ =>
          WittAuxiliary.act2 B (wittVariables p (binaryDepth n) (PrimeCoordinates.PrimeFieldClosure p)) 0) := by
  refine MvPolynomial.algHom_ext fun w => ?_
  simp only [AlgHom.comp_apply, ev, aeval_X]
  rw [binary_witt_variables_coeff_of_lt 0 w.2]
  exact matrixAction_apply B _

theorem matrix_action_eval (B : Matrix (Fin 2) (Fin 2) (WittVector p (PrimeCoordinates.PrimeFieldClosure p))) :
    WittAuxiliary.act2 B (wittVariables p (binaryDepth n) (PrimeCoordinates.PrimeFieldClosure p)) 0 =
        wittLinearForm p n (B 0 0) (B 0 1) := by
  simp only [WittAuxiliary.act2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
      WittAuxiliary.constantLift, wittLinearForm]

theorem matrix_action_bound (B : Matrix (Fin 2) (Fin 2) (WittVector p (PrimeCoordinates.PrimeFieldClosure p))) {t : ℝ}
    {Q : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n)}
    (hQ : Q ∈ weightIdeal2 p (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n) n (wittVariables p (binaryDepth n)
        (PrimeCoordinates.PrimeFieldClosure p) 0) t) :
    matrixAction p n B Q ∈ weightIdeal2 p (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n) n (wittLinearForm p n
        (B 0 0) (B 0 1)) t := by
  have hle : weightIdeal2 p (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n) n (wittVariables p (binaryDepth n)
      (PrimeCoordinates.PrimeFieldClosure p) 0) t ≤
      (weightIdeal2 p (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n) n (wittLinearForm p n (B 0 0)
          (B 0 1)) t).comap (matrixAction p n B) := by
    refine Ideal.span_le.2 fun g hg => ?_
    obtain ⟨P, hP, rfl⟩ := hg
    rw [SetLike.mem_coe, Ideal.mem_comap]
    refine Ideal.subset_span (Submodule.mem_map.2 ⟨P, hP, ?_⟩)
    have e := DFunLike.congr_fun (matrixAction_comp (n := n) B) P
    rw [AlgHom.comp_apply, matrix_action_eval] at e
    simpa using e.symm
  exact hle hQ

end Substitution

theorem primitive_lift_exists : weightPreservingLinearFormEmbedding := by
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
  exact ⟨matrixAction p n B, matrix_action_of_isUnit_det hB, fun γ Q hQ => matrix_action_preserves_weight B hQ,
    fun t Q hQ => matrix_action_bound B hQ⟩

end ArithmeticCore.Roth2
