/- Reading edition
Relates nonvanishing of the second partial derivative of a defining plane relation at a
point to a local coordinate divisibility condition.
-/

import Mathlib

namespace ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations.ComplexBranchEstimates.SmoothPointCriterion.PlaneDerivativeCriterion

open MvPolynomial

variable {L A : Type} [Field L] [CommRing A] [Algebra L A]

private theorem exists_bivariate_point_decomposition (P : MvPolynomial (Fin 2) L) (p : Fin 2 → L) :
    ∃ G H : MvPolynomial (Fin 2) L, P = C (eval p P) + (X 0 - C (p 0)) * G + (X 1 - C (p 1)) * H := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨0, 0, by simp⟩
  | add P Q hP hQ =>
    obtain ⟨G₁, H₁, h₁⟩ := hP
    obtain ⟨G₂, H₂, h₂⟩ := hQ
    refine ⟨G₁ + G₂, H₁ + H₂, ?_⟩
    simp only [map_add]
    linear_combination h₁ + h₂
  | mul_X P i hP =>
    obtain ⟨G, H, h⟩ := hP
    fin_cases i
    · refine ⟨G * X 0 + C (eval p P), H * X 0, ?_⟩
      simp only [Fin.zero_eta, map_mul, eval_X]
      linear_combination (X 0 : MvPolynomial (Fin 2) L) * h
    · refine ⟨G * X 1, H * X 1 + C (eval p P), ?_⟩
      simp only [Fin.mk_one, map_mul, eval_X]
      linear_combination (X 1 : MvPolynomial (Fin 2) L) * h

private theorem character_aeval_pair_eq_eval (y z : A) (χ : A →ₐ[L] L) (P : MvPolynomial (Fin 2) L) :
    χ (aeval ![y, z] P) = eval ![χ y, χ z] P := by
  rw [MvPolynomial.comp_aeval_apply]
  have h : (fun i => χ (![y, z] i)) = ![χ y, χ z] := by
    ext i
    fin_cases i <;> rfl
  rw [h]
  rfl

theorem pderiv_ne_zero_iff_local_divisibility (y z : A) (F : MvPolynomial (Fin 2) L)
    (hMinimal23 : ∀ G : MvPolynomial (Fin 2) L, aeval ![y, z] G = 0 → F ∣ G) (hF : aeval ![y, z] F = 0)
    (χ : A →ₐ[L] L) :
    eval ![χ y, χ z] (pderiv 1 F) ≠ 0 ↔ ∃ s ∈ (aeval (R := L) ![y, z]).range, χ s ≠ 0 ∧
      ∃ u ∈ (aeval (R := L) ![y, z]).range, s * (z - algebraMap L A (χ z)) = (y - algebraMap L A (χ y)) * u := by
  have hEvalAux3 : eval ![χ y, χ z] F = 0 := by rw [← character_aeval_pair_eq_eval, hF, map_zero]
  constructor
  · intro hd
    obtain ⟨G, H, hGH⟩ := exists_bivariate_point_decomposition F ![χ y, χ z]
    have hDerivative : eval ![χ y, χ z] (pderiv 1 F) = eval ![χ y, χ z] H := by
      rw [hGH]
      simp [Derivation.leibniz, pderiv_X]
    have h0 := congrArg (aeval (R := L) ![y, z]) hGH
    simp only [hF, hEvalAux3, map_add, map_mul, map_sub, aeval_X, aeval_C, map_zero, zero_add,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h0
    refine ⟨aeval ![y, z] H, ⟨H, rfl⟩, ?_, -aeval ![y, z] G, ⟨-G, map_neg _ _⟩, ?_⟩
    · rw [character_aeval_pair_eq_eval, ← hDerivative]
      exact hd
    · linear_combination -h0
  · rintro ⟨s, hsAux2, hs, u, huReal, hsu⟩ hd
    obtain ⟨S, hS⟩ := hsAux2
    obtain ⟨U, hU⟩ := huReal
    replace hS : aeval ![y, z] S = s := hS
    replace hU : aeval ![y, z] U = u := hU
    subst hS hU
    have hG : aeval ![y, z] (S * (X 1 - C (χ z)) - (X 0 - C (χ y)) * U) = 0 := by
      simp only [map_sub, map_mul, aeval_X, aeval_C, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination hsu
    obtain ⟨Q, hQ⟩ := hMinimal23 _ hG
    have h1 := congrArg (fun P => eval ![χ y, χ z] (pderiv 1 P)) hQ
    simp only [Derivation.leibniz, map_sub, map_mul, map_add, smul_eq_mul, pderiv_X, pderiv_C,
      eval_X, eval_C, hEvalAux3, hd] at h1
    rw [character_aeval_pair_eq_eval] at hs
    apply hs
    simpa using h1

end ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations.ComplexBranchEstimates.SmoothPointCriterion.PlaneDerivativeCriterion
