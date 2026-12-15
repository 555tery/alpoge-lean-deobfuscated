/- Reading edition
Uses Fourier inversion to prove evenness and determinant support for principal parts, then
constructs a realizing function under a submodule membership condition.
-/

module
public import P.Consequences.R.RationalPrincipalPartRealizationPart2

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

private theorem det_neg_fin_two (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : (-X).det = X.det := by
  rw [Matrix.det_neg]
  simp

private theorem modular_s_smul_twice (τ : ℍ) : ModularGroup.S • (ModularGroup.S • τ) = τ := by
  have hS : ModularGroup.S * ModularGroup.S = -1 := Subtype.ext <| by
    rw [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.S_mul_S_eq, Matrix.SpecialLinearGroup.coe_neg,
      Matrix.SpecialLinearGroup.coe_one]
  rw [← mul_smul, hS, ModularGroup.SL_neg_smul, one_smul]

theorem IsWeightZeroMatrixForm.even_of_fourier_inversion (hL : MatrixFourierIdentities) {F : Matrix (Fin 2)
    (Fin 2) (ZMod p) → ℍ → ℂ} (hF : IsWeightZeroMatrixForm F)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) (τ : ℍ) : F (-X) τ = F X τ := by
  symm
  calc F X τ = F X (ModularGroup.S • (ModularGroup.S • τ)) := by rw [modular_s_smul_twice]
    _ = ((p : ℂ) ^ 4)⁻¹ * ∑ Y, ∑ Z,
          ZMod.stdAddChar (traceAdjugatePairing X Y) * ZMod.stdAddChar (traceAdjugatePairing Y Z) * F Z τ := by
        simp only [hF.2, matrixFourierTransform, Finset.mul_sum]
        refine Finset.sum_congr rfl fun Y _ => Finset.sum_congr rfl fun Z _ => ?_
        ring
    _ = F (-X) τ := (hL p).1 (fun Z => F Z τ) X

theorem HasMatrixPrincipalPart.even_and_det_support (hL : MatrixFourierIdentities) {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ}
    {P : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ} (hF : IsWeightZeroMatrixForm F) (hP : HasMatrixPrincipalPart F P) :
    (∀ m X, P (m, -X) = P (m, X)) ∧ ∀ m X, P (m, X) ≠ 0 → (m : ZMod p) = X.det := by
  obtain ⟨A, c, hc, hPc⟩ := hP
  have hneg : ∀ X, F (-X) = F X := fun X => funext fun τ => hF.even_of_fourier_inversion hL X τ
  have hc' : HasMatrixLaurentExpansion F A (fun m X => c m (-X)) := by
    intro X
    obtain ⟨h1, h2, h3⟩ := hc (-X)
    refine ⟨by simpa only [hneg] using h1, h2, fun m hm => h3 m ?_⟩
    rwa [det_neg_fin_two]
  have hcc := hc.coeffs_unique hc'
  refine ⟨fun m X => ?_, fun m X hIff => ?_⟩
  · have h := congrFun (congrFun hcc (-(m : ℤ))) X
    exact_mod_cast (hPc m (-X)).symm.trans (h.symm.trans (hPc m X))
  · have hNonzero : c (-(m : ℤ)) X ≠ 0 := by
      rw [hPc]
      exact_mod_cast hIff
    by_contra h
    refine hNonzero ((hc X).2.2 _ ?_)
    push_cast
    exact fun h' => h (neg_injective h')

private theorem relation_pair_sum_eq_zero {R : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ}
    (hR : R ∈ matrixIndexRelationSpan p) {m : ℕ} {X : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hm : (m : ZMod p) = X.det) : R (m, X) + R (m, -X) = 0 := by
  let l : (ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ) →ₗ[ℚ] ℚ :=
    Finsupp.lapply (m, X) + Finsupp.lapply (m, -X)
  suffices h : matrixIndexRelationSpan p ≤ LinearMap.ker l from LinearMap.mem_ker.1 (h hR)
  refine Submodule.span_le.2 ?_
  rintro _ (⟨m', X', hm', rfl⟩ | ⟨m', X', rfl⟩)
  · simp only [SetLike.mem_coe, LinearMap.mem_ker, l, LinearMap.add_apply, Finsupp.lapply_apply,
      Finsupp.single_apply, Prod.mk.injEq]
    have h1 : ¬(m' = m ∧ X' = X) := by
      rintro ⟨rfl, rfl⟩
      exact hm' hm
    have h2 : ¬(m' = m ∧ X' = -X) := by
      rintro ⟨rfl, rfl⟩
      exact hm' (hm.trans (det_neg_fin_two X).symm)
    simp [h1, h2]
  · simp only [SetLike.mem_coe, LinearMap.mem_ker, l, LinearMap.add_apply, Finsupp.lapply_apply,
      Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply, Prod.mk.injEq, neg_eq_iff_eq_neg, neg_neg]
    ring

theorem exists_realization_of_even_det_support (hL : MatrixFourierIdentities) {P : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ}
    (heven : ∀ m X, P (m, -X) = P (m, X)) (hEq2 : ∀ m X, P (m, X) ≠ 0 → (m : ZMod p) = X.det)
    (hP : P ∈ matrixPrincipalPartSpan p ⊔ matrixIndexRelationSpan p) :
    ∃ F, IsBoundedDenominatorMatrixForm F ∧ HasMatrixPrincipalPart F P := by
  obtain ⟨Q, hQ, R, hR, rfl⟩ := Submodule.mem_sup.1 hP
  obtain ⟨F, hF, hNondegFQ⟩ := mem_principal_part_space_iff.1 hQ
  obtain ⟨hQe, hDenPos⟩ := hNondegFQ.even_and_det_support hL hF.1
  have hBezout2 : ∀ m X, R (m, -X) = R (m, X) := fun m X => by
    have h := heven m X
    rw [Finsupp.add_apply, Finsupp.add_apply, hQe] at h
    exact add_left_cancel h
  have hWeighted2 : ∀ m X, R (m, X) ≠ 0 → (m : ZMod p) = X.det := fun m X h => by
    by_cases hq : Q (m, X) = 0
    · exact hEq2 m X (by rwa [Finsupp.add_apply, hq, zero_add])
    · exact hDenPos m X hq
  have hRBound : R = 0 := by
    refine Finsupp.ext fun ⟨m, X⟩ => ?_
    rw [Finsupp.coe_zero, Pi.zero_apply]
    by_contra h
    have h2 := relation_pair_sum_eq_zero hR (hWeighted2 m X h)
    rw [hBezout2] at h2
    exact h (add_self_eq_zero.1 h2)
  subst hRBound
  exact ⟨F, hF, by rwa [add_zero]⟩

end ArithmeticResults
