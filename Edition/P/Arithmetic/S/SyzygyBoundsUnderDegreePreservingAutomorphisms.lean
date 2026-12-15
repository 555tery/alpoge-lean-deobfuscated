/- Reading edition
Shows that solution degree bounds for a polynomial matrix descend from its image under an
algebra automorphism preserving total degree, via compatibility of matrix–vector products.
-/

module
public import P.Arithmetic.Q.QuantitativeSyzygyAndIdealMembershipStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.Specialization12

open MvPolynomial Matrix

private theorem mulVec_map_algEquiv_apply {k σ μ ι : Type} [Field k] [Fintype ι]
    (φ : MvPolynomial σ k ≃ₐ[k] MvPolynomial σ k) (B : Matrix μ ι (MvPolynomial σ k))
    (x : ι → MvPolynomial σ k) (m : μ) : (B.map φ *ᵥ fun i => φ (x i)) m = φ ((B *ᵥ x) m) := by
  simp [Matrix.mulVec, dotProduct, map_sum]

theorem SyzygyDegreeBound2.of_degree_preserving_equiv {k σ μ ι : Type} [Field k] [Fintype ι] {A : Matrix μ ι (MvPolynomial σ k)} {β : ℕ}
    (ψ : MvPolynomial σ k ≃ₐ[k] MvPolynomial σ k) (hψ : ∀ Q, (ψ Q).totalDegree = Q.totalDegree)
    (h : SyzygyDegreeBound2 (A.map ψ) β) : SyzygyDegreeBound2 A β := by
  have hsymm : ∀ Q, (ψ.symm Q).totalDegree = Q.totalDegree := fun Q => by
    simpa using (hψ (ψ.symm Q)).symm
  have hInvSmul : (A.map ψ).map ψ.symm = A := by
    ext i j
    simp
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun x hx => ?_, fun x e he => ?_⟩
  · have hx' : A.map ψ *ᵥ (fun i => ψ (x i)) = 0 := by
      funext m
      rw [mulVec_map_algEquiv_apply, hx]
      simp
    have hWeightPreserved : ∀ v ∈ Submodule.span (MvPolynomial σ k)
        {v | A.map ψ *ᵥ v = 0 ∧ ∀ i, (v i).totalDegree ≤ β},
        (fun i => ψ.symm (v i)) ∈
          Submodule.span (MvPolynomial σ k) {v | A *ᵥ v = 0 ∧ ∀ i, (v i).totalDegree ≤ β} := by
      intro v hvSpan
      induction hvSpan using Submodule.span_induction with
      | mem v hvSpan =>
        obtain ⟨hv1, hVSpec3⟩ := hvSpan
        apply Submodule.subset_span
        refine ⟨?_, fun i => (hsymm _).trans_le (hVSpec3 i)⟩
        funext m
        rw [← hInvSmul, mulVec_map_algEquiv_apply, hv1]
        simp
      | zero =>
        convert Submodule.zero_mem _ using 1
        funext i
        simp
      | add v w _ _ hvSpan hw =>
        convert Submodule.add_mem _ hvSpan hw using 1
        funext i
        simp
      | smul a v _ hvSpan =>
        convert Submodule.smul_mem _ (ψ.symm a) hvSpan using 1
        funext i
        simp
    simpa using hWeightPreserved _ (h1 _ hx')
  · have heBound2 : ∀ m, ((A.map ψ *ᵥ fun i => ψ (x i)) m).totalDegree ≤ e := by
      intro m
      rw [mulVec_map_algEquiv_apply, hψ]
      exact he m
    obtain ⟨x', hxPrimeScale, hXBound7⟩ := h2 _ e heBound2
    refine ⟨fun i => ψ.symm (x' i), ?_, fun i => (hsymm _).trans_le (hXBound7 i)⟩
    funext m
    conv_lhs => rw [← hInvSmul]
    rw [mulVec_map_algEquiv_apply, hxPrimeScale, mulVec_map_algEquiv_apply]
    simp

end ArithmeticCore.Specialization12
