/- Reading edition
Shows that a minimal polynomial has as many distinct roots as its degree and transfers
valuation and separation conditions from Galois conjugates to all roots.
-/

import P.Arithmetic.G.GaloisInvariantValuationSubrings

namespace ArithmeticCore.ImportedLogarithmicSpecialAck.LogDifferentialLattice

variable {K E : Type} [Field K] [Field E] [Algebra K E]

theorem minpoly_roots_card_and_separation [DecidableEq E] [FiniteDimensional K E] [IsGalois K E]
    (O : ValuationSubring E) (hσ : ∀ (σ : E ≃ₐ[K] E) x, σ x ∈ O ↔ x ∈ O)
    {γ : E} (hsep : ∀ σ : E ≃ₐ[K] E, σ γ = γ ∨ O.valuation (σ γ - γ) = O.valuation γ) :
    ((minpoly K γ).aroots E).toFinset.card = (minpoly K γ).natDegree ∧
      (∀ r ∈ ((minpoly K γ).aroots E).toFinset, ∃ σ : E ≃ₐ[K] E, σ γ = r) ∧
      (∀ r ∈ ((minpoly K γ).aroots E).toFinset, O.valuation r = O.valuation γ) ∧
      ∀ r ∈ ((minpoly K γ).aroots E).toFinset, ∀ r' ∈ ((minpoly K γ).aroots E).toFinset, r ≠ r' →
        O.valuation (r - r') = O.valuation γ := by
  have halg : IsAlgebraic K γ := (Algebra.IsIntegral.isIntegral γ).isAlgebraic
  have hsplit : Polynomial.Splits ((minpoly K γ).map (algebraMap K E)) :=
    Normal.splits inferInstance γ
  have hMinpolyMapSeparable : ((minpoly K γ).map (algebraMap K E)).Separable :=
    Polynomial.Separable.map (Algebra.IsSeparable.isSeparable K γ)
  have hconj : ∀ r ∈ ((minpoly K γ).aroots E).toFinset, ∃ σ : E ≃ₐ[K] E, σ γ = r := by
    intro r hr
    rw [Multiset.mem_toFinset, Polynomial.mem_aroots] at hr
    exact minpoly.exists_algEquiv_of_root' halg hr.2
  refine ⟨?_, hconj, fun r hr => ?_, fun r hr r' hr' hNonzero => ?_⟩
  · rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hMinpolyMapSeparable),
      Polynomial.splits_iff_card_roots.mp hsplit, Polynomial.natDegree_map]
  · obtain ⟨σ, rfl⟩ := hconj r hr
    exact valuation_eq_of_preserves_subring O σ (hσ σ) γ
  · obtain ⟨σ, rfl⟩ := hconj r hr
    obtain ⟨τ, rfl⟩ := hconj r' hr'
    have h : σ γ - τ γ = τ (τ.symm (σ γ) - γ) := by rw [map_sub, AlgEquiv.apply_symm_apply]
    rw [h, valuation_eq_of_preserves_subring O τ (hσ τ)]
    rcases hsep (σ.trans τ.symm) with h' | h'
    · rw [AlgEquiv.trans_apply] at h'
      exact absurd (τ.symm.injective (h'.trans (τ.symm_apply_apply γ).symm)) hNonzero
    · rwa [AlgEquiv.trans_apply] at h'

end ArithmeticCore.ImportedLogarithmicSpecialAck.LogDifferentialLattice
