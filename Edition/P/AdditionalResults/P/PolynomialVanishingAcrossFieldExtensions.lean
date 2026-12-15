/- Reading edition
Shows that a polynomial vanishing on all common zeros over an algebraically closed
extension vanishes on every common zero over any field extension.
-/

import P.AdditionalResults.H.HomogeneousZeroLocusIrreducibility

namespace AbelianSetting2

namespace HomogeneousGenericPoints

open MvPolynomial

theorem aeval_eq_zero_of_vanishes_on_algClosed_zeros {k E L : Type} [Field k] [Field E] [IsAlgClosed E] [Algebra k E] [Field L]
    [Algebra k L] {N : ℕ} (S : Set (MvPolynomial (Fin N) k)) (x : Fin N → L) (hx : ∀ s ∈ S, aeval x s = 0)
    (a : MvPolynomial (Fin N) k) (ha : ∀ y : Fin N → E, (∀ s ∈ S, aeval y s = 0) → aeval y a = 0) :
    aeval x a = 0 := by
  classical
  by_contra hxa
  set σ := Fin N ⊕ Unit
  let φ : MvPolynomial σ k →ₐ[k] L := aeval (Sum.elim x fun _ => (aeval x a)⁻¹)
  let I : Ideal (MvPolynomial σ k) :=
    Ideal.span ((rename Sum.inl '' S) ∪ {rename Sum.inl a * X (Sum.inr ()) - 1})
  have hILeKer : I ≤ RingHom.ker φ := by
    rw [Ideal.span_le]
    rintro p (⟨s, hs, rfl⟩ | hp)
    · simp [φ, aeval_rename, Function.comp_def, hx s hs]
    · rw [Set.mem_singleton_iff] at hp
      subst hp
      simp [φ, aeval_rename, Function.comp_def, hxa]
  have hI : I ≠ ⊤ := by
    intro h
    have h1 : (1 : MvPolynomial σ k) ∈ RingHom.ker φ := hILeKer (h ▸ Submodule.mem_top)
    simp at h1
  obtain ⟨weights5, hM, hIM⟩ := Ideal.exists_le_maximal I hI
  letI : Field (MvPolynomial σ k ⧸ weights5) := Ideal.Quotient.field weights5
  haveI : Algebra.FiniteType k (MvPolynomial σ k ⧸ weights5) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k weights5)
      (Ideal.Quotient.mkₐ_surjective k weights5)
  haveI : Module.Finite k (MvPolynomial σ k ⧸ weights5) :=
    finite_of_finite_type_of_isJacobsonRing k _
  haveI : Algebra.IsAlgebraic k (MvPolynomial σ k ⧸ weights5) := inferInstance
  let ψ : MvPolynomial σ k →ₐ[k] E :=
    (IsAlgClosed.lift (R := k) (S := MvPolynomial σ k ⧸ weights5) (M := E)).comp (Ideal.Quotient.mkₐ k weights5)
  have hψ : ∀ p ∈ weights5, ψ p = 0 := fun p hp => by
    simp [ψ, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.mpr hp]
  have hAux31 : ∀ p ∈ I, ψ p = 0 := fun p hp => hψ p (hIM hp)
  have hPsiSpec2 : ψ = aeval (ψ ∘ X) := aeval_unique ψ
  let y : Fin N → E := fun i => ψ (X (Sum.inl i))
  have hy : ∀ p : MvPolynomial (Fin N) k, aeval y p = ψ (rename Sum.inl p) := fun p => by
    rw [hPsiSpec2, aeval_rename]; rfl
  have hyS : ∀ s ∈ S, aeval y s = 0 := fun s hs => by
    rw [hy]; exact hAux31 _ (Ideal.subset_span (Or.inl ⟨s, hs, rfl⟩))
  have h0 := hAux31 (rename Sum.inl a * X (Sum.inr ()) - 1)
    (Ideal.subset_span (Or.inr (Set.mem_singleton _)))
  rw [map_sub, map_mul, map_one, ← hy, ha y hyS, zero_mul, zero_sub] at h0
  exact one_ne_zero (neg_eq_zero.mp h0)

end HomogeneousGenericPoints

end AbelianSetting2
