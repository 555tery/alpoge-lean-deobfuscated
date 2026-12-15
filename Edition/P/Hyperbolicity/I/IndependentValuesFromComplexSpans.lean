/- Reading edition
Uses linear evaluation and compatibility of complexification with scalar operations to
extract independent values from a finite generating set when evaluation is injective on
its span.
-/

import P.Hyperbolicity.P.ProjectiveHyperbolicityAndValuativeForms

noncomputable section

open MvPolynomial

namespace ArithmeticCore.Hyperbolic2.WeightedBoundDescent

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

def fractionValueLinearMap (ξ : Fin n → K) (t : K) : Polynomial (MvPolynomial (Fin n) k) →ₗ[k] K where
  toFun := evalPolynomialAtParams ξ t
  map_add' S S' := by simp [evalPolynomialAtParams, Polynomial.eval₂_add]
  map_smul' a S := by
    rw [← algebraMap_smul (MvPolynomial (Fin n) k) a S]
    simp [evalPolynomialAtParams, Algebra.smul_def]

theorem fractionValueLinearMap_apply (ξ : Fin n → K) (t : K) (S : Polynomial (MvPolynomial (Fin n) k)) :
    fractionValueLinearMap ξ t S = evalPolynomialAtParams ξ t S := rfl

variable [Algebra k ℂ]

omit [Field K] [Algebra k K] in
theorem complexifyPolynomial_add (S S' : Polynomial (MvPolynomial (Fin n) k)) :
    complexifyPolynomial (S + S') = complexifyPolynomial S + complexifyPolynomial S' := by
  simp [complexifyPolynomial]

omit [Field K] [Algebra k K] in
theorem complexifyPolynomial_smul (a : k) (S : Polynomial (MvPolynomial (Fin n) k)) :
    complexifyPolynomial (a • S) = algebraMap k ℂ a • complexifyPolynomial S := by
  ext q α
  simp [complexifyPolynomial, Polynomial.coeff_map, coeff_map, Algebra.smul_def]

omit [Field K] [Algebra k K] in
theorem nested_constant_mul_eq_smul (c : ℂ) (Q : Polynomial (MvPolynomial (Fin n) ℂ)) :
    Polynomial.C (MvPolynomial.C c) * Q = c • Q := by
  ext q α
  simp

theorem representativeOrZero {r : ℕ} (ξ : Fin n → K) (t : K) (A : Set (Polynomial (MvPolynomial (Fin n) k)))
    (hA : A.Finite) (hinj : ∀ Q ∈ Submodule.span k A, evalPolynomialAtParams ξ t Q = 0 → Q = 0)
    (S : Fin r → Polynomial (MvPolynomial (Fin n) ℂ))
    (hS : LinearIndependent ℂ S) (hSpan : ∀ i, S i ∈ Submodule.span ℂ (complexifyPolynomial '' A)) :
    ∃ s : Fin r → K, LinearIndependent k s ∧ ∀ a, ∃ F ∈ A, s a = evalPolynomialAtParams ξ t F := by
  classical
  obtain ⟨T, hT4, hSpan6, hLinearIndependent⟩ := exists_linearIndependent k A
  have : Fintype T := (hA.subset hT4).fintype
  have hcx : ∀ F ∈ Submodule.span k T,
      complexifyPolynomial F ∈ Submodule.span ℂ
        (Set.range fun x : T => complexifyPolynomial (x : Polynomial (MvPolynomial (Fin n) k))) := by
    intro F hF
    induction hF using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩
    | zero => simp [complexifyPolynomial]
    | add x y _ _ hx hy => rw [complexifyPolynomial_add]; exact add_mem hx hy
    | smul a x _ hx => rw [complexifyPolynomial_smul]; exact Submodule.smul_mem _ _ hx
  have hle : Submodule.span ℂ (Set.range S) ≤
      Submodule.span ℂ
        (Set.range fun x : T => complexifyPolynomial (x : Polynomial (MvPolynomial (Fin n) k))) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine Submodule.span_le.2 ?_ (hSpan i)
    rintro _ ⟨F, hF, rfl⟩
    exact hcx F (hSpan6 ▸ Submodule.subset_span hF)
  have hr : r ≤ Fintype.card T := by
    have h1 := finrank_span_eq_card hS
    have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun x : T =>
        complexifyPolynomial (x : Polynomial (MvPolynomial (Fin n) k)))) :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
    have h2 := Submodule.finrank_mono hle
    have h3 := finrank_range_le_card (R := ℂ)
      fun x : T => complexifyPolynomial (x : Polynomial (MvPolynomial (Fin n) k))
    simp only [Fintype.card_fin] at h1
    rw [Set.finrank] at h3
    omega
  have hli : LinearIndependent k
      (fractionValueLinearMap ξ t ∘ (Subtype.val : T → Polynomial (MvPolynomial (Fin n) k))) := by
    refine hLinearIndependent.map ?_
    rw [Submodule.disjoint_def]
    intro Q hQ hKer
    rw [Subtype.range_coe, hSpan6] at hQ
    exact hinj Q hQ hKer
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin r) (β := T) (by simpa using hr)
  exact ⟨fun a => evalPolynomialAtParams ξ t (e a : Polynomial (MvPolynomial (Fin n) k)), hli.comp e e.injective,
    fun a => ⟨e a, hT4 (e a).2, rfl⟩⟩

end ArithmeticCore.Hyperbolic2.WeightedBoundDescent
