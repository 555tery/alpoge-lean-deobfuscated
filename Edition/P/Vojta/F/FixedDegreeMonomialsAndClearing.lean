/- Reading edition
Counts exponent vectors of fixed total degree and proves that cleared monomials satisfy
the bound 2g + 4 under the given polynomial and exponent bounds.
-/

import P.Vojta.G.GrowthIterateAndLiftBounds
import P.Vojta.S.SpecializationOfClearedSubstitutions
import P.Vojta.B.BoundedPolynomialSumProductRules
import P.Vojta.P.PolynomialCoefficientNormBounds

section

noncomputable section
namespace ArithmeticCore.V.Vojta.TransferCertificate
open MvPolynomial ArithmeticCore.V.QuotientAndDeterminantSizeBounds
    ArithmeticCore.V.QuotientAndDeterminantSizeBounds.AuxiliaryPolynomials2
open Size2.MonicRootAddMulBound (bounded_add2 bounded_mul26 bounded_mono92)
open ExplicitBoundsAndTwoVarietyInputs.HypersurfaceHeightBound (bounded_rename22 bounded_neg2)

namespace ClearedMonomialBounds

abbrev FixedDegreeExponent (σ : Type) (κ : ℕ) : Type := {b : σ →₀ ℕ // b.degree = κ}

instance {σ : Type} [Finite σ] (κ : ℕ) : Finite (FixedDegreeExponent σ κ) :=
    (Finsupp.finite_of_degree_eq κ).to_subtype

noncomputable instance {σ : Type} [Finite σ] (κ : ℕ) : Fintype (FixedDegreeExponent σ κ) :=
    Fintype.ofFinite _

theorem card_fixed_degree_exponent_le (σ : Type) [Fintype σ] (κ : ℕ) :
    Fintype.card (FixedDegreeExponent σ κ) ≤ (κ + 1) ^ Fintype.card σ := by
  classical
  have h := Fintype.card_le_of_injective
    (fun b : FixedDegreeExponent σ κ => fun s : σ =>
      (⟨b.1 s, Nat.lt_succ_of_le ((Finsupp.le_degree s b.1).trans_eq b.2)⟩ : Fin (κ + 1)))
    (fun b b' h => Subtype.ext (Finsupp.ext fun s => congrArg Fin.val (congrFun h s)))
  simpa [Fintype.card_fun, Fintype.card_fin] using h

theorem bounded_monomial_one2 {τ : Type} (s : τ →₀ ℕ) : Bounded2 s.degree (monomial s (1 : ℤ)) := by
  classical
  refine ⟨(totalDegree_monomial s one_ne_zero).trans_le (le_of_eq rfl), ?_⟩
  simpa [support_monomial] using Nat.one_le_two_pow

theorem bounded_X {τ : Type} (i : τ) : Bounded2 1 (X i : MvPolynomial τ ℤ) := by
  have h := bounded_monomial_one2 (Finsupp.single i 1)
  rw [Finsupp.degree_single] at h
  exact h

theorem bounded_sub {τ : Type} {g : ℕ} {P Q : MvPolynomial τ ℤ} (hP : Bounded2 g P)
    (hQ : Bounded2 g Q) :
    Bounded2 (g + 1) (P - Q) := by
  rw [sub_eq_add_neg]
  exact bounded_add2 hP (bounded_neg2 hQ)

theorem specialize_den_num_relation {γ α β σ μ : Type} (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ)
    (e : σ → α) (u : α) (a E g : ℕ) (mon : μ → σ →₀ ℕ) (hg : 1 ≤ g) (hden : Bounded2 g den)
    (hnum : ∀ l, Bounded2 g (num l)) (ha : a ≤ g) (hE : E ≤ g) (hMon : ∀ i, (mon i).degree ≤ g)
    (q : β ⊕ Bool ⊕ μ × μ) : Bounded2 (2 * g + 4) (clearedMonomial den num e u a E mon q) := by
  rcases q with l | b | ⟨b, i⟩
  · simp only [clearedMonomial]
    exact bounded_mono92 (by omega) (bounded_sub (bounded_mul26 (bounded_rename22 _ hden) (bounded_X _))
      (bounded_mono92 (by omega) (bounded_rename22 _ (hnum l))))
  · cases b
    · simp only [clearedMonomial]
      exact bounded_mono92 (by omega) (bounded_sub (bounded_mono92 (by omega : 1 ≤ 1 + g) (bounded_X _))
        (bounded_mul26 (bounded_X _) (bounded_rename22 _ hden)))
    · simp only [clearedMonomial]
      rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
      have hm := bounded_monomial_one2 ((Finsupp.single
          (Sum.inr (Sum.inl (Sum.inl u)) : γ ⊕ AuxiliaryRelationVar α β μ) a) +
        Finsupp.single (Sum.inr (Sum.inr (Sum.inl 1))) E)
      rw [map_add, Finsupp.degree_single, Finsupp.degree_single] at hm
      exact bounded_mono92 (by omega) (bounded_sub
          (bounded_mono92 (by omega : 1 ≤ 2 * g + 3) (bounded_X _))
        (bounded_mono92 (by omega : a + E ≤ 2 * g + 3) hm))
  · simp only [clearedMonomial]
    have h1 := bounded_mul26 (bounded_X (Sum.inr (Sum.inr (Sum.inr (Sum.inl b))) :
        γ ⊕ AuxiliaryRelationVar α β μ))
      (bounded_rename22 (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e) (bounded_monomial_one2 (mon i)))
    have h2 := bounded_mul26 (bounded_X (Sum.inr (Sum.inr (Sum.inl 3)) : γ ⊕ AuxiliaryRelationVar α β μ))
      (bounded_X (Sum.inr (Sum.inr (Sum.inr (Sum.inr (b, i, false)))) : γ ⊕ AuxiliaryRelationVar α β μ))
    have h3 := bounded_add2 (bounded_mono92 (by have := hMon i; omega : 1 + (mon i).degree ≤ g + 1) h1)
      (bounded_mono92 (by omega : 1 + 1 ≤ g + 1) h2)
    exact bounded_mono92 (by omega) (bounded_sub
        (bounded_mono92 (by omega : 1 ≤ g + 1 + 1) (bounded_X _)) h3)

section OrderedLevels
variable {G : ℕ → ℕ} {b i j x y : ℕ}

end OrderedLevels

end ClearedMonomialBounds

end ArithmeticCore.V.Vojta.TransferCertificate
