/- Reading edition
Defines integral dependence over an ideal using monic polynomials with coefficients in
Jⁿ⁻ⁱ. It states that such elements are radical, and that generators span the unit ideal
after inverting a suitable element.
-/

module
public import Mathlib

@[expose] public section

namespace ArithmeticCore.AbelianHeights2.Growth4

def integralOverIdeal {A : Type*} [CommRing A] (J : Ideal A) (x : A) : Prop :=
  ∃ p : Polynomial A, p.Monic ∧ (∀ i, p.coeff i ∈ J ^ (p.natDegree - i)) ∧ p.eval x = 0

def integralOverIdealRadicalStatement : Prop :=
  ∀ (A : Type) [CommRing A] (J : Ideal A) (x : A), integralOverIdeal J x → x ∈ J.radical

def localizationSpanTopOfRadicalStatement : Prop :=
  ∀ (A : Type) [CommRing A] {ι φ σ : Type} (θ : ι → A) (W : φ → A) (χ : σ → A) (e : ℕ)
    (ch : A), ch ∈ Ideal.span (Set.range χ) → (∀ s, χ s ∈ Ideal.span (Set.range θ)) →
    (∀ s a, χ s * θ a ^ e ∈ (Ideal.span (Set.range W)).radical) →
    Ideal.span (Set.range fun f => algebraMap A (Localization.Away ch) (W f)) = ⊤

def localizationSpanTopOfIntegralStatement : Prop :=
  ∀ (A : Type) [CommRing A] {ι φ σ : Type} (θ : ι → A) (W : φ → A) (χ : σ → A) (e : ℕ)
    (ch : A), ch ∈ Ideal.span (Set.range χ) → (∀ s, χ s ∈ Ideal.span (Set.range θ)) →
    (∀ s a, integralOverIdeal (Ideal.span (Set.range W)) (χ s * θ a ^ e)) →
    Ideal.span (Set.range fun f => algebraMap A (Localization.Away ch) (W f)) = ⊤

end ArithmeticCore.AbelianHeights2.Growth4
