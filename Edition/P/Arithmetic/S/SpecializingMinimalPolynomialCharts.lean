/- Reading edition
Defines evaluation of parametrized polynomials, a monic minimal polynomial condition
compatible with every specialization of an algebraic parameter, and ring maps into
localized quotients serving as coordinate charts.
-/

module
public import P.Arithmetic.E.EffectivePolynomialAlgebraFramework

@[expose] public section

noncomputable section
namespace ArithmeticCore.Specialization12.SpecializationChart
open MvPolynomial ArithmeticCore.V.Vojta

def evalAtParameters {K σ : Type} [CommRing K] (ζ : K) (t : σ → K) (x : K)
    (H : Polynomial (MvPolynomial (Option σ) ℤ)) : K :=
  H.eval₂ (aeval fun o : Option σ => o.elim ζ t).toRingHom x

abbrev spec {σ : Type} (k : Type) [CommRing k] (ω : k) : MvPolynomial (Option σ) ℤ →+* MvPolynomial σ k :=
  (aeval fun o : Option σ => o.elim (C ω) (X : σ → MvPolynomial σ k)).toRingHom

def PreservesIntegerPolynomialRoots {K k : Type} [CommRing K] [CommRing k] (ζ : K) (ω : k) : Prop :=
  ∀ r : Polynomial ℤ, Polynomial.aeval ζ r = 0 → Polynomial.aeval ω r = 0

def IsSpecializingMinimalPoly {K σ : Type} [CommRing K] (ζ : K) (t : σ → K) (x : K)
    (W : Polynomial (MvPolynomial (Option σ) ℤ)) : Prop :=
  W.Monic ∧ 0 < W.natDegree ∧ evalAtParameters ζ t x W = 0 ∧
    ∀ R : Polynomial (MvPolynomial (Option σ) ℤ), R.natDegree < W.natDegree → evalAtParameters ζ t x R = 0 →
      ∀ (k : Type) [Field k] (ω : k), PreservesIntegerPolynomialRoots ζ ω → R.map (spec k ω) = 0

section Loc
variable {k σ : Type} [Field k]

abbrev LocalizedQuotient2 (W : Polynomial (MvPolynomial σ k)) (den : MvPolynomial σ k) : Type :=
  Localization.Away (Ideal.Quotient.mk (Ideal.span {W}) (Polynomial.C den))

abbrev toLocalizedQuotient3 (W : Polynomial (MvPolynomial σ k)) (den : MvPolynomial σ k) :
    Polynomial (MvPolynomial σ k) →+* LocalizedQuotient2 W den :=
  (algebraMap (Polynomial (MvPolynomial σ k) ⧸ Ideal.span {W}) (LocalizedQuotient2 W den)).comp (Ideal.Quotient.mk _)

def chartHom {ι : Type} (W : Polynomial (MvPolynomial σ k)) (den : MvPolynomial σ k)
    (num : ι → Polynomial (MvPolynomial σ k)) : MvPolynomial ι k →+* LocalizedQuotient2 W den :=
  eval₂Hom ((toLocalizedQuotient3 W den).comp (Polynomial.C.comp C)) fun l =>
    toLocalizedQuotient3 W den (num l) * IsLocalization.Away.invSelf (Ideal.Quotient.mk (Ideal.span {W}) (Polynomial.C den))

structure ChartCompatibility {ι : Type} (J : Ideal (MvPolynomial ι k)) (base : σ → MvPolynomial ι k) (P : MvPolynomial ι k)
    (den : MvPolynomial σ k) (num : ι → Polynomial (MvPolynomial σ k)) (W : Polynomial (MvPolynomial σ k)) :
    Prop where
  evalMem : W.eval₂ (aeval base).toRingHom P ∈ J
  relMem : ∀ l, aeval base den * X l - (num l).eval₂ (aeval base).toRingHom P ∈ J
  vanish : ∀ F ∈ J, chartHom W den num F = 0
  baseEq2 : ∀ j, chartHom W den num (base j) = toLocalizedQuotient3 W den (Polynomial.C (X j))
  genEq2 : chartHom W den num P = toLocalizedQuotient3 W den Polynomial.X

end Loc
end ArithmeticCore.Specialization12.SpecializationChart
