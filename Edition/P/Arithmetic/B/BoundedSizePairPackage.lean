/- Reading edition
Defines the algebraically independent sub-tuple of a pair as generator data and a
structure recording size bounds for coordinates, ratios, units, Jacobians, form values,
sections and quotients.
-/

module
public import P.Arithmetic.E.EffectiveHeightBoundFramework

@[expose] public section

noncomputable section
namespace ArithmeticCore.EffectiveHeights.GaussianChartsFromTransfer
open StatementData NumberField MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticCore.V.AbcCriteria

def coordinateParameterField (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (h : AlgebraicIndependent ℚ (P.x ∘ T)) :
    IndependentParameterField where
  K := P.K
  τ := Fin P.n
  y := P.x ∘ T
  indep := h

structure Sized2 (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (g₁ m k : ℕ) {t N : ℕ} (u : Fin t → P.K)
    (f : Fin N → P.K) : Prop where
  card : P.n + P.M + 2 * t + t ^ P.n + 2 ≤ g₁
  coord : ∀ b, AlgOfSize2 g₁ (P.x ∘ T) (P.x b) ∧ AlgOfSize2 g₁ (P.x ∘ T) (P.x b)⁻¹
  ratio : ∀ i b, AlgOfSize2 g₁ (P.x ∘ T) (P.x i / P.x b)
  unit : ∀ l, AlgOfSize2 g₁ (P.x ∘ T) (u l) ∧ AlgOfSize2 g₁ (P.x ∘ T) (u l)⁻¹
  jac : ∀ I I' : Fin P.n → Fin t, AlgOfSize2 g₁ (P.x ∘ T) (P.logJacobian2 (u ∘ I)) ∧
    AlgOfSize2 g₁ (P.x ∘ T) (P.logJacobian2 (u ∘ I))⁻¹ ∧
    AlgOfSize2 g₁ (P.x ∘ T) (P.logJacobian2 (u ∘ I') / P.logJacobian2 (u ∘ I))
  form : ∀ j b, AlgOfSize2 g₁ (P.x ∘ T) (aeval (fun i => P.x i / P.x b) (P.g j)) ∧
    AlgOfSize2 g₁ (P.x ∘ T) (aeval (fun i => P.x i / P.x b) (P.g j))⁻¹
  sec : ∀ i, AlgOfSize2 g₁ (P.x ∘ T) (f i) ∧ AlgOfSize2 g₁ (P.x ∘ T) (f i)⁻¹
  quot : ∀ (I : Fin P.n → Fin t) b i,
    AlgOfSize2 g₁ (P.x ∘ T) (P.x b ^ k * P.logJacobian2 (u ∘ I) ^ m / f i)

end ArithmeticCore.EffectiveHeights.GaussianChartsFromTransfer
