/- Reading edition
Formulates a reduction of algebraic size arithmetic to elementary operations, bounded
monic relations for scaled elements and characteristic polynomial bounds for sums and
products of roots.
-/

module
public import P.Vojta.A.AlgebraicSizeEstimateAssembly

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.Size2
open MvPolynomial

def ElementaryAlgebraicSizeBounds : Prop := ∀ {τ K : Type} [Field K] (y : τ → K) (g : ℕ) (a : K),
  (AlgOfSize2 g y a → AlgOfSize2 g y (-a) ∧ AlgOfSize2 (2 * g) y a⁻¹) ∧ (∀ i, AlgOfSize2 1 y (y i)) ∧
    ∀ m : ℤ, m.natAbs ≤ 2 ^ g → AlgOfSize2 (g + 1) y (m : K)

def ScaledMonicRelationBound : Prop := ∀ (E : IndependentParameterField) (g : ℕ) (a : E.K), AlgOfSize2 g E.y a →
  ∃ (c : MvPolynomial E.τ ℤ) (W : Polynomial (MvPolynomial E.τ ℤ)), Bounded2 g c ∧ aeval E.y c ≠ 0 ∧ W.Monic ∧
    UnivariateCoefficientBound (g * g) W ∧ W.eval₂ (aeval E.y).toRingHom (aeval E.y c * a) = 0

def CharacteristicPolynomialBound : Prop := ∀ {τ ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι (MvPolynomial τ ℤ)) (s : ℕ),
  (∀ i j, Bounded2 s (M i j)) → UnivariateCoefficientBound ((Fintype.card ι + s + 1) ^ 2) M.charpoly

def MonicRootAddMulBound : Prop := ∀ {τ K : Type} [Field K] (y : τ → K) (n : ℕ) (V W : Polynomial (MvPolynomial τ ℤ))
  (α β : K), V.Monic → W.Monic → UnivariateCoefficientBound n V → UnivariateCoefficientBound n W → V.eval₂ (aeval y).toRingHom α = 0 →
    W.eval₂ (aeval y).toRingHom β = 0 → ∃ (N : ℕ) (S P : Matrix (Fin N) (Fin N) (MvPolynomial τ ℤ)), N ≤ n ^ 2 ∧
      (∀ i j, Bounded2 (2 * n) (S i j) ∧ Bounded2 (2 * n) (P i j)) ∧
      S.charpoly.eval₂ (aeval y).toRingHom (α + β) = 0 ∧ P.charpoly.eval₂ (aeval y).toRingHom (α * β) = 0

def AlgOfSizeFromScaledMonicRelation : Prop := ∀ {τ K : Type} [Field K] (y : τ → K) (s : ℕ) (c : MvPolynomial τ ℤ)
  (W : Polynomial (MvPolynomial τ ℤ)) (x : K), Bounded2 s c → aeval y c ≠ 0 → W.Monic → UnivariateCoefficientBound s W →
    W.eval₂ (aeval y).toRingHom (aeval y c * x) = 0 → AlgOfSize2 ((s + 2) ^ 2) y x

def AlgebraicSizeArithmeticStep : Prop :=
  ElementaryAlgebraicSizeBounds → ScaledMonicRelationBound → CharacteristicPolynomialBound → MonicRootAddMulBound →
      AlgOfSizeFromScaledMonicRelation → ArithmeticBoundsOfLift

end ArithmeticCore.V.Vojta.Size2
