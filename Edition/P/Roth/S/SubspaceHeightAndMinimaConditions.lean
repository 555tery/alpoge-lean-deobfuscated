/- Reading edition
Packages scalar invariance of heights and approximation expressions, positivity properties
for nonzero vectors, and positivity and monotonicity conditions for successive minima.
-/

module
public import P.Roth.S.SubspaceMinimaAndWedgeRigidity

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField Matrix

def HeightAndSuccessiveMinimaProperties : Prop :=
  (∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (x : Fin n → K) (μ : K), μ ≠ 0 →
      absoluteLogProjectiveHeight (μ • x) = absoluteLogProjectiveHeight x) ∧
  (∀ (K : Type) [Field K] [NumberField K] (n R : ℕ) (L : Fin R → Fin n → K)
      (T : Finset (FinitePlace K)) (archIndex : InfinitePlace K → Fin n → Fin R)
      (finiteIndex3 : FinitePlace K → Fin n → Fin R) (x : Fin n → K) (μ : K), μ ≠ 0 →
      lhs L T archIndex finiteIndex3 (μ • x) = lhs L T archIndex finiteIndex3 x) ∧
  (∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (x : Fin n → K), x ≠ 0 →
      0 < relativeMultiplicativeHeight x ∧ 0 ≤ absoluteLogProjectiveHeight x) ∧
  (∀ (K : Type) [Field K] [NumberField K] (m n : ℕ) (x : Fin n → K) (e : Fin m ↪ Fin n),
      (fun i => x (e i)) ≠ 0 → absoluteLogProjectiveHeight (fun i => x (e i)) ≤ absoluteLogProjectiveHeight x) ∧
  (∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (x : Fin n → K) (h : ℝ), x ≠ 0 →
      (∀ j, IsIntegral ℤ (x j)) → (∀ j, house (x j) ≤ Real.exp h) → absoluteLogProjectiveHeight x ≤ h) ∧
  (∀ (K : Type) [Field K] [NumberField K] (n R : ℕ) (L : Fin R → Fin n → K) (r : Fin R),
      L r ≠ 0 → absoluteLogProjectiveHeight (L r) ≤ formHeight2 (L r) ∧ formHeight2 (L r) ≤ listHeight2 L) ∧
  (∀ (K : Type) [Field K] [NumberField K] (n R : ℕ) (L : Fin R → Fin n → K)
      (T : Finset (FinitePlace K)), 0 ≤ Real.log |(discr K : ℝ)| ∧ 0 ≤ Real.log (placesNormProduct T) ∧
      0 ≤ listHeight2 L ∧ 1 ≤ subspaceHeightParameter L T) ∧
  (∀ (K : Type) [Field K] [NumberField K] (n R : ℕ) (L : Fin R → Fin n → K)
      (T : Finset (FinitePlace K)) (archIndex : InfinitePlace K → Fin n → Fin R)
      (finiteIndex3 : FinitePlace K → Fin n → Fin R), PlacewiseLinearIndependent L T archIndex finiteIndex3 →
      ∀ (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ)
        (x : Fin n → Fin n → K) (lam : Fin n → ℝ), successiveMinima (LocalFormMatrices.ofPlacewiseRows L T archIndex finiteIndex3) a b x lam →
        (∀ k, 0 < lam k) ∧ Monotone lam)

end ArithmeticCore.Roth2.Subspace2
