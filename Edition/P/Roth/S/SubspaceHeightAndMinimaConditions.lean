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
      affineHeight2 (μ • x) = affineHeight2 x) ∧
  (∀ (K : Type) [Field K] [NumberField K] (n R : ℕ) (L : Fin R → Fin n → K)
      (T : Finset (FinitePlace K)) (fI2 : InfinitePlace K → Fin n → Fin R)
      (fF2 : FinitePlace K → Fin n → Fin R) (x : Fin n → K) (μ : K), μ ≠ 0 →
      lhs L T fI2 fF2 (μ • x) = lhs L T fI2 fF2 x) ∧
  (∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (x : Fin n → K), x ≠ 0 →
      0 < relativeLogHeight2 x ∧ 0 ≤ affineHeight2 x) ∧
  (∀ (K : Type) [Field K] [NumberField K] (m n : ℕ) (x : Fin n → K) (e : Fin m ↪ Fin n),
      (fun i => x (e i)) ≠ 0 → affineHeight2 (fun i => x (e i)) ≤ affineHeight2 x) ∧
  (∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (x : Fin n → K) (h : ℝ), x ≠ 0 →
      (∀ j, IsIntegral ℤ (x j)) → (∀ j, house (x j) ≤ Real.exp h) → affineHeight2 x ≤ h) ∧
  (∀ (K : Type) [Field K] [NumberField K] (n R : ℕ) (L : Fin R → Fin n → K) (r : Fin R),
      L r ≠ 0 → affineHeight2 (L r) ≤ formHeight2 (L r) ∧ formHeight2 (L r) ≤ listHeight2 L) ∧
  (∀ (K : Type) [Field K] [NumberField K] (n R : ℕ) (L : Fin R → Fin n → K)
      (T : Finset (FinitePlace K)), 0 ≤ Real.log |(discr K : ℝ)| ∧ 0 ≤ Real.log (placesNormProduct T) ∧
      0 ≤ listHeight2 L ∧ 1 ≤ subspaceHeightParameter L T) ∧
  (∀ (K : Type) [Field K] [NumberField K] (n R : ℕ) (L : Fin R → Fin n → K)
      (T : Finset (FinitePlace K)) (fI2 : InfinitePlace K → Fin n → Fin R)
      (fF2 : FinitePlace K → Fin n → Fin R), PlacewiseLinearIndependent L T fI2 fF2 →
      ∀ (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ)
        (x : Fin n → Fin n → K) (lam : Fin n → ℝ), successiveMinima (Scheme2.ofPlacewiseRows L T fI2 fF2) a b x lam →
        (∀ k, 0 < lam k) ∧ Monotone lam)

end ArithmeticCore.Roth2.Subspace2
