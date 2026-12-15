/- Reading edition
Formulates a condition relating smooth models away from a prescribed boundary to
logarithmic tensors with algebraically independent ratios.
-/

import P.Hypersurfaces.S.SmoothFormsAndHyperbolicity
import P.Hyperbolicity.L.LogPluriformsAndArithmeticFiniteness

noncomputable section

open MvPolynomial ArithmeticCore ArithmeticCore.V.SchemeSetting2 ArithmeticCore.Hyperbolic2

namespace SmoothHypersurfaces2.Quantitative2

def AlgebraicOrIndependentLogForms : Prop := ∀ (n d N s e : ℕ) (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (x : Fin N → K)
  (g : Fin s → MvPolynomial (Fin N) k) (F : MvPolynomial (Fin n) K), 3 ≤ d → x ≠ 0 → (∀ l, (g l).IsHomogeneous e) →
  F.IsHomogeneous d → IsSmoothForm2 F →
  (∀ O : ValuationSubring K, (∀ a : k, algebraMap k K a ∈ O) → Log2.OffBoundary2 g e x O →
    ∃ (F' : MvPolynomial (Fin n) K) (h : GL (Fin n) (AlgebraicClosure K)),
      (∃ F₀ : MvPolynomial (Fin n) O, map O.subtype F₀ = F' ∧ IsSmoothForm2 F₀) ∧
        map (algebraMap K (AlgebraicClosure K)) F' = subst h.val (map (algebraMap K (AlgebraicClosure K)) F)) →
    (∃ h : GL (Fin n) (AlgebraicClosure K), ∀ α,
      IsAlgebraic k ((subst h.val (map (algebraMap K (AlgebraicClosure K)) F)).coeff α)) ∨
    ∃ (p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K), 0 < p ∧
      IndependentRatios2 k p m (fun i => ImportedLogarithmicSpecialAck.power2 k m τ (f i)) ∧
        ∀ i (O : ValuationSubring K), (∀ a : k, algebraMap k K a ∈ O) → Log2.IsLogOn2 g e x O (ImportedLogarithmicSpecialAck.power2 k m τ (f i))

end SmoothHypersurfaces2.Quantitative2
