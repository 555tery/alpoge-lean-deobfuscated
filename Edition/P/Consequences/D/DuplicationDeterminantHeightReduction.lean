/- Reading edition
Defines archimedean and p-adic bounds for duplication evaluation determinants and combines
their conditional derivations to reduce the determinant height inequality to auxiliary
estimates.
-/

module
public import P.Consequences.E.EllipticHeightAndTorsionReductions

@[expose] public section

namespace ArithmeticResults

open Filter Topology

def DuplicationDetLogUpperBound : Prop :=
  ∃ C : ℝ, ∀ A B : ℤ, shortDiscriminantFactor A B ≠ 0 → ∀ (j m : ℕ) (v : (Fin j → Fin 4) → Fin 2 → ℤ),
    j ≤ m → (∀ b, v b ≠ 0) →
      Real.log |((duplicationEvaluationMatrix A B j v).det : ℝ)| ≤ Real.log ((4 ^ j).factorial : ℝ) +
        ∑ b, (((4 : ℝ) ^ j - 1) / 4 ^ m * Real.log ‖(duplicationForms A B)^[m] (v b)‖ +
          3 * j * C * shortCurveHeight A B)

def DuplicationDetUpperBoundReduction : Prop := DuplicationLogNormBound → DuplicationGcdDivisibility → DuplicationDetLogUpperBound

def DuplicationDetValuationLowerBound : Prop :=
  ∀ A B : ℤ, shortDiscriminantFactor A B ≠ 0 → ∀ p : ℕ, p.Prime →
    ∀ (j m : ℕ) (v : (Fin j → Fin 4) → Fin 2 → ℤ), j ≤ m → (∀ b, IsCoprime (v b 0) (v b 1)) →
      (duplicationEvaluationMatrix A B j v).det ≠ 0 →
        ∑ b, (((4 : ℝ) ^ j - 1) / 4 ^ m *
            (padicValNat p (Int.gcd ((duplicationForms A B)^[m] (v b) 0) ((duplicationForms A B)^[m] (v b) 1)) : ℝ) -
          3 * j * (padicValInt p (4 * shortDiscriminantFactor A B) : ℝ)) ≤
          (padicValInt p (duplicationEvaluationMatrix A B j v).det : ℝ)

def DuplicationDetLowerBoundReduction : Prop := DuplicationGcdDivisibility → DuplicationDetValuationLowerBound

def DeterminantHeightFromLocalBounds : Prop :=
  CanonicalHeightConvergence → DuplicationXRepFormula → DuplicationGcdDivisibility → DuplicationDetLogUpperBound →
      DuplicationDetValuationLowerBound → DuplicationDeterminantNonzero →
    BadPrimeDeterminantDivisibility → NonsingularDuplicationGcdUnit → DeterminantHeightInequality

def CanonicalNaiveComparisonReduction : Prop :=
  CanonicalHeightConvergence → DuplicationXRepFormula → DuplicationGcdDivisibility → DuplicationLogNormBound →
      CanonicalNaiveHeightComparison

theorem determinant_height_reduction (hU : DuplicationDetUpperBoundReduction) (hL : DuplicationDetLowerBoundReduction)
    (hP : DeterminantHeightFromLocalBounds) : DeterminantHeightReduction :=
  fun hC hF hFoundation3 hA hNAux2 hDiv hN ↦ hP hC hF hFoundation3 (hU hA hFoundation3) (hL hFoundation3) hNAux2 hDiv hN

end ArithmeticResults
