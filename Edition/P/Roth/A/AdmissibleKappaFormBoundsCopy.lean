/- Reading edition
Duplicate of the coprime-point lower bounds for squarefree homogeneous forms under
binomial-tail admissibility of κ, including Roth-type approximation statements and
verified numerical instances for cubic forms.
-/

module
public import P.Roth.W.WeightedThueStatementsMirrorCopy

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2
open MvPolynomial

def binomialUpperTail (n : ℕ) (s : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, ((2 * n - 1).choose (n + i) : ℝ) * s ^ (n + i) * (1 - s) ^ (n - 1 - i)

def ThueSiegelAdmissible (n d : ℕ) (κ : ℝ) : Prop := 2 ≤ κ ∧ (d : ℝ) * binomialUpperTail n (1 / κ) ≤ 1

def pairHeight (x y : ℤ) : ℝ := max |(x : ℝ)| |(y : ℝ)|

def SquarefreeHomogeneousForm (d : ℕ) (F : MvPolynomial (Fin 2) ℤ) : Prop :=
  F.IsHomogeneous d ∧ Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F)

def BinaryFormValueLowerBound2 (d : ℕ) (κ β C : ℝ) (F : MvPolynomial (Fin 2) ℤ) : Prop :=
  ∀ x y : ℤ, IsCoprime x y → evalBinary F x y ≠ 0 → C * (1 + Real.log (binaryCoeffNorm F)) ≤ Real.log (pairHeight x y) →
    ((d : ℝ) - κ - β) * Real.log (pairHeight x y) < Real.log |(evalBinary F x y : ℝ)|

def EffectiveCoprimeFormValueBound : Prop :=
  ∀ n d : ℕ, 2 ≤ n → 3 ≤ d → ∀ β : ℝ, 0 < β → β ≤ 1 → ∃ C : ℝ,
    ∀ κ : ℝ, ThueSiegelAdmissible n d κ → β ≤ d - κ → ∀ F : MvPolynomial (Fin 2) ℤ, SquarefreeHomogeneousForm d F → BinaryFormValueLowerBound2 d κ β C F

def CoprimeFormValueBoundWithConstant (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, ThueSiegelAdmissible n d κ → 1 / ((t : ℝ) + 1) ≤ d - κ →
    ∀ F : MvPolynomial (Fin 2) ℤ, SquarefreeHomogeneousForm d F → BinaryFormValueLowerBound2 d κ (1 / ((t : ℝ) + 1)) (C n d t) F

def ComputableCoprimeFormValueBound : Prop := ∃ C : ℕ × ℕ × ℕ → ℕ, Computable C ∧ CoprimeFormValueBoundWithConstant fun n d t => C (n, d, t)

def ThueSiegelAdmissibleChernoff (n d : ℕ) (κ : ℝ) : Prop := 2 ≤ κ ∧ (d : ℝ) * (4 * (κ - 1)) ^ n ≤ κ ^ (2 * n)

def CoprimeFormValueBoundWithConstantChernoff (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, ThueSiegelAdmissibleChernoff n d κ → 1 / ((t : ℝ) + 1) ≤ d - κ →
    ∀ F : MvPolynomial (Fin 2) ℤ, SquarefreeHomogeneousForm d F → BinaryFormValueLowerBound2 d κ (1 / ((t : ℝ) + 1)) (C n d t) F

def RothTypeApproximationBound (d : ℕ) (ε C : ℝ) : Prop :=
  ∀ f : Polynomial ℤ, f.natDegree = d → Irreducible (f.map (Int.castRingHom ℚ)) →
    ∀ α : ℝ, Polynomial.aeval α f = 0 → ∀ x y : ℤ, 0 < y → C * (1 + Real.log (integerPolynomialCoeffL1 f)) ≤ Real.log y →
      (y : ℝ) ^ (-2 - ε) < |α - x / y|

def EffectiveRothTypeApproximation : Prop := ∀ d : ℕ, 2 ≤ d → ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ C : ℝ, RothTypeApproximationBound d ε C

def RothTypeApproximationWithConstant (C : ℕ → ℕ → ℕ) : Prop := ∀ d t : ℕ, 2 ≤ d → RothTypeApproximationBound d (1 / ((t : ℝ) + 1)) (C d t)

def ComputableRothTypeApproximation : Prop := ∃ C : ℕ × ℕ → ℕ, Computable C ∧ RothTypeApproximationWithConstant fun d t => C (d, t)

theorem thueSiegelAdmissible_two_three_example : ThueSiegelAdmissible 2 3 (11 / 4) ∧ 1 / ((4 : ℕ) + 1 : ℝ) ≤ (3 : ℕ) - (11 / 4 : ℝ) := by
  refine ⟨⟨by norm_num, ?_⟩, by norm_num⟩
  simp [binomialUpperTail, Finset.sum_range_succ, Nat.choose]
  norm_num

theorem thueSiegelChernoff_fifteen_three_example : ThueSiegelAdmissibleChernoff 15 3 (11 / 4) := by
  refine ⟨by norm_num, ?_⟩
  norm_num

theorem cubeRootTwo_form_value_example :
    (X 0 ^ 3 - C 2 * X 1 ^ 3 : MvPolynomial (Fin 2) ℤ).IsHomogeneous 3 ∧
      IsCoprime (5 : ℤ) 4 ∧ evalBinary (X 0 ^ 3 - C 2 * X 1 ^ 3) 5 4 = -3 := by
  have h2 : (C 2 * X 1 ^ 3 : MvPolynomial (Fin 2) ℤ).IsHomogeneous 3 := by
    simpa using (isHomogeneous_C (Fin 2) (2 : ℤ)).mul (isHomogeneous_X_pow (R := ℤ) (1 : Fin 2) 3)
  refine ⟨(isHomogeneous_X_pow _ _).sub h2, ?_, ?_⟩
  · exact ⟨1, -1, by norm_num⟩
  · norm_num [evalBinary]

end ArithmeticCore.Roth2
