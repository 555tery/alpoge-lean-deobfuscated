/- Reading edition
Defines truncated radical and S-part logarithms and statements bounding them below for
values of squarefree binary forms, plus S-adic root approximation and abc-exponent
statements with numeric cubic instances.
-/

module
public import P.Roth.A.AdmissibleKappaFormBoundsCopy

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2
open MvPolynomial

def truncatedLogCounting (r : ℕ) (m : ℤ) : ℝ :=
  ∑ l ∈ m.natAbs.primeFactors, ((min r (m.natAbs.factorization l) : ℕ) : ℝ) * Real.log l

def logPartOutside (S : Finset ℕ) (m : ℤ) : ℝ :=
  ∑ l ∈ m.natAbs.primeFactors \ S, (m.natAbs.factorization l : ℝ) * Real.log l

def sumOfPrimeLogs (S : Finset ℕ) : ℝ := ∑ l ∈ S, Real.log l

def ExtendedAdmissibleKappa (n d : ℕ) (κ : ℝ) : Prop := ThueSiegelAdmissible n d κ ∨ (n = 2 ∧ Real.sqrt (2 * d) ≤ κ)

def TruncatedRadicalBound (n d : ℕ) (κ β C : ℝ) (F : MvPolynomial (Fin 2) ℤ) : Prop :=
  ∀ x y : ℤ, IsCoprime x y → evalBinary F x y ≠ 0 → C * (1 + Real.log (binaryCoeffNorm F)) ≤ Real.log (pairHeight x y) →
    ((d : ℝ) - κ - 2 * β) * Real.log (pairHeight x y) < truncatedLogCounting (n - 1) (evalBinary F x y)

def TruncatedRadicalLowerBound : Prop :=
  ∀ n d : ℕ, 2 ≤ n → 3 ≤ d → ∀ β : ℝ, 0 < β → β ≤ 1 → ∃ C : ℝ,
    ∀ κ : ℝ, ExtendedAdmissibleKappa n d κ → ∀ F : MvPolynomial (Fin 2) ℤ, SquarefreeHomogeneousForm d F → TruncatedRadicalBound n d κ β C F

def TruncatedRadicalBoundWith (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, ExtendedAdmissibleKappa n d κ →
    ∀ F : MvPolynomial (Fin 2) ℤ, SquarefreeHomogeneousForm d F → TruncatedRadicalBound n d κ (1 / ((t : ℝ) + 1)) (C n d t) F

def TruncatedRadicalComputable : Prop := ∃ C : ℕ × ℕ × ℕ → ℕ, Computable C ∧ TruncatedRadicalBoundWith fun n d t => C (n, d, t)

def SUnitSplitBound (n d : ℕ) (κ β C : ℝ) (F : MvPolynomial (Fin 2) ℤ) : Prop :=
  ∀ S : Finset ℕ, (∀ l ∈ S, l.Prime) → ∀ x y : ℤ, IsCoprime x y → evalBinary F x y ≠ 0 →
    C * (1 + Real.log (binaryCoeffNorm F)) ≤ Real.log (pairHeight x y) →
      ((d : ℝ) - κ - 2 * β) * Real.log (pairHeight x y) < logPartOutside S (evalBinary F x y) + ((n - 1 : ℕ) : ℝ) * sumOfPrimeLogs S

def SUnitSplitLowerBound : Prop :=
  ∀ n d : ℕ, 2 ≤ n → 3 ≤ d → ∀ β : ℝ, 0 < β → β ≤ 1 → ∃ C : ℝ,
    ∀ κ : ℝ, ExtendedAdmissibleKappa n d κ → ∀ F : MvPolynomial (Fin 2) ℤ, SquarefreeHomogeneousForm d F → SUnitSplitBound n d κ β C F

def SUnitSplitBoundWith (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, ExtendedAdmissibleKappa n d κ →
    ∀ F : MvPolynomial (Fin 2) ℤ, SquarefreeHomogeneousForm d F → SUnitSplitBound n d κ (1 / ((t : ℝ) + 1)) (C n d t) F

def SUnitSplitComputable : Prop := ∃ C : ℕ × ℕ × ℕ → ℕ, Computable C ∧ SUnitSplitBoundWith fun n d t => C (n, d, t)

def SUnitValueBound (n d : ℕ) (κ β C : ℝ) (F : MvPolynomial (Fin 2) ℤ) : Prop :=
  ∀ S : Finset ℕ, (∀ l ∈ S, l.Prime) → ∀ x y : ℤ, IsCoprime x y → evalBinary F x y ≠ 0 →
    (∀ l : ℕ, l.Prime → l ∣ (evalBinary F x y).natAbs → l ∈ S) →
      Real.log (pairHeight x y) < C * (1 + Real.log (binaryCoeffNorm F)) ∨
        ((d : ℝ) - κ - 2 * β) * Real.log (pairHeight x y) < ((n - 1 : ℕ) : ℝ) * sumOfPrimeLogs S

def SUnitValueLowerBound : Prop :=
  ∀ n d : ℕ, 2 ≤ n → 3 ≤ d → ∀ β : ℝ, 0 < β → β ≤ 1 → ∃ C : ℝ,
    ∀ κ : ℝ, ExtendedAdmissibleKappa n d κ → ∀ F : MvPolynomial (Fin 2) ℤ, SquarefreeHomogeneousForm d F → SUnitValueBound n d κ β C F

def SUnitValueBoundWith (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, ExtendedAdmissibleKappa n d κ →
    ∀ F : MvPolynomial (Fin 2) ℤ, SquarefreeHomogeneousForm d F → SUnitValueBound n d κ (1 / ((t : ℝ) + 1)) (C n d t) F

def SUnitValueComputable : Prop := ∃ C : ℕ × ℕ × ℕ → ℕ, Computable C ∧ SUnitValueBoundWith fun n d t => C (n, d, t)

def RidoutLocalProductBound (d : ℕ) (ε C : ℝ) : Prop :=
  ∀ f : Polynomial ℤ, f.natDegree = d → Irreducible (f.map (Int.castRingHom ℚ)) →
    ∀ α : ℝ, Polynomial.aeval α f = 0 → ∀ S : Finset ℕ, (∀ l ∈ S, l.Prime) →
      ∀ x y : ℤ, x ≠ 0 → 0 < y → IsCoprime x y → C * (1 + Real.log (integerPolynomialCoeffL1 f) + sumOfPrimeLogs S) ≤ Real.log y →
        (y : ℝ) ^ (-2 - ε) < |α - x / y| * ∏ l ∈ S, ((padicNorm l (x : ℚ) * padicNorm l (y : ℚ) : ℚ) : ℝ)

def SAdicRootApproxBound : Prop := ∀ d : ℕ, 2 ≤ d → ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ C : ℝ, RidoutLocalProductBound d ε C

def RidoutBoundWithConstant (C : ℕ → ℕ → ℕ) : Prop := ∀ d t : ℕ, 2 ≤ d → RidoutLocalProductBound d (1 / ((t : ℝ) + 1)) (C d t)

def SAdicRootApproxComputable : Prop := ∃ C : ℕ × ℕ → ℕ, Computable C ∧ RidoutBoundWithConstant fun d t => C (d, t)

def AbcExponentBoundWith (ε C : ℝ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → Nat.Coprime a b → a + b = c → C ≤ Real.log c →
    (c : ℝ) < ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ) ^ (1 / (3 - Real.sqrt 6) + ε)

def AbcExponentBound : Prop := ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, AbcExponentBoundWith ε C

def AbcExponentBoundSeq (C : ℕ → ℕ) : Prop := ∀ t : ℕ, AbcExponentBoundWith (1 / ((t : ℝ) + 1)) (C t)


theorem extended_admissible_two_three : ExtendedAdmissibleKappa 2 3 (5 / 2) ∧ 2 * (1 / ((19 : ℕ) + 1 : ℝ)) ≤ (3 : ℕ) - (5 / 2 : ℝ) := by
  refine ⟨Or.inr ⟨rfl, ?_⟩, by norm_num⟩
  rw [show (5 / 2 : ℝ) = Real.sqrt ((5 / 2) ^ 2) by rw [Real.sqrt_sq]; norm_num]
  exact Real.sqrt_le_sqrt (by norm_num)

theorem product_form_example_value :
    (X 0 * X 1 * (X 0 + X 1) : MvPolynomial (Fin 2) ℤ).IsHomogeneous 3 ∧
      IsCoprime (1 : ℤ) 2 ∧ evalBinary (X 0 * X 1 * (X 0 + X 1)) 1 2 = 6 := by
  refine ⟨((isHomogeneous_X _ _).mul (isHomogeneous_X _ _)).mul
    ((isHomogeneous_X _ _).add (isHomogeneous_X _ _)), isCoprime_one_left, ?_⟩
  norm_num [evalBinary]

end ArithmeticCore.Roth2
