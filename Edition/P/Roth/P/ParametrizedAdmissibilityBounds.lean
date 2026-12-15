/- Reading edition
Generalizes the truncated radical and S-unit bound statements over an arbitrary
admissibility predicate, records definitional equivalences with earlier versions, and
verifies a simple admissible instance for cubic forms.
-/

module
public import P.Roth.T.TruncatedRadicalAndSUnitBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2
open MvPolynomial

def SimpleOrSqrtKappa (n d : ℕ) (κ : ℝ) : Prop := ThueSiegelAdmissibleChernoff n d κ ∨ (n = 2 ∧ Real.sqrt (2 * d) ≤ κ)

def TruncatedRadicalBoundFor (adm : ℕ → ℕ → ℝ → Prop) (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, adm n d κ →
    ∀ F : MvPolynomial (Fin 2) ℤ, SquarefreeHomogeneousForm d F → TruncatedRadicalBound n d κ (1 / ((t : ℝ) + 1)) (C n d t) F

def SUnitSplitBoundFor (adm : ℕ → ℕ → ℝ → Prop) (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, adm n d κ →
    ∀ F : MvPolynomial (Fin 2) ℤ, SquarefreeHomogeneousForm d F → SUnitSplitBound n d κ (1 / ((t : ℝ) + 1)) (C n d t) F

def SUnitValueBoundFor (adm : ℕ → ℕ → ℝ → Prop) (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, adm n d κ →
    ∀ F : MvPolynomial (Fin 2) ℤ, SquarefreeHomogeneousForm d F → SUnitValueBound n d κ (1 / ((t : ℝ) + 1)) (C n d t) F

def TruncatedRadicalComputableSimple : Prop := ∃ C : ℕ × ℕ × ℕ → ℕ, Computable C ∧
    TruncatedRadicalBoundFor SimpleOrSqrtKappa fun n d t => C (n, d, t)

def SUnitSplitComputableSimple : Prop := ∃ C : ℕ × ℕ × ℕ → ℕ, Computable C ∧ SUnitSplitBoundFor SimpleOrSqrtKappa fun n d t => C (n, d, t)

def SUnitValueComputableSimple : Prop := ∃ C : ℕ × ℕ × ℕ → ℕ, Computable C ∧ SUnitValueBoundFor SimpleOrSqrtKappa fun n d t => C (n, d, t)

def KappaTwoRadicalBoundWith (N C : ℕ → ℕ → ℕ) : Prop :=
  ∀ d t : ℕ, 3 ≤ d → ∀ F : MvPolynomial (Fin 2) ℤ, SquarefreeHomogeneousForm d F →
    TruncatedRadicalBound (N d t) d 2 (1 / (2 * ((t : ℝ) + 1))) (C d t) F

def KappaTwoSplitBoundWith (N C : ℕ → ℕ → ℕ) : Prop :=
  ∀ d t : ℕ, 3 ≤ d → ∀ F : MvPolynomial (Fin 2) ℤ, SquarefreeHomogeneousForm d F →
    SUnitSplitBound (N d t) d 2 (1 / (2 * ((t : ℝ) + 1))) (C d t) F

theorem truncatedRadicalBoundWith_iff (C : ℕ → ℕ → ℕ → ℕ) : TruncatedRadicalBoundWith C ↔
    TruncatedRadicalBoundFor ExtendedAdmissibleKappa C := Iff.rfl

theorem sUnitSplitBoundWith_iff (C : ℕ → ℕ → ℕ → ℕ) : SUnitSplitBoundWith C ↔ SUnitSplitBoundFor ExtendedAdmissibleKappa C := Iff.rfl

theorem sUnitValueBoundWith_iff (C : ℕ → ℕ → ℕ → ℕ) : SUnitValueBoundWith C ↔ SUnitValueBoundFor ExtendedAdmissibleKappa C := Iff.rfl

theorem simple_admissible_forty_three :
    SimpleOrSqrtKappa 40 3 (5 / 2) ∧ 2 * (1 / ((7 : ℕ) + 1 : ℝ)) ≤ (3 : ℕ) - (5 / 2 : ℝ) :=
  ⟨Or.inl ⟨by norm_num, by norm_num⟩, by norm_num⟩

end ArithmeticCore.Roth2
