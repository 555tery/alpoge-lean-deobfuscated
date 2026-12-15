import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Core definitions for Effective Roth's Theorem

Reading edition of project 11:
- `P.M97282` (lines 11–13, 58): binary form evaluation and coefficient norms
- `P.M21204` (lines 14–21, 33–46, 55–66): squarefree form predicates, admissible exponents,
  binary form bounds, Roth-type bounds, and sanity checks
- `P.M94612` (lines 8–20): coefficient norm lower bound for nonzero forms
- `P.M10391` (lines 20–28, 79–94): parameter formulas, positive-input bounds, shear extension,
  and the binary-form-to-Roth reduction predicate
- `P.M45653` (lines 6–7) & `Statements.EffectiveRoth` (lines 12–25): public Roth cutoff and statement
-/

namespace EffectiveRothReading

open MvPolynomial

-- Project 11 · P.M97282 · lines 11–13
noncomputable def evalForm (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ) : ℤ := MvPolynomial.eval ![x, y] F
noncomputable def formNorm (F : MvPolynomial (Fin 2) ℤ) : ℝ := ∑ m ∈ F.support, |(F.coeff m : ℝ)|

-- Project 11 · P.M97282 · lines 58–58
noncomputable def polyNorm (f : Polynomial ℤ) : ℝ := ∑ i ∈ f.support, |(f.coeff i : ℝ)|

-- Project 11 · P.M21204 · lines 14–21
noncomputable def maxCoord (x y : ℤ) : ℝ := max |(x : ℝ)| |(y : ℝ)|

def IsSquarefreeForm (d : ℕ) (F : MvPolynomial (Fin 2) ℤ) : Prop :=
  F.IsHomogeneous d ∧ Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F)

def BinaryFormBound (d : ℕ) (κ β C : ℝ) (F : MvPolynomial (Fin 2) ℤ) : Prop :=
  ∀ x y : ℤ, IsCoprime x y → evalForm F x y ≠ 0 →
    C * (1 + Real.log (formNorm F)) ≤ Real.log (maxCoord x y) →
    ((d : ℝ) - κ - β) * Real.log (maxCoord x y) < Real.log |(evalForm F x y : ℝ)|

-- Project 11 · P.M21204 · lines 33–37
def SimpleAdmissible (n d : ℕ) (κ : ℝ) : Prop :=
  2 ≤ κ ∧ (d : ℝ) * (4 * (κ - 1)) ^ n ≤ κ ^ (2 * n)

def BinaryFormFamilyBound (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, SimpleAdmissible n d κ →
    1 / ((t : ℝ) + 1) ≤ d - κ → ∀ F : MvPolynomial (Fin 2) ℤ,
    IsSquarefreeForm d F → BinaryFormBound d κ (1 / ((t : ℝ) + 1)) (C n d t) F

-- Project 11 · P.M21204 · lines 39–46
def RothBoundAt (d : ℕ) (ε C : ℝ) : Prop :=
  ∀ f : Polynomial ℤ, f.natDegree = d → Irreducible (f.map (Int.castRingHom ℚ)) →
    ∀ α : ℝ, Polynomial.aeval α f = 0 → ∀ x y : ℤ, 0 < y →
    C * (1 + Real.log (polyNorm f)) ≤ Real.log y →
    (y : ℝ) ^ (-2 - ε) < |α - x / y|

def QualitativeRoth : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ C : ℝ, RothBoundAt d ε C

def RothBoundFamily (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ d t : ℕ, 2 ≤ d → RothBoundAt d (1 / ((t : ℝ) + 1)) (C d t)

-- Project 11 · P.M10391 · lines 79–82
def PositiveInputBound (d : ℕ) (κ C : ℝ) (F : MvPolynomial (Fin 2) ℤ) : Prop :=
  ∀ x y : ℤ, 0 < x → 0 < y → IsCoprime x y → x ≤ (d + 2) * y → y ≤ (d + 2) * x →
    evalForm F x y ≠ 0 → C * (1 + Real.log (formNorm F)) ≤ Real.log (min x y : ℝ) →
    ((d : ℝ) - κ) * Real.log (min x y : ℝ) < Real.log |(evalForm F x y : ℝ)|

-- Project 11 · P.M10391 · lines 18, 20–28
def scaledCutoff (J₀ Q k : ℕ) : ℕ := (J₀ + Q + 1) * (k + 1) ^ 2
def shearCutoff (C d : ℕ) : ℕ := (C + 1) * (d + 2) ^ 2
def paramN (d t : ℕ) : ℕ := 12 * (Nat.log 2 d + 1) * (t + 1) ^ 2 + 2
def paramT (t : ℕ) : ℕ := 12 * t + 11
def rothCutoff (C : ℕ → ℕ → ℕ → ℕ) (d t : ℕ) : ℕ :=
  (d + 4) * (C (paramN d t) d (paramT t) + 8 * (d + 2) * (t + 1))

-- Project 11 · P.M45653 · lines 6–7
def publicRothCutoff (e n : ℕ) : ℕ :=
  2 ^ (2 ^ 64 * (n + 1) ^ 6 * (Nat.log 2 (e * (n + 1)) + 2) ^ 5)

-- Project 11 · Statements.EffectiveRoth · lines 15–25
def EffectiveRothStatement : Prop :=
  ∀ (n : ℕ) (f : Polynomial ℤ), 2 ≤ f.natDegree →
    Irreducible (f.map (Int.castRingHom ℚ)) → ∀ α : ℝ, Polynomial.aeval α f = 0 →
    ∀ x y : ℤ, 0 < y →
    publicRothCutoff f.natDegree n * (1 + Real.log (∑ i ∈ f.support, |(f.coeff i : ℝ)|)) ≤
      Real.log y →
    (y : ℝ) ^ (-2 - 1 / ((n : ℝ) + 1)) < |α - x / y|

-- Project 11 · P.M10391 · lines 89–94
def ShearExtension : Prop :=
  ∀ (d C : ℕ) (κ : ℝ), 3 ≤ d →
    (∀ F : MvPolynomial (Fin 2) ℤ, IsSquarefreeForm d F → evalForm F 1 0 ≠ 0 → PositiveInputBound d κ C F) →
    ∀ F : MvPolynomial (Fin 2) ℤ, IsSquarefreeForm d F → BinaryFormBound d κ 0 (shearCutoff C d) F

def BinaryToRothReduction : Prop :=
  ∀ C : ℕ → ℕ → ℕ → ℕ, BinaryFormFamilyBound C → RothBoundFamily (rothCutoff C)

-- Project 11 · P.M94612 · lines 8–20
/-- Every nonzero binary integer form has coefficient ℓ¹-norm at least `1`. -/
theorem one_le_formNorm {F : MvPolynomial (Fin 2) ℤ} (hF : F ≠ 0) : 1 ≤ formNorm F := by
  obtain ⟨m, hm⟩ : F.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    exact hF (MvPolynomial.support_eq_empty.mp h)
  have hc : F.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  have h1 : (1 : ℝ) ≤ |(F.coeff m : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hc
  unfold formNorm
  exact h1.trans
    (Finset.single_le_sum (f := fun m => |(F.coeff m : ℝ)|) (fun _ _ => abs_nonneg _) hm)

-- Project 11 · P.M21204 · lines 55–57
/-- Sanity check for `SimpleAdmissible` at `n = 15`, `d = 3`, `κ = 11 / 4`. -/
theorem simpleAdmissible_15_3 : SimpleAdmissible 15 3 (11 / 4) := by
  refine ⟨by norm_num, ?_⟩
  norm_num

-- Project 11 · P.M21204 · lines 59–66
/-- Sanity check for a homogeneous cubic form evaluated at coprime `(5, 4)`. -/
theorem cubic_example :
    (X 0 ^ 3 - C 2 * X 1 ^ 3 : MvPolynomial (Fin 2) ℤ).IsHomogeneous 3 ∧
      IsCoprime (5 : ℤ) 4 ∧ evalForm (X 0 ^ 3 - C 2 * X 1 ^ 3) 5 4 = -3 := by
  have h2 : (C 2 * X 1 ^ 3 : MvPolynomial (Fin 2) ℤ).IsHomogeneous 3 := by
    simpa using (isHomogeneous_C (Fin 2) (2 : ℤ)).mul (isHomogeneous_X_pow (R := ℤ) (1 : Fin 2) 3)
  refine ⟨(isHomogeneous_X_pow _ _).sub h2, ?_, ?_⟩
  · exact ⟨1, -1, by norm_num⟩
  · norm_num [evalForm]

end EffectiveRothReading
