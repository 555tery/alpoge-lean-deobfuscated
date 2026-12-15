import EffectiveRoth.Basic
import EffectiveRoth.Homogenize
import EffectiveRoth.Approximation
import EffectiveRoth.Exponents
import EffectiveRoth.CoordChange
import EffectiveRoth.ShearChoice
import EffectiveRoth.PositiveReduction
import EffectiveRoth.ValueBounds
import EffectiveRoth.PointWeights
import EffectiveRoth.PrimeContradiction
import EffectiveRoth.Resultant
import EffectiveRoth.GoodReduction
import EffectiveRoth.WittHensel
import EffectiveRoth.Dehomogenize
import EffectiveRoth.WittFactorization
import EffectiveRoth.BinaryForms
import EffectiveRoth.WitnessParameters
import EffectiveRoth.Computability

/-!
# Effective Roth's Theorem from Binary Form Bounds

Reading edition of project 11, `P.M45653` (lines 6–15), `Statements.EffectiveRoth`
(lines 12–25), the coordinate-change reduction in `P.M69746`, `P.M38082`, and `P.M11173`,
the value-encoding and prime-selection contradiction in `P.M79108`, `P.M02479`, `P.M71398`,
and `P.M07083`, and the pure algebraic witness ingredients in `P.M30137`, `P.M85093`,
`P.M95651`, `P.M29167`, `P.M42982`, `P.M74519`, `P.M33124`, and `P.M45235`.

The top-level reductions deduce `EffectiveRothStatement` from `BinaryFormFamilyBound`,
from `PositiveInputBound`, and directly from two-stage prime selection (`PrimeSelection
terminalVanishing`), a nonvanishing witness family (`NonvanishingWitness`), and the cutoff
comparison with `publicRothCutoff`.
-/

namespace EffectiveRothReading

open RationalAbcReading
open RationalAbcReading.WeightedPoint
open EffectiveRothReading.PointWeights
open EffectiveRothReading.PrimeContradiction

-- Project 11 · P.M45653 · lines 9–15 · adapted
/-- Top-level reduction from any binary-form family bound `BinaryFormFamilyBound C`
satisfying `rothCutoff C d n ≤ publicRothCutoff d n` for `2 ≤ d` to the public
Effective Roth statement `EffectiveRothStatement`. -/
theorem effective_roth_of_binary_form_family (C : ℕ → ℕ → ℕ → ℕ)
    (hC : BinaryFormFamilyBound C)
    (hBound : ∀ d n : ℕ, 2 ≤ d → rothCutoff C d n ≤ publicRothCutoff d n) :
    EffectiveRothStatement := by
  intro n f hf hirr α hα x y hy hLog
  have hRoth := roth_family_of_binary_form_family C hC f.natDegree n hf f rfl hirr α hα x y hy
  apply hRoth
  have hCut : (rothCutoff C f.natDegree n : ℝ) ≤ publicRothCutoff f.natDegree n := by
    exact_mod_cast hBound f.natDegree n hf
  have hNorm : 1 ≤ polyNorm f := one_le_polyNorm_of_irreducible rfl hf hirr
  have hFactor : 0 ≤ 1 + Real.log (polyNorm f) :=
    add_nonneg zero_le_one (Real.log_nonneg hNorm)
  exact le_trans (mul_le_mul_of_nonneg_right hCut hFactor) hLog

/-- A positive-input bound for squarefree forms with `F(1, 0) ≠ 0` and a comparison of the
cutoff after the shear with the public cutoff imply `EffectiveRothStatement`. -/
theorem effective_roth_of_positive_input_family (C : ℕ → ℕ → ℕ → ℕ)
    (hPos : ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, SimpleAdmissible n d κ →
      1 / ((t : ℝ) + 1) ≤ d - κ → ∀ F : MvPolynomial (Fin 2) ℤ,
      IsSquarefreeForm d F → evalForm F 1 0 ≠ 0 →
      PositiveInputBound d (κ + 1 / ((t : ℝ) + 1)) (C n d t) F)
    (hBound : ∀ d n : ℕ, 2 ≤ d →
      rothCutoff (fun m e t => shearCutoff (C m e t) e) d n ≤ publicRothCutoff d n) :
    EffectiveRothStatement := by
  refine effective_roth_of_binary_form_family (fun m e t => shearCutoff (C m e t) e) ?_ hBound
  intro n d t hn hd κ hκ hβ F hF
  have hShear :=
    binary_form_of_positive_inputs d (C n d t) (κ + 1 / ((t : ℝ) + 1)) hd
      (hPos n d t hn hd κ hκ hβ) F hF
  intro x y hxy hne hlog
  have h := hShear x y hxy hne hlog
  have heq : (d : ℝ) - κ - 1 / ((t : ℝ) + 1) = (d : ℝ) - (κ + 1 / ((t : ℝ) + 1)) - 0 := by ring
  rw [heq]
  exact h

/-- End-to-end reduction from two-stage `PrimeSelection terminalVanishing`, a nonvanishing
witness family (`NonvanishingWitness`), and the cutoff inequality to the verbatim public
`EffectiveRothStatement`. -/
theorem effective_roth_of_selection_and_witness (k : ℕ → ℕ → ℕ → ℕ) (J₀ Q : ℕ → ℕ → ℕ)
    (hSel : ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d →
      PrimeSelection terminalVanishing (Fin 3) Unit (Fin 2) n 2 (k n d t)
        (J₀ n (k n d t)) (Q n (k n d t)))
    (hWit : ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, SimpleAdmissible n d κ →
      1 / ((t : ℝ) + 1) ≤ d - κ →
      ∃ K h e t₀ : ℕ,
        GoodParams n d (k n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1)) ∧
        NonvanishingWitness n d (k n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1)))
    (hBound : ∀ d n : ℕ, 2 ≤ d →
      rothCutoff
        (fun m e t => shearCutoff (scaledCutoff (J₀ m (k m e t)) (Q m (k m e t)) (k m e t)) e)
        d n ≤ publicRothCutoff d n) :
    EffectiveRothStatement := by
  refine effective_roth_of_positive_input_family
    (fun m e t => scaledCutoff (J₀ m (k m e t)) (Q m (k m e t)) (k m e t)) ?_ hBound
  intro n d t hn hd κ hκ hβ F hF hF10
  obtain ⟨K, h, e, t₀, hG, hN⟩ := hWit n d t hn hd κ hκ hβ
  exact positive_input_bound n d (k n d t) K h e t₀ (J₀ n (k n d t)) (Q n (k n d t))
    (κ + 1 / ((t : ℝ) + 1)) hd hG hN (hSel n d t hn hd) F hF hF10

end EffectiveRothReading
