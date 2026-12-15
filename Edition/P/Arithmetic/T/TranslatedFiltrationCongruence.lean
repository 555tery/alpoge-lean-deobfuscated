/- Reading edition
Shows translated weight-above submodules depend only on integer points modulo p^depth on
the indicator set, and are monotone in that set, establishing the translated monotonicity
statement.
-/

import P.Arithmetic.T.TranslatedWeightCongruenceInclusion
import P.CoordinateModels.W.WittWeightFiltrationsAndAnnihilators

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.ConstantTuple2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K]

omit [Fintype ι] in
theorem indicator_weight_mono2 {T T' : Finset ι} (h : T ⊆ T') (l : ι) : indicatorWeight2 T l ≤ indicatorWeight2 T' l := by
  unfold indicatorWeight2
  split_ifs with h1 h2
  exacts [le_rfl, (h2 (h h1)).elim, zero_le_one, le_rfl]

omit [Fintype ι] [DecidableEq ι] in
theorem translated_weight_above_mono {dep : ι → ℕ} {y : CoordinateFamily p ι K} {ω ω' : ι → ℝ} (h : ∀ l, ω l ≤ ω' l) {θ : ℝ} :
    translatedWeightAbove dep K y ω θ ≤ translatedWeightAbove dep K y ω' θ :=
  fun _ hQ => mem_weight_gt_iff.2 fun a ha => lt_of_lt_of_le (mem_weight_gt_iff.1 hQ a ha) (indexWeight_mono h a)

theorem translatedWeightAbove_congr [CharP K p] {dep : ι → ℕ} {y y' : ι → ℤ} {T : Finset ι} {θ : ℝ}
    (h : ∀ l ∈ T, y l ≡ y' l [ZMOD (p : ℤ) ^ dep l]) :
    translatedWeightAbove dep K (integerWittPoint p K y) (indicatorWeight2 T) θ = translatedWeightAbove dep K
        (integerWittPoint p K y') (indicatorWeight2 T) θ := by
  refine vanishing_eq_of_truncate_eq fun l hl => truncate_integer_family_of_mod_eq ?_
  have hT : l ∈ T := by
    by_contra h'
    exact hl (by simp [indicatorWeight2, h'])
  exact h l hT
end

theorem translated_monotone_statement_holds : TranslatedWeightCongruenceMonotonicity := by
  intro ι _ _ p _ dep y y' T T' θ h hT
  rw [translatedWeightAbove_congr h]
  exact translated_weight_above_mono (indicator_weight_mono2 hT)

end ArithmeticCore.ConstantTuple2
