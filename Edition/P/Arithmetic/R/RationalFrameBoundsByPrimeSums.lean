/- Reading edition
Rewrites a rational frame determinant bound over all places as an equivalent inequality
involving the usual absolute value and prime indexed p-adic norms.
-/

module

public import P.Arithmetic.D.DeterminantFrameHeightCriterion
import P.Vojta.R.RationalFinitePlacesAndPadicNorms

@[expose] public section

noncomputable section
namespace ArithmeticCore.IntegralPointCounting2.Frames2
open NumberField MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticResults.RelativeHeightBounds

variable {Z σ ν : Type} [Fintype σ] [DecidableEq σ]

private lemma rat_infinite_place_log_det_sum (x : σ ⊕ ν → ℚ) (v : σ → σ ⊕ ν → ℚ) (a : InfinitePlace ℚ → σ → σ ⊕ ν) :
    ∑ w : InfinitePlace ℚ, w.mult * Real.log (w (tangentLogMinor x v (a w))) =
      Real.log |((tangentLogMinor x v (a Rat.infinitePlace) : ℚ) : ℝ)| := by
  rw [Fintype.sum_unique]
  rw [Subsingleton.elim (default : InfinitePlace ℚ) Rat.infinitePlace, Rat.isReal_infinitePlace.mult_eq_one,
    Rat.infinitePlace_apply]
  simp

open Classical in
private lemma rat_finite_place_sum_eq_prime_sum (e : FinitePlace ℚ ≃ Nat.Primes)
    (he : ∀ w : FinitePlace ℚ, Ideal.absNorm w.maximalIdeal.asIdeal = (e w : ℕ) ∧
      ∀ t : ℚ, w t = ArithmeticCore.V.AbcCriteria.placeNorm (some (e w)) t)
    (z : Z → ℚ) (x : σ ⊕ ν → ℚ) (v : σ → σ ⊕ ν → ℚ) (b : Nat.Primes → σ → σ ⊕ ν) :
    ∑ᶠ w : FinitePlace ℚ, (Real.log (w (tangentLogMinor x v (b (e w)))) -
        if (∀ j, z j ≠ 0 → w (z j) = 1) ∧ ∃ s, w (x (b (e w) s)) ≠ 1 then importedCharts.logNorm2 w else 0) =
      ∑ᶠ q : Nat.Primes, (Real.log ((padicNorm q (tangentLogMinor x v (b q)) : ℚ) : ℝ) -
        if (∀ j, z j ≠ 0 → padicNorm q (z j) = 1) ∧ ∃ s, padicNorm q (x (b q s)) ≠ 1 then
          Real.log (q : ℕ) else 0) := by
  rw [← finsum_comp_equiv e]
  refine finsum_congr fun w => ?_
  have hVal2 : ∀ t : ℚ, w t = ((padicNorm (e w) t : ℚ) : ℝ) := (he w).2
  simp only [hVal2, importedCharts.logNorm2, (he w).1]
  have hCompare : ((∀ j, z j ≠ 0 → ((padicNorm (e w) (z j) : ℚ) : ℝ) = 1) ∧
      ∃ s, ((padicNorm (e w) (x (b (e w) s)) : ℚ) : ℝ) ≠ 1) ↔
      ((∀ j, z j ≠ 0 → padicNorm (e w) (z j) = 1) ∧ ∃ s, padicNorm (e w) (x (b (e w) s)) ≠ 1) := by
    norm_cast
  rw [if_congr hCompare rfl rfl]

theorem frame_place_bound_iff_prime_bound : frameHeightCharacterization := by
  intro Z σ ν _ _ _ _ z x v E
  obtain ⟨e, he⟩ := ArithmeticCore.V.AbcCriteria.Assumptions2.rational_finite_place_prime_equivalence
  unfold CorrectedPlaceLogSumBound
  constructor
  · intro h I b hI hb
    have hsum := h (fun _ => I) (fun w => b (e w)) (fun _ => hI) (fun w => hb _)
    rw [rat_infinite_place_log_det_sum, rat_finite_place_sum_eq_prime_sum e he] at hsum
    exact hsum
  · intro h a b ha hb
    obtain ⟨c, rfl⟩ : ∃ c : Nat.Primes → σ → σ ⊕ ν, b = fun w => c (e w) :=
      ⟨fun q => b (e.symm q), by simp⟩
    rw [rat_infinite_place_log_det_sum, rat_finite_place_sum_eq_prime_sum e he]
    exact h (a Rat.infinitePlace) c (ha _) (fun q => by simpa using hb (e.symm q))

end ArithmeticCore.IntegralPointCounting2.Frames2
