/- Reading edition
Combines the scaled indicator degree formula with the Busemann scaling identity to show
that the local value equals the negative scaled constrained value at zero volume.
-/

import P.NumberFields.L.LocalValueAndGramGapConditions

open MeasureTheory
open scoped NNReal
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates
open AuxiliaryTheory ArithmeticCore.NumberFields.SlopeEstimates

namespace LocalValueScaledIndicator

theorem degree_smul_indicator (A : LocalExpansionData) (T : A.M.Sub Unit) (x : ℝ≥0) :
    A.D (x • Filtration2.indicator2 T) = -(x * A.indexWeight T) := by
  have h := A.D_smul_translate x 0 (Filtration2.indicator2 T)
  rw [Filtration2.translate_zero, A.D_boolIndicator] at h
  rw [h, mul_neg]

theorem busemann_indicator_eq_local_height3 (A : LocalExpansionData) (q : Nat.Primes) (n : A.X q) (T :
    A.M.Sub Unit) (h0 : (A.bracket2 q).volume3 n = 0) :
    (A.bracket2 q).b (Filtration2.indicator2 T) n = A.B.localHeight q T n := by
  rw [(A.bracket2 q).busemann_eq_integral _ (FiltrationCost.finite_range_boolIndicator T) n h0]
  have htop : (A.bracket2 q).T.heightAt ((A.bracket2 q).placeImage ⊤) n.pt.1 = 0 := by
    have h := (A.bracket2 q).T.heightAt_origin_pow (ι := Unit) n.pt.2
    rw [SubmoduleModel.Sub.pow_unit] at h
    rw [(A.bracket2 q).lift_top2, h, show (A.bracket2 q).T.toMeasuredLattice.volume3 n.pt.1 = 0 from h0, mul_zero]
  have hbot : (A.bracket2 q).T.heightAt ((A.bracket2 q).placeImage ⊥) n.pt.1 = 0 := by
    rw [(A.bracket2 q).lift_bot]
    exact (A.bracket2 q).T.heightAt_bot n.pt.2
  have e : (fun β => (A.bracket2 q).T.heightAt ((A.bracket2 q).placeImage ((Filtration2.indicator2 T).step β)) n.pt.1) =
      (Set.Ioc 0 1).indicator fun _ => (A.bracket2 q).T.heightAt ((A.bracket2 q).placeImage T) n.pt.1 := by
    funext a
    rcases le_or_gt a 0 with h₀ | h₀
    · rw [Filtration2.step_indicator_of_nonpos T h₀, htop, Set.indicator_of_notMem fun h => h.1.not_ge h₀]
    rcases le_or_gt a 1 with h₁ | h₁
    · rw [Filtration2.step_indicator_of_pos_le_one T h₀ h₁, Set.indicator_of_mem (Set.mem_Ioc.2 ⟨h₀, h₁⟩)]
    · rw [Filtration2.step_indicator_of_one_lt T h₁, hbot, Set.indicator_of_notMem fun h => h.2.not_gt h₁]
  rw [e, integral_indicator_const _ measurableSet_Ioc]
  simp [ArithmeticModel2.localHeight, A.B.embeddingEq]

end LocalValueScaledIndicator

theorem local_value_smul_indicator : LocalValueScaledIndicator := by
  intro A q n T x h0
  have hb := (A.bracket2 q).busemann_smul_shift x 0 (Filtration2.indicator2 T) n
  rw [Filtration2.translate_zero] at hb
  rw [LocalExpansionData.localFiltrationValue, LocalExpansionData.constrainedValue,
      LocalValueScaledIndicator.degree_smul_indicator, hb,
      LocalValueScaledIndicator.busemann_indicator_eq_local_height3 A q n T h0]
  ring

end ArithmeticCore.NumberFields.BoxEstimates
