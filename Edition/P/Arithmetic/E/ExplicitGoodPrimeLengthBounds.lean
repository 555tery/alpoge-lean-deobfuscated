/- Reading edition
Defines auxiliary size parameters and derives explicit good-prime lifting and length
bounds for rule systems satisfying the stage or admissibility hypotheses.
-/

import P.PrimeSelection.P.PrimeSelectionAndExplicitAbcBounds
import P.PrimeSelection.A.AuxiliaryHeightEstimateAssembly
import P.Arithmetic.P.PrimeParameterLiftFamily

namespace ArithmeticCore.EffectiveMordell2
def auxiliarySize (m : ℕ) : ℕ := (100 * m ^ 3) ^ 12
def ruleSystemSize (c n E k : ℕ) : ℕ := (k + 1) * PrimeBounds.auxiliaryHeight c n E ^ 2
def amplifiedRuleSystemSize (a s n k : ℕ) : ℕ :=
  ruleSystemSize ((2 * s + 3) * a) n (PrimeBounds.inputScale s k) (AbcCriteria.amplificationFactor a s n k)
def combinedScale (a s n k : ℕ) : ℕ := (auxiliarySize (amplifiedRuleSystemSize a s n k) + 1) * AbcCriteria.amplificationFactor a s n k
end ArithmeticCore.EffectiveMordell2

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.EffectiveMordell2
open PrimeBounds

section
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm E E.PrimeLifting

theorem good_prime_lift_of_explicit_growth (T : RuleSystem) (grading_rep : T.V →
    ℝ) (s : CoordinateModels.InfiniteDepthScaling) (m : ℕ) (J : ℝ) (hyp :
    LiftedConstraints.satisfiesStageHypotheses T s m)
    (hl : ∀ r ∈ T.rules, 0 ≤ grading_rep r.z ∧ grading_rep r.z ≤ T.k) (hIndexJ : explicitGrowth T.n m ≤ J) :
    goodPrimeLift T grading_rep s m (auxiliarySize m) J :=
  prime_witness_of_explicit_growth choose_scale (realize_sizes_of_lifts @provide_lifts) hyp hl hIndexJ le_rfl
end

section
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm E

theorem explicit_good_prime_length (T : RuleSystem) (grading_rep : T.V → ℝ) (c E : ℕ) (wf : T.WellFormed) (hτ : ∀ l, T.τ l ≤ 1)
    (hc : Fintype.card T.ι ≤ c) (hE : 4 ≤ E) (sp : rulesWeightAdmissible T grading_rep (1 / E)) :
    goodPrimeLength T grading_rep (1 / E) (explicitGrowth T.n (ruleSystemSize c T.n E T.k)) (auxiliarySize
        (ruleSystemSize c T.n E T.k)) := by
  intro J hIndexJ M hM hLeJ
  obtain ⟨s, hLocalBound, hSupport, hBoxAverage, sF, hLocalConclusion⟩ := local_estimate T.dep T.n c E wf.ne wf.dep hc hE
  have hFourLeAuxHeight : 4 ≤ auxiliaryHeight c T.n E := by
    have pos : 0 < auxiliaryHeight c T.n E := Nat.pos_of_ne_zero fun h => by
      rw [h, Nat.cast_zero, zero_mul] at sF
      exact absurd sF (by norm_num)
    exact Nat.le_of_dvd pos ((Dvd.intro _ rfl).mul_right _)
  unfold ruleSystemSize at hIndexJ ⊢
  generalize auxiliaryHeight c T.n E = F at *
  have hFourLeE : (4 : ℝ) ≤ E := by exact_mod_cast hE
  have he : (0 : ℝ) ≤ 1 / E := by positivity
  have hInvELeQuarter : (1 : ℝ) / E ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hFourLeE
  generalize (1 : ℝ) / E = e at *
  have hCastKPos : (0 : ℝ) < T.k := Nat.cast_pos.2 wf.card.2.2
  have hFourLeF : (4 : ℝ) ≤ F := by exact_mod_cast hFourLeAuxHeight
  have hm : (((T.k + 1) * F ^ 2 : ℕ) : ℝ) = (T.k + 1) * F * F := by push_cast; ring
  have hFourMulSuccLe : 4 * ((T.k : ℝ) + 1) ≤ (T.k + 1) * F := by nlinarith
  have hFLeSuccMulSq : (F : ℝ) ≤ ((T.k + 1) * F ^ 2 : ℕ) := by rw [hm]; nlinarith
  have km : (T.k : ℝ) + 1 ≤ ((T.k + 1) * F ^ 2 : ℕ) := by rw [hm]; nlinarith
  have hJNonneg : 0 ≤ J := (Nat.cast_nonneg _).trans hIndexJ
  obtain ⟨q, hq, hMBound, hQBound, hy⟩ :=
    good_prime_lift_of_explicit_growth (shiftRuleSystem e T) (fun v => (1 - e) * grading_rep v - e) s ((T.k + 1) * F ^ 2) J
    ⟨shift_rule_system_valid wf he hInvELeQuarter sp, hτ, Nat.cast_le.1 ((le_add_of_nonneg_right zero_le_one).trans km),
        hLocalBound.trans hFLeSuccMulSq, hSupport, hBoxAverage,
      sF.trans (mul_le_mul_of_nonneg_right hFLeSuccMulSq s.N_pos.le)⟩
    (fun r' hr' => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
      exact shifted_threshold_bounds he hInvELeQuarter (sp r hr).1 (sp r hr).2.1)
    hIndexJ M hM (hLeJ.trans (mul_le_mul_of_nonneg_right (by linarith) hJNonneg))
  refine ⟨q, hq, hMBound, hQBound, fun y a hV => ?_⟩
  obtain ⟨p, hp, hp0, W, ζ, σ, X, hNotDvdProduct, ex, un, hSigmaMem, hReduction, rules⟩ := hy y a (admissible_data_shift hV)
  have σ1 : 1 ≤ σ := by linarith
  have hNBound := s.N_pos
  have low : ((T.k : ℝ) + 1) * F ≤ s.N * σ :=
    calc ((T.k : ℝ) + 1) * F ≤ (T.k + 1) * F * (F * s.N) := le_mul_of_one_le_right (by positivity) sF
      _ = s.N * ((T.k + 1) * F * F) := by ring
      _ ≤ s.N * σ := mul_le_mul_of_nonneg_left (hm ▸ hSigmaMem) hNBound.le
  have high : s.N * σ ≤ σ := mul_le_of_le_one_left (by linarith) hBoxAverage
  refine ⟨p, hp, (1 - e) * (s.N * σ), hNotDvdProduct, ?_, by nlinarith, ?_, fun y' hy' => ?_⟩
  · exact_mod_cast (km.trans hSigmaMem).trans ((le_self_pow₀ σ1 (by norm_num)).trans hReduction)
  · exact (pow_le_pow_left₀ (mul_nonneg (by linarith) (by positivity)) (by nlinarith) 3).trans hReduction
  · have law := hLocalConclusion p W ζ σ X y' T.k wf.card.2.2 ex un hSigmaMem hReduction
    refine ⟨_, law, rule_inequality_of_shift he hInvELeQuarter (by linarith) ?_ law.nonneg (rules y' hy')⟩
    rw [hm, mul_one_div, mul_one_div, div_le_div_iff₀ (by positivity) hCastKPos, ← mul_assoc, mul_comm (F : ℝ)]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
end

end ArithmeticCore.EffectiveMordell2
