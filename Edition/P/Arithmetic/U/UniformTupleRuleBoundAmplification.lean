/- Reading edition
Transfers uniform bounds for admissible tuple rule systems with weights at most one to
bounds with both parameters enlarged to (Q + 1) times the size constant.
-/

import P.Arithmetic.W.WittSubstitutionAndExpansionMembership
import P.Arithmetic.W.WittStageProductWeightBounds
import P.Arithmetic.D.DiscreteStageWeightSelection
import P.Arithmetic.S.StageRelativeDimensionGainBounds
import P.Arithmetic.W.WittStageNonvanishingReduction
import P.Arithmetic.S.StageExpressionSizeAndConstraintBounds
import P.Arithmetic.W.WittStageImageInclusions
import P.Arithmetic.T.TupleRuleBoundTransfer
import P.Arithmetic.T.TupleRuleWeightsAtMostOne
import P.Arithmetic.D.DimensionGainSubmoduleInequalities
import P.Arithmetic.W.WittConstraintDimensionGain
import P.Arithmetic.T.TranslatedFiltrationCongruence
import P.Arithmetic.V.VanishingPolynomialFinitenessArgument
import P.Arithmetic.I.IntegerPolynomialEvaluationHeight
import P.Arithmetic.W.WittSubstitutionWeightBounds
import P.Arithmetic.R.RationalZeroPowerDivisibility

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.ConstantTuple2.Sized2
open AuxiliaryTheory MvPolynomial ArithmeticCore.E ArithmeticCore.E.PositivelyHomogeneous

theorem coordinate_vanishing_of_rule_system_prime [Size2] {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k Q : ℕ}
    (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k) (hφ : Fintype.card φ ≤ k) (hn : 0 < n) (hnk : n ≤ k)
    (hL : ScaleBounds3 ι κ φ n s k)
    (hF : ∀ x : RuleParameters ι φ s k, (ruleSystem ι κ φ n s k x).WellFormed → (∀ l, (ruleSystem ι κ φ n s k x).τ l ≤ 1) →
      ruleSystemPrimeCriterion (ruleSystem ι κ φ n s k x) Q Q) :
    coordinateVanishingCriterion ι κ φ n s k ((Q + 1) * Size2.sz k) ((Q + 1) * Size2.sz k) := by
  intro J pl w g τ γ M hBoundLeJ hτ hGammaSpec hM hMSpec
  have hs := hL.le
  have hOneLeK : 1 ≤ k := le_trans hn hnk
  obtain ⟨hk, hwf⟩ := tuple_rule_systems_well_formed ι κ φ n s k hι hκ hφ hn hnk hL
  have hOneLeSize : 1 ≤ Size2.sz k := le_trans hOneLeK hk.le
  have hJPos : (0 : ℝ) < J :=
    lt_of_lt_of_le (by exact_mod_cast Nat.mul_pos (Nat.succ_pos _) hOneLeSize) hBoundLeJ
  obtain ⟨x, hA, hG, -⟩ := balanced_tuple_selection ι φ s k hι hφ hOneLeK hs g τ γ (fun j f => integerLogHeight (w j f) / J) hτ
    (fun j hj => ⟨fun f => ⟨((hGammaSpec j hj).1 f).1, div_nonneg (Real.log_nonneg (le_max_left _ _)) hJPos.le, by
      rw [div_le_iff₀ hJPos]; linarith [((hGammaSpec j hj).1 f).2.2.2]⟩, (hGammaSpec j hj).2.2.1, (hGammaSpec j hj).2.2.2⟩)
  have hM' : integerLogHeight M ≤ ((ruleSystem ι κ φ n s k x).k : ℝ) * J :=
    hMSpec.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) hJPos.le)
  have hQLeJ : (Q : ℝ) ≤ J := by
    refine le_trans ?_ hBoundLeJ
    exact_mod_cast (show Q ≤ (Q + 1) * Size2.sz k from le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ hOneLeSize))
  obtain ⟨q, hq, hQSpec, hQBound, hImportedBound⟩ := hF x (hwf x) (tuple_weights_at_most_one ι κ φ n s k x hOneLeK) J hQLeJ M hM hM'
  refine ⟨q, hq, hQSpec, hQBound, ?_⟩
  intro y e ρ hYSpec hρ hRhoAux
  obtain ⟨p, hp, N, hNotDvdProduct, hkp, hkLe, hNSpec, hPrimeSpec⟩ := hImportedBound _ _
    (conic_approx_certificate integer_polynomial_eval_height_bound ι κ φ n s k hι hκ hφ hn hnk hL Q J pl w g τ γ M q y e ρ x hBoundLeJ hτ
      (fun j hj => ⟨(hGammaSpec j hj).1, (hGammaSpec j hj).2.1⟩) hQSpec hYSpec (fun i => (hρ i).1) hRhoAux hA)
  refine ⟨p, hp, hNotDvdProduct, lt_trans hk hkp, ?_⟩
  intro z hz
  have hpq : ¬ (p : ℤ) ∣ q := fun h => hNotDvdProduct (Dvd.dvd.mul_right h M)
  obtain ⟨hrep, hRepSpec⟩ := relations_pow_dvd_eval ι κ φ n s k pl w y e ρ q p z hp.out hpq (fun i => (hρ i).2) hRhoAux hz
  exact witt_vanishing_from_stage_bounds pre_finiteness_statement_holds translation_length_lower_bound
      translated_monotone_statement_holds finiteness_statement_holds (stage_membership_from_component_bounds
      translated_monotone_statement_holds stage_product_weight_estimate copied_substitution_weight_bounds
      substitution_statement_holds frobenius_power_statement_holds constant_tuple_expression_membership)
      stage_relative_dimension_gain_bound ι κ φ n s k hι hκ hφ hn hnk hL z ρ (fun j f => X (pl j f)) g τ γ x p N
    (vertexInput (s := s) (k := k) n z ρ (fun j f => X (pl j f))) (fun v l => integerLogHeight (vertexCoordValue (s :=
        s) (k := k) n y w ρ pl v l) / J)
    (fun i f => integerLogHeight (w i f) / J)
    (fun c => ⟨(hρ c).1.1, hRepSpec c⟩) (fun j _ f => by rw [totalDegree_X]; exact hOneLeK) hkp hkLe hNSpec
    (fun _ _ => Int.ModEq.refl _) (fun _ _ => rfl) hG (hPrimeSpec _ hrep) hA

end ArithmeticCore.ConstantTuple2.Sized2
