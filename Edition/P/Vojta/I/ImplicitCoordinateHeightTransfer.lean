/- Reading edition
Bounds dependent coordinate heights using implicit derivative estimates and combines these
bounds with point estimates at an enlarged degree parameter.
-/

import P.Arithmetic.P.PointBoundStageStatements
import P.Vojta.E.ExplicitNumberFieldHeightInequalities
import P.Vojta.S.SpecializedTangentPlaceSumBound

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly
open MvPolynomial NumberField Module Height ArithmeticCore.V.Vojta PlaceSumLinearAssembly
open StatementData (ht)
open Fintype (card)

private theorem logHeight_dependent_coord_le (hPolyBound15 : PolynomialBoundProperties) {G : ℕ → ℕ} (hG : Lang2.ImplicitDerivativeHeightBound G) {F σ ν : Type} [Field F]
    [NumberField F] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] {R : ν → MvPolynomial (Option σ) ℤ}
    {x : σ ⊕ ν → F} {v : σ → σ ⊕ ν → F} (htan : IsTangentData (off_lines_criterion R) x v) {b : ℕ} (l : ν) (hR : Bounded2 b (R l)) :
    logHeight₁ (x (.inr l)) ≤ G b * (finrank ℚ F + ∑ i, logHeight₁ (x (.inl i))) := by
  have hc : x ∘ (fun o : Option σ => o.elim (Sum.inr l) Sum.inl) = fun o => o.elim (x (.inr l)) (x ∘ Sum.inl) := by
    funext o
    rcases o with _ | s <;> rfl
  have h := hG b F σ (x ∘ .inl) (x (.inr l)) _ (univariate_bound_of_bounded2 hPolyBound15 hR) (by
    by_contra imported_bound_spec
    push Not at imported_bound_spec
    refine htan.2.1 (Matrix.det_eq_zero_of_row_eq_zero l fun j => ?_)
    rw [Matrix.of_apply]
    by_cases hj : l = j
    · subst hj
      rw [show pderiv (Sum.inr l) (off_lines_criterion R l) =
          rename (fun o : Option σ => o.elim (Sum.inr l) Sum.inl) (pderiv none (R l)) from
          pderiv_rename (optionElim_inr_injective l) none (R l), aeval_rename, hc]
      exact pderiv_none_eval_eq_zero_of_coeffs imported_bound_spec
    · rw [pderiv_inr_specialize_other R hj, map_zero]) (by
    rw [eval_two_option_equiv_left, ← hc, ← aeval_rename]
    exact htan.1 l)
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  simp only [StatementData.ht, Function.comp, ← Finset.sum_div] at h
  rw [div_le_iff₀ hd] at h
  refine h.trans (le_of_eq ?_)
  field_simp

theorem point_bounds_of_implicit_height (hPolyBound15 : PolynomialBoundProperties) {G E : ℕ → ℕ} (hG : Lang2.ImplicitDerivativeHeightBound G)
    (hE : PointBounds2.TangentMinorHeightBound E) : TangentMinorEstimate (fun n β _ => E (powerDegreeBound G n β)) fun n β d L =>
      E (powerDegreeBound G n β) * (d * (1 + Real.log d) ^ E (powerDegreeBound G n β) + L) + d := by
  intro n β σ ν _ _ _ _ R hσ hν hR F _ _ x v htan
  have hOneLe := fun l => logHeight_dependent_coord_le hPolyBound15 hG htan l (hR l)
  have hg : powerDegreeBound G n β = n + 2 ^ β * (1 + 2 ^ β * G (2 ^ β)) := rfl
  have hB : 1 ≤ 2 ^ β := Nat.one_le_two_pow
  have hcast : (2 : ℝ) ^ β = ((2 ^ β : ℕ) : ℝ) := by push_cast; rfl
  beta_reduce
  rw [hcast]
  generalize powerDegreeBound G n β = g at hg ⊢
  generalize G (2 ^ β) = K at hg hOneLe
  generalize 2 ^ β = B at hν hR hg hB ⊢
  have hBg : n + B ≤ g := by nlinarith [Nat.zero_le (B * (B * K))]
  refine (hE g σ ν (off_lines_criterion R) (by rw [Fintype.card_sum]; omega) (fun l => ?_) F x v htan).imp_right
    fun h a b ha hb => (h a b ha hb).trans ?_
  · have h1 : B ≤ 2 ^ 2 ^ g := le_trans (by omega) (Nat.lt_two_pow_self.le.trans (Nat.lt_two_pow_self (n := 2 ^ g)).le)
    exact (hPolyBound15 (Option σ) (σ ⊕ ν) _ 0 (R l) 0).2.2.2.2.2.2.2.2.2.1 ((hPolyBound15 (Option σ) σ _ _ (R l) 0).1 h1 (hR l)) _
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hIndexJ : 0 ≤ ∑ i, logHeight₁ (x (.inl i)) := Finset.sum_nonneg fun i _ => zero_le_logHeight₁ _
  have hsum := Finset.sum_le_card_nsmul Finset.univ _ _ fun l _ => hOneLe l
  have hSumLe : finrank ℚ F * NumberFields.parameterBound4 (E g) F =
      E g * (finrank ℚ F * (1 + Real.log (finrank ℚ F)) ^ E g + Real.log |(discr F : ℝ)|) := by
    rw [NumberFields.parameterBound4, NumberFields.logRootDiscriminant]
    field_simp
  rw [Fintype.sum_sum_type, hSumLe]
  rw [nsmul_eq_mul, Finset.card_univ] at hsum
  generalize ∑ l, logHeight₁ (x (.inr l)) = J' at hsum ⊢
  generalize ∑ i, logHeight₁ (x (.inl i)) = J at hsum hIndexJ ⊢
  generalize (finrank ℚ F : ℝ) = d at hsum hd ⊢
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hν' : (card ν : ℝ) ≤ B := by exact_mod_cast hν
  have hg' : (B : ℝ) * (1 + B * K) ≤ g + 1 := by
    have : B * (1 + B * K) ≤ g + 1 := by omega
    exact_mod_cast this
  have h1 : J + J' ≤ (1 + B * K) * (J + d) := by
    have : (card ν : ℝ) * (K * (d + J)) ≤ B * (K * (d + J)) := by gcongr
    nlinarith
  have h2 : 1 / ((g : ℝ) + 1) * (J + J') ≤ 1 / B * (J + d) := by
    rw [one_div_mul_eq_div, one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
    calc (J + J') * B ≤ (1 + B * K) * (J + d) * B := by gcongr
      _ = (J + d) * (B * (1 + B * K)) := by ring
      _ ≤ _ := by gcongr
  have h3 : 1 / (B : ℝ) * d ≤ d := mul_le_of_le_one_left hd.le ((div_le_one (by positivity)).2 hB')
  linarith [mul_add (1 / (B : ℝ)) J d]

end ArithmeticCore.V.AtlasAssembly
