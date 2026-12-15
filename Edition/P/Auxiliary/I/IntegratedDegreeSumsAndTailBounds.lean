/- Reading edition
Computes integrated degree for indicator and finite step filtrations, proves a comparison
principle, and bounds both weighted tails by the squared norm.
-/

module

public import P.Auxiliary.F.FiltrationInnerProductLayerCake

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace FiltrationCost
open MetricCone Filtration2
variable {L : Type*} [CompleteValuedLattice L]

theorem integratedDegree_eq_integral_of_int {f : L → ℝ} {x : Filtration2 L}
    (h : Integrable fun a => f (x.step a) - if a ≤ 0 then f ⊤ else 0) :
    integratedDegree f x = ∫ a, (f (x.step a) - if a ≤ 0 then f ⊤ else 0) := by
  rw [← integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) h, compl_Ioi, integratedDegree]
  congr 1
  · exact setIntegral_congr_fun measurableSet_Ioi fun a ha => by simp [(mem_Ioi.1 ha).not_ge]
  · exact setIntegral_congr_fun measurableSet_Iic fun a ha => by simp [mem_Iic.1 ha]

theorem integrable_centered_step_of_finite {f : L → ℝ} (h0 : f ⊥ = 0) {x : Filtration2 L} (hx : (range x.step).Finite) :
    Integrable fun a => f (x.step a) - if a ≤ 0 then f ⊤ else 0 := by
  obtain ⟨c, hc⟩ : ∃ c, f ⊤ = c * val (⊤ : L) := by
    rcases eq_or_ne (⊤ : L) ⊥ with h | h
    · exact ⟨0, by rw [h, h0, zero_mul]⟩
    · exact ⟨_, (div_mul_cancel₀ _ fun e => h (CompleteValuedLattice.eq_bot_of_val_nonpos e.le)).symm⟩
  have h₁ := integrable_step_of_finite_range hx (fun S => f S - c * val S) (by simp [h0, CompleteValuedLattice.val_bot]) (by simp [hc])
  refine (h₁.add ((integrable_centered_val_inf_step ⊤ x).const_mul c)).congr (.of_forall fun a => ?_)
  simp only [Pi.add_apply, top_inf_eq, hc]
  split_ifs <;> ring

theorem integratedDegree_le_of_step_le {f g : L → ℝ} (hAtZero3 : f ⊥ = 0) (hStepAux5 : g ⊥ = 0) {x :
    Filtration2 L} (hx : (range x.step).Finite)
    (pos : ∀ a > 0, f (x.step a) ≤ g (x.step a)) (neg : ∀ a ≤ 0, f (x.step a) - f ⊤ ≤ g (x.step a) - g ⊤) :
    integratedDegree f x ≤ integratedDegree g x := by
  rw [integratedDegree_eq_integral_of_int (integrable_centered_step_of_finite hAtZero3 hx),
      integratedDegree_eq_integral_of_int (integrable_centered_step_of_finite hStepAux5 hx)]
  refine integral_mono (integrable_centered_step_of_finite hAtZero3 hx) (integrable_centered_step_of_finite hStepAux5 hx) fun a => ?_
  dsimp only
  split_ifs with h
  exacts [neg a h, by simpa using pos a (not_le.1 h)]

theorem finite_range_boolIndicator (S : L) : (range (indicator2 S).step).Finite :=
  (toFinite {⊤, S, ⊥}).subset (range_subset_iff.2 fun a => by rw [step_indicator]; split_ifs <;> simp)

theorem integratedDegree_boolIndicator {f : L → ℝ} (h0 : f ⊥ = 0) (S : L) : integratedDegree f (indicator2 S) = f S := by
  have e : (fun a => f ((indicator2 S).step a) - if a ≤ 0 then f ⊤ else 0) = (Ioc (0 : ℝ) 1).indicator fun _ => f S := by
    funext a
    rw [step_indicator]
    by_cases h₀ : a ≤ 0 <;> by_cases h₁ : a ≤ 1 <;> simp [indicator, h₀, h₁, h0, not_le.1, not_lt.2]
  rw [integratedDegree_eq_integral_of_int (integrable_centered_step_of_finite h0 (finite_range_boolIndicator S)),
      e, integral_indicator_const _ measurableSet_Ioc]
  simp

private theorem step_value_eq_sum_indicators {x : Filtration2 L} {n : ℕ} {β : Fin (n + 1) → ℝ} (hβ : StrictMono β)
    (hx : ∀ a, x.step a = ⨆ i, ⨆ _ : a ≤ β i, x.step (β i)) {f : L → ℝ} (h0 : f ⊥ = 0) {a : ℝ} (ha : β 0 < a) :
    f (x.step a) = ∑ i : Fin n, (Ioc (β i.castSucc) (β i.succ)).indicator (fun _ => f (x.step (β i.succ))) a := by
  by_cases h : ∃ i : Fin n, a ∈ Ioc (β i.castSucc) (β i.succ)
  · obtain ⟨i, hi⟩ := h
    rw [Finset.sum_eq_single i (fun j _ hj => indicator_of_notMem (fun hj' => ?_) _) (by simp), indicator_of_mem hi]
    · congr 1
      refine le_antisymm ((hx a).trans_le (iSup₂_le fun j hj => x.anti (hβ.monotone ?_))) (x.anti hi.2)
      exact Fin.castSucc_lt_iff_succ_le.1 (hβ.lt_iff_lt.1 (hi.1.trans_le hj))
    · have h₁ := Fin.castSucc_lt_succ_iff.1 (hβ.lt_iff_lt.1 (hi.1.trans_le hj'.2))
      have h₂ := Fin.castSucc_lt_succ_iff.1 (hβ.lt_iff_lt.1 (hj'.1.trans_le hi.2))
      exact hj (le_antisymm h₂ h₁)
  · have high : ∀ i, β i < a := fun i => by
      induction i using Fin.induction with
      | zero => exact ha
      | succ i ih => exact not_le.1 fun hi => h ⟨i, ih, hi⟩
    rw [Finset.sum_eq_zero fun i _ => indicator_of_notMem (fun hi => h ⟨i, hi⟩) _, hx a, ← h0]
    congr 1
    exact le_bot_iff.1 (iSup₂_le fun i hi => absurd hi (high i).not_ge)

theorem integratedDegree_eq_sum_of_breakpoints {x : Filtration2 L} {n : ℕ} {β : Fin (n + 1) →
    ℝ} (hβ : StrictMono β) (top : x.step (β 0) = ⊤)
    (hx : ∀ a, x.step a = ⨆ i, ⨆ _ : a ≤ β i, x.step (β i)) (fin : (range x.step).Finite) {f : L → ℝ}
    (h0 : f ⊥ = 0) :
    integratedDegree f x = β 0 * f ⊤ + ∑ i : Fin n, (β i.succ - β i.castSucc) * f (x.step (β i.succ)) := by
  have int : ∀ (u v c : ℝ), Integrable ((Ioc u v).indicator fun _ => c) := fun u v c =>
    (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc
  have e : ∀ a, (f (x.step a) - if a ≤ 0 then f ⊤ else 0) =
      ((Ioc 0 (β 0)).indicator (fun _ => f ⊤) a - (Ioc (β 0) 0).indicator (fun _ => f ⊤) a) +
      ∑ i : Fin n, (Ioc (β i.castSucc) (β i.succ)).indicator (fun _ => f (x.step (β i.succ))) a := fun a => by
    rcases le_or_gt a (β 0) with h | h
    · rw [Finset.sum_eq_zero fun i _ => indicator_of_notMem
        (fun hi => (hi.1.trans_le h).not_ge (hβ.monotone (Fin.zero_le _))) _, top_le_iff.1 (top.ge.trans (x.anti h))]
      by_cases h₀ : a ≤ 0 <;> simp [indicator, h₀, h, not_le.1, not_lt.2]
    · rw [← step_value_eq_sum_indicators hβ hx h0 h]
      by_cases h₀ : a ≤ 0 <;> simp [indicator, h₀, h, h.not_ge, sub_eq_neg_add]
  rw [integratedDegree_eq_integral_of_int (integrable_centered_step_of_finite h0 fin)]
  simp only [e]
  have hIndicatorDiffIntegrable : Integrable fun a => (Ioc 0 (β 0)).indicator (fun _ =>
      f ⊤) a - (Ioc (β 0) 0).indicator (fun _ => f ⊤) a :=
    (int _ _ _).sub (int _ _ _)
  rw [integral_add hIndicatorDiffIntegrable (integrable_finsetSum _ fun i _ => int _ _ _),
    integral_sub (int _ _ _) (int _ _ _), integral_finsetSum _ fun i _ => int _ _ _]
  simp only [integral_indicator_const _ measurableSet_Ioc, smul_eq_mul]
  congr 1
  · rw [Real.volume_real_Ioc, Real.volume_real_Ioc, ← sub_mul, sub_zero, zero_sub, max_zero_sub_max_neg_zero_eq_self]
  · exact Finset.sum_congr rfl fun i _ => by rw [Real.volume_real_Ioc_of_le (hβ i.castSucc_lt_succ).le]

private theorem lintegral_sq_le_normFromZero_sq (x : Filtration2 L) {f : ℝ → ℝ} (hf : ∀ a, f a ^ (2 : ℝ) ≤ a ^ 2) :
    ∫⁻ a, ENNReal.ofReal (f a ^ (2 : ℝ)) ∂x.extendedGroupLaw ≤ ENNReal.ofReal (norm2 x ^ 2) := by
  rw [norm_sq_eq_integral_sq, ofReal_integral_eq_lintegral_ofReal (memLp_two_id2 x).integrable_sq (.of_forall fun a => sq_nonneg a)]
  exact lintegral_mono fun a => ENNReal.ofReal_le_ofReal (hf a)

private theorem lintegral_mul_le {μ : Measure ℝ} [IsFiniteMeasure μ] {s : ℝ → Set ℝ} {g : ℝ → ℝ}
    (h : ∀ t > 0, g t = μ.real (s t)) : ∫⁻ t in Ioi 0, ENNReal.ofReal (t * g t) ≤
      ENNReal.ofReal 2 * ∫⁻ t in Ioi 0, μ (s t) * ENNReal.ofReal (t ^ ((2 : ℝ) - 1)) := by
  refine le_trans (le_of_eq ?_) (le_mul_of_one_le_left zero_le (by simp))
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [h t ht, ENNReal.ofReal_mul (le_of_lt ht), ofReal_measureReal, mul_comm]
  norm_num

theorem upper_tail_le_normFromZero_sq (x : Filtration2 L) :
    ∫⁻ t in Ioi 0, ENNReal.ofReal (t * val (x.step t)) ≤ ENNReal.ofReal (norm2 x ^ 2) := by
  refine le_trans ?_ (lintegral_sq_le_normFromZero_sq x (f := fun a => max a 0) fun a => ?_)
  · rw [lintegral_rpow_eq_lintegral_meas_le_mul _ (f := fun a => max a 0) (ae_of_all _ fun a => le_max_right a 0)
      (by fun_prop) two_pos]
    refine lintegral_mul_le fun t ht => ?_
    rw [← distribution_Ici]
    congr 1
    ext a
    simp [ht.not_ge]
  · rcases le_total a 0 with h | h <;> simp [h, sq_nonneg]

theorem lower_tail_le_normFromZero_sq (x : Filtration2 L) :
    ∫⁻ t in Ioi 0, ENNReal.ofReal (t * (mass2 L - val (x.step (-t)))) ≤ ENNReal.ofReal (norm2 x ^ 2) := by
  refine le_trans ?_ (lintegral_sq_le_normFromZero_sq x (f := fun a => max (-a) 0) fun a => ?_)
  · rw [lintegral_rpow_eq_lintegral_meas_lt_mul _ (f := fun a => max (-a) 0)
      (ae_of_all _ fun a => le_max_right (-a) 0) (by fun_prop) two_pos]
    refine lintegral_mul_le fun t ht => ?_
    rw [← distribution_Iio]
    congr 1
    ext a
    simp [ht.le.not_gt, lt_neg]
  · rcases le_total a 0 with h | h <;> simp [h]

end FiltrationCost
end AuxiliaryTheory
