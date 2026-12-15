/- Reading edition
Combines integer interval distribution estimates with growth bounds to control coprime
linear combinations and simultaneous modular reductions of transformed coordinate
families.
-/

module

public import P.Auxiliary.I.IntegerBoxDistributionEstimates

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.BoxDistributions
open GrowthScale ModularEquidistribution

variable {R : GrowthScale} {σ κ τ : Type} [Fintype σ] [Fintype κ] [Fintype τ]

theorem tendsto_log_J_div_J : Tendsto (fun i => Real.log (R.J i) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_scale_atTop

theorem eventually_one_le_log_J : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Real.log (R.J i) :=
  (Real.tendsto_log_atTop.comp tendsto_scale_atTop).eventually_ge_atTop 1

theorem eventually_J_le_exp_of_scale {z : ℕ → ℝ} (hz : R.AdmissibleLogWidth z) : ∀ᶠ i in (R.U : Filter ℕ), R.J i ≤ Real.exp (z i) := by
  filter_upwards [hz.1, eventually_one_le_log_J, eventually_J_pos] with i h₁ h₂ hIndexJ
  rw [← Real.log_le_iff_le_exp hIndexJ]
  rw [logSquaredScale] at h₁
  nlinarith

theorem linear_form_error_isBigO_inv_J {x y : ℕ → ℝ} {a c : ℕ → ℕ} (hx : R.AdmissibleLogWidth x) (h : ∀ᶠ i in (R.U : Filter ℕ),
    1 ≤ c i ∧ R.J i * c i ≤ Real.exp (y i) ∧ R.J i * (a i * Real.exp (y i)) ≤ c i * Real.exp (x i)) :
    R.IsInverseScaleError fun i => 2 * (a i * Real.exp (y i) / c i + 1) / Real.exp (x i) + 2 * c i / Real.exp (y i) +
      2 * c i / Real.exp (x i + Real.log (c i)) := by
  refine IsInverseScaleError.add (IsInverseScaleError.add ?_ (small_of_J_mul_le_exp (h.mono fun _ h => h.2.1))) (small_of_J_mul_le_exp ?_)
  · refine isBigO_of_le2 (const_div_J_small 4) (fun i => by positivity) ?_
    filter_upwards [h, eventually_J_le_exp_of_scale hx, eventually_J_pos] with i h hx hIndexJ
    have hc : (0 : ℝ) < c i := by exact_mod_cast h.1
    have h₁ : R.J i * (a i * Real.exp (y i) / c i) ≤ Real.exp (x i) := by
      rw [← mul_div_assoc, div_le_iff₀' hc]
      exact h.2.2
    rw [div_le_div_iff₀ (Real.exp_pos _) hIndexJ]
    linarith
  · filter_upwards [h, eventually_J_le_exp_of_scale hx] with i h hx
    have hc : (0 : ℝ) < c i := by exact_mod_cast h.1
    rw [Real.exp_add, Real.exp_log hc]
    gcongr

theorem map_pi_pair_of_ne (μ : σ → Measure ℤ) [∀ α, IsProbabilityMeasure (μ α)] {α γ : σ} (hNonzero : α ≠ γ) :
    (Measure.pi μ).map (fun v => (v α, v γ)) = (μ α).prod (μ γ) := by
  have h := (iIndepFun_pi (μ := μ) (X := fun _ x => x) fun _ => aemeasurable_id).indepFun hNonzero
  rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply α).aemeasurable
    (measurable_pi_apply γ).aemeasurable).1 h, (measurePreserving_eval μ α).map_eq, (measurePreserving_eval μ γ).map_eq]

theorem box_of_coprime_linear_form {Z : σ → IntegerProcess} {z : σ → ℕ → ℝ} (h : R.JointBoxLaw Z z) {α γ :
    σ} (hNonzero : α ≠ γ) {a c : ℕ → ℕ}
    (hac : ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (a i) (c i))
    (hc : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ c i ∧ R.J i * c i ≤ Real.exp (z γ i) ∧
      R.J i * (a i * Real.exp (z γ i)) ≤ c i * Real.exp (z α i))
    (hs : R.AdmissibleLogWidth fun i => z α i + Real.log (c i)) :
    R.BoxLaw (constantLift c • Z α + constantLift a • Z γ) fun i => z α i + Real.log (c i) := by
  refine box_law_of_small_total_variation (fun i => ((h.1 α i).pair2 (h.1 γ i)).comp fun v => c i * v.1 + a i * v.2) hs ?_
  refine ((h.map_total_variation_is_small fun i v => (c i : ℤ) * v α + a i * v γ).add (linear_form_error_isBigO_inv_J (h.2.1 α) hc)).mono'
    (Eventually.of_forall fun _ => total_variation_nonneg _ _) ?_
  filter_upwards [hac, hc] with i hac hc
  refine (total_variation_triangle _ _ _).trans (add_le_add le_rfl ?_)
  have := linear_form_box_error_le (z α i) (z γ i) hc.1 hac
  rwa [← map_pi_pair_of_ne (fun α => box_estimate_of_components (z α i)) hNonzero,
      Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    at this

theorem mod_error_isBigO_inv_J_of_budget {z : ℕ → ℝ} {t : ℝ} (hz : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 t)) {Q : ℕ → ℕ}
    (h1 : ∀ i, 1 ≤ Q i) (hE : R.ExpBounded (constantLift Q)) (hQ : Q = 1 ∨ R.budget (fun i => Real.log (Q i)) < t) :
    R.IsInverseScaleError fun i => totalVariationDistance ((box_estimate_of_components (z i)).map fun x =>
        x % (Q i : ℤ)) (uniformMod (Q i)) := by
  rcases hQ with hQ | hQ
  · simp only [hQ, Pi.one_apply, Nat.cast_one, map_mod_one_eq_uniformMod_one, total_variation_self]
    exact zero_is_small
  refine (small_of_J_mul_le_exp ?_).mono (fun _ => total_variation_nonneg _ _) fun i => tvDist_box_mod_le _ (h1 i)
  have h₁ := tendsto_log_J_div_J.add hE.tendsto_log_div.1
  rw [zero_add] at h₁
  filter_upwards [h₁.eventually_lt hz hQ, eventually_J_pos] with i hi hIndexJ
  have hQiPos : (0 : ℝ) < Q i := by exact_mod_cast h1 i
  rw [← add_div, div_lt_div_iff_of_pos_right hIndexJ, ← Real.log_mul hIndexJ.ne' hQiPos.ne'] at hi
  exact ((Real.log_lt_iff_lt_exp (mul_pos hIndexJ hQiPos)).1 hi).le

theorem paired_linear_form_mod_estimate {X Y : κ → IntegerProcess} {W : τ → IntegerProcess} {x y : ℕ → ℝ} {w : τ → ℕ → ℝ} {u : ℕ → ℕ}
    (h : R.JointBoxLaw (Sum.elim X (Sum.elim Y W)) (Sum.elim (fun _ => x) (Sum.elim (fun _ => y) w)))
    (hu : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ u i ∧ R.J i * u i ≤ Real.exp (y i) ∧
      R.J i * ((1 : ℕ) * Real.exp (y i)) ≤ u i * Real.exp (x i)) {t t' : ℝ}
    (ht : Tendsto (fun i => (x i + Real.log (u i)) / R.J i) (R.U : Filter ℕ) (𝓝 t))
    (ht' : Tendsto (fun i => (y i - Real.log (u i)) / R.J i) (R.U : Filter ℕ) (𝓝 t')) :
    R.UniformResiduesBelowDepth (Sum.elim (fun k => constantLift u • X k + Y k) (Sum.elim X W))
      (Sum.elim (fun _ => t) (Sum.elim (fun _ => t') fun β => R.budget (w β))) := by
  intro Q h1 hE hQ
  have hOneLeQ : ∀ s i, (1 : ℤ) ≤ Q s i := fun s i => by exact_mod_cast h1 s i
  let φ : ℕ → κ → ℤ × ℤ → ℤ × ℤ := fun i k v => ((u i * v.1 + v.2) % Q (.inl k) i, v.1 % Q (.inr (.inl k)) i)
  let ψ : ℕ → τ → ℤ → ℤ := fun i β v => v % Q (.inr (.inr β)) i
  have hBoxProd : ∀ k, R.IsInverseScaleError fun i => totalVariationDistance (((box_estimate_of_components
      (x i)).prod (box_estimate_of_components (y i))).map (φ i k))
      ((uniformMod (Q (.inl k) i)).prod (uniformMod (Q (.inr (.inl k)) i))) := fun k => by
    have hx : R.AdmissibleLogWidth x := h.2.1 (.inl k)
    refine ((linear_form_error_isBigO_inv_J (a := fun _ => 1) hx hu).add ((mod_error_isBigO_inv_J_of_budget ht
        (h1 (.inl k)) (hE _) (hQ _)).add
      (mod_error_isBigO_inv_J_of_budget ht' (h1 (.inr (.inl k))) (hE _) (hQ _)))).mono' (Eventually.of_forall fun _ =>
          total_variation_nonneg _ _) ?_
    filter_upwards [hu] with i hu using linear_form_pair_mod_error_le _ _ hu.1 (hOneLeQ _ _) (hOneLeQ _ _)
  have hW : ∀ β, R.IsInverseScaleError fun i => totalVariationDistance ((box_estimate_of_components (w β i)).map (ψ i β))
      (uniformMod (Q (.inr (.inr β)) i)) := fun β =>
    have hw : R.AdmissibleLogWidth (w β) := h.2.1 (.inr (.inr β))
    mod_error_isBigO_inv_J_of_budget hw.tendsto_pairing (h1 _) (hE _) (hQ (.inr (.inr β)))
  have hProdSpec := h.map_total_variation_is_small fun i v =>
    exists_pow_eval_lower_bound (fun k => φ i k (v (.inl k), v (.inr (.inl k))), fun β => ψ i β (v (.inr (.inr β))))
  refine (hProdSpec.add ((IsInverseScaleError.sum2 hBoxProd).add (IsInverseScaleError.sum2 hW))).mono (fun _ =>
      total_variation_nonneg _ _) fun i => ?_
  have := fun s => isProbabilityMeasure_uniformMod (hOneLeQ s i)
  have hBoxComp := pi_block_map_error_le_sum (fun s => box_estimate_of_components (Sum.elim (fun _ => x) (Sum.elim (fun _ => y) w) s i))
    (fun s => uniformMod (Q s i)) (φ i) (ψ i)
  simp only [Sum.elim_inl, Sum.elim_inr] at hBoxComp
  refine (total_variation_triangle _ _ _).trans (add_le_add (le_of_eq ?_) hBoxComp)
  refine congrArg (fun F => totalVariationDistance (pairConsistencyIndicator.map F) _) (funext fun ω => funext fun s => ?_)
  rcases s with k | k | β <;> rfl

end AuxiliaryTheory.EffectiveMixedShimuraModelForm.BoxDistributions
