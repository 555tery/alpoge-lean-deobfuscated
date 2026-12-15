/- Reading edition
Decomposes paired coordinate shears into elementary updates, derives identities for paired
level weights and establishes logarithmic growth and approximate independence estimates
for integer processes.
-/

module

public import P.Auxiliary.S.SingleLevelElementsAndShearBounds
public import P.CoordinateModels.P.PrimeLatticeDistanceConstraints
public import P.Auxiliary.T.TransvectionCancellation
import P.Auxiliary.S.SmallPerturbationsAndCongruenceQuotients
import P.Auxiliary.A.AsymptoticBoxTransformations

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AuxiliaryTheory.CoordinateModels.PairedCoordinateShears2
open EffectiveMixedShimuraModelForm EffectiveMixedShimuraModelForm.GrowthScale

section Frames
variable {n : ℕ}

theorem zero_shear_eq_self (Z : IsPlaneNorm n → IntegerProcess) : survives (0 : CoordinateFamily IntegerSequence) Z = Z := by
  funext ⟨β, b⟩
  cases b <;> simp [survives]

def partialShear (s : Finset (SignedDigitExpansion n)) (y : CoordinateFamily IntegerSequence) (Z : IsPlaneNorm n →
    IntegerProcess) : IsPlaneNorm n → IntegerProcess
  | (β, false) => if β ∈ s then Z (β, false) + y β.slot • Z (β, true) else Z (β, false)
  | (β, true) => Z (β, true)

theorem partial_shear_empty (y : CoordinateFamily IntegerSequence) (Z : IsPlaneNorm n → IntegerProcess) : partialShear ∅ y Z = Z := by
  funext ⟨β, b⟩
  cases b <;> simp [partialShear]

theorem partial_shear_univ (y : CoordinateFamily IntegerSequence) (Z : IsPlaneNorm n → IntegerProcess) :
    partialShear Finset.univ y Z = survives y Z := by
  funext ⟨β, b⟩
  cases b <;> simp [partialShear, survives]

theorem partial_shear_insert {s : Finset (SignedDigitExpansion n)} {β : SignedDigitExpansion n} (hβ : β ∉ s)
    (y : CoordinateFamily IntegerSequence) (Z : IsPlaneNorm n → IntegerProcess) :
    partialShear (insert β s) y Z = TransvectionCancel.shearMatrix (β, false) (β, true) (y β.slot) (partialShear s y Z) := by
  funext ⟨γ, b⟩
  cases b
  · by_cases hγ : γ = β
    · simp [partialShear, TransvectionCancel.shearMatrix, hγ, hβ]
    · simp [partialShear, TransvectionCancel.shearMatrix, hγ]
  · simp [partialShear, TransvectionCancel.shearMatrix]

theorem shear_induction {P : (IsPlaneNorm n → IntegerProcess) → Prop} {y : CoordinateFamily IntegerSequence}
    {Z : IsPlaneNorm n → IntegerProcess} (base : P Z)
    (step : ∀ V β, P V → P (TransvectionCancel.shearMatrix (β, false) (β, true) (y β.slot) V)) : P (survives y Z) := by
  rw [← partial_shear_univ]
  induction (Finset.univ : Finset (SignedDigitExpansion n)) using Finset.induction_on with
  | empty => rwa [partial_shear_empty]
  | insert β s hβ ih => exact partial_shear_insert hβ y Z ▸ step _ β ih

def shearAddHom {A : Type} [CommRing A] (y : CoordinateFamily A) : (IsPlaneNorm n → A) →+ (IsPlaneNorm n → A) where
  toFun := survives y
  map_zero' := by
    funext ⟨β, b⟩
    cases b <;> simp [survives]
  map_add' v w := by
    funext ⟨β, b⟩
    cases b
    · simp only [survives, Pi.add_apply, smul_eq_mul]
      ring
    · rfl

theorem shear_add_hom_surjective {A : Type} [CommRing A] (y : CoordinateFamily A) : Function.Surjective (shearAddHom (n :=
    n) y) := fun v =>
  ⟨survives (-y) v, by
    funext ⟨β, b⟩
    cases b <;> simp [shearAddHom, survives]⟩

end Frames

section Weights
variable {n : ℕ}

theorem slot_eq_six_iff_none {β : SignedDigitExpansion n} : β.slot = 6 ↔ β = none := by
  rcases β with _ | ⟨l, j⟩
  · simp [SignedDigitExpansion.slot]
  · simpa [SignedDigitExpansion.slot] using (Fin.castSucc_lt_last l).ne

theorem level_lt_of_pos (hn : 0 < n) (β : SignedDigitExpansion n) : β.depth3 < n := by
  rcases β with _ | ⟨l, j⟩
  exacts [hn, j.2]

def ord2 (hn : 0 < n) (β : SignedDigitExpansion n) : Fin n := ⟨β.depth3, level_lt_of_pos hn β⟩

def representativeOrZero (s t : SignedDigitExpansion n → ℝ≥0) (α : IsPlaneNorm n) : ℝ≥0 := if α.2 then t α.1 else s α.1

theorem wt_eq_block_level_weights (hn : 0 < n) (s t : SignedDigitExpansion n → ℝ≥0) : wt s t = blockLevelWeights (fun α =>
    ord2 hn α.1) (representativeOrZero s t) := by
  funext q
  simp [wt, blockLevelWeights, levelWeight, ord2, representativeOrZero, Fin.ext_iff]

theorem wt_apply_false (hn : 0 < n) (s t : SignedDigitExpansion n → ℝ≥0) (β : SignedDigitExpansion n) (j : Fin n) :
    wt s t ((β, false), j) = levelWeight (ord2 hn β) (s β) j := by
  simp [wt_eq_block_level_weights hn, blockLevelWeights, representativeOrZero]

theorem wt_apply_true (hn : 0 < n) (s t : SignedDigitExpansion n → ℝ≥0) (β : SignedDigitExpansion n) (j : Fin n) :
    wt s t ((β, true), j) = levelWeight (ord2 hn β) (t β) j := by
  simp [wt_eq_block_level_weights hn, blockLevelWeights, representativeOrZero]

theorem wt_add (s s' t t' : SignedDigitExpansion n → ℝ≥0) : wt (s + s') (t + t') = wt s t + wt s' t' := by
  funext q
  simp only [wt, Pi.add_apply]
  split_ifs <;> simp

theorem wt_smul (ξ : ℝ≥0) (s t : SignedDigitExpansion n → ℝ≥0) : wt (ξ • s) (ξ • t) = ξ • wt s t := by
  funext q
  simp only [wt, Pi.smul_apply]
  split_ifs <;> simp

theorem wt_eq_zero_iff (hn : 0 < n) {s t : SignedDigitExpansion n → ℝ≥0} : wt s t = 0 ↔ s = 0 ∧ t = 0 := by
  refine ⟨fun h => ⟨funext fun β => ?_, funext fun β => ?_⟩, ?_⟩
  · simpa [wt_apply_false hn, levelWeight] using congrFun h ((β, false), ord2 hn β)
  · simpa [wt_apply_true hn, levelWeight] using congrFun h ((β, true), ord2 hn β)
  · rintro ⟨rfl, rfl⟩
    funext q
    simp [wt]

theorem wt_of_slot_six_indicator (hn : 0 < n) {s : SignedDigitExpansion n → ℝ≥0} (hs : ∀ β, s β =
    if SignedDigitExpansion.slot β = 6 then 1 else 0) :
    wt s 0 = fun p => if p.1 = (none, false) then levelWeight (ord2 hn none) 1 p.2 else 0 := by
  funext ⟨⟨β, b⟩, j⟩
  cases b
  · by_cases hβ : β = none <;> simp [wt_apply_false hn, hs, slot_eq_six_iff_none, hβ, levelWeight]
  · simp [wt]

end Weights

theorem eq_zero_of_K_eq_zero {R : GrowthScale} (W : HeightModel R) {σ : Type} [Fintype σ] {Z : σ →
    IntegerProcess} (h : HeightModel.StructuralData R Z)
    {a : σ × Fin R.n → ℝ≥0} (e : W.K Z a = 0) : a = 0 := by
  have sum := W.gram_combination_eq_sum h a a
  rw [e, GramCone.gram_zero_right, eq_comm] at sum
  have κ := W.growth
  funext ⟨α, j⟩
  have h₁ := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).1 sum α (Finset.mem_univ _)
  have h₂ := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).1 h₁ j (Finset.mem_univ _)
  have h₃ := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).1 h₂ j (Finset.mem_univ _)
  have h₄ := (mul_eq_zero.1 h₃).resolve_right (by positivity)
  simpa using h₄

variable {R : GrowthScale}

theorem tendsto_log_squared_div_scale : Tendsto (fun i => R.logSquaredScale i / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
  (Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero.comp tendsto_scale_atTop

theorem tendsto_mul_scale_div_scale2 (t : ℝ) : Tendsto (fun i => t * R.J i / R.J i) (R.U : Filter ℕ) (𝓝 t) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_scale_atTop.eventually_gt_atTop 0] with i hIndexJ
  rw [mul_div_cancel_right₀ _ hIndexJ.ne']

theorem log_squared_admissible_budget_zero : R.AdmissibleLogWidth R.logSquaredScale ∧ R.budget R.logSquaredScale = 0 :=
  admissible_of_tendsto_div_scale (Eventually.of_forall fun _ => le_rfl) two_pos tendsto_log_squared_div_scale

theorem mul_scale_admissible_budget {t : ℝ} (h0 : 0 < t) (h2 : t < 2) :
    R.AdmissibleLogWidth (fun i => t * R.J i) ∧ R.budget (fun i => t * R.J i) = t := by
  refine admissible_of_tendsto_div_scale ?_ h2 (tendsto_mul_scale_div_scale2 t)
  filter_upwards [tendsto_log_squared_div_scale.eventually_le_const h0, tendsto_scale_atTop.eventually_gt_atTop 0] with i hi hIndexJ
  rwa [div_le_iff₀ hIndexJ] at hi

theorem tendsto_log_size_div_scale {u : IntegerSequence} (h : R.ExpBounded u) : Tendsto (fun i => Real.log (max 1 |(u i : ℝ)|) / R.J i)
    (R.U : Filter ℕ) (𝓝 (R.budget fun i => Real.log (max 1 |(u i : ℝ)|))) := by
  have e : ∀ i, Real.log (max 1 |(u i : ℝ)|) = Real.log ((u i).natAbs : ℕ) := fun i => by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    rcases (u i).natAbs.eq_zero_or_pos with h0 | h0
    · simp [h0]
    · rw [max_eq_right (by exact_mod_cast h0)]
  simp only [e]
  obtain ⟨C, hC⟩ := h
  exact (ExpBounded.tendsto_log_div ⟨C, hC.mono fun i hi => by simpa using hi⟩).1

theorem tendsto_const_log_size_div_scale (c : ℤ) :
    Tendsto (fun i => Real.log (max 1 |(c : ℝ)|) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_scale_atTop

theorem eventually_scaled_size_le_exp {u : IntegerSequence} {r t : ℝ}
    (h : Tendsto (fun i => Real.log (max 1 |(u i : ℝ)|) / R.J i) (R.U : Filter ℕ) (𝓝 r)) (ht : r < t) :
    ∀ᶠ i in (R.U : Filter ℕ), R.J i * |(u i : ℝ)| * Real.exp (R.logSquaredScale i) ≤ Real.exp (t * R.J i) := by
  have lim := (BoxDistributions.tendsto_log_J_div_J.add h).add tendsto_log_squared_div_scale
  rw [zero_add, add_zero] at lim
  filter_upwards [lim.eventually_le_const ht, tendsto_scale_atTop.eventually_gt_atTop 0] with i hi hIndexJ
  rw [← add_div, ← add_div, div_le_iff₀ hIndexJ] at hi
  refine le_trans ?_ (Real.exp_le_exp.2 hi)
  rw [Real.exp_add, Real.exp_add, Real.exp_log hIndexJ, Real.exp_log (one_pos.trans_le (le_max_left _ _))]
  gcongr
  exact le_max_right _ _

theorem small_const_smul_of_log_squared_box {X : IntegerProcess} (h : R.BoxLaw X R.logSquaredScale) (c : ℤ) :
    R.Small2 ((c : IntegerSequence) • X) := fun ε hε => by
  refine TransvectionCancel.imported_below_smul h.le_ack_five_factorial_add _ ?_
  filter_upwards [eventually_scaled_size_le_exp (u := c) (tendsto_const_log_size_div_scale c) hε,
      tendsto_scale_atTop.eventually_ge_atTop 1] with i hi hIndexJ
  refine le_trans ?_ hi
  rw [mul_assoc]
  exact le_mul_of_one_le_left (by positivity) hIndexJ

theorem pair_smul_independence_error {σ : Type} [Fintype σ] {Z : σ → IntegerProcess} {z} (h : R.JointBoxLaw Z z)
    {α γ : σ} (hNonzero : γ ≠ α)
    (u : IntegerSequence) : R.IsInverseScaleError fun i => totalVariationDistance (pairConsistencyIndicator.map fun ω =>
        (Z α i ω, (u • Z γ) i ω))
      ((pairConsistencyIndicator.map (Z α i)).prod (pairConsistencyIndicator.map ((u • Z γ) i))) :=
  AuxiliarySummandComparison.linear_form_error_isBigO_inv_J (V := fun _ : Unit => u • Z γ) (h.1 α) (fun _ i => (h.1 γ i).comp (u i * ·))
    ((h.approx_indep_of_other_coords α (fun _ : Unit => γ) fun _ => hNonzero).comp (h.1 α) (fun _ => h.1 γ) fun _ i x => u i * x ()) ()

end AuxiliaryTheory.CoordinateModels.PairedCoordinateShears2
