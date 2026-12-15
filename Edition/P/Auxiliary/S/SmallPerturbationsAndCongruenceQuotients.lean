/- Reading edition
Shows how small dependent shifts preserve approximate box laws and independence, controls
accumulated scale changes, and reconstructs congruent variables using bounded integer
quotients.
-/

module

public import P.Auxiliary.H.HeightModelWeightAndGramEstimates

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.AuxiliarySummandComparison
open GrowthScale

variable {R : GrowthScale} {τ : Type} [Fintype τ]

theorem imported_below_smul {Y : IntegerProcess} {N N' : ℕ → ℝ} (h : R.ImportedBelow Y N) {u : IntegerSequence}
    (hu : ∀ᶠ i in (R.U : Filter ℕ), |(u i : ℝ)| * N i ≤ N' i) : R.ImportedBelow (u • Y) N' := by
  refine IsInverseScaleError.mono' h (Eventually.of_forall fun _ => measureReal_nonneg) (hu.mono fun i hi => ?_)
  refine measureReal_mono fun ω hω => ?_
  by_contra hle
  have hY : |(Y i ω : ℝ)| ≤ N i := not_lt.1 hle
  have hlt : N' i < |((u i * Y i ω : ℤ) : ℝ)| := hω
  rw [Int.cast_mul, abs_mul] at hlt
  exact absurd ((mul_le_mul_of_nonneg_left hY (abs_nonneg _)).trans hi) (not_le.2 hlt)

theorem linear_form_error_isBigO_inv_J {Z : IntegerProcess} {V : τ → IntegerProcess} (l : ∀ i, Loc (Z i)) (l' : ∀ β i,
    Loc (V β i)) (h : R.ApproxIndependent Z V)
    (β : τ) : R.IsInverseScaleError fun i => totalVariationDistance (pairConsistencyIndicator.map fun ω =>
        (Z i ω, V β i ω)) ((pairConsistencyIndicator.map (Z i)).prod (pairConsistencyIndicator.map (V β i))) := by
  refine IsInverseScaleError.mono h (fun _ => total_variation_nonneg _ _) fun i => ?_
  have := total_variation_map_le (pairConsistencyIndicator.map fun ω => (Z i ω, fun α =>
      V α i ω)) ((pairConsistencyIndicator.map (Z i)).prod (pairConsistencyIndicator.map fun ω α => V α i ω))
    (Prod.map id fun x => x β)
  rwa [Measure.map_map Measurable.of_discrete ((measurable_of_local (l i)).prodMk (measurable_local_family (l' · i))),
    ← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id,
    Measure.map_map Measurable.of_discrete (measurable_local_family (l' · i))] at this

theorem box_indep_add_small_smul {Z : IntegerProcess} {z} {V : τ → IntegerProcess} (h : R.BoxLaw Z z) (l : ∀ β i, Loc (V β i))
    (hi : R.ApproxIndependent Z V) (u : IntegerSequence) (β : τ) (hb : R.ImportedBelow (u • V β) fun i => Real.exp (z i) / R.J i) :
    R.BoxLaw (Z + u • V β) z ∧ R.ApproxIndependent (Z + u • V β) V :=
  box_indep_add_small_shift h l hi (fun i x => u i * x β) ⟨1, by simp only [one_mul]; exact hb⟩

theorem box_of_approx_eq {Z Z' : IntegerProcess} {z} (h : R.BoxLaw Z z) (l : ∀ i, Loc (Z' i)) (e : R.ApproxEqualProcesses Z Z') :
    R.BoxLaw Z' z :=
  JointBoxLaw.of_close_laws h (fun _ => l) (close_laws_of_small_disagreement h.1 (fun _ => l) fun _ => e)

theorem approx_eq_add_left (V : IntegerProcess) {Z Z' : IntegerProcess} (e : R.ApproxEqualProcesses Z Z') :
    R.ApproxEqualProcesses (V + Z) (V + Z') :=
  IsInverseScaleError.mono e (fun _ => measureReal_nonneg) fun i =>
    measureReal_mono fun ω hω hc => hω (congrArg (V i ω + ·) hc)

theorem box_family_pair_swap {X Y : IntegerProcess} {x y} (h : R.JointBoxLaw ![X, Y] ![x, y]) : R.JointBoxLaw ![Y, X] ![y, x] := by
  have := h.comp ⟨![1, 0], by decide⟩
  convert this using 1 <;> funext a <;> fin_cases a <;> rfl

theorem box_pair_of_indep_family {Z : IntegerProcess} {z} {V : τ → IntegerProcess} (h : R.BoxLaw Z z) (l : ∀ β i, Loc (V β i))
    (hi : R.ApproxIndependent Z V) (β : τ) {v} (hWitness : R.BoxLaw (V β) v) : R.JointBoxLaw ![Z, V β] ![z, v] :=
  ModularEquidistribution.pair_level_of_indep h hWitness (hi.comp (h.1 ()) l fun _ _ x => x β)

theorem eventually_pow_mul_exp_le {u : IntegerSequence} (hu : ∀ i, 0 ≤ u i) {z : ℕ → ℕ → ℝ} {r : ℕ}
    (h : ∀ α < r, ∀ᶠ i in (R.U : Filter ℕ), R.J i * u i * Real.exp (z (α + 1) i) ≤ Real.exp (z α i)) :
    ∀ᶠ i in (R.U : Filter ℕ), |((u ^ r) i : ℝ)| * Real.exp (z r i) ≤ Real.exp (z 0 i) := by
  induction r with
  | zero => simp
  | succ r ih =>
    filter_upwards [ih fun α hα => h α (by omega), h r r.lt_succ_self, tendsto_scale_atTop.eventually_ge_atTop 1]
      with i h₁ h₂ hIndexJ
    have h0 : (0 : ℝ) ≤ u i := by exact_mod_cast hu i
    have h₃ : u i * Real.exp (z (r + 1) i) ≤ Real.exp (z r i) := by
      refine le_trans ?_ h₂
      rw [mul_assoc]
      exact le_mul_of_one_le_left (by positivity) hIndexJ
    rw [Pi.pow_apply, Int.cast_pow, abs_of_nonneg (by positivity)] at h₁ ⊢
    rw [pow_succ, mul_assoc]
    exact (mul_le_mul_of_nonneg_left h₃ (by positivity)).trans h₁

theorem rank_multiplier_nonneg (𝔭 : Place2) (i : ℕ) : 0 ≤ 𝔭.convolveMatrix i := by
  cases 𝔭 <;> simp [Place2.convolveMatrix]

noncomputable abbrev chainIndex (R : GrowthScale) (i : ℕ) : ℝ := Real.log (2 * R.J i ^ 2 * R.P₀ i)

theorem one_le_initial_power {i : ℕ} (hIndexJ : 1 ≤ R.J i) : (1 : ℝ) ≤ R.P₀ i := (one_le_pow₀ hIndexJ).trans (Nat.le_ceil _)

theorem one_le_scale_shift_factor {i : ℕ} (hIndexJ : 1 ≤ R.J i) : 1 ≤ 2 * R.J i ^ 2 * R.P₀ i :=
  one_le_mul_of_one_le_of_one_le (by nlinarith) (one_le_initial_power hIndexJ)

theorem exp_scale_shift {i : ℕ} (hIndexJ : 1 ≤ R.J i) : Real.exp (chainIndex R i) = 2 * R.J i ^ 2 * R.P₀ i :=
  Real.exp_log (zero_lt_one.trans_le (one_le_scale_shift_factor hIndexJ))

theorem tendsto_scale_shift_div_J : Tendsto (fun i => chainIndex R i / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
  have hLogBound28 : Tendsto (fun i => 14 * (Real.log (R.J i) / R.J i)) (R.U : Filter ℕ) (𝓝 0) := by
    simpa using (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp (tendsto_scale_atTop (R := R))).const_mul 14
  refine squeeze_zero' ?_ ?_ hLogBound28
  · filter_upwards [tendsto_scale_atTop.eventually_ge_atTop 1] with i hIndexJ
    exact div_nonneg (Real.log_nonneg (one_le_scale_shift_factor hIndexJ)) (zero_le_one.trans hIndexJ)
  · filter_upwards [tendsto_scale_atTop.eventually_ge_atTop 2] with i hIndexJ
    have hJ1 : 1 ≤ R.J i := one_le_two.trans hIndexJ
    have hP : (R.P₀ i : ℝ) ≤ 2 * R.J i ^ 10 := by
      have := Nat.ceil_lt_add_one (zero_le_one.trans (one_le_pow₀ (n := 10) hJ1))
      have h1 := one_le_pow₀ (n := 10) hJ1
      rw [P₀]
      linarith
    have hle : 2 * R.J i ^ 2 * R.P₀ i ≤ R.J i ^ 14 :=
      calc 2 * R.J i ^ 2 * R.P₀ i ≤ R.J i * R.J i ^ 2 * (R.J i * R.J i ^ 10) := by
            gcongr
            exact hP.trans (by gcongr)
        _ = R.J i ^ 14 := by ring
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (zero_le_one.trans hJ1)
    refine (Real.log_le_log (zero_lt_one.trans_le (one_le_scale_shift_factor hJ1)) hle).trans_eq ?_
    rw [Real.log_pow]
    norm_num

theorem scale_add_nat_mul_shift {z : ℕ → ℝ} (h : R.AdmissibleLogWidth z) (k : ℕ) : R.AdmissibleLogWidth fun i =>
    z i + k * chainIndex R i := by
  refine (admissible_of_tendsto_div_scale ?_ h.budget_mem_Ico.2 ?_).1
  · filter_upwards [h.1, tendsto_scale_atTop.eventually_ge_atTop 1] with i hi hIndexJ
    exact hi.trans (le_add_of_nonneg_right (mul_nonneg k.cast_nonneg (Real.log_nonneg (one_le_scale_shift_factor hIndexJ))))
  · simpa only [add_div, mul_div_assoc, mul_zero, add_zero] using h.tendsto_pairing.add (tendsto_scale_shift_div_J.const_mul (k : ℝ))

variable {P : ℕ → ℕ}

theorem withinBounds_fin_of_eventually (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.joinShiftedUnit i) : (Place2.fin P).withinBounds R := by
  refine ⟨?_, ⟨11, ?_⟩, fun u hu => by cases hu⟩
  · filter_upwards [hP, tendsto_scale_atTop.eventually_ge_atTop 1] with i hi hIndexJ using (R.mem_coefficient_window_iff
      hi hIndexJ).1.two_le
  · filter_upwards [hP, tendsto_scale_atTop.eventually_ge_atTop 2] with i hi hIndexJ
    have hJLeExp : R.J i ≤ Real.exp (R.J i) := by linarith [Real.add_one_le_exp (R.J i)]
    calc |((constantLift (Place2.fin P).u i : ℤ) : ℝ)| = P i := by simp [Place2.u]
      _ ≤ 2 * R.J i ^ 10 := (R.mem_coefficient_window_iff hi (one_le_two.trans     hIndexJ)).2.2.1
      _ ≤ Real.exp (R.J i) * Real.exp (R.J i) ^ 10 := by        gcongr; exact hIndexJ.trans hJLeExp
      _ = Real.exp (11 * R.J i) := by rw [← pow_succ',          ← Real.exp_nat_mul]; norm_num

theorem eventually_prime_pow_exp_bounds (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.joinShiftedUnit i) {z : ℕ →
    ℝ} (hz : R.AdmissibleLogWidth z) (r : ℕ) :
    ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ P i ^ r ∧ R.J i * (P i ^ r : ℕ) ≤ Real.exp (z i) := by
  filter_upwards [hP, hz.1, tendsto_scale_atTop.eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp tendsto_scale_atTop).eventually_ge_atTop ((11 * r + 1 : ℕ) : ℝ)] with i hi hz hIndexJ hLogBound28
  obtain ⟨hprime, -, hPrimeAux, -⟩ := R.mem_coefficient_window_iff hi (one_le_two.trans hIndexJ)
  have hpos : 0 < R.J i := two_pos.trans_le hIndexJ
  refine ⟨Nat.one_le_pow _ _ hprime.pos, ?_⟩
  calc R.J i * (P i ^ r : ℕ) = R.J i * (P i : ℝ) ^ r := by rw [Nat.cast_pow]
    _ ≤ R.J i * (R.J i * R.J i ^ 10) ^ r := by gcongr; exact hPrimeAux.trans (by gcongr)
    _ = R.J i ^ (11 * r + 1) := by ring
    _ = Real.exp ((11 * r + 1 : ℕ) * Real.log (R.J i)) := by rw [Real.exp_nat_mul, Real.exp_log hpos]
    _ ≤ Real.exp (Real.log (R.J i) ^ 2) := by
      rw [sq]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hLogBound28 (Real.log_nonneg (one_le_two.trans hIndexJ)))
    _ ≤ Real.exp (z i) := Real.exp_le_exp.2 hz

def differenceQuotient (Q : ℕ → ℕ) (X X₂ : IntegerProcess) : IntegerProcess := fun i ω => (X₂ i ω - X i ω) / Q i

theorem loc_difference_quotient (Q : ℕ → ℕ) {X X₂ : IntegerProcess} (l : ∀ i, Loc (X i)) (l₂ : ∀ i, Loc (X₂ i)) (i : ℕ) :
    Loc (differenceQuotient Q X X₂ i) :=
  ((l i).pair2 (l₂ i)).comp fun c => (c.2 - c.1) / (Q i : ℤ)

theorem approx_eq_add_mul_quotient {Q : ℕ → ℕ} {X X₂ : IntegerProcess} (h : R.CompatibleOrder Q X X₂) :
    R.ApproxEqualProcesses X₂ (X + constantLift Q • differenceQuotient Q X X₂) := by
  refine IsInverseScaleError.mono h (fun _ => measureReal_nonneg) fun i => measureReal_mono fun ω hω hc => hω ?_
  change X₂ i ω = X i ω + Q i * ((X₂ i ω - X i ω) / Q i)
  rw [Int.mul_ediv_cancel' hc.dvd, add_sub_cancel]

theorem difference_quotient_imported_below (Q : ℕ → ℕ) {X X₂ : IntegerProcess} {z} (h : R.BoxLaw X z) (h₂ : R.BoxLaw X₂ z) {N : ℕ → ℝ}
    (hN : ∀ᶠ i in (R.U : Filter ℕ), 2 * Real.exp (z i) ≤ N i) : R.ImportedBelow (differenceQuotient Q X X₂) N := by
  refine IsInverseScaleError.mono' (IsInverseScaleError.add h.le_ack_five_factorial_add h₂.le_ack_five_factorial_add)
      (Eventually.of_forall fun _ => measureReal_nonneg)
    (hN.mono fun i hi => ?_)
  refine (measureReal_mono fun ω hω => ?_).trans (measureReal_union_le _ _)
  by_contra hc
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hc
  have hq : |(differenceQuotient Q X X₂ i ω : ℝ)| ≤ |(X₂ i ω : ℝ) - X i ω| := by
    exact_mod_cast Int.abs_ediv_le_abs (X₂ i ω - X i ω) (Q i)
  have hlt : N i < |(differenceQuotient Q X X₂ i ω : ℝ)| := hω
  linarith [abs_sub (X₂ i ω : ℝ) (X i ω), hc.1, hc.2]

end AuxiliaryTheory.EffectiveMixedShimuraModelForm.AuxiliarySummandComparison
