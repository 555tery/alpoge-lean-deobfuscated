/- Reading edition
Identifies the logarithmic measure on [1,p) by transporting normalized √2 scaling to a
dense circle rotation for primes p ≥ 3.
-/

module

public import P.PrimeCoordinates.N.NormalizedScalingAndProfileIntegrability

@[expose] public section

open MeasureTheory
open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.NormalizedScaling

theorem eq_volume_of_dense_rotation_invariant {L : ℝ} [Fact (0 < L)] {θ : AddCircle L} (hθ : DenseRange fun n : ℤ => n • θ)
    (ν : Measure (AddCircle L)) [IsFiniteMeasure ν] (h : ν.map (θ + ·) = ν) (h1 : ν Set.univ = ENNReal.ofReal L) :
    ν = volume := by
  have comp : ∀ s t : AddCircle L, ν.map (s + ·) = ν → ν.map (t + ·) = ν → ν.map (s + t + ·) = ν :=
    fun s t hs ht => by
      conv_rhs => rw [← hs, ← ht, Measure.map_map (by fun_prop) (by fun_prop)]
      exact congrArg ν.map (funext fun x => add_assoc s t x)
  have neg : ν.map (-θ + ·) = ν := by
    conv_lhs => rw [← h, Measure.map_map (by fun_prop) (by fun_prop)]
    simp [Function.comp_def]
  have orbit : ∀ n : ℤ, ν.map (n • θ + ·) = ν := fun n => by
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih => simpa only [add_smul, one_smul] using comp _ _ ih h
    | pred n ih => simpa only [sub_eq_add_neg, add_smul, neg_smul, one_smul] using comp _ _ ih neg
  have : ν.IsAddLeftInvariant := ⟨fun t => ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => by
    have cont : Continuous fun s : AddCircle L => ∫ x, f (s + x) ∂ν := by
      simpa using continuous_parametric_integral_of_continuous (μ := ν)
        (f := fun s x : AddCircle L => f (s + x)) (by fun_prop) isCompact_univ
    have int : ∀ s : AddCircle L, ∫ x, f x ∂ν.map (s + ·) = ∫ x, f (s + x) ∂ν := fun s =>
      integral_map (by fun_prop) f.continuous.aestronglyMeasurable
    rw [int]
    exact hθ.induction_on t (isClosed_eq cont continuous_const) fun n => by rw [← int, orbit]⟩
  have e := Measure.isAddInvariant_eq_smul_of_compactSpace ν volume
  rw [e, Measure.smul_apply, AddCircle.measure_univ, ENNReal.smul_def, smul_eq_mul] at h1
  rw [e, ENNReal.coe_eq_one.1 ((ENNReal.mul_eq_right (by simpa using Fact.out) ENNReal.ofReal_ne_top).1 h1),
    one_smul]

variable {p : ℕ} [hp : Fact p.Prime]
instance factLogPrimePos : Fact (0 < Real.log p) := ⟨Real.log_pos one_lt_prime_cast2⟩

def logCircle (p : ℕ) (μ : ℝ) : AddCircle (Real.log p) := (Real.log μ : ℝ)
def expCircleRep (p : ℕ) [Fact p.Prime] (x : AddCircle (Real.log p)) : ℝ :=
  Real.exp (AddCircle.measurableEquivIco (Real.log p) 0 x)

omit hp in
theorem measurable_logCircle : Measurable (logCircle p) := AddCircle.measurable_mk'.comp Real.measurable_log
theorem measurable_expCircleRep : Measurable (expCircleRep p) :=
  Real.measurable_exp.comp (measurable_subtype_coe.comp (AddCircle.measurableEquivIco _ 0).measurable)
omit hp in
theorem log_mem_fundamental_interval {μ : ℝ} (h : μ ∈ Set.Ico (1 : ℝ) p) : Real.log μ ∈ Set.Ico 0 (0 + Real.log p) :=
  ⟨Real.log_nonneg h.1, by rw [zero_add]; exact Real.log_lt_log (one_pos.trans_le h.1) h.2⟩
theorem expCircleRep_logCircle {μ : ℝ} (h : μ ∈ Set.Ico (1 : ℝ) p) : expCircleRep p (logCircle p μ) = μ :=
  (congrArg Real.exp (AddCircle.equivIco_coe_of_mem (log_mem_fundamental_interval h))).trans (Real.exp_log (one_pos.trans_le h.1))
theorem map_expCircleRep_map_logCircle {m : Measure ℝ} (h : m (Set.Ico 1 (p : ℝ))ᶜ =
    0) : (m.map (logCircle p)).map (expCircleRep p) = m := by
  rw [Measure.map_map measurable_expCircleRep measurable_logCircle]
  exact (Measure.map_congr (Filter.mem_of_superset h fun _ => expCircleRep_logCircle)).trans Measure.map_id
theorem logCircle_normalized_scaling {c μ : ℝ} (hc : 0 < c) (h : 0 < μ) : logCircle p (fractionalScale p c μ) =
    logCircle p c + logCircle p μ := by
  rw [logCircle, logCircle, logCircle, log_normalized_scaling (mul_pos hc h), Real.log_mul hc.ne' h.ne',
      AddCircle.coe_sub, AddCircle.coe_add,
    ← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, sub_zero]

theorem map_logMeasure_log : (logMeasure p).map Real.log = volume.restrict (Set.Ico 0 (0 + Real.log p)) := by
  ext A hA
  have hB : MeasurableSet (Real.log ⁻¹' A ∩ Set.Ico (1 : ℝ) p) :=
    (Real.measurable_log hA).inter measurableSet_Ico
  have pos : ∀ μ ∈ Real.log ⁻¹' A ∩ Set.Ico (1 : ℝ) p, 0 < μ := fun μ h => one_pos.trans_le h.2.1
  have hLogImage : Real.log '' (Real.log ⁻¹' A ∩ Set.Ico (1 : ℝ) p) = A ∩ Set.Ico 0 (0 + Real.log p) := by
    refine Set.Subset.antisymm (by rintro _ ⟨μ, h, rfl⟩; exact ⟨h.1, log_mem_fundamental_interval h.2⟩) fun t ht => ?_
    refine ⟨Real.exp t, ⟨by simpa using ht.1, Real.one_le_exp ht.2.1, ?_⟩, Real.log_exp t⟩
    rw [← Real.lt_log_iff_exp_lt (one_pos.trans one_lt_prime_cast2), ← zero_add (Real.log p)]
    exact ht.2.2
  have := lintegral_image_eq_lintegral_abs_deriv_mul hB
    (fun μ h => (Real.hasDerivAt_log (pos μ h).ne').hasDerivWithinAt) (Real.log_injOn_pos.mono pos) 1
  rw [hLogImage] at this
  rw [Measure.map_apply Real.measurable_log hA, logMeasure, withDensity_apply _ (Real.measurable_log hA),
    Measure.restrict_restrict (Real.measurable_log hA), Measure.restrict_apply hA, ← setLIntegral_one, ← Pi.one_def,
    this]
  refine setLIntegral_congr_fun hB fun μ h => ?_
  simp [abs_of_pos (pos μ h)]

theorem map_logMeasure_logCircle : (logMeasure p).map (logCircle p) = volume := by
  rw [← (AddCircle.measurePreserving_mk (Real.log p) 0).map_eq, ← Measure.restrict_congr_set Ico_ae_eq_Ioc,
    ← map_logMeasure_log, Measure.map_map AddCircle.measurable_mk' Real.measurable_log]
  rfl

omit hp in
theorem logMeasure_compl_Ico_eq_zero : logMeasure p (Set.Ico 1 (p : ℝ))ᶜ = 0 :=
  withDensity_absolutelyContinuous _ _ (by rw [Measure.restrict_apply measurableSet_Ico.compl]; simp)

theorem dense_zsmul_logCircle_sqrt_two (h3 : 3 ≤ p) : DenseRange fun n : ℤ => n • logCircle p √2 := by
  rw [AddCircle.denseRange_zsmul_iff, addOrderOf_eq_zero_iff']
  intro n hn h
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff _).1 ((AddCircle.coe_nsmul ..).trans h)
  have hLogPPos : 0 < Real.log p := Fact.out
  have hLogTwoPos : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [Real.log_sqrt zero_le_two, zsmul_eq_mul, nsmul_eq_mul] at hk
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (a := k) (by
    have : (0 : ℝ) ≤ k * Real.log p := hk ▸ by positivity
    exact_mod_cast nonneg_of_mul_nonneg_left this hLogPPos)
  have e : ((p ^ (2 * k) : ℕ) : ℝ) = ((2 ^ n : ℕ) : ℝ) := by
    refine Real.log_injOn_pos (by simp [hp.out.pos]) (by simp) ?_
    push_cast at hk ⊢
    rw [Real.log_pow, Real.log_pow]
    push_cast
    linarith
  have dvd : 2 ∣ p ^ (2 * k) := Nat.cast_injective e ▸ dvd_pow_self 2 hn.ne'
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp.out).1 (Nat.prime_two.dvd_of_dvd_pow dvd)
  omega

theorem eq_logMeasure_of_sqrt_two_invariant (h3 : 3 ≤ p) (m : Measure ℝ) [IsFiniteMeasure m] (h0 : m (Set.Ico 1 (p : ℝ))ᶜ = 0)
    (h1 : m.real Set.univ = Real.log p) (h : m.map (fractionalScale p √2) = m) : m = logMeasure p := by
  rw [← map_expCircleRep_map_logCircle h0, ← map_expCircleRep_map_logCircle (logMeasure_compl_Ico_eq_zero (p :=
      p)), map_logMeasure_logCircle]
  refine congrArg _ (eq_volume_of_dense_rotation_invariant (dense_zsmul_logCircle_sqrt_two h3) _ ?_ ?_)
  · conv_rhs => rw [← h]
    rw [Measure.map_map (by fun_prop) measurable_logCircle, Measure.map_map measurable_logCircle (measurable_normalized_scaling _)]
    refine Measure.map_congr (Filter.mem_of_superset h0 fun μ hμ => ?_)
    exact (logCircle_normalized_scaling (by positivity) (one_pos.trans_le hμ.1)).symm
  · rw [Measure.map_apply measurable_logCircle .univ, Set.preimage_univ, ← h1, ofReal_measureReal]

end AuxiliaryTheory.PrimeCoordinates.NormalizedScaling
