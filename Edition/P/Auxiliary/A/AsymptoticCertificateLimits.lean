/- Reading edition
Passes scale hypotheses to the ultrafilter limit along primes in a window. Combines
eventual error bounds, choice of approximating shears, and little-o estimates to produce
height bounds and asymptotically vanishing reduction distances.
-/

module

public import P.Auxiliary.C.CeilingLogPowerAsymptotics
public import P.Auxiliary.A.AdmissibleFiltrationsAndLevelWitnesses
public import P.Auxiliary.F.FiniteFieldSchemeShearEstimates

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.ScaleAssembly
open GrowthScale

variable {A : ArithmeticModel} {d : DegreeTheory A} {R : GrowthScale} {b C : ℕ} {Λ : ℝ → Finset ℝ}
  {ζ : ℝ → ∀ P : Nat.Primes, PrimePowerCombination (p := P) (A.res P) R.n} {κ : ℝ}

theorem segmentPoint {q : ℝ → Prop} (h : ∀ᶠ J in atTop, q J) : ∀ᶠ i in (R.U : Filter ℕ), q (R.J i) := tendsto_scale_atTop.eventually h

theorem eventually_prime_in_window :
    ∀ᶠ p in R.indexedPrimeFilter, R.J p.1 ^ 10 ≤ ((p.2 : ℕ) : ℝ) ∧ ((p.2 : ℕ) : ℝ) ≤ 2 * R.J p.1 ^ 10 := by
  rw [R.eventually_primesFilter_iff]
  filter_upwards [R.eventually_mem_primeWindow, R.tendsto_fst_primeFilter.eventually (segmentPoint
      (eventually_ge_atTop 1))] with p h hIndexJ _
  exact ⟨(R.mem_coefficient_window_iff h hIndexJ).2.1, (R.mem_coefficient_window_iff h hIndexJ).2.2.1⟩

theorem eventually_scale_le_prime : ∀ᶠ p in R.indexedPrimeFilter, R.J p.1 ≤ ((p.2 : ℕ) : ℝ) := by
  filter_upwards [eventually_prime_in_window, R.tendsto_fst_primesFilter.eventually (segmentPoint
      (eventually_ge_atTop 1))] with p h hIndexJ
  exact (le_self_pow₀ hIndexJ (by norm_num)).trans h.1

theorem eventually_tensor_admissible (hT : ∀ᶠ J in atTop, ScaleHypotheses d b C J (Λ J) (ζ J)) : ∀ᶠ p in R.indexedPrimeFilter,
    PrimePowerCombinationLaws (ζ (R.J p.1) p.2) (ackermannBound2 (R.J p.1) (Λ (R.J p.1))) (linearBudget (R.J p.1)
        (Λ (R.J p.1))) (ceilLogPow b (R.J p.1)) := by
  filter_upwards [eventually_prime_in_window, R.tendsto_fst_primesFilter.eventually (segmentPoint hT)] with p joinShiftedUnit h
  obtain ⟨𝒥, hζ, -⟩ := h.spanningFamily
  have := schemeTensor_bound (𝒥 p.2 joinShiftedUnit.1 joinShiftedUnit.2) (ceilLogPow b (R.J p.1)) (eta_of_scale_bounds h.hLogLarge)
    fun x hx => ⟨(h.mem x hx).1, (h.mem x hx).2.trans log_pow_le_ceil⟩
  rwa [← (hζ p.2 joinShiftedUnit.1 joinShiftedUnit.2).2] at this

theorem eventually_error_le (hT : ∀ᶠ J in atTop, ScaleHypotheses d b C J (Λ J) (ζ J))
    (hκ : Tendsto (fun J => ackermannBound2 J (Λ J) / (ceilLogPow b J : ℝ) ^ 2) atTop (𝓝 κ)) (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in atTop, ∀ P : ℝ, J ≤ P → etaOfScale J * (R.n * ackermannBound2 J (Λ J)) + c * ((Λ J).card + 1) ^ 2 *
        (ceilLogPow b J : ℝ) ^ 2 / P ≤
      ε * (ceilLogPow b J : ℝ) ^ 2 := by
  have small := (tendsto_eta_of_scale.mul (hκ.const_mul (R.n : ℝ))).add ((tendsto_log_pow_div 6).const_mul |c|)
  rw [zero_mul, mul_zero, add_zero] at small
  filter_upwards [hT, small.eventually_le_const hε, eventually_gt_atTop 0] with J h le hIndexJ P hP
  have lam := one_le_ceil_log_pow (b := b) h.hLogLarge
  have ht := h.hLogLarge
  have card : ((Λ J).card + 1 : ℝ) ≤ Real.log J ^ 3 := by nlinarith [h.card]
  have second : c * ((Λ J).card + 1) ^ 2 / P ≤ |c| * (Real.log J ^ 6 / J) := by
    rw [mul_div_assoc, show 6 = 3 * 2 from rfl, pow_mul]
    refine (mul_le_mul_of_nonneg_right (le_abs_self c) (div_nonneg (sq_nonneg _) (hIndexJ.le.trans hP))).trans ?_
    gcongr
  rw [← div_le_iff₀ (by positivity), add_div, mul_div_assoc, mul_div_assoc, div_right_comm,
    mul_div_cancel_right₀ _ (by positivity)]
  linarith

theorem eventually_pair_step (hT : ∀ᶠ J in atTop, ScaleHypotheses d b C J (Λ J) (ζ J))
    (hκ : Tendsto (fun J => ackermannBound2 J (Λ J) / (ceilLogPow b J : ℝ) ^ 2) atTop (𝓝 κ))
    {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} {a : σ × Fin R.n → ℝ≥0} (k : ℕ) {ε : ℝ} (hNonzero : α ≠ γ)
    (ha : InterlacingTails (fun j => a (α, j)) fun j => a (γ, j)) (hε : 0 < ε) : ∀ᶠ p in R.indexedPrimeFilter,
      CoordinateUpdateGramBound (ζ (R.J p.1) p.2) (ackermannBound2 (R.J p.1) (Λ (R.J p.1))) α γ a k (ε *
          (ceilLogPow b (R.J p.1) : ℝ) ^ 2) := by
  obtain ⟨c, hc⟩ := exists_shear_error_bound hNonzero a ha k
  filter_upwards [eventually_prime_in_window, eventually_scale_le_prime, R.tendsto_fst_primesFilter.eventually
      (segmentPoint (hT.and ((eventually_error_le hT hκ c hε).and
    (eventually_ge_atTop ((2 * k + 8 : ℕ) : ℝ)))))] with p joinShiftedUnit hP ⟨h, err, hk⟩
  obtain ⟨𝒥, hζ, -⟩ := h.spanningFamily
  have main := hc p.2 _ _ _ (𝒥 p.2 joinShiftedUnit.1 joinShiftedUnit.2) (ceilLogPow b (R.J p.1)) (hζ _ _ _).1
      (eta_of_scale_bounds h.hLogLarge).1
    (eta_of_scale_bounds h.hLogLarge).2 (fun x hx => ⟨(h.mem x hx).1, (h.mem x hx).2.trans log_pow_le_ceil⟩) (Nat.cast_le.1 (hk.trans hP))
  rw [← (hζ p.2 joinShiftedUnit.1 joinShiftedUnit.2).2] at main
  intro E N β χ s hE hN hβ hs
  exact le_trans (sub_le_sub_left (err _ hP) _) (main E N β χ s hE hN hβ hs)

theorem exists_approximating_shears {z : ℕ → ℝ} (hz : R.AdmissibleLogWidth z) :
    ∃ E : ∀ p : ℕ × Nat.Primes, Unit → SampleDomain → ZMod ((p.2 : ℕ) ^ R.n), (∀ p, Uniform2 fun ω α => E p α ω) ∧
      ∀ᶠ p in R.indexedPrimeFilter, (prob fun ω => ∃ α, E p α ω ≠ (PrimeCoordinates.centeredCoord (z p.1) 0 ω :
          ZMod _)) ≤ (R.J p.1)⁻¹ ^ 4 := by
  choose E exists_uniform_multiplier_of_lifts hE using fun p : ℕ × Nat.Primes => exists_nondegenerate_approx (z p.1) ((p.2 : ℕ) ^ R.n)
  refine ⟨E, exists_uniform_multiplier_of_lifts, ?_⟩
  have power : ∀ᶠ p in R.indexedPrimeFilter, R.J p.1 * (((p.2 : ℕ) ^ (R.n + 1) : ℕ) : ℝ) ≤ Real.exp (R.logSquaredScale p.1) :=
    ModularEquidistribution.eventually_J_mul_pow_le_exp (R := { R with n := R.n + 1 })
  filter_upwards [power, eventually_prime_in_window, R.tendsto_fst_primesFilter.eventually (hz.1.and (hz.nonneg2.and
    (segmentPoint (eventually_ge_atTop 2))))] with p hp joinShiftedUnit ⟨low, h₀, hIndexJ⟩
  refine (hE p h₀).trans ?_
  have four : R.J p.1 ^ 4 ≤ (p.2 : ℕ) := (pow_le_pow_right₀ (by linarith) (by norm_num)).trans joinShiftedUnit.1
  rw [inv_pow, div_le_iff₀ (Real.exp_pos _), ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  refine le_trans ?_ (hp.trans (Real.exp_le_exp.2 low))
  push_cast
  rw [pow_succ _ R.n, mul_assoc]
  gcongr

theorem is_little_o_of_log_bound {ι : Type} {l : Filter ι} {J f : ι → ℝ} (hIndexJ : Tendsto J l atTop)
    (h : ∀ᶠ x in l, |f x| ≤ 10 * (Real.log (J x))⁻¹ * Real.log (J x) ^ b) :
    f =o[l] fun x => (ceilLogPow b (J x) : ℝ) := by
  refine .of_bound fun ε hε => ?_
  have small := (tendsto_inv_log.comp hIndexJ).const_mul 10
  rw [mul_zero] at small
  filter_upwards [h, small.eventually_le_const hε, hIndexJ.eventually_ge_atTop 1] with x hx le one
  rw [Real.norm_natCast]
  exact hx.trans (mul_le_mul le log_pow_le_ceil (pow_nonneg (Real.log_nonneg one) b) hε.le)

theorem sq_le_inv_mul_pow {t : ℝ} (ht : 3 ≤ t) (hb : 3 ≤ b) : t ^ 2 ≤ t⁻¹ * t ^ b := by
  rw [← div_eq_inv_mul, le_div_iff₀ (by linarith), ← pow_succ]
  exact pow_le_pow_right₀ (by linarith) hb

theorem error_term_le {t e : ℝ} (ht : 3 ≤ t) (hb : 3 ≤ b) (he : e ≤ 1) :
    2 * t ^ 2 * (2 + t ^ b * (2 * t⁻¹ ^ 5) + √e) ≤ 10 * t⁻¹ * t ^ b := by
  have t₀ : 0 < t := by linarith
  have root : t ^ 2 * √e ≤ t ^ 2 * 1 := mul_le_mul_of_nonneg_left (Real.sqrt_le_one.2 he) (sq_nonneg t)
  have inv : t ^ 2 * t⁻¹ ^ 5 ≤ t⁻¹ := by
    rw [show t ^ 2 * t⁻¹ ^ 5 = t⁻¹ ^ 3 by field_simp]
    exact pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by linarith)) (by norm_num)
  linarith [sq_le_inv_mul_pow ht hb, mul_le_mul_of_nonneg_right inv (pow_pos t₀ b).le]

section Lift
variable {c : ℝ} {j : Fin R.n} {z : ℕ → ℝ} {L : IntegerProcess} {y : ℕ → A.M.F} {badLocus : ℕ → Finset ℕ} {err : ℕ → Nat.Primes → ℝ}

theorem exists_choice_eventually {ι β : Type*} {l : Filter ι} {p q : ι → β → Prop} (hExistsWitness : ∀ i, ∃ x, p i x)
    (h : ∀ᶠ i in l, ∃ x, p i x ∧ q i x) : ∃ f : ι → β, (∀ i, p i (f i)) ∧ ∀ᶠ i in l, q i (f i) := by
  have all : ∀ i, ∃ x, p i x ∧ ((∃ x, p i x ∧ q i x) → q i x) := fun i => by
    by_cases good : ∃ x, p i x ∧ q i x
    · exact good.imp fun _ hx => ⟨hx.1, fun _ => hx.2⟩
    · exact (hExistsWitness i).imp fun _ hx => ⟨hx, fun h => absurd h good⟩
  choose f hp hq using all
  exact ⟨f, hp, h.mono hq⟩

theorem exists_certificate_sequence (hA : d.DegreeEstimates c) (hT : ∀ᶠ J in atTop, ScaleHypotheses d b C J (Λ J)
    (ζ J)) (hz : R.AdmissibleLogWidth z)
    (j : Fin R.n) : ∃ (y : ℕ → A.M.F) (badLocus : ℕ → Finset ℕ) (err : ℕ → Nat.Primes → ℝ),
      (∀ i, A.isFiniteBasic (y i) ∧ LocalModels.IsIntegerStep (y i) ⌊Real.log (R.J i) ^ (b + 5)⌋₊) ∧ ∀ᶠ i in (R.U : Filter ℕ),
        ApproxCertificate d c b C (R.J i) (ackermannBound2 (R.J i) (Λ (R.J i))) (ζ (R.J i)) j (z i)
            (PrimeCoordinates.centeredCoord (z i) 0) (y i) (badLocus i)
          (err i) := by
  obtain ⟨c', hc', high⟩ := hz.2
  obtain ⟨f, hf⟩ := exists_choice_eventually (l := (R.U : Filter ℕ))
    (p := fun i (x : A.M.F × Finset ℕ × (Nat.Primes → ℝ)) => A.isFiniteBasic x.1 ∧
        LocalModels.IsIntegerStep x.1 ⌊Real.log (R.J i) ^ (b + 5)⌋₊)
    (q := fun i x => ApproxCertificate d c b C (R.J i) (ackermannBound2 (R.J i) (Λ (R.J i))) (ζ (R.J i)) j (z i)
        (PrimeCoordinates.centeredCoord (z i) 0)
      x.1 x.2.1 x.2.2) (fun _ => ⟨(0, ∅, 0), .topPath, LocalModels.IsIntegerStep.topPath.of_le2 (Nat.zero_le _)⟩) (by
    filter_upwards [segmentPoint hT, hz.1, high, hz.nonneg2, segmentPoint (eventually_ge_atTop 0),
      segmentPoint (Real.tendsto_log_atTop.eventually_ge_atTop C)] with i h low high h₀ hIndexJ hC
    have above : C * Real.log (R.J i) ≤ z i := by
      rw [logSquaredScale, sq] at low
      exact (mul_le_mul_of_nonneg_right hC (by linarith [h.hLogLarge])).trans low
    obtain ⟨y, badLocus, err, hy⟩ := h.exists_certificate hA j above
      (high.trans (mul_le_mul_of_nonneg_right hc'.le hIndexJ)) (PrimeCoordinates.centeredCoord_nearly_uniform hIndexJ h₀ 0)
    exact ⟨(y, badLocus, err), hy⟩)
  exact ⟨fun i => (f i).1, fun i => (f i).2.1, fun i => (f i).2.2, hf⟩

theorem logHeight_le_sum (hc : 0 ≤ c) (hκ : Tendsto (fun J => ackermannBound2 J (Λ J) / (ceilLogPow b J : ℝ) ^ 2) atTop (𝓝 κ))
    (hz : R.AdmissibleLogWidth z) (h : ∀ᶠ i in (R.U : Filter ℕ), ApproxCertificate d c b C (R.J i)
        (ackermannBound2 (R.J i) (Λ (R.J i))) (ζ (R.J i)) j
      (z i) (L i) (y i) (badLocus i) (err i)) :
    ∃ g : ℕ → ℝ, Tendsto g (R.U : Filter ℕ) (𝓝 ((j + 1) * κ * R.budget z)) ∧ ∀ᶠ i in (R.U : Filter ℕ),
      ∀ T : Finset Nat.Primes,
        d.D (y i) + ∑ P ∈ T, err i P * Real.log P ≤ g i * ((ceilLogPow b (R.J i) : ℝ) ^ 2 * R.J i) := by
  have factor : Tendsto (fun J : ℝ => 1 + 3 / √(Real.log J)) atTop (𝓝 (1 + 0)) :=
    (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)).const_add 1
  have main := (((factor.mul_const ((j : ℕ) + 1 : ℝ)).mul hκ).comp R.tendsto_scale_atTop).mul hz.tendsto_pairing
  have hLogSumTendsto := (((tendsto_log_pow_div (2 + b + C)).const_mul 2).add
    ((tendsto_log_pow_div (2 + (b + 5) * 2)).const_mul (4 * c))).comp R.tendsto_scale_atTop
  have both := main.add hLogSumTendsto
  simp only [add_zero, mul_zero, one_mul] at both
  refine ⟨_, both, ?_⟩
  filter_upwards [h, segmentPoint (Real.tendsto_log_atTop.eventually_ge_atTop 3), segmentPoint (eventually_gt_atTop 0)]
    with i hi ht hIndexJ T
  refine (hi.height T).trans ?_
  have lam := one_le_ceil_log_pow (b := b) ht
  simp only [Function.comp]
  set t := Real.log (R.J i)
  set l : ℝ := (ceilLogPow b (R.J i) : ℝ)
  have hPowerSumLe : 2 * t ^ 2 * (t ^ b * t ^ C + 2 * c * (t ^ (b + 5)) ^ 2) ≤
      2 * t ^ 2 * (t ^ b * t ^ C + 2 * c * (t ^ (b + 5)) ^ 2) * l ^ 2 :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ lam)
  refine (add_le_add le_rfl hPowerSumLe).trans_eq ?_
  field_simp
  ring

theorem dist_reduction_is_little_o (hb : 3 ≤ b) (h : ∀ᶠ i in (R.U : Filter ℕ), ApproxCertificate d c b C (R.J i)
    (ackermannBound2 (R.J i) (Λ (R.J i)))
      (ζ (R.J i)) j (z i) (L i) (y i) (badLocus i) (err i))
    (sectionMassDefect : ∀ᶠ i in (R.U : Filter ℕ), ∀ T : Finset Nat.Primes, ∑ P ∈ T, err i P * Real.log P ≤ R.J i ^ 4)
    {E : ∀ p : ℕ × Nat.Primes, Unit → SampleDomain → ZMod ((p.2 : ℕ) ^ R.n)} (exists_uniform_multiplier_of_lifts : ∀ p,
        Uniform2 fun ω α => E p α ω)
    (hat : ∀ᶠ p in R.indexedPrimeFilter, (prob fun ω => ∃ α, E p α ω ≠ (L p.1 ω : ZMod _)) ≤ (R.J p.1)⁻¹ ^ 4) :
    (fun p => dist (A.restrictValue p.2 (y p.1)) (ζ (R.J p.1) p.2 (E p) (Pi.single ((), j) 1))) =o[R.indexedPrimeFilter]
      fun p => (ceilLogPow b (R.J p.1) : ℝ) := by
  have share : Tendsto (fun i => 2 * (Real.log (R.J i))⁻¹ ^ 3) (R.U : Filter ℕ) (𝓝 0) := by
    simpa only [zero_pow three_ne_zero, mul_zero, Function.comp] using
      ((tendsto_inv_log.comp R.tendsto_scale_atTop).pow 3).const_mul 2
  have good : ∀ᶠ p in R.indexedPrimeFilter, (p.2 : ℕ) ∉ badLocus p.1 :=
    R.eventually_primesFilter_iff.2 ((R.eventually_not_mem_of_card_le_mul badLocus _ share (h.mono fun i hi =>
        hi.hBadLocusCard)).mono fun _ hp _ => hp)
  refine is_little_o_of_log_bound (R.tendsto_scale_atTop.comp R.tendsto_fst_primesFilter) ?_
  filter_upwards [good, hat, eventually_prime_in_window, R.eventually_primes_le_inv_sq err (h.mono fun i hi =>
      hi.low_digit_sum_nonneg) sectionMassDefect,
    R.tendsto_fst_primesFilter.eventually (h.and (segmentPoint ((Real.tendsto_log_atTop.eventually_ge_atTop 3).and
      ((log_pow_le_rpow_eventually (b + 5) one_pos).and (eventually_ge_atTop 8)))))]
    with p good hat joinShiftedUnit small ⟨sum, ht, range, hIndexJ⟩
  rw [abs_of_nonneg dist_nonneg]
  refine (sum.red p.2 joinShiftedUnit.1 joinShiftedUnit.2 good _ (exists_uniform_multiplier_of_lifts p) hat).trans
      (error_term_le ht hb ?_)
  rw [Real.rpow_one] at range
  calc 8 * Real.log (R.J p.1) ^ (b + 5) * err p.1 p.2 ≤ R.J p.1 * R.J p.1 * (1 / R.J p.1 ^ 2) := by
        have := sum.low_digit_sum_nonneg p.2
        gcongr
    _ = 1 := by field_simp

theorem nonempty_lift_int (hA : d.DegreeEstimates c) (hb : 3 ≤ b) (hT : ∀ᶠ J in atTop, ScaleHypotheses d b C J (Λ J) (ζ J))
    (hκ : Tendsto (fun J => ackermannBound2 J (Λ J) / (ceilLogPow b J : ℝ) ^ 2) atTop (𝓝 κ)) (hz : R.AdmissibleLogWidth z) (j : Fin R.n) :
    ∃ (L : IntegerProcess) (y : ℕ → A.M.F) (E : _), R.BoxLaw L z ∧ IsAdmissibleExtension d R (fun i => ceilLogPow b (R.J i)) y ∧
      exists_ultrafilter_limit R.U (fun i => d.D (y i) / ((ceilLogPow b (R.J i) : ℝ) ^ 2 * R.J i)) ≤ (j + 1) * κ * R.budget z ∧
      R.PrimePowerApproximation (fun _ : Unit => L) E ∧
      (fun p => dist (A.restrictValue p.2 (y p.1)) (ζ (R.J p.1) p.2 (E p) (Pi.single ((), j) 1))) =o[R.indexedPrimeFilter]
        fun p => (ceilLogPow b (R.J p.1) : ℝ) := by
  have hLogLarge := segmentPoint (R := R) (Real.tendsto_log_atTop.eventually_ge_atTop 3)
  obtain ⟨y, badLocus, err, fin, sum⟩ := exists_certificate_sequence hA hT hz j
  obtain ⟨g, lim, bound⟩ := logHeight_le_sum hA.nonneg hκ hz sum
  set K := (j + 1) * κ * R.budget z + 1
  have hK := lim.eventually_le_const (lt_add_one _)
  have pos : ∀ᶠ i in (R.U : Filter ℕ), 0 < (ceilLogPow b (R.J i) : ℝ) ^ 2 * R.J i := by
    filter_upwards [hLogLarge, segmentPoint (eventually_gt_atTop 0)] with i ht hIndexJ
    exact mul_pos (pow_pos (one_pos.trans_le (one_le_ceil_log_pow ht)) 2) hIndexJ
  have height : ∀ᶠ i in (R.U : Filter ℕ), d.D (y i) / ((ceilLogPow b (R.J i) : ℝ) ^ 2 * R.J i) ≤ g i := by
    filter_upwards [bound, pos] with i hi h₀
    simpa only [div_le_iff₀ h₀, Finset.sum_empty, add_zero] using hi ∅
  have hEventuallyBound : ∀ᶠ i in (R.U : Filter ℕ), |d.D (y i) / ((ceilLogPow b (R.J i) : ℝ) ^ 2 * R.J i)| ≤ K := by
    filter_upwards [height, hK, pos] with i hi le h₀
    exact (abs_of_nonneg (div_nonneg (d.D_nonneg (fin i).1) h₀.le)).trans_le (hi.trans le)
  have sectionMassDefect : ∀ᶠ i in (R.U : Filter ℕ), ∀ T : Finset Nat.Primes, ∑ P ∈ T, err i P * Real.log P ≤ R.J i ^ 4 := by
    filter_upwards [bound, hK, pos, hLogLarge, segmentPoint (eventually_ge_atTop K), segmentPoint (eventually_ge_atTop 1),
      segmentPoint (log_pow_le_rpow_eventually ((b + 1) * 2) one_pos)] with i hi le h₀ ht h₁ hIndexJ lam T
    rw [Real.rpow_one, pow_mul] at lam
    have sq : (ceilLogPow b (R.J i) : ℝ) ^ 2 ≤ R.J i := (pow_le_pow_left₀ (Nat.cast_nonneg _) (ceil_log_pow_le ht) 2).trans lam
    calc ∑ P ∈ T, err i P * Real.log P ≤ g i * ((ceilLogPow b (R.J i) : ℝ) ^ 2 * R.J i) := by
          linarith [hi T, d.D_nonneg (fin i).1]
      _ ≤ R.J i * (R.J i * R.J i) := by
          gcongr
          exact le.trans h₁
      _ = R.J i ^ 3 := by ring
      _ ≤ R.J i ^ 4 := pow_le_pow_right₀ hIndexJ (by norm_num)
  obtain ⟨E, exists_uniform_multiplier_of_lifts, hat⟩ := exists_approximating_shears hz
  refine ⟨fun i => PrimeCoordinates.centeredCoord (z i) 0, y, E, ?_, ⟨fun i => (fin i).1, ⟨_, fun i => (fin i).2, ?_⟩, ?_, ?_⟩,
    le_of_tendsto_of_tendsto (tendsto_ultrafilterLimit_of_bounded R.U hEventuallyBound) lim height,
        ⟨.of_forall exists_uniform_multiplier_of_lifts, ?_⟩,
    dist_reduction_is_little_o hb sum sectionMassDefect exists_uniform_multiplier_of_lifts hat⟩
  · exact box_law_of_small_total_variation (fun i => loc_sample _) hz
      (zero_is_small.mono' (.of_forall fun _ => total_variation_nonneg _ _) (hz.nonneg2.mono fun _ => dependence_sample_nonpos))
  · refine .of_bound' ?_
    filter_upwards [hLogLarge, segmentPoint (log_pow_le_rpow_eventually (b + 5) (by norm_num : (0 : ℝ) < 1 / 10))] with i ht le
    rw [Real.norm_natCast]
    exact (Nat.floor_le (by positivity)).trans (le.trans (le_abs_self _))
  · refine is_little_o_of_log_bound R.tendsto_scale_atTop ?_
    filter_upwards [sum, hLogLarge] with i hi ht
    linarith [hi.mean, sq_le_inv_mul_pow ht hb, sq_nonneg (Real.log (R.J i))]
  · refine .of_bound K ?_
    filter_upwards [hEventuallyBound, pos] with i hi h₀
    rwa [abs_div, div_le_iff₀ (abs_pos.2 h₀.ne')] at hi
  · refine ModularEquidistribution.isBigO_of_le2 (isBigO_refl _ _) (fun _ => ModularEquidistribution.prob_nonneg _) ?_
    filter_upwards [hat, R.tendsto_fst_primesFilter.eventually (segmentPoint (eventually_ge_atTop 1))] with p hp hIndexJ
    rw [one_div]
    exact hp.trans (pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ hIndexJ) (by norm_num))
end Lift

end AuxiliaryTheory.EffectiveMixedShimuraModelForm.ScaleAssembly
