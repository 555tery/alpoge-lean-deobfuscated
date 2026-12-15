/- Reading edition
Derives level witnesses from degree estimates for parameters between one half and one,
with prescribed constants and eventual spread along the indexed prime filter.
-/

module
public import P.CoordinateModels.S.SeparatedIntervalFrameApproximation
public import P.Auxiliary.A.AdmissibleFiltrationsAndLevelWitnesses
public import P.Auxiliary.F.FiniteFieldSchemeShearEstimates
public import P.PrimeCoordinates.U.UniformArithmeticTowerApproximation
public import P.Auxiliary.B.BoxLawShiftsAndModularEquidistribution
import P.Auxiliary.A.AsymptoticCertificateLimits
import P.CoordinateModels.F.FrameGramBoundStability
import P.CoordinateModels.S.ScaleMomentFrameApproximation

@[expose] public section
open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open EffectiveMixedShimuraModelForm EffectiveMixedShimuraModelForm.ScaleAssembly

theorem level_witness_frame_comparison {R : GrowthScale} (S : FinitePlace2 R) (numerator kappa42 : ℕ → ℝ)
    (ζ : ∀ p : ℕ × Nat.Primes, PrimePowerCombination (p := p.2) (S.A.res p.2) R.n)
    (lim : Tendsto (fun i => numerator i / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 S.κ))
    (hRatioTendsto : Tendsto (fun i => kappa42 i / S.lam i) (R.U : Filter ℕ) (𝓝 S.κ₁))
    (zeta : ∀ᶠ p in R.indexedPrimeFilter, PrimePowerCombinationLaws (ζ p) (numerator p.1) (kappa42 p.1) (S.lam p.1))
    (controlled_approx_of_same_point : ∀ ε > 0, ∀ᶠ p in R.indexedPrimeFilter, ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
      (E : σ → SampleDomain → ZMod ((p.2 : ℕ) ^ R.n)) (a : σ × Fin R.n → ℝ≥0), Uniform2 (fun ω α => E α ω) →
      dist (ζ p E a) (S.ζ p E a) ≤ ε * (∑ q, (a q : ℝ)) * S.lam p.1) :
    ∃ S' : FinitePlace2 R, S'.κ = S.κ ∧ S'.κ₁ = S.κ₁ ∧ S'.numerator = numerator ∧
      ∀ q : ∀ p : ℕ × Nat.Primes, ∀ W : PrimeCoordinates.ResidueClosureModel p.2, PrimePowerCombination (p := p.2) W R.n → Prop,
        (∀ᶠ p in R.indexedPrimeFilter, q p _ (ζ p)) → ∀ᶠ p in R.indexedPrimeFilter, q p _ (S'.ζ p) :=
  ⟨{ S with
      numerator := numerator
      kappa42 := kappa42
      tendstoKappa := lim
      tendstoRatio := hRatioTendsto
      ζ := ζ
      scheme_tensor_admissible := zeta
      auxiliary_arithmetic_input := fun _ _ _ k _ hNonzero ha hε =>
          FrameApproximation.eventually_coordinate_gram_bound lim controlled_approx_of_same_point k hNonzero ha hε
      lift := fun z hz j => by
        obtain ⟨L, y, E, size, adm, height, hat, red⟩ := S.lift z hz j
        exact ⟨L, y, E, size, adm, height, hat, FrameApproximation.dist_to_close_frame_is_little_o
            controlled_approx_of_same_point hat.1 red⟩ },
    rfl, rfl, rfl, fun _ h => h⟩

theorem exists_levelWitness_eventually_spread {A : ArithmeticModel} (d : DegreeTheory A) {C} (hA :
    d.DegreeEstimates C) {θ : ℝ} (h0 : 1 / 2 ≤ θ) (h1 : θ < 1)
    (R : GrowthScale) : ∃ S : FinitePlace2 R, S.κ = (1 - θ ^ 2) / 2 ∧ S.κ₁ = 1 - θ ∧
      ∀ᶠ p in R.indexedPrimeFilter, IsAdmissibleZeta (S.ζ p) (S.numerator p.1) := by
  obtain ⟨b, C', Λ, ζ, ζ', hb, both, hκ, hκ₁⟩ := FrameApproximation.exists_scale_frame_approximations
      (separated_approx_of_degree_estimates d hA) R.n h0 h1
  have hT := both.mono fun _ h => h.1
  have hLogLarge := R.hIndexJ.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 3)
  let S : FinitePlace2 R := {
    A := A
    d := d
    c₀ := C
    hA := hA
    lam := fun i => ceilLogPow b (R.J i)
    tendsto_lambda_atTop := tendsto_nat_ceil_atTop.comp ((tendsto_log_prime_pow_div_J (by omega)).comp R.hIndexJ)
    logEventually := hLogLarge.mono fun i ht => (le_self_pow₀ (by linarith) (by omega)).trans log_pow_le_ceil
    eventualGrowthBound := by
      filter_upwards [hLogLarge, R.hIndexJ.eventually (log_pow_le_rpow_eventually (b + 1) (by norm_num : (0 : ℝ) < 1 / 20))]
        with i ht le using (ceil_log_pow_le ht).trans le
    κ := (1 - θ ^ 2) / 2
    κ₁ := 1 - θ
    growth := by nlinarith
    numerator := fun i => ackermannBound2 (R.J i) (Λ (R.J i))
    kappa42 := fun i => linearBudget (R.J i) (Λ (R.J i))
    tendstoKappa := hκ.comp R.tendsto_scale_atTop
    tendstoRatio := hκ₁.comp R.tendsto_scale_atTop
    ζ := fun p => ζ (R.J p.1) p.2
    scheme_tensor_admissible := eventually_tensor_admissible hT
    auxiliary_arithmetic_input := fun _ _ _ k _ hNonzero ha hε => eventually_pair_step hT hκ k hNonzero ha hε
    lift := fun _ hz j => nonempty_lift_int hA hb hT hκ hz j }
  have lim := FrameApproximation.tendsto_div_of_scale_squeeze (g := fun J => intervalFirstMomentSum (etaOfScale J)
      (Λ J)) 2 (fun _ => sq_nonneg _) hκ
    (hT.mono fun _ h => FrameApproximation.second_window_moment_bounds (eta_of_scale_bounds h.hLogLarge).1
        (eta_of_scale_bounds h.hLogLarge).2 fun l hl => (h.mem l hl).1)
  have hRatioTendsto := FrameApproximation.tendsto_div_of_scale_squeeze (g := fun J =>
      intervalLengthSum (etaOfScale J) (Λ J)) 1 (fun _ => Nat.cast_nonneg _) hκ₁
    (hT.mono fun _ h => by
      simpa only [pow_one] using
        FrameApproximation.first_window_moment_bounds (eta_of_scale_bounds h.hLogLarge).1
            (eta_of_scale_bounds h.hLogLarge).2 fun l hl => (h.mem l hl).1)
  have hEventuallyBound : ∀ᶠ p in R.indexedPrimeFilter, FrameApproximation.FrameApproximationData (etaOfScale
      (R.J p.1)) (Λ (R.J p.1)) (ceilLogPow b (R.J p.1))
      (ζ' (R.J p.1) p.2) (ζ (R.J p.1) p.2) := by
    filter_upwards [eventually_prime_in_window, R.tendsto_fst_primesFilter.eventually
        (segmentPoint both)] with p joinShiftedUnit h using h.2 p.2 joinShiftedUnit.1 joinShiftedUnit.2
  have small := (tendsto_eta_of_scale.const_mul √(2 * R.n)).comp (R.tendsto_scale_atTop.comp R.tendsto_fst_primesFilter)
  rw [mul_zero] at small
  obtain ⟨S', e, e₁, numerator, keep⟩ := level_witness_frame_comparison S (fun i =>
      intervalFirstMomentSum (etaOfScale (R.J i)) (Λ (R.J i)))
    (fun i => intervalLengthSum (etaOfScale (R.J i)) (Λ (R.J i))) (fun p => ζ' (R.J p.1) p.2) (lim.comp R.tendsto_scale_atTop)
    (hRatioTendsto.comp R.tendsto_scale_atTop) (hEventuallyBound.mono fun _ h => h.scheme_tensor_admissible) fun ε hε => by
      filter_upwards [hEventuallyBound, small.eventually_le_const hε] with p h le σ _ _ E a hE
      exact (h.controlled_approx_of_same_point E a hE).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right le (by positivity)) (Nat.cast_nonneg _))
  refine ⟨S', e, e₁, ?_⟩
  rw [numerator]
  exact keep (fun p _ ξ => IsAdmissibleZeta ξ (intervalFirstMomentSum (etaOfScale (R.J p.1)) (Λ (R.J p.1))))
      (hEventuallyBound.mono fun _ h => h.exact)

end AuxiliaryTheory.CoordinateModels
