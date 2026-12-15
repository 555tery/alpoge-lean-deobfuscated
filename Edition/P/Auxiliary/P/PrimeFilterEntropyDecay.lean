/- Reading edition
Shows that local errors supported on events of probability O(1/J) have vanishing entropy
modulo prime powers and applies this to differences of representatives.
-/

module

public import P.Auxiliary.B.BoxLawShiftsAndModularEquidistribution

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.TaggedLimits
variable {R : GrowthScale}

theorem eventually_exists_prime {q : ℕ × Nat.Primes → Prop} (h : ∀ᶠ p in R.indexedPrimeFilter, q p) :
    ∀ᶠ i in (R.U : Filter ℕ), ∃ P, q (i, P) := by
  by_contra none
  obtain ⟨p, hp, hp'⟩ := (h.and (R.tendsto_fst_primesFilter.eventually (Ultrafilter.eventually_not.2 none))).exists
  exact hp' ⟨p.2, hp⟩

theorem rep_independent_of_decidableEq {σ : Type} [Fintype σ] (d d' : DecidableEq σ) {Z : σ → IntegerProcess} {E}
    (h : @GrowthScale.PrimePowerApproximation R σ _ d Z E) : @GrowthScale.PrimePowerApproximation R σ _ d' Z E :=
  Subsingleton.elim d d' ▸ h

theorem tendsto_log_prime_pow_div_J :
    Tendsto (fun p : ℕ × Nat.Primes => Real.log ((p.2 : ℕ) ^ R.n : ℕ) / R.J p.1) R.indexedPrimeFilter (𝓝 0) := by
  have hTendstoAtTop := GrowthScale.tendsto_scale_atTop.comp R.tendsto_fst_primesFilter
  have sq := (Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero.comp hTendstoAtTop
  refine squeeze_zero' ?_ ?_ sq
  · filter_upwards [hTendstoAtTop.eventually_ge_atTop 0] with p hp using div_nonneg (Real.log_natCast_nonneg _) hp
  · filter_upwards [hTendstoAtTop.eventually_ge_atTop 1, ModularEquidistribution.eventually_J_mul_pow_le_exp (R := R)] with p hp hle
    have pos : (0 : ℝ) < ((p.2 : ℕ) ^ R.n : ℕ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
    refine div_le_div_of_nonneg_right ((Real.log_le_iff_le_exp pos).2 (le_trans ?_ hle)) (zero_le_one.trans hp)
    exact le_mul_of_one_le_left pos.le hp

theorem tendsto_entropy_of_rare_nonzero {D : ∀ p : ℕ × Nat.Primes, SampleDomain → ZMod ((p.2 : ℕ) ^ R.n)} (l :
    ∀ᶠ p in R.indexedPrimeFilter, Loc (D p))
    (h : (fun p => prob fun ω => D p ω ≠ 0) =O[R.indexedPrimeFilter] fun p => 1 / R.J p.1) :
    Tendsto (fun p => PrimeCoordinates.H (D p)) R.indexedPrimeFilter (𝓝 0) := by
  have small : Tendsto (fun p => prob fun ω => D p ω ≠ 0) R.indexedPrimeFilter (𝓝 0) :=
    h.trans_tendsto (tendsto_const_nhds.div_atTop (GrowthScale.tendsto_scale_atTop.comp R.tendsto_fst_primesFilter))
  have binary := (Real.binEntropy_continuous.tendsto' 0 0 Real.binEntropy_zero).comp small
  have count : Tendsto (fun p => (prob fun ω => D p ω ≠ 0) * Real.log ((p.2 : ℕ) ^ R.n : ℕ)) R.indexedPrimeFilter (𝓝 0) :=
    (h.mul (isBigO_refl _ _)).trans_tendsto (tendsto_log_prime_pow_div_J.congr fun p => (one_div_mul_eq_div _ _).symm)
  refine squeeze_zero' (.of_forall fun p => PrimeCoordinates.entropy_nonneg _) (l.mono fun p hp => ?_) (by simpa using binary.add count)
  simpa [ZMod.card] using PrimeCoordinates.entropy_le_fano_const hp 0

theorem tendsto_entropy_sub_unit_reps {Z : Unit → IntegerProcess} {E E'} (h : R.PrimePowerApproximation Z E)
    (h' : R.PrimePowerApproximation Z E') :
    Tendsto (fun p => PrimeCoordinates.H fun ω => E p () ω - E' p () ω) R.indexedPrimeFilter (𝓝 0) := by
  refine tendsto_entropy_of_rare_nonzero ((h.1.and h'.1).mono fun p hp => (hp.1.1.pair2 hp.2.1).comp fun c => c.1 () - c.2 ()) ?_
  refine ModularEquidistribution.isBigO_of_le2 (h.2.add h'.2) (fun _ => ModularEquidistribution.prob_nonneg _) (.of_forall fun p => ?_)
  refine le_trans (measureReal_mono fun ω hω => ?_) (measureReal_union_le _ _)
  by_contra agree
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_not] at agree
  exact hω (by rw [agree.1, agree.2, sub_self])

end AuxiliaryTheory.EffectiveMixedShimuraModelForm.TaggedLimits
