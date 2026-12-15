/- Reading edition
Compares evaluations of integer shears with a two-coefficient update, bounding the norm
from above and the Gram product from below using a mass difference.
-/

module

public import P.Auxiliary.C.ClassWordGenericFiberRepresentatives
public import P.Auxiliary.B.BoxLawShiftsAndModularEquidistribution

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.ClassWordReduction
variable {R : GrowthScale} (S : FinitePlace2 R) {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → IntegerProcess}
  (E : ∀ p : ℕ × Nat.Primes, σ → SampleDomain → ZMod ((p.2 : ℕ) ^ R.n)) (α γ : σ) (w : σ × Fin R.n → ℝ≥0)

abbrev integerShearFrame (u : ℤ) : S.PrimeFiltrationFamily := fun p =>
  S.ζ p (Function.update (E p) α fun ω => E p α ω + (u : ZMod _) * E p γ ω) w
abbrev linearUpdateFrame (s₁ s₂ : IntegerSequence) : S.PrimeFiltrationFamily := fun p =>
  S.ζ p (Function.update (E p) α fun ω => (s₂ p.1 : ZMod _) * E p α ω + (s₁ p.1 : ZMod _) * E p γ ω) w

variable {E α γ} {k : ℕ} {N : Fin k → ℤ} {s₁ s₂ : IntegerSequence}

theorem rep_update_integer_shear (hE : R.PrimePowerApproximation Z E) (hNonzero : α ≠ γ) (u : ℤ) :
    R.PrimePowerApproximation (Function.update Z α (Z α + (fun _ => u : IntegerSequence) • Z γ)) fun p =>
      Function.update (E p) α fun ω => E p α ω + (u : ZMod _) * E p γ ω := by
  simpa only [one_smul, Pi.one_apply, Int.cast_one, one_mul] using
    hE.shearMatrix hNonzero (β := 1) (χ := fun _ => u) (GrowthScale.exponential_bound_const 1) (.of_forall fun _ => one_ne_zero)

theorem eventually_eval_dist_and_norm_le (hN : Function.Injective N) (u u' : Fin k → S.PrimeFiltrationFamily)
    (s₁ s₂ : IntegerSequence) : ∀ᶠ p in R.indexedPrimeFilter,
    dist (twice_score_sub_norm_sq_le N u s₁ s₂ p) (twice_score_sub_norm_sq_le N u' s₁ s₂ p) ≤ ∑ v, dist (u v p) (u' v p) ∧
      MetricCone.norm2 (twice_score_sub_norm_sq_le N u s₁ s₂ p) ≤ ∑ v, MetricCone.norm2 (u v p) :=
  (eventually_injective_int_cast R hN).mono fun p hp =>
    dist_and_norm_charPGlued_le (S.A.res p.2).mass p.2 (residue_point_injective.comp hp) (fun v => u v p) (fun v =>
        u' v p) (residueProjectivePoint (residueRatio s₁ s₂ p))

theorem eventually_shear_eval_norm_le (hE : R.PrimePowerApproximation Z E) (hNonzero : α ≠ γ) (hN :
    Function.Injective N) (h₂ : R.ExpBounded s₂)
    (unit : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0) : ∀ᶠ p in R.indexedPrimeFilter,
    MetricCone.norm2 (twice_score_sub_norm_sq_le N (fun v => integerShearFrame S E α γ w (N v)) s₁ s₂ p) ≤ k *
        MetricCone.norm2 (linearUpdateFrame S E α γ w s₁ s₂ p) := by
  filter_upwards [eventually_eval_dist_and_norm_le S hN (fun v => integerShearFrame S E α γ w (N v)) 0 s₁ s₂, S.scheme_tensor_admissible,
    eventually_all.2 fun v => (rep_update_integer_shear hE hNonzero (N v)).1, (hE.shearMatrix hNonzero (χ :=
        s₁) h₂ unit).1] with p distBound2 zeta node point
  refine distBound2.2.trans_eq ?_
  rw [Finset.sum_congr rfl fun v _ => frame_norm_eq_of_nondegenerate zeta (node v) point w, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul]

theorem eventually_shear_eval_gram_lower (hn : 0 < R.n) (hE : R.PrimePowerApproximation Z E) (hNonzero :
    α ≠ γ) (hN : Function.Injective N)
    (hw : InterlacingTails (fun j => w (α, j)) fun j => w (γ, j)) (h₂ : R.ExpBounded s₂)
    (unit : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ p in R.indexedPrimeFilter,
    k * MetricCone.norm2 (linearUpdateFrame S E α γ w s₁ s₂ p) ^ 2 -
        (mass2 R.n (S.numerator p.1) (fun j => w (α, j)) - mass2 R.n (S.numerator p.1) fun j => w (γ, j)) - ε * (S.lam p.1 : ℝ) ^ 2 ≤
      MetricCone.pairing2 (twice_score_sub_norm_sq_le N (fun v => integerShearFrame S E α γ w (N v)) s₁ s₂ p)
          (linearUpdateFrame S E α γ w s₁ s₂ p) := by
  filter_upwards [S.auxiliary_arithmetic_input α γ w k ε hNonzero hw hε, S.scheme_tensor_admissible, hE.1,
      (hE.shearMatrix hNonzero (χ := s₁) h₂ unit).1,
    eventually_injective_int_cast R hN, cast_coprime_pair_ne_zero h₂ unit,
        R.eventually_primes_not_dvd s₂ h₂ unit] with p c2 zeta exists_uniform_multiplier_of_lifts point inj ne hNotDvdSub
  have isUnit : IsUnit (s₂ p.1 : ZMod ((p.2 : ℕ) ^ R.n)) := by
    rw [ZMod.coe_int_isUnit_iff_isCoprime, Nat.cast_pow]
    exact ((Nat.prime_iff_prime_int.1 p.2.2).coprime_iff_not_dvd.2 hNotDvdSub).pow_left
  have bound := c2 (E p) (fun v => N v) (s₂ p.1) (s₁ p.1) (residueRatio s₁ s₂ p) exists_uniform_multiplier_of_lifts
    (by simpa only [reduce_prime_pow_int_cast hn] using inj) isUnit
    (by rw [reduce_prime_pow_int_cast hn, reduce_prime_pow_int_cast hn, div_mul_cancel₀ _ ne])
  simp only [reduce_prime_pow_int_cast hn] at bound
  rwa [frame_norm_eq_of_nondegenerate zeta point exists_uniform_multiplier_of_lifts w]

end AuxiliaryTheory.EffectiveMixedShimuraModelForm.ClassWordReduction
