/- Reading edition
Passes normalized Gram and distance estimates from prime-indexed representatives to cone
limits, removes an arbitrary positive error, and proves convergence of normalized mass.
-/

module

public import P.Auxiliary.P.PrimeReductionApproximationAndLimits
import P.Auxiliary.G.GenericFiberReductionAtIntegralNodes
import P.Auxiliary.C.ConeNormalizationGrowthEstimates

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.ClassWordReduction
variable {R : GrowthScale} {S : FinitePlace2 R} {k : ℕ} {x z : S.X} {u h w : S.PrimeFiltrationFamily} {δ μ :
    ℕ × Nat.Primes → ℝ} {dist3 m : ℝ}

private theorem limit_gram_and_dist_with_error (hk : 0 < k) (hx : S.IntegralChangeOfBasis x u) (hz : S.IntegralChangeOfBasis z w)
    (controlled_approx_of_same_point : ∀ᶠ p in R.indexedPrimeFilter, dist (u p) (h p) ≤ δ p)
    (hδ : Tendsto (fun p => δ p / S.lam p.1) R.indexedPrimeFilter (𝓝 (k * dist3)))
    (hμ : Tendsto (fun p => μ p / (S.lam p.1 : ℝ) ^ 2) R.indexedPrimeFilter (𝓝 m))
    (norm : ∀ᶠ p in R.indexedPrimeFilter, MetricCone.norm2 (h p) ≤ k * MetricCone.norm2 (w p)) {ε : ℝ}
    (c2 : ∀ᶠ p in R.indexedPrimeFilter, k * MetricCone.norm2 (w p) ^ 2 - μ p - ε * (S.lam p.1 : ℝ) ^ 2 ≤
        MetricCone.pairing2 (h p) (w p)) :
    k * norm2 z ^ 2 - (m + ε) - k * dist3 * norm2 z ≤ pairing2 x z ∧ dist ((k : ℝ≥0)⁻¹ • x) z ≤ dist3 + √(2 * (m + ε) / k) := by
  have hEventuallyBounds : ∀ᶠ p in R.indexedPrimeFilter, (0 : ℝ) < S.lam p.1 ∧
      k * MetricCone.norm2 (w p) ^ 2 - (μ p + ε * (S.lam p.1 : ℝ) ^ 2) - δ p * MetricCone.norm2 (w p) ≤ MetricCone.pairing2 (u p) (w p) ∧
      dist ((k : ℝ≥0)⁻¹ • u p) (w p) ≤ δ p / k + √(2 * (μ p + ε * (S.lam p.1 : ℝ) ^ 2) / k) := by
    filter_upwards [controlled_approx_of_same_point, norm, c2, R.tendsto_fst_primesFilter.eventually
        (FiltrationApproximation.eventually_one_le_lam S)] with p controlled_approx_of_same_point norm c2 one
    exact ⟨by linarith, gram_and_dist_of_near_multiple hk norm rfl (by rwa [← sub_sub]) controlled_approx_of_same_point⟩
  constructor
  · refine le_of_tendsto_of_tendsto ((((hz.tendsto_scaled_norm.pow 2).const_mul (k : ℝ)).sub (hμ.add_const ε)).sub
      (hδ.mul hz.tendsto_scaled_norm)) (hx.tendsto_scaled_inner hz) (hEventuallyBounds.mono fun p ⟨pos, prod, _⟩ => ?_)
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right prod (sq_nonneg _))
    field_simp
  · have bound := (hδ.div_const k).add (((hμ.add_const ε).const_mul 2).div_const k).sqrt
    rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hk.ne')] at bound
    refine le_of_tendsto_of_tendsto ((hx.smul _).tendsto_dist_ultraproduct hz) bound (hEventuallyBounds.mono fun p ⟨pos,
        _, hPointwiseBound⟩ => ?_)
    refine (div_le_div_of_nonneg_right hPointwiseBound pos.le).trans (le_of_eq ?_)
    have root : 2 * (μ p / (S.lam p.1 : ℝ) ^ 2 + ε) / k =
        2 * (μ p + ε * (S.lam p.1 : ℝ) ^ 2) / k / (S.lam p.1 : ℝ) ^ 2 := by field_simp
    simp only [root]
    rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq pos.le, add_div, div_right_comm]

theorem exists_extension_preserving_asymp (hk : 0 < k) (hx : S.IntegralChangeOfBasis x u) (hz :
    S.IntegralChangeOfBasis z w) (controlled_approx_of_same_point : ∀ᶠ p in R.indexedPrimeFilter, dist (u p) (h p) ≤ δ p)
    (hδ : Tendsto (fun p => δ p / S.lam p.1) R.indexedPrimeFilter (𝓝 (k * dist3)))
    (hμ : Tendsto (fun p => μ p / (S.lam p.1 : ℝ) ^ 2) R.indexedPrimeFilter (𝓝 m))
    (norm : ∀ᶠ p in R.indexedPrimeFilter, MetricCone.norm2 (h p) ≤ k * MetricCone.norm2 (w p))
    (c2 : ∀ ε > 0, ∀ᶠ p in R.indexedPrimeFilter,
      k * MetricCone.norm2 (w p) ^ 2 - μ p - ε * (S.lam p.1 : ℝ) ^ 2 ≤ MetricCone.pairing2 (h p) (w p)) :
    k * norm2 z ^ 2 - m - k * dist3 * norm2 z ≤ pairing2 x z ∧ dist ((k : ℝ≥0)⁻¹ • x) z ≤ dist3 + √(2 * m / k) := by
  have all := fun ε hε => limit_gram_and_dist_with_error hk hx hz controlled_approx_of_same_point hδ hμ norm (c2 ε hε)
  refine ⟨le_of_forall_pos_le_add fun ε hε => by linarith [(all ε hε).1], ?_⟩
  have cont : Tendsto (fun ε : ℝ => dist3 + √(2 * (m + ε) / k)) (𝓝 0) (𝓝 (dist3 + √(2 * m / k))) :=
    (by fun_prop : Continuous fun ε : ℝ => dist3 + √(2 * (m + ε) / k)).tendsto' 0 _ (by rw [add_zero])
  exact ge_of_tendsto (cont.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
    (eventually_nhdsWithin_of_forall fun ε hε => (all ε hε).2)

theorem tendsto_mass (S : FinitePlace2 R) (a : Fin R.n → ℝ≥0) :
    Tendsto (fun p : ℕ × Nat.Primes => mass2 R.n (S.numerator p.1) a / (S.lam p.1 : ℝ) ^ 2) R.indexedPrimeFilter
        (𝓝 (mass2 R.n S.κ a)) := by
  simp only [mass2, Finset.sum_div, mul_div_assoc]
  exact tendsto_finsetSum _ fun j _ => (S.tendstoKappa.comp R.tendsto_fst_primesFilter).const_mul _

end AuxiliaryTheory.EffectiveMixedShimuraModelForm.ClassWordReduction
