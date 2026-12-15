/- Reading edition
Shows that weighted sums over finite primes of positive zero orders, or of pole orders, of
a nonzero element never exceed its logarithmic height.
-/

module
public import P.AdditionalResults.P.ProjectiveVanishingOrderBasics

@[expose] public section

namespace NumberFieldHeights

open NumberField IsDedekindDomain Real Height

variable {F : Type} [Field F] [NumberField F]

private lemma vanishingOrder_one (v : HeightOneSpectrum (𝓞 F)) : projectiveVanishingOrder v (1 : F) = 0 := by
  simp [projectiveVanishingOrder]

private lemma vanishingOrder_inv {v : HeightOneSpectrum (𝓞 F)} {x : F} (hx : x ≠ 0) :
    projectiveVanishingOrder v x⁻¹ = -projectiveVanishingOrder v x := by
  have h := projectiveVanishingOrder_mul v hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, vanishingOrder_one] at h
  omega

private lemma max_mul_log_eq_posLog_zpow {N : ℝ} (hN : 1 < N) (k : ℤ) :
    ((max k 0 : ℤ) : ℝ) * log N = log⁺ (N ^ k) := by
  have hl : 0 < log N := log_pos hN
  rw [show log⁺ (N ^ k) = max 0 (log (N ^ k)) from rfl, log_zpow]
  push_cast
  rw [max_mul_of_nonneg _ _ hl.le, zero_mul, max_comm]

private lemma sum_posLog_le_finsum_places {x : F} (hx : x ≠ 0) (s : Finset (HeightOneSpectrum (𝓞 F))) :
    ∑ v ∈ s, log⁺ (FinitePlace.mk v x) ≤ ∑ᶠ w : FinitePlace F, log⁺ (w x) := by
  classical
  have hfin : (Function.support fun w : FinitePlace F ↦ log⁺ (w x)).Finite := by
    refine (FinitePlace.hasFiniteMulSupport hx).subset fun w hw ↦ ?_
    simp only [Function.mem_support, Function.mem_mulSupport] at hw ⊢
    intro h1
    exact hw (by rw [h1, posLog_one])
  rw [← Finset.sum_image (f := fun w : FinitePlace F ↦ log⁺ (w x))
      (fun a _ b _ h ↦ FinitePlace.mk_eq_iff.mp h),
    finsum_eq_sum_of_support_subset _ (s := hfin.toFinset ∪ s.image FinitePlace.mk)
      (fun w hw ↦ by
        simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, Set.Finite.mem_toFinset]
        exact Or.inl hw)]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
    fun _ _ _ ↦ posLog_nonneg

theorem sum_pole_orders_le_logHeight {x : F} (hx : x ≠ 0) (s : Finset (HeightOneSpectrum (𝓞 F))) :
    ∑ v ∈ s, ((max (-projectiveVanishingOrder v x) 0 : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal) ≤ logHeight₁ x := by
  have hPointwise : ∀ v ∈ s, ((max (-projectiveVanishingOrder v x) 0 : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal) =
      log⁺ (FinitePlace.mk v x) := by
    intro v _
    rw [finitePlace_eq_absNorm_zpow v hx, max_mul_log_eq_posLog_zpow]
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  rw [Finset.sum_congr rfl hPointwise, NumberField.logHeight₁_eq]
  refine (sum_posLog_le_finsum_places hx s).trans (le_add_of_nonneg_left ?_)
  exact Finset.sum_nonneg fun w _ ↦ mul_nonneg (Nat.cast_nonneg _) posLog_nonneg

theorem sum_zero_orders_le_logHeight {x : F} (hx : x ≠ 0) (s : Finset (HeightOneSpectrum (𝓞 F))) :
    ∑ v ∈ s, ((max (projectiveVanishingOrder v x) 0 : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal) ≤ logHeight₁ x := by
  have h := sum_pole_orders_le_logHeight (inv_ne_zero hx) s
  simp only [vanishingOrder_inv hx, neg_neg, logHeight₁_inv] at h
  exact h

end NumberFieldHeights
