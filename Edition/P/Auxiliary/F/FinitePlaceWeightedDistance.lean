/- Reading edition
Establishes weighted distance estimates over prime divisors, constructs local
representatives fixed by prescribed subgroups, and identifies the limit of normalized
local Busemann sums.
-/

module

public import P.Auxiliary.N.NegligibleErrorsAtHeightScale
import P.Auxiliary.W.WeightedFixedPointsInConvexSets

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm

open MetricCone
namespace FinitePlace2
variable {R : GrowthScale} (S : FinitePlace2 R) {u : ℕ → ℕ}

theorem mem_support_iff_mem_primeFactors {m : ℕ} {ℓ : Nat.Primes} : ℓ ∈ supportFunction m ↔ (ℓ : ℕ) ∈ m.primeFactors := Finset.mem_subtype

theorem weight_pos {m : ℕ} {ℓ : Nat.Primes} (h : ℓ ∈ supportFunction m) : 0 < Real.log ℓ / m.factorization ℓ := by
  obtain ⟨hp, hd, h0⟩ := Nat.mem_primeFactors.1 (mem_support_iff_mem_primeFactors.1 h)
  exact div_pos (Real.log_pos (by exact_mod_cast hp.one_lt)) (by exact_mod_cast hp.factorization_pos_of_dvd h0 hd)

theorem sum_factorization_mul_log (m : ℕ) : ∑ ℓ ∈ supportFunction m, (m.factorization ℓ : ℝ) * Real.log ℓ = Real.log m := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  exact Finset.sum_subtype_of_mem (fun p : ℕ => (m.factorization p : ℝ) * Real.log p)
    fun p hp => Nat.prime_of_mem_primeFactors hp

theorem weightedDistSq_nonneg (n n' : S.LocalSequence) (i : ℕ) : 0 ≤ S.weightedDistSq u n n' i :=
  div_nonneg (Finset.sum_nonneg fun _ h => mul_nonneg (weight_pos h).le (sq_nonneg _))
    (mul_nonneg (Real.log_natCast_nonneg _) (sq_nonneg _))

theorem weightedDistSq_triangle (n n' n'' : S.LocalSequence) (i : ℕ) : S.weightedDistSq u n n'' i ≤ 2 *
    S.weightedDistSq u n n' i + 2 * S.weightedDistSq u n' n'' i := by
  simp only [weightedDistSq, ← mul_div_assoc, ← add_div, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun ℓ h => ?_)
    (mul_nonneg (Real.log_natCast_nonneg _) (sq_nonneg _))
  have degree_blockSum_ge := pow_le_pow_left₀ dist_nonneg (dist_triangle (n i ℓ) (n' i ℓ) (n'' i ℓ)) 2
  have sq := degree_blockSum_ge.trans (add_sq_le (a := dist (n i ℓ) (n' i ℓ)) (b := dist (n' i ℓ) (n'' i ℓ)))
  linarith [mul_le_mul_of_nonneg_left sq (weight_pos h).le]

theorem sq_sum_dist_log_le (n n' : S.LocalSequence) {i : ℕ} (hu : 2 ≤ u i) (hl : 0 < (S.lam i : ℝ)) :
    (∑ ℓ ∈ supportFunction (u i), dist (n i ℓ) (n' i ℓ) * Real.log ℓ) ^ 2 ≤
      (Real.log (u i) * S.lam i) ^ 2 * S.weightedDistSq u n n' i := by
  have log : 0 < Real.log (u i) := Real.log_pos (by exact_mod_cast hu)
  refine (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (supportFunction (u i))
    (f := fun ℓ => ((u i).factorization ℓ : ℝ) * Real.log ℓ)
    (g := fun ℓ => Real.log ℓ / (u i).factorization ℓ * dist (n i ℓ) (n' i ℓ) ^ 2)
    (fun ℓ _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _))
    (fun ℓ h => mul_nonneg (weight_pos h).le (sq_nonneg _)) fun ℓ h => le_of_eq ?_).trans_eq ?_
  · have : ((u i).factorization ℓ : ℝ) ≠ 0 := fun e => by simpa [e] using weight_pos h
    field_simp
  · rw [sum_factorization_mul_log, weightedDistSq]
    field_simp

theorem _root_.AuxiliaryTheory.EffectiveMixedShimuraModelForm.exists_local_data_of_coprime_blocks {A :
    ArithmeticModel} {m : ℕ} (hm : 0 < m) (v : Fin m → ℕ)
    (n : Fin m → ∀ ℓ, A.X ℓ) (hn : ∀ k ℓ, (A.pl ℓ).volume3 (n k ℓ) = 0) :
    ∃ (ν : ArithmeticModel.LocalPointData A) (c : Nat.Primes → Fin m), (∀ ℓ ∈ ν.supp, ℓ ∈ supportFunction (v (c ℓ))) ∧
      (∀ ℓ, ν.n ℓ = n (c ℓ) ℓ) ∧ ((Pairwise fun k k' => Nat.Coprime (v k) (v k')) → ∀ f : ∀ ℓ, A.X ℓ → ℝ,
        ∑ ℓ ∈ ν.supp, f ℓ (ν.n ℓ) = ∑ k, ∑ ℓ ∈ supportFunction (v k), f ℓ (n k ℓ)) := by
  classical
  have block : ∀ ℓ : Nat.Primes, ∃ k, ∀ k', ℓ ∈ supportFunction (v k') → ℓ ∈ supportFunction (v k) := fun ℓ => by
    by_cases h : ∃ k, ℓ ∈ supportFunction (v k)
    exacts [h.imp fun _ hk _ _ => hk, ⟨⟨0, hm⟩, fun k hk => absurd ⟨k, hk⟩ h⟩]
  choose c hc using block
  refine ⟨⟨Finset.univ.biUnion fun k => supportFunction (v k), fun ℓ => n (c ℓ) ℓ, fun ℓ => hn _ ℓ⟩, c, fun ℓ hℓ => ?_,
    fun _ => rfl, fun wittAdditionPullback f => ?_⟩
  · obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 hℓ
    exact hc ℓ k hk
  · have hDisjoint7 : Pairwise fun k k' => Disjoint (supportFunction (v k)) (supportFunction (v k')) := fun k k' h =>
      Finset.disjoint_left.2 fun ℓ h₁ h₂ =>
        Finset.disjoint_left.1 (wittAdditionPullback h).disjoint_primeFactors (mem_support_iff_mem_primeFactors.1 h₁)
            (mem_support_iff_mem_primeFactors.1 h₂)
    rw [Finset.sum_biUnion fun k _ k' _ h => hDisjoint7 h]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun ℓ hℓ => ?_
    have e : c ℓ = k := by_contra fun h => Finset.disjoint_left.1 (hDisjoint7 h) (hc ℓ k hℓ) hℓ
    rw [← e]

variable (hu : (Place2.fin u).withinBounds R)
include hu

theorem tendsto_log_div_J :
    Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 ((Place2.fin u).depth R)) :=
  hu.2.1.tendsto_log_div.1

theorem origin_family_and_model_zero : S.IsBoundedVolumeZeroFamily u (fun _ _ => ImportedChain.o) ∧
    (S.stageFactor (.fin u)).ν 0 = S.point2 u fun _ _ => ImportedChain.o := by
  simpa only [MetricCone.smul_zero2, IndexSet.center_zero] using (S.finite_stage_factor_spec hu).nu_family_spec 0 _ zero_represents_zero

theorem exists_fixed_representative (Γ : ℕ → Subgroup finiteRenamingGroup) (p : (S.stageFactor (.fin u)).B)
    (hp : ∀ h : ProjectiveVarieties2, (∀ i, h i ∈ Γ i) → h • p = p) :
    ∃ n, S.IsBoundedVolumeZeroFamily u n ∧ S.point2 u n = p ∧ ∀ i, ∀ ℓ ∈ supportFunction (u i), ∀ h ∈ Γ i, h • n i ℓ = n i ℓ := by
  have link := S.finite_stage_factor_spec hu
  obtain ⟨n, rowSchedule, rfl⟩ := link.surj p
  have : ∀ i ℓ, IsIsometricSMul (Γ i) (S.A.X ℓ) := fun i ℓ => ⟨fun g => isometry_smul (S.A.X ℓ) g.1⟩
  have one := fun i => CompleteCATZeroSpace.exists_fixedPoint_finset_dist_le (G := Γ i) (X :=
      S.A.X) (supportFunction (u i)) (fun _ => weight_pos)
    (fun ℓ => (S.A.pl ℓ).zeroHeight_closed_convex) (fun _ => ImportedChain.o) (fun g ℓ =>
        (S.A.height_smul_origin_fixed ℓ g.1 ImportedChain.o).2) (n i)
    fun g ℓ => ⟨S.A.shiftEq ℓ ▸ Set.mem_univ _, (S.A.height_smul_origin_fixed ℓ g.1 _).1.trans (rowSchedule.1 i ℓ)⟩
  choose n' h mem fix controlled_approx_of_same_point using one
  obtain ⟨exists_bounded_eigen, hEq8⟩ := link.smulCompatible (fun i => h i) n rowSchedule
  have maskedPushforward := link.tendsto_dist_sq _ _ exists_bounded_eigen rowSchedule
  rw [← hEq8, hp _ fun i => (h i).2, dist_self, zero_pow two_ne_zero] at maskedPushforward
  have close : Tendsto (S.weightedDistSq u n' n) (R.U : Filter ℕ) (𝓝 0) := by
    refine squeeze_zero (S.weightedDistSq_nonneg _ _) (fun i => ?_) (by simpa using maskedPushforward.const_mul 2)
    rw [weightedDistSq, weightedDistSq, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (controlled_approx_of_same_point i) (mul_nonneg (Real.log_natCast_nonneg _) (sq_nonneg _))
  have hFactorCond : S.IsBoundedVolumeZeroFamily u n' := by
    obtain ⟨C, hC⟩ := rowSchedule.2
    refine ⟨fun i ℓ => (mem i ℓ).2, 2 * 1 + 2 * C, ?_⟩
    filter_upwards [hC, close.eventually_le_const one_pos] with i h₁ h₂
    linarith [S.weightedDistSq_triangle (u := u) n' n (fun _ _ => ImportedChain.o) i]
  refine ⟨n', hFactorCond, ?_, fun i ℓ hℓ g hg => fix i ⟨g, hg⟩ ℓ hℓ⟩
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (tendsto_nhds_unique (link.tendsto_dist_sq _ _ hFactorCond rowSchedule) close))

theorem tendsto_normalized_busemann_sum {x : S.X} {y} {n : S.LocalSequence} (hy : S.DegreeCompatible y x.1) (hn :
    S.IsBoundedVolumeZeroFamily u n) :
    Tendsto (fun i => (∑ ℓ ∈ supportFunction (u i), Real.log ℓ * (S.A.pl ℓ).b (y i) (n i ℓ)) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 ((Place2.fin u).depth R * (S.stageFactor (.fin u)).busemannSlope x (S.point2 u n))) := by
  refine ((tendsto_log_div_J hu).mul ((S.finite_stage_factor_spec hu).weighted_sum_tendsto x y n hy hn)).congr' ?_
  filter_upwards [hu.1] with i hi
  have log : 0 < Real.log (u i) := Real.log_pos (by exact_mod_cast hi)
  field_simp

theorem weighted_dist_sum_le {n : S.LocalSequence} (hn : S.IsBoundedVolumeZeroFamily u n) {a : ℝ}
    (ha : (Place2.fin u).depth R * dist (S.point2 u n) ((S.stageFactor (.fin u)).ν 0) < a) : ∀ᶠ i in (R.U : Filter ℕ),
    ∑ ℓ ∈ supportFunction (u i), dist (n i ℓ) ImportedChain.o * Real.log ℓ ≤ a * (S.lam i * R.J i) := by
  have h0 : 0 ≤ (Place2.fin u).depth R * dist (S.point2 u n) ((S.stageFactor (.fin u)).ν 0) :=
    mul_nonneg hu.2.1.tendsto_log_div.2 dist_nonneg
  have lim := ((tendsto_log_div_J hu).pow 2).mul ((S.finite_stage_factor_spec hu).tendsto_dist_sq _ _ hn
      (S.origin_family_and_model_zero hu).1)
  rw [← (S.origin_family_and_model_zero hu).2, ← mul_pow] at lim
  filter_upwards [lim.eventually_le_const (pow_lt_pow_left₀ ha h0 two_ne_zero), hu.1, S.eventually_scale_bounds2]
    with i hi h2 ⟨hl, hIndexJ, _⟩
  have a0 : 0 ≤ a := h0.trans ha.le
  refine (pow_le_pow_iff_left₀ (Finset.sum_nonneg fun ℓ _ => mul_nonneg dist_nonneg (Real.log_natCast_nonneg _))
    (by positivity) two_ne_zero).1 ((S.sq_sum_dist_log_le (u := u) n (fun _ _ => ImportedChain.o) h2 (by positivity)).trans ?_)
  refine le_of_eq_of_le ?_ ((mul_le_mul_of_nonneg_right hi (sq_nonneg (S.lam i * R.J i))).trans_eq (by ring))
  field_simp

end FinitePlace2
end AuxiliaryTheory.EffectiveMixedShimuraModelForm
