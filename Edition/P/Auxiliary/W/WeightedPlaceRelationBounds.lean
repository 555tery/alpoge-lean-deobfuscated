/- Reading edition
Combines local distance estimates and a weighted prime sum inequality to obtain
nonpositive shifted relation bounds for level witnesses with equal ν images.
-/

module

public import P.Auxiliary.L.LocalRelativeDefectAndLimitBounds
import P.Auxiliary.F.FiniteFiltrationLiftComparison
import P.Auxiliary.W.WeightedProductOfLocalCones
import P.Auxiliary.C.ConeNormalizationGrowthEstimates
import P.Auxiliary.B.BoundedStepFiltrationsIntegrals

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.IndexSet
variable {𝔏 : Type} [CompleteValuedLattice 𝔏] (v : IndexSet 𝔏)

theorem lift_rel_le_dist_smul {y y' : Filtration2 𝔏} (hy : (Set.range y.step).Finite) (hy' : (Set.range y'.step).Finite)
    {q : ℝ≥0} (hq : q ≠ 0) (a : ℝ) {g : ℝ} (hg : 0 ≤ g) :
    (v.T.rel (v.placeImage (y.step a)) (v.T.joinShiftedUnit (g * q) (v.placeImage (y'.step (a - g))))).toReal ≤
      dist (v.lubMap (q • y)) (v.lubMap (q • y')) := by
  have hq' : (q : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hq
  have key := FiniteFiltrationLift.lift_rel_le_dist_smul v (Filtration2.finite_range_smul hy q)
      (Filtration2.finite_range_smul hy' q) (a * q)
    (mul_nonneg hg q.coe_nonneg)
  rwa [Filtration2.smul_step_of_ne_zero hq, Filtration2.smul_step_of_ne_zero hq, ← sub_mul, mul_div_cancel_right₀ _ hq',
      mul_div_cancel_right₀ _ hq'] at key

end AuxiliaryTheory.IndexSet

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm
open MetricCone ValuedLattice

namespace FinitePlace2
variable {R : GrowthScale} {S : FinitePlace2 R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.SubmoduleSequence}

private theorem prime_log_sum_le_weighted_rms {m : ℕ} (hm : 2 ≤ m) (d : Nat.Primes → ℝ) : ∑ ℓ ∈ supportFunction m, Real.log ℓ * d ℓ ≤
    Real.log m * √((∑ ℓ ∈ supportFunction m, Real.log ℓ / m.factorization ℓ * d ℓ ^ 2) / Real.log m) := by
  have pos : 0 < Real.log m := Real.log_pos (by exact_mod_cast hm)
  have cs : (∑ ℓ : supportFunction m, ProductConeConstruction.logRatio m ℓ.1 * d ℓ.1) ^ 2 ≤ (∑ ℓ : supportFunction m,
      ProductConeConstruction.logRatio m ℓ.1 * m.factorization ℓ.1) *
      ∑ ℓ : supportFunction m, ProductConeConstruction.logRatio m ℓ.1 / m.factorization ℓ.1 * d ℓ.1 ^ 2 := by
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun ℓ _ => (mul_pos (ProductConeConstruction.logWeight_pos ℓ)
        (ProductConeConstruction.factorization_pos ℓ)).le)
      (fun ℓ _ => mul_nonneg (div_pos (ProductConeConstruction.logWeight_pos ℓ)
          (ProductConeConstruction.factorization_pos ℓ)).le (sq_nonneg _)) fun ℓ _ => le_of_eq ?_
    field_simp [(ProductConeConstruction.factorization_pos ℓ).ne']
  rw [ProductConeConstruction.sum_logWeight_mul_factorization hm, one_mul, Finset.sum_coe_sort (supportFunction m) fun ℓ =>
      ProductConeConstruction.logRatio m ℓ * d ℓ,
    Finset.sum_coe_sort (supportFunction m) fun ℓ => ProductConeConstruction.logRatio m ℓ / m.factorization ℓ * d ℓ ^ 2] at cs
  rw [← div_le_iff₀' pos, Finset.sum_div, Finset.sum_div]
  refine Real.le_sqrt_of_sq_le ?_
  convert cs using 2
  · exact Finset.sum_congr rfl fun ℓ _ => by rw [ProductConeConstruction.logRatio, div_mul_eq_mul_div]
  · rw [ProductConeConstruction.logRatio]
    ring

private theorem weighted_shifted_rel_le_sum_dist (m : ℕ) {w w' : S.A.M.F} (hw : (Set.range w.step).Finite)
    (hw' : (Set.range w'.step).Finite) (a : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    S.weightedShiftedRelation m φ (w.center2.step a) (w'.center2.step (a - φ)) ≤ ∑ ℓ ∈ supportFunction m, Real.log ℓ *
      dist ((S.A.pl ℓ).nu2 ((m.factorization ℓ : ℝ≥0) • w)) ((S.A.pl ℓ).nu2 ((m.factorization ℓ : ℝ≥0) • w')) := by
  refine Finset.sum_le_sum fun ℓ hℓ => mul_le_mul_of_nonneg_left ?_ (Real.log_natCast_nonneg _)
  have hq : (m.factorization ℓ : ℝ≥0) ≠ 0 := by exact_mod_cast (ProductConeConstruction.factorization_pos ⟨ℓ, hℓ⟩).ne'
  rw [IndexSet.nu2, IndexSet.nu2, Filtration2.truncation_smul, Filtration2.truncation_smul, S.A.embeddingEq, S.A.embeddingEq]
  exact (S.A.pl ℓ).lift_rel_le_dist_smul (Filtration2.finite_range_shift hw _) (Filtration2.finite_range_shift hw' _) hq a hφ

private theorem DegreeCompatible.centered_step_rel_nonpos {u : ℕ → ℕ} (hu : (Place2.fin u).withinBounds R) {g : ℝ} (hg : 0 ≤ g)
    (e : S.exists_geometric_base_change.ν (.fin u) x = S.exists_geometric_base_change.ν (.fin u) x') (h :
        S.DegreeCompatible y x.1) (h' : S.DegreeCompatible y' x'.1) (b : ℝ) :
    S.residueCount u g (fun i => (y i).center2.step (b * S.lam i)) (fun i => (y' i).center2.step (b * S.lam i - g * S.lam i)) ≤ 0 := by
  obtain ⟨hFactorLeft, pt⟩ := (S.finite_stage_factor_spec hu).nu_family_spec x y h
  obtain ⟨hFactorLeft2, hFactorRight⟩ := (S.finite_stage_factor_spec hu).nu_family_spec x' y' h'
  have small := (S.finite_stage_factor_spec hu).tendsto_dist_sq _ _ hFactorLeft hFactorLeft2
  rw [← pt, ← hFactorRight, show (S.stageFactor (.fin u)).ν x = (S.stageFactor (.fin u)).ν x' from e, dist_self] at small
  have lim := hu.2.1.tendsto_log_div.1.mul small.sqrt
  rw [zero_pow two_ne_zero, Real.sqrt_zero, mul_zero] at lim
  refine le_of_tendsto_of_tendsto (tendsto_localRelSum_div hu hg _ _) lim ?_
  filter_upwards [hu.1, FiltrationApproximation.eventually_one_le_lam S,
      FiltrationApproximation.eventually_one_le_J R] with i hm hl hIndexJ
  have hl' : (0 : ℝ) < S.lam i := one_pos.trans_le hl
  have le := (weighted_shifted_rel_le_sum_dist (u i) (h.1.fin i).1 (h'.1.fin i).1 (b * S.lam i) (mul_nonneg hg hl'.le)).trans
    (prime_log_sum_le_weighted_rms hm _)
  refine (div_le_div_of_nonneg_right le (by positivity)).trans_eq ?_
  rw [weightedDistSq, ← div_div _ _ ((S.lam i : ℝ) ^ 2), Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hl'.le, div_mul_div_comm,
    mul_comm (R.J i)]
  rfl

private theorem DegreeCompatible.tendsto_scaled_sub_div (h : S.DegreeCompatible y x.1) (b : ℝ) :
    Tendsto (fun i => (b * S.lam i - -(y i).mean2) / S.lam i) (R.U : Filter ℕ) (𝓝 b) := by
  have lim := h.1.mean.tendsto_div_nhds_zero.const_add b
  rw [add_zero] at lim
  refine lim.congr' ((FiltrationApproximation.eventually_one_le_lam S).mono fun i hl => ?_)
  have hl' : (S.lam i : ℝ) ≠ 0 := (one_pos.trans_le hl).ne'
  field_simp
  ring

theorem shifted_rel_nonpos_of_nu_eq {u : ℕ → ℕ} (hu : (Place2.fin u).withinBounds R) {g β : ℝ} (hg : 0 ≤ g)
    (e : S.exists_geometric_base_change.ν (.fin u) x = S.exists_geometric_base_change.ν (.fin u) x') (h :
        S.weightLevelSet T ≤ (S.copyIndex x).step β)
    (h' : (S.copyIndex x').step (β - g) ≤ S.weightLevelSet T') : S.residueCount u g T T' ≤ 0 := by
  have bound : ∀ b < β - g, S.residueCount u g T T' ≤
      (Place2.fin u).depth R * g * (val ((S.copyIndex x').step b) - val ((S.copyIndex x').step (β - g))) := fun b hb => by
    have rep := S.rep_spec2 x
    have hRep := S.rep_spec2 x'
    have mid := rep.centered_step_rel_nonpos hu hg e hRep (b + g)
    simp only [← sub_mul, add_sub_cancel_right] at mid
    set U : S.SubmoduleSequence := fun i => (S.rep x i).center2.step ((b + g) * S.lam i)
    set U' : S.SubmoduleSequence := fun i => (S.rep x' i).center2.step (b * S.lam i)
    have low : S.weightLevelSet T ≤ S.weightLevelSet U := h.trans (rep.copy_step_le_of_limit_lt
        (rep.tendsto_scaled_sub_div (b + g)) (by linarith))
    have high : S.weightLevelSet U' ≤ (S.copyIndex x').step b := hRep.scaled_step_le_class_of_lt (hRep.tendsto_scaled_sub_div b) le_rfl
    have first := stage_sequence_length_le hu hg T U
    rw [rel_eq_zero_of_le low, mul_zero] at first
    have tail : rel (S.weightLevelSet U') (S.weightLevelSet T') ≤ val ((S.copyIndex x').step b) -
        val ((S.copyIndex x').step (β - g)) := by
      refine ((rel_mono_left high _).trans (rel_anti_right _ h')).trans_eq ?_
      rw [rel, inf_eq_right.2 ((S.copyIndex x').anti hb.le)]
    have last := (stage_sequence_length_le hu hg U' T').trans
      (mul_le_mul_of_nonneg_left tail (mul_nonneg hu.2.1.tendsto_log_div.2 hg))
    linarith [limLocalRel_triangle hu hg T U T', limLocalRel_triangle hu hg U U' T']
  have lim := ((Filtration2.tendsto_val_step_left (S.copyIndex x') (β - g)).sub_const (val ((S.copyIndex x').step (β - g)))).const_mul
    ((Place2.fin u).depth R * g)
  rw [sub_self, mul_zero] at lim
  exact ge_of_tendsto lim (eventually_nhdsWithin_of_forall bound)

end FinitePlace2
end AuxiliaryTheory.EffectiveMixedShimuraModelForm
