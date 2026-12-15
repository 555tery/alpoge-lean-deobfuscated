/- Reading edition
Uses tensor powers to eliminate logarithmic errors in frequency slice bounds and derives
sharp weighted valuation inequalities for nonzero tensors obtained by weighted
degeneration.
-/

module

public import P.Auxiliary.T.TensorPowerFrequencySlices
public import P.Auxiliary.W.WeightedPolynomialTensorDegenerations

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation
variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

set_option linter.unusedSectionVars false

theorem le_of_mul_le_mul_add_log {a b C : ℝ} {n : ℕ}
    (h : ∀ m : ℕ, 0 < m → m * a ≤ m * b + C * Real.log ((m * n : ℕ) + 1)) : a ≤ b := by
  have h1 : Tendsto (fun m : ℕ => Real.log ((m * n : ℕ) + 1) / m) atTop (𝓝 0) := by
    have hl : Tendsto (fun m : ℕ => Real.log m / m) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
    have hc : Tendsto (fun m : ℕ => Real.log (n + 1) / m) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    refine squeeze_zero' (.of_forall fun m => div_nonneg (Real.log_nonneg (by simp; positivity)) m.cast_nonneg)
      ?_ (by simpa using hl.add hc)
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    rw [← add_div, ← Real.log_mul (by positivity) (by positivity)]
    gcongr
    push_cast
    linarith
  refine ge_of_tendsto (x := atTop) (f := fun m : ℕ => b + C * (Real.log ((m * n : ℕ) + 1) / m))
    (by simpa using (h1.const_mul C).const_add b) ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  refine le_of_mul_le_mul_left ((h m hm).trans_eq ?_) hm'
  field_simp

namespace WeightedValuationBounds
variable (φ : WeightedValuationBounds V)

theorem val_tensor_pow_zero (T : (∀ v, X v) → ℚ) : φ.val (scale2 0 T) = 0 := by
  have one {Y : V → Type} (U : (∀ v, Y v) → ℚ) : scale2 0 U ≠ 0 := fun h => by
    simpa [scale2] using congrFun h fun _ i => i.elim0
  have res {Y Z : V → Type} [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)] (U : (∀ v, Y v) → ℚ) (W : (∀ v, Z v) → ℚ) :
      φ.val (scale2 0 U) ≤ φ.val (scale2 0 W) :=
    φ.mono (int_restricts_of_masked_pullback (fun _ _ i => i.elim0) (fun _ _ => True) (fun _ _ => by simp [scale2]) (by simp)) (one U)
  have h := φ.pow 0 (one T)
  rw [Nat.cast_zero, zero_mul] at h
  exact le_antisymm ((res _ _).trans_eq h) (h.ge.trans (res _ _))

theorem val_slice_le_mul_val {Λ : V → Type} {c : ∀ v, X v → Λ v} {T : (∀ v, X v) → ℚ} {n : ℕ} {τ : ∀ v, Λ v → ℕ}
    (h : coordinateSubmodule c T n τ ≠ 0) : φ.val (coordinateSubmodule c T n τ) ≤ n * φ.val T := by
  refine (φ.mono (slice_int_restricts_pow c T n τ) h).trans_eq ?_
  rcases n with _ | n
  · simp [val_tensor_pow_zero]
  · refine φ.pow _ ?_
    rintro rfl
    obtain ⟨z, hz⟩ := Function.ne_iff.1 h
    exact pow_ne_zero_of_slice_ne_zero hz (by simp [scale2])

def HasLogSliceBound (T : (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) (s C : ℝ) : Prop :=
  ∀ n τ, coordinateSubmodule (fun _ a => a) T n τ ≠ 0 →
    φ.val (coordinateSubmodule (fun _ a => a) T n τ) + frequencyWeight wt τ ≤ n * s + C * Real.log (n + 1)

variable {φ} {T : (∀ v, X v) → ℚ} {wt : ∀ v, X v → ℝ} {s C w : ℝ} {R : (∀ v, Y v) → ℚ} {n : ℕ}

theorem HasLogSliceBound.degeneration_le_with_log_error (h : φ.HasLogSliceBound T wt s C)
    (hR : WeightedDegeneration R (fun _ => w) (scale2 n T) fun z => ∑ v, ∑ i, wt v (z v i)) (h0 : R ≠ 0) :
    φ.val R + w ≤ n * s + (C + φ.G * ∑ v, (Fintype.card (X v) : ℝ)) * Real.log (n + 1) := by
  classical
  set U : (∀ v, X v → Fin (n + 1)) → (∀ v, Fin n → X v) → ℚ := fun τ =>
    if w ≤ frequencyWeight wt fun v a => τ v a then coordinateSubmodule (fun _ a => a) T n fun v a => τ v a else 0 with hU
  have hsum (z : ∀ v, Fin n → X v) : (∑ τ, U τ) z = if w ≤ ∑ v, ∑ i, wt v (z v i) then scale2 n T z else 0 := by
    rw [sum_eq_at_frequency_profile (c := fun _ a => a) U fun τ z hz => ?_]
    · have hz : ∀ v, left_independent_input_proof (fun a => a) (z v) = fun a => (frequencyProfile (fun _ a =>
        a) z v a : ℕ) := fun _ => rfl
      simp only [hU, frequency_weight_eq_sum (c := fun _ a => a) wt hz, ite_apply, slice_eq_pow_of_counts_eq _ T hz, Pi.zero_apply]
    · simp only [hU, ite_apply, slice_eq_zero_of_counts_ne _ T hz, Pi.zero_apply, ite_self]
  obtain ⟨A, e, hA⟩ := hR.cut2 (U := ∑ τ, U τ) (fun z hz => by rw [hsum, ite_eq_left hz])
    fun z hz => by rw [hsum, ite_eq_right hz.not_ge]
  have h1 := φ.sum_le U (s := n * s + C * Real.log (n + 1) - w) (fun τ hτ => ?_) (hA.ne_zero_of_ne_zero h0)
  · rw [log_card_frequency_profiles] at h1
    have h2 := φ.val_le_of_degenerates_with hA h0
    linarith
  · simp only [hU] at hτ ⊢
    split_ifs at hτ ⊢ with hw
    · linarith [h n _ hτ]
    · exact absurd rfl hτ

theorem HasLogSliceBound.le (h : φ.HasLogSliceBound T wt s C)
    (hR : WeightedDegeneration R (fun _ => w) (scale2 n T) fun z => ∑ v, ∑ i, wt v (z v i)) (h0 : R ≠ 0) : φ.val R + w ≤ n * s := by
  refine le_of_mul_le_mul_add_log (C := C + φ.G * ∑ v, (Fintype.card (X v) : ℝ)) (n := n) fun m _ => ?_
  have hm : WeightedDegeneration (scale2 m R) (fun _ => m * w) (scale2 (m * n) T) fun z => ∑ v, ∑ k, wt v (z v k) := by
    have hp : WeightedDegeneration (scale2 m R) (fun _ => m * w) (scale2 m (scale2 n T)) fun z => ∑ j, ∑ v, ∑ i, wt v (z v j i) := by
      simpa using hR.scale2 m
    refine hp.rename (fun v => (flattenEquiv (X v) m n).symm) (fun z => by rw [← tensor_pow_flatten]; simp) fun z => ?_
    rw [sum_comm]
    exact (sum_congr rfl fun v _ => by rw [← sum_flatten2]; simp).le
  have := h.degeneration_le_with_log_error hm (tensorPow_ne_zero h0 m)
  rw [φ.pow m h0] at this
  push_cast at this ⊢
  linarith

variable (φ)

theorem normalized_slice_values_bddAbove (T : (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) :
    BddAbove {r | ∃ (n : ℕ) (τ : ∀ v, X v → ℕ), 0 < n ∧ coordinateSubmodule (fun _ a => a) T n τ ≠ 0 ∧
      r = (φ.val (coordinateSubmodule (fun _ a => a) T n τ) + frequencyWeight wt τ) / n} := by
  refine ⟨φ.val T + ∑ v, ∑ a, |wt v a|, ?_⟩
  rintro _ ⟨n, τ, hn, h, rfl⟩
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h
  rw [div_le_iff₀' (by exact_mod_cast hn), mul_add, frequency_weight_eq_sum wt (counts_eq_of_slice_ne_zero hz), mul_sum]
  refine add_le_add (φ.val_slice_le_mul_val h) (sum_le_sum fun v _ => ?_)
  calc ∑ i, wt v (z v i) ≤ ∑ _i : Fin n, ∑ a, |wt v a| := sum_le_sum fun i _ =>
        (le_abs_self _).trans (single_le_sum (f := fun a => |wt v a|) (fun _ _ => abs_nonneg _) (mem_univ _))
    _ = _ := by simp

theorem weighted_value_has_log_slice_bound (T : (∀ v, X v) → ℚ) (wt : ∀ v, X v →
    ℝ) : φ.HasLogSliceBound T wt (φ.weightedValue T wt) 0 := by
  intro n τ h
  rw [zero_mul, add_zero]
  rcases n.eq_zero_or_pos with rfl | hn
  · obtain ⟨z, hz⟩ := Function.ne_iff.1 h
    simpa [frequency_weight_eq_sum wt (counts_eq_of_slice_ne_zero hz)] using φ.val_slice_le_mul_val h
  · exact (div_le_iff₀' (by exact_mod_cast hn)).1 (le_csSup (φ.normalized_slice_values_bddAbove T wt) ⟨n, τ, hn, h, rfl⟩)

theorem val_add_le_mul_weighted_value (hR : WeightedDegeneration R (fun _ => w) (scale2 n T) fun z =>
    ∑ v, ∑ i, wt v (z v i)) (h0 : R ≠ 0) :
    φ.val R + w ≤ n * φ.weightedValue T wt := (φ.weighted_value_has_log_slice_bound T wt).le hR h0

theorem masked_pullback_le_weighted_value (f : ∀ v, Y v → Fin n → X v) (p : ∀ v, Y v → Prop)
    (hR : ∀ x, (∀ v, p v (x v)) → R x = scale2 n T fun v => f v (x v)) (hSizePos2 : ∀ x, ¬(∀ v, p v (x v)) → R x = 0)
    (hw : ∀ x : ∀ v, Y v, (∀ v, p v (x v)) → w ≤ ∑ v, ∑ i, wt v (f v (x v) i)) (h0 : R ≠ 0) :
    φ.val R + w ≤ n * φ.weightedValue T wt :=
  φ.val_add_le_mul_weighted_value ((WeightedDegeneration.refl2 _ _).comap2 f p hR hSizePos2 hw) h0

theorem weighted_value_le (h0 : T ≠ 0) (h : ∀ n τ, coordinateSubmodule (fun _ a => a) T n τ ≠ 0 →
    φ.val (coordinateSubmodule (fun _ a => a) T n τ) + frequencyWeight wt τ ≤ n * s) : φ.weightedValue T wt ≤ s := by
  refine csSup_le ?_ ?_
  · obtain ⟨z, hz⟩ := Function.ne_iff.1 (tensorPow_ne_zero h0 1)
    refine ⟨_, 1, fun v => left_independent_input_proof (fun a => a) (z v), one_pos, fun hp => hz ?_, rfl⟩
    rw [← slice_eq_pow_of_counts_eq (fun _ a => a) T fun _ => rfl, hp]
  · rintro _ ⟨n, τ, hn, hp, rfl⟩
    exact (div_le_iff₀' (by exact_mod_cast hn)).2 (h n τ hp)

theorem _root_.AuxiliaryTheory.PlanarValuation.WeightedDegeneration.coordinateSubmodule {Λ : V → Type} [∀ v,
    Fintype (Λ v)] (c : ∀ v, X v → Λ v) (β : ∀ v, Λ v → ℝ)
    {τ : ∀ v, Λ v → ℕ} {U : (∀ v, Y v) → ℚ} {realWeight : (∀ v, Y v) → ℝ} (h : WeightedDegeneration (scale2 n T) (fun z =>
        ∑ v, ∑ i, β v (c v (z v i))) U realWeight) :
    WeightedDegeneration (coordinateSubmodule c T n τ) (fun _ => frequencyWeight β τ) U realWeight :=
  h.comap2 (fun _ a => a) (fun v a => left_independent_input_proof (c v) a = τ v) (fun _ => slice_eq_pow_of_counts_eq c T)
    (fun _ => slice_eq_zero_of_counts_ne c T) fun _ hx => (frequency_weight_eq_sum β hx).le

theorem HasLogSliceBound.weighted_value_le {φ : WeightedValuationBounds V} (h : φ.HasLogSliceBound T wt s C)
    (h0 : T ≠ 0) : φ.weightedValue T wt ≤ s :=
  φ.weighted_value_le h0 fun _ _ hp => h.le ((WeightedDegeneration.refl2 _ _).coordinateSubmodule (fun _ a => a) wt) hp

end WeightedValuationBounds
end AuxiliaryTheory.PlanarValuation
