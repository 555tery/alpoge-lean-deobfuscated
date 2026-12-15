/- Reading edition
Bounds relative dimensions of truncated suprema by endpoint growth rates and integrates
these estimates to compute the volume of the full closed supremum.
-/

module

public import P.Auxiliary.M.MeasuredLatticeMonotoneLimits
import P.Auxiliary.R.RealConvexityAndIntegralBounds

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace AuxiliaryTheory.LatticeGrowth
open Closed2
variable {T : Closed2} {ι : Type} [Fintype ι] {A : ℝ → T.Sub ι}

def pairing_radical_bound (A : ℝ → T.Sub ι) (a c : ℝ) : Set (T.Sub ι) :=
  insert (T.scale2 (-a) (T.o.pow ι)) ((fun b => T.scale2 (-b) (A b)) '' Set.Iic c)

theorem mem_upperBounds_truncated_shifts {a c : ℝ} {U : T.Sub ι} :
    U ∈ upperBounds (pairing_radical_bound A a c) ↔ T.scale2 (-a) (T.o.pow ι) ≤ U ∧ ∀ b ≤ c, T.scale2 (-b) (A b) ≤ U := by
  simp only [pairing_radical_bound, mem_upperBounds, Set.forall_mem_insert, Set.forall_mem_image, Set.mem_Iic]

theorem shift_unit_upperBound_truncated (hA : ∀ b, T.isIntegralSaturated (A b)) {a c d : ℝ} (ha : a ≤ d) (hc : c ≤ d) :
    T.scale2 (-d) (T.o.pow ι) ∈ upperBounds (pairing_radical_bound A a c) :=
  mem_upperBounds_truncated_shifts.2 ⟨shift_antitone (neg_le_neg ha) base_pow_mem_closed, fun b hb =>
    ((shift_le_shift_iff _ (hA b).1 base_pow_mem_closed).2 (hA b).2.1).trans (shift_antitone (neg_le_neg
        (hb.trans hc)) base_pow_mem_closed)⟩

theorem exists_lattice_lub_truncated (hA : ∀ b, T.isIntegralSaturated (A b)) (a c : ℝ) : ∃ N ∈ T.L ι,
    IsLUB (pairing_radical_bound A a c) N := by
  refine exists_lub_directed ?_ (Set.mem_insert _ _) (shift_mem_lattice _ (T.base_mem_closed ι))
    (shift_unit_upperBound_truncated hA (le_max_left a c) (le_max_right a c))
  rintro _ (rfl | ⟨b, -, rfl⟩)
  exacts [shift_unit_mem _, T.tensorPow_mem _ _ (hA b).1]

section Window
variable {a : ℝ} {N : ℝ → T.Sub ι}

theorem monotone_truncated_lub (hN : ∀ c, IsLUB (pairing_radical_bound A a c) (N c)) : Monotone N := fun _ y h =>
  (hN _).mono (hN y) (Set.insert_subset_insert (Set.image_mono (Set.Iic_subset_Iic.2 h)))

theorem mul_growthRate_right_le_rel (hA : ∀ b, T.isIntegralSaturated (A b)) (hN : ∀ c,
    IsLUB (pairing_radical_bound A a c) (N c)) {x y : ℝ} (hx : a ≤ x)
    (h : x ≤ y) : ENNReal.ofReal ((y - x) * T.growthRate (A y)) ≤ T.rel (N y) (N x) := by
  rw [← rel_self_shift_eq_mul_growthRate (hA y) (sub_nonneg.2 h), ← rel_shift_unit_eq_self_of_saturated (hA y) (sub_nonneg.2 h),
    ← rel_tensor_self (-y) (hA y).1 (shift_unit_mem _), shift_shift_unit, show -y + (y - x) = -x by ring]
  exact (T.rel_mono_left ((mem_upperBounds_truncated_shifts.1 (hN y).1).2 y le_rfl) _).trans
    (T.rel_anti_right _ ((hN x).2 (shift_unit_upperBound_truncated hA hx le_rfl)))

theorem rel_le_mul_growthRate_left (hA : ∀ b, T.isIntegralSaturated (A b)) (anti : Antitone A) (hN : ∀ c,
    IsLUB (pairing_radical_bound A a c) (N c)) {x y : ℝ}
    (h : x ≤ y) : T.rel (N y) (N x) ≤ ENNReal.ofReal ((y - x) * T.growthRate (A x)) := by
  obtain ⟨h₁, h₂⟩ := mem_upperBounds_truncated_shifts.1 (hN x).1
  have le : N y ≤ N x ⊔ T.scale2 (-y) (A x) := by
    refine (hN y).2 (mem_upperBounds_truncated_shifts.2 ⟨le_sup_of_le_left h₁, fun b hb => ?_⟩)
    rcases le_total b x with hbx | hbx
    · exact le_sup_of_le_left (h₂ b hbx)
    · exact le_sup_of_le_right
        (((shift_le_shift_iff _ (hA b).1 (hA x).1).2 (anti hbx)).trans (shift_antitone (neg_le_neg hb) (hA x).1))
  rw [← rel_self_shift_eq_mul_growthRate (hA x) (sub_nonneg.2 h), ← rel_tensor_self (-y) (hA x).1 (T.tensorPow_mem _ _ (hA x).1),
    ← shift_add5 _ _ (hA x).1, show -y + (y - x) = -x by ring]
  exact (T.rel_mono_left le _).trans ((T.rel_sup_left_comm _ _).trans_le (T.rel_anti_right _ (h₂ x le_rfl)))

theorem antitone_growthRate (hA : ∀ b, T.isIntegralSaturated (A b)) (anti : Antitone A) : Antitone fun b => T.growthRate (A b) :=
  fun x _ h => shiftOverlap_mono (hA x).2.1 (anti h) zero_le_one

theorem volume_truncated_lub_eq_integral (hA : ∀ b, T.isIntegralSaturated (A b)) (anti : Antitone A) (hL : ∀ c, N c ∈ T.L ι)
    (hN : ∀ c, IsLUB (pairing_radical_bound A a c) (N c)) {c : ℝ} (hc : a ≤ c) :
    T.toMeasuredLattice.volume3 (N c) = a * Fintype.card ι + ∫ b in a..c, T.growthRate (A b) := by
  have start : N a = T.scale2 (-a) (T.o.pow ι) :=
    le_antisymm ((hN a).2 (shift_unit_upperBound_truncated hA le_rfl le_rfl)) ((hN a).1 (Set.mem_insert _ _))
  have main := sub_eq_intervalIntegral_of_antitone (V := fun c => T.toMeasuredLattice.volume3 (N c)) (antitone_growthRate hA anti) hc
    fun x y hx h => by
      have h₁ := mul_growthRate_right_le_rel hA hN hx h
      have h₂ := rel_le_mul_growthRate_left hA anti hN h
      rw [rel_eq_ofReal_volume_sub (hL y) (hL x) (monotone_truncated_lub hN h)] at h₁ h₂
      exact ⟨(ENNReal.ofReal_le_ofReal_iff (sub_nonneg.2 (volume_mono (hL y) (hL x) (monotone_truncated_lub hN h)))).1 h₁,
        (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sub_nonneg.2 h) ENNReal.toReal_nonneg)).1 h₂⟩
  rw [start, volume_shift _ (T.base_mem_closed ι), MeasuredLattice.height_origin] at main
  linarith
end Window

theorem integral_eq_sum {a c m : ℝ} (ha : a ≤ 0) (hc : 0 ≤ c) (anti : Antitone fun b : ℝ => if b < 0 then m else 0) :
    ∫ b in a..c, (if b < 0 then m else 0) = -a * m := by
  have h₁ : ∫ b in a..0, (if b < 0 then m else 0) = ∫ _ in a..0, m :=
    intervalIntegral.integral_congr_ae ((Measure.ae_ne volume (0 : ℝ)).mono fun b hb hb' => by
      rw [Set.uIoc_of_le ha] at hb'
      exact ite_eq_left (lt_of_le_of_ne hb'.2 hb))
  have h₂ : ∫ b in (0 : ℝ)..c, (if b < 0 then m else 0) = ∫ _ in (0 : ℝ)..c, (0 : ℝ) :=
    intervalIntegral.integral_congr fun b hb => by
      rw [Set.uIcc_of_le hc] at hb
      exact ite_eq_right hb.1.not_gt
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0) anti.intervalIntegrable anti.intervalIntegrable,
    h₁, h₂]
  simp

theorem exists_lub_volume_eq_tail_integral (hA : ∀ b, T.isIntegralSaturated (A b)) (anti : Antitone A)
    (int : Integrable fun b => T.growthRate (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) {a : ℝ} (ha : a ≤ 0) :
    ∃ M ∈ T.L ι, IsLUB (insert (T.scale2 (-a) (T.o.pow ι)) (Set.range fun b => T.scale2 (-b) (A b))) M ∧
      T.toMeasuredLattice.volume3 M = ∫ b in Set.Ioi a, (T.growthRate (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) := by
  choose N hL hN using exists_lattice_lub_truncated hA a
  have step : Antitone fun b : ℝ => if b < 0 then (Fintype.card ι : ℝ) else 0 := fun x y h => by
    by_cases hy : y < 0
    · simp [hy, h.trans_lt hy]
    · simp only [hy, ite_false]
      positivity
  have lim := intervalIntegral_tendsto_integral_Ioi a int.integrableOn tendsto_natCast_atTop_atTop
  obtain ⟨M, hM, lub, volume3⟩ := exists_lub_of_volume_tendsto (a := fun j : ℕ => N j) (fun j => hL j)
    ((monotone_truncated_lub hN).comp Nat.mono_cast) (lim.congr fun j => by
      rw [volume_truncated_lub_eq_integral hA anti hL hN (ha.trans j.cast_nonneg), intervalIntegral.integral_sub
        (antitone_growthRate hA anti).intervalIntegrable step.intervalIntegrable, integral_eq_sum ha j.cast_nonneg step]
      ring)
  refine ⟨M, hM, ⟨?_, fun U hU => lub.2 (Set.forall_mem_range.2 fun j => (hN j).2
    (upperBounds_mono_set (Set.insert_subset_insert (Set.image_subset_range _ _)) hU))⟩, volume3⟩
  rintro _ (rfl | ⟨b, rfl⟩)
  · exact ((hN (0 : ℕ)).1 (Set.mem_insert _ _)).trans (lub.1 ⟨0, rfl⟩)
  · exact ((mem_upperBounds_truncated_shifts.1 (hN ⌈b⌉₊).1).2 b (Nat.le_ceil b)).trans (lub.1 ⟨_, rfl⟩)

theorem exists_lub_volume_eq_integral (hA : ∀ b, T.isIntegralSaturated (A b)) (anti : Antitone A)
    (int : Integrable fun b => T.growthRate (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) :
    ∃ n ∈ T.L ι, T.isClosedLUB (Set.range fun b => T.scale2 (-b) (A b)) n ∧
      T.toMeasuredLattice.volume3 n = ∫ b, (T.growthRate (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) := by
  choose M hL hM volume3 using fun k : ℕ => exists_lub_volume_eq_tail_integral hA anti int (neg_nonpos.2 k.cast_nonneg)
  simp only [neg_neg] at hM
  have up : ∀ k b, T.scale2 (-b) (A b) ≤ M k := fun k b => (hM k).1 (Set.mem_insert_of_mem _ ⟨b, rfl⟩)
  have hMAntitone : Antitone M := fun k k' h => (hM k').2 <| by
    rintro _ (rfl | ⟨b, rfl⟩)
    exacts [(shift_antitone (Nat.cast_le.2 h) base_pow_mem_closed).trans ((hM k).1 (Set.mem_insert _ _)), up k b]
  have lim := (aecover_Ioi (μ := volume) (tendsto_neg_atTop_atBot.comp
    (tendsto_natCast_atTop_atTop (R := ℝ)))).integral_tendsto_of_countably_generated int
  obtain ⟨n, hn, hGlbLe, hGlbTendsto⟩ := exists_glb_of_volume_tendsto hL hMAntitone (lim.congr fun k => (volume3 k).symm)
  refine ⟨n, hn, ⟨T.closure3 ι hn, Set.forall_mem_range.2 fun b => hGlbLe.2 (Set.forall_mem_range.2 fun k => up k b),
    fun B hB le => le_of_le_joinShiftedUnit (T.closure3 ι hn) hB fun k => (hGlbLe.1 ⟨k, rfl⟩).trans ((hM k).2 ?_)⟩, hGlbTendsto⟩
  rintro _ (rfl | hb)
  exacts [le_sup_right, le_sup_of_le_left (le _ hb)]

end AuxiliaryTheory.LatticeGrowth
