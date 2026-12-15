/- Reading edition
Combines volume identities for envelopes with integrability and continuity estimates to
express the distance limit along an envelope ray as an integral of centered heights.
-/

module

public import P.Auxiliary.L.LeastUpperBoundEnvelopes
public import P.Auxiliary.G.GeodesicRayDistanceLimits
public import P.Auxiliary.I.ImportedChainDistanceIntegral

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace Filtration2
namespace Closed2
namespace PureLift
variable {T : Closed2}

theorem volume_sup_add_volume_inf2 {ι : Type} [Fintype ι] {A B : T.Sub ι} (hA : A ∈ T.L ι) (hB : B ∈ T.L ι) :
    T.toMeasuredLattice.volume3 (A ⊔ B) + T.toMeasuredLattice.volume3 (A ⊓ B) = T.toMeasuredLattice.volume3 A +
        T.toMeasuredLattice.volume3 B :=
  MeasuredLattice.volume_sup_add_inf (N := T.toMeasuredLattice) ⟨A, hA⟩ ⟨B, hB⟩

theorem abs_volume_sub_le_dist (F G : T.toMeasuredLattice.X) : |T.toMeasuredLattice.volume3 F.pt.1 -
    T.toMeasuredLattice.volume3 G.pt.1| ≤ dist F G := by
  have h := (ValuedLattice.abs_val_sub_le_valDist F.pt G.pt).trans (ImportedChain.dist_map_le F G)
  rwa [rank_one2, Real.sqrt_one, one_mul] at h

theorem abs_heightAt_sub_le_dist {S : T.Sub Unit} (hS : T.isIntegralSaturated S) (F G : T.toMeasuredLattice.X) :
    |T.heightAt S F.pt.1 - T.heightAt S G.pt.1| ≤ dist F G := by
  have h₁ := heightAt_sub_le_rel hS F.pt.2 G.pt.2
  have h₂ := heightAt_sub_le_rel hS G.pt.2 F.pt.2
  have h₃ := rel_le_dist F G
  have h₄ := rel_le_dist G F
  rw [Fintype.card_unit, Nat.cast_one, one_mul] at h₁ h₂
  rw [dist_comm] at h₄
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem heightAt_origin_eq_volume {n : T.Sub Unit} (hn : n ∈ T.L Unit) : T.heightAt T.o n = T.toMeasuredLattice.volume3 n := by
  simpa [pow_unit] using heightAt_origin_pow (ι := Unit) hn

theorem bounded_origin {φ : ℝ} (hφ : 0 ≤ φ) : T.Bounded2 T.o φ :=
  ⟨T.pow_le_pow_of_le φ hφ _ origin_mem_C, (shift_zero origin_mem_C).ge.trans (shift_antitone (neg_nonpos.2 hφ) origin_mem_C)⟩

theorem shift_inf_shift_origin {S : T.Sub Unit} (hS : T.isIntegralSaturated S) {φ M : ℝ} (h : φ ≤ M) :
    T.scale2 (-M) S ⊓ T.scale2 (-φ) T.o = T.scale2 (-φ) S := by
  have pure := hS.2.2 (M - φ) (sub_nonneg.2 h)
  rw [pow_unit] at pure
  rw [show -φ = -M + (M - φ) by ring, shift_add5 _ _ origin_mem_C, shift_add5 _ _ hS.1,
    ← shift_inf _ hS.1 (T.tensorPow_mem _ _ origin_mem_C), pure]

private theorem volume_inf_eq_heightAt_add {S G n : T.Sub Unit} {φ M : ℝ} (hS : T.isIntegralSaturated S) (hG :
    G ∈ T.L Unit) (hn : n ∈ T.L Unit)
    (hb : T.Bounded2 n φ) (hM : φ ≤ M) (low : T.scale2 (-φ) S ≤ G) (high : G ≤ T.scale2 (-M) S ⊔ T.scale2 φ T.o) :
    T.toMeasuredLattice.volume3 (n ⊓ G) = T.heightAt S n + (T.toMeasuredLattice.volume3 (G ⊓ T.scale2 φ T.o) -
        T.toMeasuredLattice.volume3 (T.scale2 φ T.o) +
      T.toMeasuredLattice.volume3 (T.scale2 (-φ) S ⊔ T.scale2 φ T.o) - φ * T.growthRate S) := by
  have hE : T.scale2 φ T.o ∈ T.L Unit := shift_mem_lattice φ origin_mem_L
  have hW : T.scale2 (-φ) S ⊔ T.scale2 φ T.o ∈ T.L Unit := by
    simpa only [pow_unit] using T.supShiftedOriginMem φ _ (T.tensorPow_mem (-φ) S hS.1)
  have meet : n ⊓ G ⊔ T.scale2 φ T.o = n ⊓ (T.scale2 (-φ) S ⊔ T.scale2 φ T.o) := by
    rw [inf_sup_assoc_of_le _ hb.1]
    refine le_antisymm (le_inf inf_le_left ?_) (inf_le_inf_left n (sup_le_sup_right low _))
    calc n ⊓ (G ⊔ T.scale2 φ T.o) ≤ T.scale2 (-φ) T.o ⊓ (T.scale2 (-M) S ⊔ T.scale2 φ T.o) :=
          inf_le_inf hb.2 (sup_le high le_sup_right)
      _ = T.scale2 (-φ) S ⊔ T.scale2 φ T.o := by
          rw [← inf_sup_assoc_of_le _ (hb.1.trans hb.2), inf_comm, shift_inf_shift_origin hS hM]
  have h₁ := volume_sup_add_volume_inf2 ((T.L Unit).inf_mem hn hG) hE
  have h₂ := volume_sup_add_volume_inf2 hn hW
  have h₃ := (mem_and_eq_volume_diff hS hn φ).2
  rw [← heightAt_eq_of_le hS hn hb.2, pow_unit] at h₃
  rw [meet, inf_right_comm, inf_eq_right.2 hb.1, inf_comm _ G] at h₁
  rw [← sup_assoc, sup_right_comm, sup_eq_left.2 hb.1] at h₂
  linarith

variable {𝔏 : Type} [CompleteValuedLattice 𝔏] {P : T.PureLift 𝔏} {s : ℝ → 𝔏} {G n : T.Sub Unit}

theorem IsEnvelope.volume_inf_sub_eq_heightAt (h : P.IsEnvelope s G) (hs : IsBoundedStep s) (hn : n ∈ T.L Unit) {φ : ℝ} (hφ : 0 ≤ φ)
    (hb : T.Bounded2 n φ) (e : s (-φ) = s φ) :
    T.toMeasuredLattice.volume3 (n ⊓ G) - T.toMeasuredLattice.volume3 (T.o ⊓ G) = T.heightAt (P.placeImage (s φ)) n := by
  obtain ⟨R, hR, -, top⟩ := hs.exists_radius
  have high : G ≤ T.scale2 (-(R + φ)) (P.placeImage (s φ)) ⊔ T.scale2 φ T.o := h.le_of_upper_bound fun β => by
    rcases le_total β (-φ) with h₁ | h₁
    · exact (((shift_le_shift_iff _ (P.lift_mem_C _) origin_mem_C).2 (P.lift_le_origin _)).trans
        (shift_antitone (by linarith) origin_mem_C)).trans le_sup_right
    rcases le_total β R with h₂ | h₂
    · exact (((shift_le_shift_iff _ (P.lift_mem_C _) (P.lift_mem_C _)).2 (P.placeImage.monotone (e ▸ hs.anti h₁))).trans
        (shift_antitone (by linarith) (P.lift_mem_C _))).trans le_sup_left
    · rw [top β h₂, P.lift_bot, shift_bot]
      exact bot_le
  have hM : φ ≤ R + φ := le_add_of_nonneg_left hR
  rw [volume_inf_eq_heightAt_add (P.pure _) (h.mem_L hs) hn hb hM (h.le φ) high,
    volume_inf_eq_heightAt_add (P.pure _) (h.mem_L hs) origin_mem_L (bounded_origin hφ) hM (h.le φ) high, heightAt_origin (P.pure _)]
  ring

variable (P) in
def heightIntegrand (y : Filtration2 𝔏) (n : T.Sub Unit) (β : ℝ) : ℝ :=
  T.heightAt (P.placeImage (y.step β)) n - if β < 0 then T.toMeasuredLattice.volume3 n else 0

theorem heightIntegrand_eq_zero_of_step {y : Filtration2 𝔏} (hn : n ∈ T.L Unit) {β : ℝ} (h : β < 0 ∧ y.step β = ⊤ ∨
    0 ≤ β ∧ y.step β = ⊥) :
    P.heightIntegrand y n β = 0 := by
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [heightIntegrand, h₂, P.lift_top2, heightAt_origin_eq_volume hn, ite_eq_left h₁, sub_self]
  · rw [heightIntegrand, h₂, P.lift_bot, heightAt_bot hn, ite_eq_right h₁.not_gt, sub_self]

private def centeredIntersectionMeasure (F : T.toMeasuredLattice.X) (n : T.Sub Unit) (ξ : ℝ≥0) (a : ℝ) : ℝ :=
  T.toMeasuredLattice.volume3 (n ⊓ T.scale2 (ξ * a) F.pt.1) - T.toMeasuredLattice.volume3 (T.o ⊓ T.scale2 (ξ * a) F.pt.1) -
    if a < 0 then T.toMeasuredLattice.volume3 n else 0

private theorem dist_sq_sub_div_eq_integral (F H : T.toMeasuredLattice.X) {ξ : ℝ≥0} (hξ : 0 < ξ) :
    (dist ImportedChain.o F ^ 2 - dist H F ^ 2) / (2 * ξ) = ∫ a, centeredIntersectionMeasure F H.pt.1 ξ a := by
  have hXiNonzero : (0 : ℝ) < ξ := hξ
  have comp := Measure.integral_comp_mul_left (fun β => val (H.pt ⊓ ShiftValuedLattice.shift β F.pt) -
    val ((ImportedChain.o : T.toMeasuredLattice.X).pt ⊓ ShiftValuedLattice.shift β F.pt) -
      if 0 < β then val H.pt - val (ImportedChain.o : T.toMeasuredLattice.X).pt else 0) (-ξ)
  rw [← ImportedChain.dist_sq_sub_eq_integral, inv_neg, abs_neg, abs_of_pos (inv_pos.2 hXiNonzero), smul_eq_mul] at comp
  rw [dist_comm _ F, dist_comm _ F, ← div_div, div_eq_inv_mul, ← comp]
  refine integral_congr_ae (.of_forall fun a => ?_)
  have sign : 0 < -(ξ : ℝ) * a ↔ a < 0 := by
    rw [neg_mul, neg_pos]
    exact ⟨fun h => neg_of_mul_neg_right h hXiNonzero.le, mul_neg_of_pos_of_neg hXiNonzero⟩
  have base : val (ImportedChain.o : T.toMeasuredLattice.X).pt = 0 := ShiftValuedLattice.heightOrigin
  have shift : T.scale2 (ξ * a) F.pt.1 = (ShiftValuedLattice.shift (-ξ * a) F.pt).1 := by rw [shift_coe, neg_mul, neg_neg]
  simp only [centeredIntersectionMeasure, sign, base, sub_zero, shift, ← origin_point]
  rfl

private theorem measurable_volumeIntegrand (F : T.toMeasuredLattice.X) (hn : n ∈ T.L Unit) (ξ : ℝ≥0) :
    Measurable (centeredIntersectionMeasure F n ξ) := by
  have anti : ∀ m ∈ T.L Unit, Antitone fun a : ℝ => T.toMeasuredLattice.volume3 (m ⊓ T.scale2 (ξ * a) F.pt.1) := fun m hm a b h =>
    volume_mono2 ((T.L Unit).inf_mem hm (shift_mem_lattice _ F.pt.2)) ((T.L Unit).inf_mem hm (shift_mem_lattice _ F.pt.2))
      (inf_le_inf_left m (shift_antitone (mul_le_mul_of_nonneg_left h ξ.coe_nonneg) (T.closure3 _ F.pt.2)))
  exact ((anti n hn).measurable.sub (anti _ origin_mem_L).measurable).sub
    (Measurable.ite measurableSet_Iio measurable_const measurable_const)

private theorem abs_volumeIntegrand_le (F H : T.toMeasuredLattice.X) (ξ : ℝ≥0) (a : ℝ) :
    |centeredIntersectionMeasure F H.pt.1 ξ a| ≤ 2 * dist H ImportedChain.o := by
  have h₁ := (ValuedLattice.abs_val_sub_le_valDist _ _).trans ((ValuedLattice.valDist_inf_le H.pt (ImportedChain.o :
      T.toMeasuredLattice.X).pt
    ⟨_, shift_mem_lattice (ξ * a) F.pt.2⟩).trans (ImportedChain.dist_map_le H ImportedChain.o))
  have h₂ := abs_volume_sub_le_dist H ImportedChain.o
  rw [rank_one2, Real.sqrt_one, one_mul] at h₁
  rw [show T.toMeasuredLattice.volume3 (ImportedChain.o : T.toMeasuredLattice.X).pt.1 =
      0 from T.toMeasuredLattice.height_origin Unit, sub_zero] at h₂
  have h₃ : |if a < 0 then T.toMeasuredLattice.volume3 H.pt.1 else 0| ≤ dist H ImportedChain.o := by
    split_ifs
    exacts [h₂, by simp]
  rw [centeredIntersectionMeasure, ← origin_point, two_mul]
  exact (abs_sub _ _).trans (add_le_add h₁ h₃)

variable {y : Filtration2 𝔏} {F : T.toMeasuredLattice.X} {ξ : ℝ≥0} {φ : ℝ}

private theorem volumeIntegrand_eq_heightIntegrand (hy : (range y.step).Finite) (h : P.IsEnvelope (ξ • y).step F.pt.1) (hξ : 0 < ξ)
    (hn : n ∈ T.L Unit) (hφ : 0 ≤ φ) (hb : T.Bounded2 n φ) {a : ℝ} (e₁ : y.step (a - φ / ξ) = y.step a)
    (e₂ : y.step (a + φ / ξ) = y.step a) : centeredIntersectionMeasure F n ξ a = P.heightIntegrand y n a := by
  have hXiNonzero : (ξ : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hξ.ne'
  have hs := boundedStep_of_finite_range (finite_range_smul hy ξ)
  have step : ∀ c, (ξ • y).step (c - -(ξ * a)) = y.step (a + c / ξ) := fun c => by
    rw [smul_step_of_ne_zero hξ.ne']
    congr 1
    field_simp
    ring
  have := (h.scale2 hs (-(ξ * a))).volume_inf_sub_eq_heightAt (hs.sub2 _) hn hφ hb (by rw [step, step, e₂, neg_div, ← sub_eq_add_neg, e₁])
  rw [neg_neg, step, e₂] at this
  rw [centeredIntersectionMeasure, this, heightIntegrand]

variable {γ : ℝ≥0 → T.toMeasuredLattice.X} {c : ℝ}

private theorem rayPairing_eq_integral_of_bounded (hy : (range y.step).Finite) (h : ∀ ξ, P.IsEnvelope (ξ • y).step (γ ξ).pt.1)
    (h₀ : γ 0 = ImportedChain.o) (H : T.toMeasuredLattice.X) (hφ : 0 ≤ φ) (hb : T.Bounded2 H.pt.1 φ) :
    busemannSlope γ H = ∫ β, P.heightIntegrand y H.pt.1 β := by
  obtain ⟨R, hR, low, high⟩ := (boundedStep_of_finite_range hy).exists_radius
  have small : Tendsto (fun ξ : ℝ≥0 => φ / ξ) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (NNReal.tendsto_coe_atTop.2 tendsto_id)
  refine rayPairing_eq_of_tendsto (Tendsto.congr' ?_ (tendsto_integral_filter_of_dominated_convergence
    (F := fun ξ => centeredIntersectionMeasure (γ ξ) H.pt.1 ξ) ((Icc (-(R + φ)) (R + φ)).indicator fun _ => 2 * dist H ImportedChain.o)
    (.of_forall fun ξ => (measurable_volumeIntegrand _ H.pt.2 ξ).aestronglyMeasurable) ?_
    ((integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc) ?_))
  · filter_upwards [eventually_gt_atTop 0] with ξ hξ
    rw [rayPairingApprox, h₀, dist_sq_sub_div_eq_integral _ _ hξ]
  · filter_upwards [eventually_ge_atTop 1] with ξ hξ
    refine .of_forall fun a => ?_
    by_cases ha : a ∈ Icc (-(R + φ)) (R + φ)
    · rw [indicator_of_mem ha]
      exact abs_volumeIntegrand_le _ _ _ _
    have h₁ : φ / ξ ≤ φ := div_le_self hφ hξ
    have h₂ : 0 ≤ φ / ξ := by positivity
    rw [indicator_of_notMem ha, norm_le_zero_iff]
    rcases not_and_or.1 ha with ha | ha <;> rw [not_le] at ha
    · rw [volumeIntegrand_eq_heightIntegrand hy (h ξ) (one_pos.trans_le hξ) H.pt.2 hφ hb (by rw [low, low] <;> linarith)
        (by rw [low, low] <;> linarith), heightIntegrand_eq_zero_of_step H.pt.2 (.inl ⟨by linarith, low a (by linarith)⟩)]
    · rw [volumeIntegrand_eq_heightIntegrand hy (h ξ) (one_pos.trans_le hξ) H.pt.2 hφ hb (by rw [high, high] <;> linarith)
        (by rw [high, high] <;> linarith), heightIntegrand_eq_zero_of_step H.pt.2 (.inr ⟨by linarith, high a (by linarith)⟩)]
  · filter_upwards [ae_locally_const hy] with a ha
    have l₁ : Tendsto (fun ξ : ℝ≥0 => a - φ / ξ) atTop (𝓝 a) := by simpa using small.const_sub a
    have l₂ : Tendsto (fun ξ : ℝ≥0 => a + φ / ξ) atTop (𝓝 a) := by simpa using small.const_add a
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [l₁.eventually ha, l₂.eventually ha, eventually_gt_atTop 0] with ξ e₁ e₂ hξ
    exact (volumeIntegrand_eq_heightIntegrand hy (h ξ) hξ H.pt.2 hφ hb e₁ e₂).symm

theorem integrable_heightIntegrand (hy : (range y.step).Finite) (hn : n ∈ T.L Unit) : Integrable (P.heightIntegrand y n) := by
  have int := integrable_step_of_finite_range hy (fun S => T.heightAt (P.placeImage S) n - val S * T.toMeasuredLattice.volume3 n)
    (by rw [P.lift_bot, heightAt_bot hn, CompleteValuedLattice.val_bot, zero_mul, sub_self])
    (by rw [P.lift_top2, heightAt_origin_eq_volume hn, ← mass2, P.mass_eq_one, one_mul, sub_self])
  refine (int.add ((boundedStep_of_finite_range hy).integrable_profile.mul_const (T.toMeasuredLattice.volume3 n))).congr
      (.of_forall fun β => ?_)
  simp only [Pi.add_apply, level2, heightIntegrand, P.mass_eq_one]
  split_ifs <;> ring

private theorem continuous_integral_heightIntegrand (hy : (range y.step).Finite) :
    Continuous fun H : T.toMeasuredLattice.X => ∫ β, P.heightIntegrand y H.pt.1 β := by
  obtain ⟨R, hR, low, high⟩ := (boundedStep_of_finite_range hy).exists_radius
  refine (LipschitzWith.of_dist_le' (K := 2 * R * 2) fun H H' => ?_).continuous
  rw [dist_eq_norm, ← integral_sub (integrable_heightIntegrand hy H.pt.2) (integrable_heightIntegrand hy H'.pt.2)]
  refine (norm_integral_le_of_norm_le (g := (Icc (-R) R).indicator fun _ => 2 * dist H H')
    ((integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc)
    (.of_forall fun β => ?_)).trans_eq ?_
  · by_cases hβ : β ∈ Icc (-R) R
    · have h₁ := abs_le.1 (abs_heightAt_sub_le_dist (P.pure (y.step β)) H H')
      have h₂ := abs_le.1 (abs_volume_sub_le_dist H H')
      rw [indicator_of_mem hβ, heightIntegrand, heightIntegrand, Real.norm_eq_abs, abs_le]
      split_ifs <;> constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, dist_nonneg (x := H) (y := H')]
    · have off : β < 0 ∧ y.step β = ⊤ ∨ 0 ≤ β ∧ y.step β = ⊥ := by
        rcases not_and_or.1 hβ with h | h <;> rw [not_le] at h
        exacts [.inl ⟨by linarith, low β h.le⟩, .inr ⟨by linarith, high β h.le⟩]
      rw [indicator_of_notMem hβ, heightIntegrand_eq_zero_of_step H.pt.2 off, heightIntegrand_eq_zero_of_step H'.pt.2 off,
          sub_self, norm_zero]
  · rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
    ring

theorem rayPairing_eq_integral_heightIntegrand (hy : (range y.step).Finite) (h : ∀ ξ, P.IsEnvelope (ξ • y).step (γ ξ).pt.1)
    (upperRay : isConstSpeedGeodesic γ c) (h₀ : γ 0 = ImportedChain.o) (H : T.toMeasuredLattice.X) : busemannSlope γ H =
        ∫ β, P.heightIntegrand y H.pt.1 β := by
  obtain ⟨tr, e, lim, -⟩ := exists_truncation_tendsto H
  refine tendsto_nhds_unique ((upperRay.continuous_rayPairing.tendsto H).comp lim)
    ((((continuous_integral_heightIntegrand hy).tendsto H).comp lim).congr fun φ => ?_)
  have hb := bounded_origin (T := T) (Nat.cast_nonneg φ)
  refine (rayPairing_eq_integral_of_bounded hy h h₀ (tr φ) (Nat.cast_nonneg φ) ?_).symm
  rw [e]
  exact ⟨le_sup_right, sup_le inf_le_right (hb.1.trans hb.2)⟩

end PureLift
end Closed2
end AuxiliaryTheory
