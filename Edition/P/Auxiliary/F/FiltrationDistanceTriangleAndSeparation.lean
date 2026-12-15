/- Reading edition
Derives the triangle inequality from weighted overlap estimates and proves separation by
bounding the integral of step distances using the joint measure.
-/

module

public import P.Auxiliary.S.ShiftOverlapAndJointMeasureMoments

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace AuxiliaryTheory.Filtration5
open ValuedLattice Filtration2
variable {L : Type*} [CompleteValuedLattice L]

theorem filtrationDist_nonneg (x y : Filtration2 L) : 0 ≤ filtrationDist x y := Real.sqrt_nonneg _

theorem shiftOverlap_eq_zero_of_step_le {x y : Filtration2 L} {r : ℝ} (h : ∀ a, x.step a ≤ y.step (a - r)) : shiftOverlap x y r = 0 := by
  simp only [shiftOverlap, fun a => rel_eq_zero_of_le (h a), integral_zero]

theorem filtrationDist_self (x : Filtration2 L) : filtrationDist x x = 0 := by
  have zero : ∫ r in Ioi (0:ℝ), shiftOverlap x x r = 0 := setIntegral_eq_zero_of_forall_eq_zero fun r hr =>
    shiftOverlap_eq_zero_of_step_le fun a => x.anti (sub_le_self a (le_of_lt hr))
  simpa [zero] using filtrationDist_sq_eq_sum_integrals x x

theorem shiftOverlap_add_le2 (x y z : Filtration2 L) (r r' : ℝ) : shiftOverlap x z (r + r') ≤ shiftOverlap x y r +
    shiftOverlap y z r' := by
  have shift : shiftOverlap y z r' = ∫ a, rel (y.step (a - r)) (z.step (a - r - r')) :=
    (integral_sub_right_eq_self (fun a => rel (y.step a) (z.step (a - r'))) r).symm
  have int : Integrable fun a => rel (y.step (a - r)) (z.step (a - r - r')) :=
    (integrable_rel y z r').comp_sub_right r
  rw [shift, shiftOverlap, shiftOverlap, ← integral_add (integrable_rel x y r) int]
  refine integral_mono (integrable_rel x z _) ((integrable_rel x y r).add int) fun a => ?_
  simp only [sub_add_eq_sub_sub]
  exact rel_triangle _ _ _

theorem integral_shiftOverlap_weighted_le (x y z : Filtration2 L) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h : s + t = 1) :
    ∫ r in Ioi (0:ℝ), shiftOverlap x z r ≤ s⁻¹ * (∫ r in Ioi (0:ℝ), shiftOverlap x y r) + t⁻¹ * ∫ r in Ioi (0:ℝ), shiftOverlap y z r := by
  have int : ∀ (x y : Filtration2 L) {s : ℝ}, 0 < s → IntegrableOn (fun r => shiftOverlap x y (s * r)) (Ioi 0) := fun x y s hs =>
    (integrableOn_Ioi_comp_mul_left_iff (shiftOverlap x y) 0 hs).2 (by simpa using integrableOn_pair x y)
  have scale : ∀ (x y : Filtration2 L) {s : ℝ}, 0 < s →
      s⁻¹ * ∫ r in Ioi (0:ℝ), shiftOverlap x y r = ∫ r in Ioi (0:ℝ), shiftOverlap x y (s * r) := fun x y s hs => by
    rw [integral_comp_mul_left_Ioi (shiftOverlap x y) 0 hs, mul_zero, smul_eq_mul]
  rw [scale x y hs, scale y z ht, ← integral_add (int x y hs) (int y z ht)]
  refine integral_mono (integrableOn_pair x z) ((int x y hs).add (int y z ht)) fun r => ?_
  have := shiftOverlap_add_le2 x y z (s * r) (t * r)
  rwa [← add_mul, h, one_mul] at this

theorem filtrationDist_sq_weighted_le (x y z : Filtration2 L) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h : s + t = 1) :
    filtrationDist x z ^ 2 ≤ s⁻¹ * filtrationDist x y ^ 2 + t⁻¹ * filtrationDist y z ^ 2 := by
  have h₁ := integral_shiftOverlap_weighted_le x y z hs ht h
  have h₂ := integral_shiftOverlap_weighted_le z y x ht hs (by linarith)
  simp only [filtrationDist_sq_eq_sum_integrals]
  linarith

theorem filtrationDist_triangle (x y z : Filtration2 L) : filtrationDist x z ≤ filtrationDist x y + filtrationDist y z := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨a, ha⟩ : ∃ a, a = filtrationDist x y + ε / 2 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = filtrationDist y z + ε / 2 := ⟨_, rfl⟩
  have a₀ : 0 < a := by linarith [filtrationDist_nonneg x y]
  have b₀ : 0 < b := by linarith [filtrationDist_nonneg y z]
  have le : filtrationDist x z ^ 2 ≤ (a + b) ^ 2 :=
    calc filtrationDist x z ^ 2 ≤ (a / (a + b))⁻¹ * filtrationDist x y ^ 2 + (b / (a + b))⁻¹ * filtrationDist y z ^ 2 :=
          filtrationDist_sq_weighted_le x y z (by positivity) (by positivity) (by field_simp)
      _ ≤ (a / (a + b))⁻¹ * a ^ 2 + (b / (a + b))⁻¹ * b ^ 2 := by
          gcongr <;> first | exact filtrationDist_nonneg _ _ | linarith
      _ = (a + b) ^ 2 := by field_simp
  linarith [abs_le_of_sq_le_sq' le (by positivity)]

theorem measurable_step_dist (x y : Filtration2 L) : Measurable fun a => dist2 (x.step a) (y.step a) := by
  simpa only [valDist_eq_rel_add_rel, sub_zero] using (measurable_shifted_step_rel x y 0).fun_add (measurable_shifted_step_rel y x 0)

theorem lintegral_step_dist_eq_joint (x y : Filtration2 L) :
    ∫⁻ a, ENNReal.ofReal (dist2 (x.step a) (y.step a)) = ∫⁻ p, ENNReal.ofReal |p.1 - p.2| ∂jointMeasure x y := by
  have h₁ := lintegral_shifted_step_rel x y 0
  have h₂ := lintegral_shifted_step_rel y x 0
  have m₁ := measurable_shifted_step_rel x y 0
  rw [jointMeasure_swap x y, lintegral_map (by fun_prop) measurable_swap] at h₂
  simp only [sub_zero, Prod.fst_swap, Prod.snd_swap] at h₁ h₂ m₁
  simp only [valDist_eq_rel_add_rel, fun a b => ENNReal.ofReal_add (rel_nonneg (L := L) a b) (rel_nonneg b a)]
  rw [lintegral_add_left m₁.ennreal_ofReal, h₁, h₂, ← lintegral_add_left (by fun_prop)]
  refine lintegral_congr fun p => ?_
  rcases le_total p.1 p.2 with h | h
  · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.2 h), zero_add, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
  · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.2 h), add_zero, abs_of_nonneg (sub_nonneg.2 h)]

theorem integrable_step_dist (x y : Filtration2 L) : Integrable fun a => dist2 (x.step a) (y.step a) := by
  have int : Integrable fun a => rel (x.step a) (y.step (a - 0)) + rel (y.step a) (x.step (a - 0)) :=
    (integrable_rel x y 0).add (integrable_rel y x 0)
  simpa only [valDist_eq_rel_add_rel, sub_zero] using int

theorem integral_step_dist_eq_joint (x y : Filtration2 L) : ∫ a, dist2 (x.step a) (y.step a) = ∫ p, |p.1 - p.2| ∂jointMeasure x y := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun a => valDist_nonneg _ _) (integrable_step_dist x y).1,
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun a => abs_nonneg _) (by fun_prop), lintegral_step_dist_eq_joint]

theorem integral_sq_le_mass_mul_integral_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ}
    (hf : MemLp f 2 μ) : (∫ ω, f ω ∂μ) ^ 2 ≤ μ.real univ * ∫ ω, f ω ^ 2 ∂μ := by
  have int := hf.integrable one_le_two
  have hQuadNonneg : ∀ t : ℝ, 0 ≤ μ.real univ * (t * t) + (-2 * ∫ ω, f ω ∂μ) * t + ∫ ω, f ω ^ 2 ∂μ := fun t => by
    have expand : ∫ ω, (t * t + (-2 * t) * f ω + f ω ^ 2) ∂μ =
        μ.real univ * (t * t) + (-2 * t) * (∫ ω, f ω ∂μ) + ∫ ω, f ω ^ 2 ∂μ := by
      have lin : Integrable (fun ω => t * t + (-2 * t) * f ω) μ := (integrable_const _).add (int.const_mul _)
      rw [integral_add lin hf.integrable_sq,
        integral_add (integrable_const _) (int.const_mul _), integral_const, integral_const_mul, smul_eq_mul]
    have nonneg : 0 ≤ ∫ ω, (t * t + (-2 * t) * f ω + f ω ^ 2) ∂μ :=
      integral_nonneg fun ω => by dsimp only [Pi.zero_apply]; nlinarith [sq_nonneg (t - f ω)]
    linarith
  have := discrim_le_zero hQuadNonneg
  rw [discrim] at this
  linarith

theorem integrable_step_dist_and_bound (x y : Filtration2 L) : ∫ a, dist2 (x.step a) (y.step a) ≤ √(mass2 L) * filtrationDist x y := by
  have cs := integral_sq_le_mass_mul_integral_sq (show MemLp (fun p : ℝ × ℝ =>
      |p.1 - p.2|) 2 (jointMeasure x y) from (memLp_joint_sub x y).abs)
  simp only [sq_abs, ← filtrationDist_sq_eq_integral, jointMeasure_univ] at cs
  rw [integral_step_dist_eq_joint]
  refine (abs_le_of_sq_le_sq' ?_ (mul_nonneg (Real.sqrt_nonneg _) (filtrationDist_nonneg x y))).2
  rwa [mul_pow, Real.sq_sqrt CompleteValuedLattice.total_nonneg]

theorem eq_of_filtrationDist_eq_zero {x y : Filtration2 L} (h : filtrationDist x y = 0) : x = y := by
  have zero : ∫ a, dist2 (x.step a) (y.step a) = 0 :=
    le_antisymm (by simpa [h] using integrable_step_dist_and_bound x y) (integral_nonneg fun a => valDist_nonneg _ _)
  rw [integral_eq_zero_iff_of_nonneg (fun a => valDist_nonneg _ _) (integrable_step_dist x y)] at zero
  exact ext_of_dense (Measure.dense_of_ae zero) fun a ha => eq_of_valDist_eq_zero ha

end AuxiliaryTheory.Filtration5
