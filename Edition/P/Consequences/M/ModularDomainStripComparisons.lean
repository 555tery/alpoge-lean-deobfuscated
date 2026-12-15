/- Reading edition
Proves measurability and covering relations for the modular fundamental domain and
vertical strips, together with monotonicity and subadditivity of squared-norm integrals.
-/

module
public import P.Consequences.C.CuspFormMassAndPeriodBounds

@[expose] public section

namespace ArithmeticResults

open StatementData Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal

private lemma coe_image_upper_half_plane_set (p : ℂ → Prop) :
    ((↑) : ℍ → ℂ) '' {τ : ℍ | p τ} = {z : ℂ | 0 < z.im ∧ p z} := by
  ext z
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    exact ⟨τ.im_pos, hτ⟩
  · rintro ⟨hz, hp⟩
    exact ⟨⟨z, hz⟩, hp, rfl⟩

theorem measurable_set_coe_image_strip (h Y : ℝ) :
    MeasurableSet (((↑) : ℍ → ℂ) '' truncatedVerticalStrip h Y) := by
  have e := coe_image_upper_half_plane_set (fun z : ℂ ↦ 0 ≤ z.re ∧ z.re < h ∧ Y ≤ z.im)
  simp only [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im] at e
  rw [truncatedVerticalStrip, e]
  refine (measurableSet_lt measurable_const Complex.continuous_im.measurable).inter
    ((measurableSet_le measurable_const Complex.continuous_re.measurable).inter
      ((measurableSet_lt Complex.continuous_re.measurable measurable_const).inter
        (measurableSet_le measurable_const Complex.continuous_im.measurable)))

theorem measurable_set_coe_fundamental_domain : MeasurableSet (((↑) : ℍ → ℂ) '' ModularGroup.fd) := by
  have e := coe_image_upper_half_plane_set (fun z : ℂ ↦ 1 ≤ Complex.normSq z ∧ |z.re| ≤ 1 / 2)
  simp only [UpperHalfPlane.coe_re] at e
  rw [ModularGroup.fd, e]
  refine (measurableSet_lt measurable_const Complex.continuous_im.measurable).inter
    ((measurableSet_le measurable_const Complex.continuous_normSq.measurable).inter
      (measurableSet_le (continuous_abs.comp Complex.continuous_re).measurable measurable_const))

theorem integral_mono_set (g : ℍ → ℂ) {s t : Set ℍ} (hst : s ⊆ t) : squareNormIntegral g s ≤ squareNormIntegral g t :=
  lintegral_mono_set (Set.image_mono hst)

theorem norm_sq_integral_union_le (g : ℍ → ℂ) (s t : Set ℍ) :
    squareNormIntegral g (s ∪ t) ≤ squareNormIntegral g s + squareNormIntegral g t := by
  unfold squareNormIntegral
  rw [Set.image_union]
  exact lintegral_union_le _ _ _

theorem fd_above_subset_strip_union_inv_shift (Y : ℝ) :
    ModularGroup.fd ∩ {τ | Y ≤ τ.im} ⊆
      truncatedVerticalStrip 1 Y ∪ (fun τ ↦ ModularGroup.T⁻¹ • τ) '' truncatedVerticalStrip 1 Y := by
  rintro τ ⟨⟨-, hTailBound⟩, (hY : Y ≤ τ.im)⟩
  rw [abs_le] at hTailBound
  rcases le_or_gt 0 τ.re with h0 | h0
  · exact Or.inl ⟨h0, by linarith, hY⟩
  · refine Or.inr ⟨ModularGroup.T • τ, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩ <;>
        simp only [ModularGroup.re_T_smul, ModularGroup.im_T_smul] <;> linarith
    · simp only [inv_smul_smul]

theorem fd_subset_im_ge_half : ModularGroup.fd ⊆ {τ | 1 / 2 ≤ τ.im} := by
  intro τ hτ
  have h3 := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hτ
  have hpos := τ.im_pos
  show 1 / 2 ≤ τ.im
  nlinarith

theorem unit_strip_subset_fd_union_shift : truncatedVerticalStrip 1 1 ⊆ ModularGroup.fd ∪ (fun τ ↦ ModularGroup.T •
    τ) '' ModularGroup.fd := by
  rintro τ ⟨h0, h1, hMapAux4⟩
  rcases le_or_gt τ.re (1 / 2) with hh | hh
  · refine Or.inl ⟨?_, ?_⟩
    · rw [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
      nlinarith
    · rw [abs_le]
      constructor <;> linarith
  · refine Or.inr ⟨ModularGroup.T⁻¹ • τ, ⟨?_, ?_⟩, ?_⟩
    · rw [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im,
        ModularGroup.re_T_inv_smul, ModularGroup.im_T_inv_smul]
      nlinarith
    · rw [ModularGroup.re_T_inv_smul, abs_le]
      constructor <;> linarith
    · simp only [smul_inv_smul]

end ArithmeticResults
