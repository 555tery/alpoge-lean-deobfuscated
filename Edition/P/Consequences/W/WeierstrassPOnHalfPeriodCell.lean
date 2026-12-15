/- Reading edition
Studies the shifted Weierstrass ℘ map on an open half period cell, proving injectivity, a
null complement of its image, and a derivative formula, then assembles them into a curve
area identity.
-/

module
public import P.Consequences.E.EllipticPeriodsAndHeightConductorBounds

public section

namespace ArithmeticResults

open MeasureTheory Complex Set

variable (L : PeriodPair)

private noncomputable def periodCoordMap : ℂ →L[ℝ] ℂ :=
  reCLM.smulRight L.ω₁ + imCLM.smulRight L.ω₂

private lemma periodCoordMap_apply (w : ℂ) :
    periodCoordMap L w = (w.re : ℂ) * L.ω₁ + (w.im : ℂ) * L.ω₂ := by
  simp [periodCoordMap, Complex.real_smul]

private lemma periodCoordMap_injective : Function.Injective (periodCoordMap L) := by
  intro a b h
  rw [periodCoordMap_apply, periodCoordMap_apply] at h
  have := LinearIndependent.pair_iff.1 L.indep (a.re - b.re) (a.im - b.im)
    (by simp only [Complex.real_smul]; push_cast; linear_combination h)
  exact Complex.ext (sub_eq_zero.1 this.1) (sub_eq_zero.1 this.2)

private lemma periodCoordMap_surjective : Function.Surjective (periodCoordMap L) :=
  (LinearMap.injective_iff_surjective (f := (periodCoordMap L : ℂ →ₗ[ℝ] ℂ))).1 (periodCoordMap_injective L)

private lemma periodCoordMap_det :
    (periodCoordMap L).det = L.ω₁.re * L.ω₂.im - L.ω₂.re * L.ω₁.im := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, periodCoordMap_apply]

private lemma coords_eq_of_lattice_eq {w : ℂ} {m n : ℤ}
    (h : (m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂ = periodCoordMap L w) : w.re = m ∧ w.im = n := by
  have : w = ⟨m, n⟩ := periodCoordMap_injective L (by rw [← h, periodCoordMap_apply]; simp)
  rw [this]
  exact ⟨rfl, rfl⟩

private def halfCellOpen : Set ℂ := {w | 0 < w.re ∧ w.re < 1 ∧ 0 < w.im ∧ w.im < 1 / 2}

private def halfCellClosed : Set ℂ := {w | 0 ≤ w.re ∧ w.re ≤ 1 ∧ 0 ≤ w.im ∧ w.im ≤ 1 / 2}

private lemma isOpen_halfCellOpen : IsOpen halfCellOpen :=
  (isOpen_lt continuous_const continuous_re).inter ((isOpen_lt continuous_re continuous_const).inter
    ((isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const)))

private lemma volume_halfCellOpen : volume.real halfCellOpen = 1 / 2 := by
  have : halfCellOpen = measurableEquivRealProd ⁻¹' (Ioo 0 1 ×ˢ Ioo 0 (1 / 2)) := by
    ext w
    simp [halfCellOpen, measurableEquivRealProd, and_assoc]
  rw [this, measureReal_def, volume_preserving_equiv_real_prod.measure_preimage_equiv,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
    ← ENNReal.ofReal_mul (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
  norm_num

private lemma volume_halfCell_boundary : volume (halfCellClosed \ halfCellOpen) = 0 := by
  have hsub : halfCellClosed \ halfCellOpen ⊆ measurableEquivRealProd ⁻¹'
      (({0, 1} : Set ℝ) ×ˢ univ ∪ univ ×ˢ ({0, 1 / 2} : Set ℝ)) := by
    rintro w ⟨⟨h1, h2, h3, h4⟩, h5⟩
    simp only [halfCellOpen, mem_ofPred_eq, not_and_or, not_lt] at h5
    simp only [measurableEquivRealProd, mem_preimage, mem_union, mem_prod, mem_insert_iff,
      mem_singleton_iff, mem_univ, and_true, true_and]
    rcases h5 with h | h | h | h
    · exact Or.inl (Or.inl (show w.re = 0 by linarith))
    · exact Or.inl (Or.inr (show w.re = 1 by linarith))
    · exact Or.inr (Or.inl (show w.im = 0 by linarith))
    · exact Or.inr (Or.inr (show w.im = 1 / 2 by linarith))
  refine measure_mono_null hsub ?_
  rw [volume_preserving_equiv_real_prod.measure_preimage_equiv, Measure.volume_eq_prod]
  refine measure_union_null ?_ ?_
  · rw [Measure.prod_prod, (Set.toFinite ({0, 1} : Set ℝ)).measure_zero, zero_mul]
  · rw [Measure.prod_prod, (Set.toFinite ({0, 1 / 2} : Set ℝ)).measure_zero, mul_zero]

private noncomputable def shiftedWeierstrassP (W : WeierstrassCurve ℂ) (w : ℂ) : ℂ :=
  L.weierstrassP (periodCoordMap L w) - W.b₂ / 12

private lemma twoCubic_shiftedWeierstrassP {W : WeierstrassCurve ℂ} (hL : IsCompatiblePeriodPair W L) {w : ℂ}
    (hw : periodCoordMap L w ∉ L.lattice) :
    importedTwoCubic W (shiftedWeierstrassP L W w) = L.derivWeierstrassP (periodCoordMap L w) ^ 2 := by
  rw [L.derivWeierstrassP_sq _ hw, shiftedWeierstrassP, importedTwoCubic, hL.1, hL.2]
  simp only [WeierstrassCurve.c₄, WeierstrassCurve.c₆]
  ring

private lemma hasFDerivAt_shiftedWeierstrassP (W : WeierstrassCurve ℂ) {w : ℂ}
    (hw : periodCoordMap L w ∉ L.lattice) :
    HasFDerivAt (shiftedWeierstrassP L W)
      ((L.derivWeierstrassP (periodCoordMap L w) • ContinuousLinearMap.id ℝ ℂ).comp (periodCoordMap L))
      w := by
  have hd : HasDerivAt L.weierstrassP (L.derivWeierstrassP (periodCoordMap L w)) (periodCoordMap L w) := by
    have := (L.differentiableOn_weierstrassP.differentiableAt
      (L.isClosed_lattice.isOpen_compl.mem_nhds hw)).hasDerivAt
    rwa [L.deriv_weierstrassP] at this
  have h2 := ((hd.hasFDerivAt.restrictScalars ℝ).comp w
    (periodCoordMap L).hasFDerivAt).sub_const (W.b₂ / 12)
  exact h2.congr_fderiv (ContinuousLinearMap.ext fun x => by simp [mul_comm])

private lemma abs_det_smul_comp (p : ℂ) :
    |((p • ContinuousLinearMap.id ℝ ℂ).comp (periodCoordMap L)).det| =
      ‖p‖ ^ 2 * |(periodCoordMap L).det| := by
  have h : ((p • ContinuousLinearMap.id ℝ ℂ : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = Algebra.lmul ℝ ℂ p :=
    LinearMap.ext fun x => by simp
  change |LinearMap.det (((p • ContinuousLinearMap.id ℝ ℂ : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) ∘ₗ
    (periodCoordMap L : ℂ →ₗ[ℝ] ℂ))| = _
  rw [LinearMap.det_comp, h,
    ← Algebra.norm_apply, Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq, abs_mul,
    abs_of_nonneg (by positivity)]

private lemma periodCoordMap_not_mem_lattice {w : ℂ} (hw : w ∈ halfCellOpen) : periodCoordMap L w ∉ L.lattice := by
  intro h
  obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.1 h
  obtain ⟨-, hn⟩ := coords_eq_of_lattice_eq L hmn
  obtain ⟨-, -, h3, h4⟩ := hw
  rw [hn] at h3 h4
  have : (0 : ℤ) < n := by exact_mod_cast h3
  have : n < 1 := by exact_mod_cast (by linarith : (n : ℝ) < 1)
  omega

private lemma injOn_shiftedWeierstrassP (hF : WeierstrassPFiberDescription) (W : WeierstrassCurve ℂ) :
    InjOn (shiftedWeierstrassP L W) halfCellOpen := by
  intro a ha b hb hab
  have he : L.weierstrassP (periodCoordMap L a) = L.weierstrassP (periodCoordMap L b) := by
    simpa [shiftedWeierstrassP] using hab
  have ha' := periodCoordMap_not_mem_lattice L ha
  have hb' := periodCoordMap_not_mem_lattice L hb
  obtain ⟨hFractLt, ha2, ha3, ha4⟩ := ha
  obtain ⟨hb1, hb2, hBBound, hProductEstimate⟩ := hb
  rcases (hF L).2 _ ha' _ hb' he with h | h
  · rw [← map_sub] at h
    obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.1 h
    obtain ⟨hm, hn⟩ := coords_eq_of_lattice_eq L hmn
    simp only [sub_re, sub_im] at hm hn
    have h1 : (-1 : ℤ) < m := by exact_mod_cast (by linarith : (-1 : ℝ) < m)
    have h2 : m < 1 := by exact_mod_cast (by linarith : (m : ℝ) < 1)
    have h3 : (-1 : ℤ) < n := by exact_mod_cast (by linarith : (-1 : ℝ) < n)
    have h4 : n < 1 := by exact_mod_cast (by linarith : (n : ℝ) < 1)
    have hm0 : m = 0 := by omega
    have hnZero : n = 0 := by omega
    subst hm0 hnZero
    push_cast at hm hn
    exact Complex.ext (by linarith) (by linarith)
  · rw [← map_add] at h
    obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.1 h
    obtain ⟨-, hn⟩ := coords_eq_of_lattice_eq L hmn
    simp only [add_im] at hn
    have h3 : (0 : ℤ) < n := by exact_mod_cast (by linarith : (0 : ℝ) < n)
    have h4 : n < 1 := by exact_mod_cast (by linarith : (n : ℝ) < 1)
    omega

private lemma compl_image_subset_boundary_image (hF : WeierstrassPFiberDescription) (W : WeierstrassCurve ℂ) :
    (shiftedWeierstrassP L W '' halfCellOpen)ᶜ ⊆
      shiftedWeierstrassP L W '' {w | w ∈ halfCellClosed \ halfCellOpen ∧ periodCoordMap L w ∉ L.lattice} := by
  intro x hx
  obtain ⟨z, hz, hzx⟩ := (hF L).1 (x + W.b₂ / 12)
  obtain ⟨w, rfl⟩ := periodCoordMap_surjective L z
  have key : ∀ v : ℂ, v ∈ halfCellClosed → periodCoordMap L v ∉ L.lattice →
      L.weierstrassP (periodCoordMap L v) = L.weierstrassP (periodCoordMap L w) →
      x ∈ shiftedWeierstrassP L W '' {w | w ∈ halfCellClosed \ halfCellOpen ∧ periodCoordMap L w ∉ L.lattice} := by
    intro v hWitness hvMem hvp
    have hxv : shiftedWeierstrassP L W v = x := by rw [shiftedWeierstrassP, hvp, hzx]; ring
    exact ⟨v, ⟨⟨hWitness, fun hMem => hx ⟨v, hMem, hxv⟩⟩, hvMem⟩, hxv⟩
  have hl : (⌊w.re⌋ : ℂ) * L.ω₁ + (⌊w.im⌋ : ℂ) * L.ω₂ ∈ L.lattice :=
    PeriodPair.mem_lattice.2 ⟨_, _, rfl⟩
  set u := periodCoordMap L w - ((⌊w.re⌋ : ℂ) * L.ω₁ + (⌊w.im⌋ : ℂ) * L.ω₂) with hu
  have hpu : L.weierstrassP u = L.weierstrassP (periodCoordMap L w) :=
    L.weierstrassP_sub_coe _ ⟨_, hl⟩
  have hnot : u ∉ L.lattice := fun h => hz (by simpa [hu] using L.lattice.add_mem h hl)
  have ha0 := Int.fract_nonneg w.re
  have hFractLt := Int.fract_lt_one w.re
  have hFractNonneg := Int.fract_nonneg w.im
  have hb1 := Int.fract_lt_one w.im
  by_cases hb : Int.fract w.im ≤ 1 / 2
  · have hWitness : periodCoordMap L ⟨Int.fract w.re, Int.fract w.im⟩ = u := by
      rw [hu, periodCoordMap_apply, periodCoordMap_apply, ← Int.self_sub_floor, ← Int.self_sub_floor]
      push_cast
      ring
    refine key ⟨Int.fract w.re, Int.fract w.im⟩ ⟨ha0, hFractLt.le, hFractNonneg, hb⟩ ?_ ?_ <;> rw [hWitness]
    · exact hnot
    · exact hpu
  · have hω : L.ω₁ + L.ω₂ ∈ L.lattice := L.lattice.add_mem L.ω₁_mem_lattice L.ω₂_mem_lattice
    have hWitness : periodCoordMap L ⟨1 - Int.fract w.re, 1 - Int.fract w.im⟩ = -u + (L.ω₁ + L.ω₂) := by
      rw [hu, periodCoordMap_apply, periodCoordMap_apply, ← Int.self_sub_floor, ← Int.self_sub_floor]
      push_cast
      ring
    refine key ⟨1 - Int.fract w.re, 1 - Int.fract w.im⟩
      ⟨show (0 : ℝ) ≤ 1 - Int.fract w.re by linarith, show 1 - Int.fract w.re ≤ (1 : ℝ) by linarith,
        show (0 : ℝ) ≤ 1 - Int.fract w.im by linarith,
        show 1 - Int.fract w.im ≤ (1 / 2 : ℝ) by linarith⟩ ?_ ?_ <;> rw [hWitness]
    · intro h
      exact hnot (by simpa using L.lattice.sub_mem hω h)
    · rw [L.weierstrassP_add_coe (-u) ⟨_, hω⟩, L.weierstrassP_neg, hpu]

private lemma twoCubic_roots_finite (W : WeierstrassCurve ℂ) :
    {x | importedTwoCubic W x = 0}.Finite := by
  let P : Cubic ℂ := ⟨4, W.b₂, 2 * W.b₄, W.b₆⟩
  refine (Polynomial.finite_setOfPred_isRoot
    (Cubic.ne_zero_of_a_ne_zero (P := P) (by norm_num))).subset fun x hx => ?_
  simp only [mem_ofPred_eq, Polynomial.IsRoot, Cubic.toPoly, P, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [← hx.out, importedTwoCubic]

private lemma derivWeierstrassP_zeros_finite (hF : WeierstrassPFiberDescription) {W : WeierstrassCurve ℂ}
    (hL : IsCompatiblePeriodPair W L) :
    {w | w ∈ halfCellOpen ∧ L.derivWeierstrassP (periodCoordMap L w) = 0}.Finite := by
  refine Set.Finite.of_finite_image ((twoCubic_roots_finite W).subset ?_)
    ((injOn_shiftedWeierstrassP L hF W).mono fun w hw => hw.1)
  rintro _ ⟨w, ⟨hNotMem50, hw0⟩, rfl⟩
  simp [twoCubic_shiftedWeierstrassP L hL (periodCoordMap_not_mem_lattice L hNotMem50), hw0]

theorem curveArea_eq_via_weierstrassP : PeriodCovolumeOfPFibers := by
  intro hF W L hL
  have hComplNull : volume (shiftedWeierstrassP L W '' halfCellOpen)ᶜ = 0 :=
    measure_mono_null (compl_image_subset_boundary_image L hF W)
      (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
        (fun w hw => (hasFDerivAt_shiftedWeierstrassP L W hw.2).differentiableAt.differentiableWithinAt)
        (measure_mono_null (fun w hw => hw.1) volume_halfCell_boundary))
  have h1 : ∫ x, ‖importedTwoCubic W x‖⁻¹ = ∫ x in shiftedWeierstrassP L W '' halfCellOpen, ‖importedTwoCubic W x‖⁻¹ := by
    rw [← setIntegral_univ]
    exact setIntegral_congr_set (ae_eq_univ.2 hComplNull).symm
  rw [importedCurveArea, h1, integral_image_eq_integral_abs_det_fderiv_smul volume
    isOpen_halfCellOpen.measurableSet
    (fun w hw => (hasFDerivAt_shiftedWeierstrassP L W (periodCoordMap_not_mem_lattice L hw)).hasFDerivWithinAt)
    (injOn_shiftedWeierstrassP L hF W)]
  have hMeasZero := (derivWeierstrassP_zeros_finite L hF hL).measure_zero volume
  rw [setIntegral_congr_ae (g := fun _ => |(periodCoordMap L).det|) isOpen_halfCellOpen.measurableSet ?_]
  · rw [setIntegral_const, volume_halfCellOpen, periodCovolume, periodCoordMap_det, smul_eq_mul,
      show (L.ω₁ * (starRingEnd ℂ) L.ω₂).im = -(L.ω₁.re * L.ω₂.im - L.ω₂.re * L.ω₁.im) by
        simp [Complex.mul_im]; ring, abs_neg]
    ring
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hMeasZero] with w hw hNotMem50
    have hp : L.derivWeierstrassP (periodCoordMap L w) ≠ 0 := fun h => hw ⟨hNotMem50, h⟩
    rw [abs_det_smul_comp, twoCubic_shiftedWeierstrassP L hL (periodCoordMap_not_mem_lattice L hNotMem50), smul_eq_mul, norm_pow]
    field_simp

end ArithmeticResults
