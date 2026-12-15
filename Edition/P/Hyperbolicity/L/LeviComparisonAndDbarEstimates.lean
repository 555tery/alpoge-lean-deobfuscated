/- Reading edition
Derives Levi form comparison at local extrema from second derivative inequalities and
bounds the antiholomorphic directional derivative using its conjugate-linear expansion in
coordinate directions.
-/

import P.Hyperbolicity.P.PlurisubharmonicHormanderFramework

noncomputable section
open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace ArithmeticCore.Hyperbolic2.Subharmonic.CombinedIntermediateConditionStep.LeviComparisonAndDbar

open ArithmeticCore.Hyperbolic2

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma eventually_differentiable_at_of_cont_diff_at {f : E → ℝ} {y : E} (hf : ContDiffAt ℝ 2 f y) :
    ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ f z :=
  (hf.eventually (by simp)).mono fun _ hz => hz.differentiableAt (by norm_num)

private lemma differentiable_at_fderiv_of_cont_diff_at {f : E → ℝ} {y : E} (hf : ContDiffAt ℝ 2 f y) :
    DifferentiableAt ℝ (fderiv ℝ f) y :=
  (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)

private lemma second_fderiv_add2 {f g : E → ℝ} {y : E} (hf : ContDiffAt ℝ 2 f y) (hg : ContDiffAt ℝ 2 g y) :
    fderiv ℝ (fderiv ℝ (f + g)) y = fderiv ℝ (fderiv ℝ f) y + fderiv ℝ (fderiv ℝ g) y := by
  have h : fderiv ℝ (f + g) =ᶠ[𝓝 y] fderiv ℝ f + fderiv ℝ g := by
    filter_upwards [eventually_differentiable_at_of_cont_diff_at hf, eventually_differentiable_at_of_cont_diff_at hg] with z hfz hSupport37
    exact fderiv_add hfz hSupport37
  rw [h.fderiv_eq]
  exact fderiv_add (differentiable_at_fderiv_of_cont_diff_at hf) (differentiable_at_fderiv_of_cont_diff_at hg)

private lemma second_fderiv_sub2 {f g : E → ℝ} {y : E} (hf : ContDiffAt ℝ 2 f y) (hg : ContDiffAt ℝ 2 g y) :
    fderiv ℝ (fderiv ℝ (f - g)) y = fderiv ℝ (fderiv ℝ f) y - fderiv ℝ (fderiv ℝ g) y := by
  have h : fderiv ℝ (f - g) =ᶠ[𝓝 y] fderiv ℝ f - fderiv ℝ g := by
    filter_upwards [eventually_differentiable_at_of_cont_diff_at hf, eventually_differentiable_at_of_cont_diff_at hg] with z hfz hSupport37
    exact fderiv_sub hfz hSupport37
  rw [h.fderiv_eq]
  exact fderiv_sub (differentiable_at_fderiv_of_cont_diff_at hf) (differentiable_at_fderiv_of_cont_diff_at hg)

theorem levi_form_add5 {f g : E → ℝ} {y : E} (hf : ContDiffAt ℝ 2 f y) (hg : ContDiffAt ℝ 2 g y) (v : E) :
    leviForm2 (f + g) y v = leviForm2 f y v + leviForm2 g y v := by
  simp only [leviForm2, second_fderiv_add2 hf hg]
  simp
  ring

private lemma levi_form_sub {f g : E → ℝ} {y : E} (hf : ContDiffAt ℝ 2 f y) (hg : ContDiffAt ℝ 2 g y) (v : E) :
    leviForm2 (f - g) y v = leviForm2 f y v - leviForm2 g y v := by
  simp only [leviForm2, second_fderiv_sub2 hf hg]
  simp
  ring

theorem levi_form_const_mul4 {f : E → ℝ} {y : E} (hf : ContDiffAt ℝ 2 f y) (c : ℝ) (v : E) :
    leviForm2 (fun z => c * f z) y v = c * leviForm2 f y v := by
  have h : fderiv ℝ (fun z => c * f z) =ᶠ[𝓝 y] fun z => c • fderiv ℝ f z := by
    filter_upwards [eventually_differentiable_at_of_cont_diff_at hf] with z hz
    exact fderiv_const_mul hz c
  have h2 : fderiv ℝ (fun z => c • fderiv ℝ f z) y = c • fderiv ℝ (fderiv ℝ f) y :=
    fderiv_const_smul (differentiable_at_fderiv_of_cont_diff_at hf) c
  simp only [leviForm2, h.fderiv_eq, h2]
  simp
  ring

private lemma second_fderiv_nonneg_of_is_local_min {f : E → ℝ} {y : E} (hf : ContDiffAt ℝ 2 f y)
    (hm : IsLocalMin f y) (u : E) : 0 ≤ fderiv ℝ (fderiv ℝ f) y u u := by
  by_contra hneg
  rw [not_le] at hneg
  set L := fderiv ℝ (fderiv ℝ f) y
  set g : ℝ → ℝ := fun t => fderiv ℝ f (y + t • u) u with hg
  have hSAux : ∀ x : ℝ, HasDerivAt (fun t : ℝ => y + t • u) u x := fun x => by
    simpa using ((hasDerivAt_id x).smul_const u).const_add y
  have hL : HasFDerivAt (fderiv ℝ f) L y := (differentiable_at_fderiv_of_cont_diff_at hf).hasFDerivAt
  have hg0 : g 0 = 0 := by simp [hg, hm.fderiv_eq_zero]
  have hgd : HasDerivAt g (L u u) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => fderiv ℝ f (y + t • u)) (L u) 0 := by
      have hL' : HasFDerivAt (fderiv ℝ f) L (y + (0 : ℝ) • u) := by simpa using hL
      exact hL'.comp_hasDerivAt (0 : ℝ) (hSAux 0)
    have := h1.clm_apply (hasDerivAt_const (0 : ℝ) u)
    simpa [hg] using this
  have hEventuallyNeg : ∀ᶠ t in 𝓝[>] (0 : ℝ), g t < 0 := by
    have hs := hgd.tendsto_slope_zero_right
    have : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ • (g (0 + t) - g 0) < 0 :=
      hs.eventually (gt_mem_nhds hneg)
    filter_upwards [this, self_mem_nhdsWithin] with t ht htPos
    simp only [zero_add, hg0, sub_zero, smul_eq_mul] at ht
    exact (mul_neg_iff.mp ht).elim (fun h => h.2) fun h => absurd h.1 (not_lt.mpr (inv_pos.mpr htPos).le)
  have hcont : Continuous fun t : ℝ => y + t • u := by fun_prop
  have htend : Tendsto (fun t : ℝ => y + t • u) (𝓝 0) (𝓝 y) := by simpa using hcont.tendsto 0
  have hdiff : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ f (y + t • u) :=
    htend.eventually (eventually_differentiable_at_of_cont_diff_at hf)
  have hLocalMin4 : ∀ᶠ t in 𝓝 (0 : ℝ), f y ≤ f (y + t • u) := htend.eventually hm
  obtain ⟨a, ha, hA⟩ := Metric.eventually_nhds_iff_ball.mp (hdiff.and hLocalMin4)
  obtain ⟨b, hb, hB⟩ := (mem_nhdsGT_iff_exists_Ioo_subset.mp hEventuallyNeg)
  set t := min (a / 2) (b / 2) with ht
  have htPos : 0 < t := lt_min (half_pos ha) (by have := hb; simp at this; linarith)
  have htBound5 : t < b := by
    have : (0 : ℝ) < b := by simpa using hb
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hPowAux4 : ∀ s ∈ Icc 0 t, s ∈ ball (0 : ℝ) a := fun s hs => by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    exact lt_of_le_of_lt hs.2 (lt_of_le_of_lt (min_le_left _ _) (half_lt_self ha))
  obtain ⟨c, hc, hcs⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ => f (y + s • u)) g htPos
    (fun s hs => ((hA s (hPowAux4 s hs)).1.hasFDerivAt.comp_hasDerivAt s (hSAux s)).continuousAt.continuousWithinAt)
    (fun s hs => by
      exact (hA s (hPowAux4 s (Ioo_subset_Icc_self hs))).1.hasFDerivAt.comp_hasDerivAt s (hSAux s))
  have hSign5 : g c < 0 := hB ⟨hc.1, lt_trans hc.2 htBound5⟩
  have hft := (hA t (hPowAux4 t ⟨htPos.le, le_rfl⟩)).2
  rw [hcs] at hSign5
  simp only [zero_smul, add_zero, sub_zero] at hSign5
  have : f (y + t • u) - f y < 0 := by
    have := div_neg_iff.mp hSign5
    rcases this with h | h
    · exact absurd h.2 (not_lt.mpr htPos.le)
    · exact h.1
  linarith

theorem levi_nonneg_of_is_local_min {f : E → ℝ} {y : E} (hf : ContDiffAt ℝ 2 f y) (hm : IsLocalMin f y) (v : E) :
    0 ≤ leviForm2 f y v := by
  unfold leviForm2
  have := second_fderiv_nonneg_of_is_local_min hf hm v
  have := second_fderiv_nonneg_of_is_local_min hf hm (I • v)
  positivity

theorem levi_le_of_is_local_max_sub {w ψ : E → ℝ} {y : E} (hw : ContDiffAt ℝ 2 w y) (hψ : ContDiffAt ℝ 2 ψ y)
    (hm : IsLocalMax (w - ψ) y) (v : E) : leviForm2 w y v ≤ leviForm2 ψ y v := by
  have hLocalMin4 : IsLocalMin (ψ - w) y := by
    have := hm.neg
    simpa [neg_sub, Pi.neg_def, Pi.sub_def] using this
  have := levi_nonneg_of_is_local_min (hψ.sub hw) hLocalMin4 v
  rw [show (fun x => ψ x - w x) = ψ - w from rfl, levi_form_sub hψ hw] at this
  linarith

variable {n : ℕ}

private lemma dbar_real_smul (g : ComplexVec n → ℂ) (y w : ComplexVec n) (r : ℝ) :
    wirtingerDbar g y (r • w) = r * wirtingerDbar g y w := by
  simp only [wirtingerDbar]
  rw [show I • (r • w) = r • (I • w) from smul_comm _ _ _, map_smul, map_smul]
  simp only [Complex.real_smul]
  ring

private lemma dbar_I_smul (g : ComplexVec n → ℂ) (y w : ComplexVec n) : wirtingerDbar g y (I • w) = -I * wirtingerDbar g y w := by
  simp only [wirtingerDbar, smul_smul, I_mul_I, neg_smul, one_smul, map_neg]
  ring_nf
  rw [I_sq]
  ring

private lemma dbar_add (g : ComplexVec n → ℂ) (y w z : ComplexVec n) : wirtingerDbar g y (w + z) = wirtingerDbar g y w + wirtingerDbar g y z := by
  simp only [wirtingerDbar, smul_add, map_add]
  ring

private lemma dbar_smul (g : ComplexVec n → ℂ) (y w : ComplexVec n) (c : ℂ) :
    wirtingerDbar g y (c • w) = (starRingEnd ℂ) c * wirtingerDbar g y w := by
  have hc : c • w = (c.re : ℝ) • w + (c.im : ℝ) • (I • w) := by
    conv_lhs => rw [← re_add_im c]
    rw [add_smul, mul_comm, mul_smul, Complex.coe_smul, Complex.coe_smul]
    congr 1
    exact smul_comm _ _ _
  rw [hc, dbar_add, dbar_real_smul, dbar_real_smul, dbar_I_smul]
  apply Complex.ext <;> simp

private lemma dbar_eq_sum_conj_mul_basis (g : ComplexVec n → ℂ) (y v : ComplexVec n) :
    wirtingerDbar g y v = ∑ j, (starRingEnd ℂ) (v j) * wirtingerDbar g y (restrictToVar j) := by
  have hWitness : v = ∑ j, v j • restrictToVar j := by
    ext i
    simp [restrictToVar, Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hWitness]
  have : ∀ s : Finset (Fin n), wirtingerDbar g y (∑ j ∈ s, v j • restrictToVar j) = ∑ j ∈ s, (starRingEnd ℂ) (v j) * wirtingerDbar g y (restrictToVar j) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have := dbar_real_smul g y 0 0
      simpa using this
    | insert a s has_transfer ih => rw [Finset.sum_insert has_transfer, Finset.sum_insert has_transfer, dbar_add, dbar_smul, ih]
  exact this _

theorem norm_dbar_sq_le_sum_basis_sq_mul {g : ComplexVec n → ℂ} {y : ComplexVec n} (_hg : DifferentiableAt ℝ g y) (v : ComplexVec n) :
    ‖wirtingerDbar g y v‖ ^ 2 ≤ (∑ j, ‖wirtingerDbar g y (restrictToVar j)‖ ^ 2) * normSq2 v := by
  rw [dbar_eq_sum_conj_mul_basis]
  have h1 : ‖∑ j, (starRingEnd ℂ) (v j) * wirtingerDbar g y (restrictToVar j)‖ ≤ ∑ j, ‖v j‖ * ‖wirtingerDbar g y (restrictToVar j)‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    simp
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖v j‖) fun j => ‖wirtingerDbar g y (restrictToVar j)‖
  calc ‖∑ j, (starRingEnd ℂ) (v j) * wirtingerDbar g y (restrictToVar j)‖ ^ 2 ≤ (∑ j, ‖v j‖ * ‖wirtingerDbar g y (restrictToVar j)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2
    _ = _ := by rw [normSq2, mul_comm]

end ArithmeticCore.Hyperbolic2.Subharmonic.CombinedIntermediateConditionStep.LeviComparisonAndDbar
