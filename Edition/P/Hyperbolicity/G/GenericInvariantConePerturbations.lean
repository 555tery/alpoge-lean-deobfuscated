/- Reading edition
Constructs smooth scale invariant perturbations and uses a dimension inequality to show
that parameters producing a critical zero locally on the cone have measure zero.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights
import P.Hyperbolicity.N.NullZeroSetsOfAffineFamilies
import P.Hyperbolicity.P.ProjectiveBoundForScaleInvariantLeviForms
import P.Hyperbolicity.N.NormalizedProjectiveCoordinates

open MeasureTheory Metric Set Filter Topology Complex Module
open scoped ContDiff

namespace ArithmeticCore.Hyperbolic2

open ProjectiveCoordinates

private lemma levi_sum_const_mul {N : ℕ} {ι : Type} [Fintype ι] (e : ι → ComplexVec N → ℝ) (p : ι → ℝ) (y V : ComplexVec N)
    (he : ∀ i, ContDiffAt ℝ 2 (e i) y) :
    leviForm2 (fun z => ∑ i, p i * e i z) y V = ∑ i, p i * leviForm2 (e i) y V := by
  have hd : ∀ᶠ z in 𝓝 y, ∀ i, DifferentiableAt ℝ (e i) z := by
    rw [eventually_all]
    intro i
    filter_upwards [(he i).eventually (by simp)] with z hz
    exact hz.differentiableAt (by norm_num)
  have h1 : fderiv ℝ (fun z => ∑ i, p i * e i z) =ᶠ[𝓝 y] fun z => ∑ i, p i • fderiv ℝ (e i) z := by
    filter_upwards [hd] with z hz
    exact (HasFDerivAt.fun_sum fun i _ => ((hz i).hasFDerivAt.const_mul (p i))).fderiv
  have h2 : HasFDerivAt (fun z => ∑ i, p i • fderiv ℝ (e i) z) (∑ i, p i • fderiv ℝ (fderiv ℝ (e i)) y) y :=
    HasFDerivAt.fun_sum fun i _ =>
      (((he i).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt.const_smul (p i)
  simp only [leviForm2, h1.fderiv_eq, h2.fderiv, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, Finset.sum_add_distrib.symm, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma contDiffAt_invariant_comp_analytic {N n : ℕ} {ψ : ComplexVec N → ℝ} (hψ : isScaleInvariantSmooth ψ) {χ : ComplexVec n → ComplexVec N}
    {t : ComplexVec n} (hχ : AnalyticAt ℂ χ t) (h0 : χ t ≠ 0) : ContDiffAt ℝ ∞ (ψ ∘ χ) t :=
  ((hψ.1.contDiffAt (isOpen_compl_singleton.mem_nhds h0))).comp t
    ((hχ.contDiffAt (n := ∞)).restrict_scalars ℝ)

private lemma fderiv_invariant_smul {N : ℕ} {h : ComplexVec N → ℝ} (hh : isScaleInvariantSmooth h) {c : ℂ} (hc : c ≠ 0)
    {x : ComplexVec N} (hx : x ≠ 0) (W : ComplexVec N) : fderiv ℝ h x W = fderiv ℝ h (c • x) (c • W) := by
  let M : ComplexVec N →L[ℝ] ComplexVec N := (c • ContinuousLinearMap.id ℂ (ComplexVec N)).restrictScalars ℝ
  have hcx : c • x ≠ 0 := smul_ne_zero hc hx
  have hd : DifferentiableAt ℝ h (c • x) :=
    ((hh.1.contDiffAt (isOpen_compl_singleton.mem_nhds hcx)).differentiableAt (by simp))
  have H : HasFDerivAt (h ∘ M) ((fderiv ℝ h (c • x)).comp M) x :=
    (show HasFDerivAt h (fderiv ℝ h (c • x)) (M x) from hd.hasFDerivAt).comp x M.hasFDerivAt
  have he : h ∘ M = h := funext fun z => by simpa [M] using hh.2 c z hc
  rw [he] at H
  rw [H.fderiv]
  simp [M]

private lemma tangent_chart_derivative {N n : ℕ} (C : Cone N n) {χ : ComplexVec n → ComplexVec N} {t : ComplexVec n}
    (hF : C.IsFrame2 (χ t) (chartFrame2 χ t)) (e : ComplexVec n) : C.IsTangent2 (χ t) (fderiv ℂ χ t e) := by
  intro j
  have he : e = ∑ k, e k • restrictToVar k := by
    ext m
    simp [restrictToVar, Finset.sum_apply, Pi.single_apply]
  rw [he, map_sum, dotProduct_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [map_smul, dotProduct_smul]
  have := hF.2.1 k.succ j
  simp only [chartFrame2, Fin.cons_succ] at this
  rw [this, smul_zero]

private noncomputable def invariantPerturbation {N : ℕ} (p : Fin N × Fin N × Bool → ℝ) (y : ComplexVec N) : ℝ :=
  ∑ i, p i * projectiveCoordinate3 i y

private lemma smooth_invariant_perturbation {N : ℕ} (p : Fin N × Fin N × Bool → ℝ) :
    isScaleInvariantSmooth (invariantPerturbation p) := by
  refine ⟨ContDiffOn.sum fun i _ => contDiffOn_const.mul (projective_coordinate_scale_smooth i).1, fun c y hc => ?_⟩
  simp [invariantPerturbation, (projective_coordinate_scale_smooth _).2 c y hc]

private lemma regular_potential_add {N : ℕ} {f g : ComplexVec N → ℝ} (hf : isScaleInvariantSmooth f) (hg : isScaleInvariantSmooth g) :
    isScaleInvariantSmooth (f + g) :=
  ⟨hf.1.add hg.1, fun c y hc => by simp [hf.2 c y hc, hg.2 c y hc]⟩

private lemma finrank_lt_real_prod_dual {n : ℕ} :
    finrank ℝ (ComplexVec n) < finrank ℝ (ℝ × (ComplexVec n →L[ℝ] ℝ)) := by
  have h1 : finrank ℝ (ComplexVec n →L[ℝ] ℝ) = finrank ℝ (ComplexVec n) := by
    rw [← (LinearMap.toContinuousLinearMap : (ComplexVec n →ₗ[ℝ] ℝ) ≃ₗ[ℝ] _).finrank_eq,
      Module.finrank_linearMap_self]
  rw [Module.finrank_prod, h1, Module.finrank_self]
  omega

private lemma locally_null_critical_zero_parameters {N n : ℕ} (C : Cone N n) (hC : ConeGeometry3)
    (f : ComplexVec N → ℝ) (hf : isScaleInvariantSmooth f)
    (y₀ : ComplexVec N) (hy₀ : y₀ ∈ C.periodPoints2) : ∃ S ∈ 𝓝[C.periodPoints2] y₀, volume {p : Fin N × Fin N × Bool → ℝ |
      ∃ y ∈ C.periodPoints2 ∩ S, f y + invariantPerturbation p y = 0 ∧
        ∀ V, C.IsTangent2 y V → fderiv ℝ (f + invariantPerturbation p) y V = 0} = 0 := by
  obtain ⟨-, -, hloc⟩ := hC N n C
  obtain ⟨-, ⟨V₀, hVAux3⟩, -, growthLabelVertex, hcov⟩ := hloc y₀ hy₀
  obtain ⟨χ, hChiAnalytic, hChiNeZero, hChiEq2⟩ := growthLabelVertex V₀ hVAux3
  have hChiValue : χ 0 = y₀ := by simpa [chartFrame2] using congrFun hChiNeZero 0
  set U := interior {t | AnalyticAt ℂ χ t ∧ C.IsFrame2 (χ t) (chartFrame2 χ t)}
  have hU3 : U ∈ 𝓝 0 := interior_mem_nhds.2 (hChiAnalytic.eventually_analyticAt.and hChiEq2)
  have hUt : ∀ t ∈ U, AnalyticAt ℂ χ t ∧ C.IsFrame2 (χ t) (chartFrame2 χ t) := fun t ht =>
    (interior_subset ht : t ∈ {t | AnalyticAt ℂ χ t ∧ C.IsFrame2 (χ t) (chartFrame2 χ t)})
  refine ⟨{z | ∃ t ∈ U, ∃ c : ℂ, z = c • χ t}, hcov χ 0 hChiAnalytic hChiValue hChiEq2 U hU3, ?_⟩
  have hSmooth28 : ∀ t ∈ U, ∀ ψ : ComplexVec N → ℝ, isScaleInvariantSmooth ψ → ContDiffAt ℝ ∞ (ψ ∘ χ) t :=
    fun t ht ψ hψ => contDiffAt_invariant_comp_analytic hψ (hUt t ht).1 (hUt t ht).2.1.1
  let a : ComplexVec n → ℝ × (ComplexVec n →L[ℝ] ℝ) := fun t => (f (χ t), fderiv ℝ (f ∘ χ) t)
  let v : Fin N × Fin N × Bool → ComplexVec n → ℝ × (ComplexVec n →L[ℝ] ℝ) :=
    fun i t => (projectiveCoordinate3 i (χ t), fderiv ℝ (projectiveCoordinate3 i ∘ χ) t)
  let L : ComplexVec n → (Fin N × Fin N × Bool → ℝ) →L[ℝ] ℝ × (ComplexVec n →L[ℝ] ℝ) :=
    fun t => ∑ i, (ContinuousLinearMap.proj i).smulRight (v i t)
  have hLApply : ∀ t ∈ U, ∀ p, L t p = (invariantPerturbation p (χ t), fderiv ℝ (invariantPerturbation p ∘ χ) t) := by
    intro t ht p
    have hd : HasFDerivAt (invariantPerturbation p ∘ χ) (∑ i, p i • fderiv ℝ (projectiveCoordinate3 i ∘ χ) t) t :=
      HasFDerivAt.fun_sum fun i _ =>
        (((hSmooth28 t ht _ (projective_coordinate_scale_smooth i)).differentiableAt (by simp)).hasFDerivAt.const_mul (p i))
    rw [hd.fderiv]
    simp [L, v, invariantPerturbation, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]
  have ha : ∀ t ∈ U, ContDiffAt ℝ 1 a t := fun t ht =>
    ((hSmooth28 t ht f hf).of_le (by simp)).prodMk ((hSmooth28 t ht f hf).fderiv_right (by simp))
  have hWitness : ∀ i, ∀ t ∈ U, ContDiffAt ℝ 1 (v i) t := fun i t ht =>
    ((hSmooth28 t ht _ (projective_coordinate_scale_smooth i)).of_le (by simp)).prodMk
      ((hSmooth28 t ht _ (projective_coordinate_scale_smooth i)).fderiv_right (by simp))
  have hLc : ∀ t ∈ U, ContDiffAt ℝ 1 L t := fun t ht =>
    ContDiffAt.sum fun i _ => contDiffAt_const.smulRight (hWitness i t ht)
  have hsurj : ∀ t ∈ U, Function.Surjective (L t) := by
    intro t ht ⟨r, l⟩
    have hF := (hUt t ht).2
    have hx : χ t ≠ 0 := hF.1.1
    obtain ⟨u, hu⟩ := exists_dot_eq_of_linearIndependent (chartFrame2 χ t) hF.2.2
      (Fin.cons 0 fun j => (l (restrictToVar j) : ℂ) - I * l (I • restrictToVar j))
    have hw : star (star u) ⬝ᵥ χ t = 0 := by simpa [chartFrame2] using hu 0
    obtain ⟨q, hqPos2, hqBound⟩ := exists_coordinate_sum_with_fderiv (χ t) (star u) hx hw
    let q₁ : Fin N × Fin N × Bool → ℝ := fun i => if i.1 = i.2.1 ∧ i.2.2 = false then 1 else 0
    have hq₁ : ∀ y, y ≠ 0 → invariantPerturbation q₁ y = 1 := fun y hy => by
      rw [← sum_diagonal_coordinates_eq_one y hy]
      simp [invariantPerturbation, q₁, Fintype.sum_prod_type]
    have hL₁ : L t q₁ = (1, 0) := by
      rw [hLApply t ht]
      have hRealization : invariantPerturbation q₁ ∘ χ =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
        filter_upwards [(hUt t ht).1.continuousAt.eventually_ne hx] with s hs
        exact hq₁ _ hs
      rw [hRealization.fderiv_eq, hq₁ _ hx]
      simp
    have hL₂ : L t q = (0, l) := by
      rw [hLApply t ht]
      refine Prod.ext (by simpa [invariantPerturbation] using hqPos2) ?_
      ext e
      have hqAux : DifferentiableAt ℝ (invariantPerturbation q) (χ t) :=
        ((smooth_invariant_perturbation q).1.contDiffAt (isOpen_compl_singleton.mem_nhds hx)).differentiableAt (by simp)
      have hFDeriv4 : HasFDerivAt χ ((fderiv ℂ χ t).restrictScalars ℝ) t :=
        (hUt t ht).1.differentiableAt.hasFDerivAt.restrictScalars ℝ
      rw [(hqAux.hasFDerivAt.comp t hFDeriv4).fderiv]
      change fderiv ℝ (fun y => ∑ i, q i * projectiveCoordinate3 i y) (χ t) (fderiv ℂ χ t e) = l e
      rw [hqBound, star_star]
      have he : e = ∑ k, e k • restrictToVar k := by
        ext m
        simp [restrictToVar, Finset.sum_apply, Pi.single_apply]
      have hle : l e = ∑ k, ((e k).re * l (restrictToVar k) + (e k).im * l (I • restrictToVar k)) := by
        conv_lhs => rw [he]
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hk : e k • restrictToVar k = (e k).re • restrictToVar k + (e k).im • (I • restrictToVar k) := by
          ext m
          simp only [restrictToVar, Pi.add_apply, Pi.smul_apply, Pi.single_apply]
          split_ifs <;> simp
        rw [hk, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      rw [hle]
      conv_lhs => rw [he]
      rw [map_sum, dotProduct_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, dotProduct_smul, smul_eq_mul]
      have hk := hu k.succ
      simp only [chartFrame2, Fin.cons_succ] at hk
      rw [hk]
      simp [Complex.mul_re]
    refine ⟨r • q₁ + q, ?_⟩
    rw [map_add, map_smul, hL₁, hL₂]
    simp
  refine measure_mono_null ?_ (NullZeroSetsOfAffineFamilies.volume_affine_family_zeros_eq_zero U isOpen_interior a L ha hLc hsurj
    finrank_lt_real_prod_dual)
  rintro p ⟨y, ⟨hy, t, ht, c, rfl⟩, h0, hT⟩
  have hF := (hUt t ht).2
  have hx : χ t ≠ 0 := hF.1.1
  have hc : c ≠ 0 := by
    rintro rfl
    exact hy.1 (zero_smul ℂ _)
  have hh := regular_potential_add hf (smooth_invariant_perturbation p)
  refine ⟨t, ht, ?_⟩
  have hDf2 := ((hSmooth28 t ht f hf).differentiableAt (by simp))
  have third_joint_of_generation_and_bounds := ((hSmooth28 t ht _ (smooth_invariant_perturbation p)).differentiableAt (by simp))
  have hcomp : (f + invariantPerturbation p) ∘ χ = f ∘ χ + invariantPerturbation p ∘ χ := rfl
  have hDerivAux : DifferentiableAt ℝ (f + invariantPerturbation p) (χ t) :=
    (hh.1.contDiffAt (isOpen_compl_singleton.mem_nhds hx)).differentiableAt (by simp)
  have hFDeriv4 : HasFDerivAt χ ((fderiv ℂ χ t).restrictScalars ℝ) t :=
    (hUt t ht).1.differentiableAt.hasFDerivAt.restrictScalars ℝ
  rw [hLApply t ht p]
  refine Prod.ext ?_ ?_
  · have := h0
    rw [hf.2 c _ hc, (smooth_invariant_perturbation p).2 c _ hc] at this
    simpa [a] using this
  · ext e
    have h1 : fderiv ℝ (f ∘ χ) t + fderiv ℝ (invariantPerturbation p ∘ χ) t =
        fderiv ℝ ((f + invariantPerturbation p) ∘ χ) t := by
      rw [hcomp, fderiv_add hDf2 third_joint_of_generation_and_bounds]
    have h2 : fderiv ℝ ((f + invariantPerturbation p) ∘ χ) t e =
        fderiv ℝ (f + invariantPerturbation p) (χ t) (fderiv ℂ χ t e) := by
      rw [(hDerivAux.hasFDerivAt.comp t hFDeriv4).fderiv]
      rfl
    have hW := tangent_chart_derivative C hF e
    have hW' := ((hloc (χ t) hF.1).1 c hc).2 _ hW
    have hT' : C.IsTangent2 (c • χ t) (c • fderiv ℂ χ t e) := fun j => by rw [dotProduct_smul, hW' j, smul_zero]
    simp only [a, Prod.snd_add]
    rw [h1, h2, fderiv_invariant_smul hh hc hx, hT _ hT']
    rfl

theorem generic_invariant_perturbation_step : InitialIdempotenceConditionStep := by
  intro hL hG hC N n C f hf η hη
  choose K hK using fun i : Fin N × Fin N × Bool =>
    ScaleInvariantLeviBounds.exists_levi_bound_by_projective_form hL hG _ (projective_coordinate_scale_smooth i)
  set ρ := η / (Fintype.card (Fin N × Fin N × Bool) + ∑ i, |K i| + 1) with hRhoDef
  have hden : 0 < (Fintype.card (Fin N × Fin N × Bool) : ℝ) + ∑ i, |K i| + 1 := by positivity
  have hρ : 0 < ρ := div_pos hη hden
  have hRhoEq3 : ((Fintype.card (Fin N × Fin N × Bool) : ℝ) + ∑ i, |K i| + 1) * ρ = η := by
    rw [hRhoDef]
    field_simp
  set errorSubspace := {p : Fin N × Fin N × Bool → ℝ | ∃ y ∈ C.periodPoints2, f y + invariantPerturbation p y = 0 ∧
    ∀ V, C.IsTangent2 y V → fderiv ℝ (f + invariantPerturbation p) y V = 0}
  have hCountable : volume errorSubspace = 0 := by
    choose! S hS hSn using fun y (hy : y ∈ C.periodPoints2) => locally_null_critical_zero_parameters C hC f hf y hy
    obtain ⟨T, hTs, hCountBound, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin hS
    refine measure_mono_null ?_ ((measure_biUnion_null_iff hCountBound).2 fun y₀ hy₀ => hSn y₀ (hTs hy₀))
    rintro p ⟨y, hy, h0, hT⟩
    obtain ⟨y₀, hy0Mem, hyS⟩ := mem_iUnion₂.1 (hcov hy)
    exact mem_iUnion₂.2 ⟨y₀, hy0Mem, y, ⟨hy, hyS⟩, h0, hT⟩
  obtain ⟨p, hp, hMonic⟩ : ∃ p ∈ ball (0 : Fin N × Fin N × Bool → ℝ) ρ, p ∉ errorSubspace := by
    by_contra hcon
    push Not at hcon
    exact (measure_ball_pos volume _ hρ).ne' (measure_mono_null hcon hCountable)
  have hpi : ∀ i, |p i| ≤ ρ := fun i => by
    have h1 := norm_le_pi_norm p i
    rw [mem_ball, dist_zero_right] at hp
    rw [← Real.norm_eq_abs]
    linarith
  refine ⟨invariantPerturbation p, smooth_invariant_perturbation p, fun y hy => ⟨?_, fun V => ?_⟩, fun y hy h0 => ?_⟩
  · calc |invariantPerturbation p y| ≤ ∑ i, |p i * projectiveCoordinate3 i y| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin N × Fin N × Bool, ρ := Finset.sum_le_sum fun i _ => by
          rw [abs_mul]
          exact (mul_le_mul (hpi i) (abs_projective_coordinate_le_one i y) (abs_nonneg _) hρ.le).trans_eq (mul_one ρ)
      _ = Fintype.card (Fin N × Fin N × Bool) * ρ := by simp
      _ ≤ η := by
          rw [← hRhoEq3]
          nlinarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => abs_nonneg (K i)]
  · have hFormNonneg : 0 ≤ projectiveMetricSq y V := ((hG N 0).2 y hy).2 V |>.2.1
    have hSmooth28 : ∀ i, ContDiffAt ℝ 2 (projectiveCoordinate3 i) y := fun i =>
      ((projective_coordinate_scale_smooth i).1.contDiffAt (isOpen_compl_singleton.mem_nhds hy)).of_le (by simp)
    change |leviForm2 (fun z => ∑ i, p i * projectiveCoordinate3 i z) y V| ≤ η * projectiveMetricSq y V
    rw [levi_sum_const_mul _ p y V hSmooth28]
    calc |∑ i, p i * leviForm2 (projectiveCoordinate3 i) y V| ≤ ∑ i, |p i * leviForm2 (projectiveCoordinate3 i) y V| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ρ * (|K i| * projectiveMetricSq y V) := Finset.sum_le_sum fun i _ => by
          rw [abs_mul]
          refine mul_le_mul (hpi i) (((hK i y hy V).trans ?_)) (abs_nonneg _) hρ.le
          exact mul_le_mul_of_nonneg_right (le_abs_self _) hFormNonneg
      _ = (∑ i, |K i|) * ρ * projectiveMetricSq y V := by
          rw [Finset.sum_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ η * projectiveMetricSq y V := by
          refine mul_le_mul_of_nonneg_right ?_ hFormNonneg
          rw [← hRhoEq3]
          nlinarith
  · by_contra hcon
    push Not at hcon
    exact hMonic ⟨y, hy, h0, hcon⟩

end ArithmeticCore.Hyperbolic2
