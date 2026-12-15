/- Reading edition
Shows an upper semicontinuous viscosity plurisubharmonic function on an embedded closed
complex disk is bounded at the center by the real part of any polynomial dominating it on
the boundary circle.
-/

import P.Hyperbolicity.P.PlurisubharmonicHormanderFramework

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace ArithmeticCore.Hyperbolic2.ViscosityPolynomialDiskBound

open ArithmeticCore.Hyperbolic2

section Auxiliary53

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma differentiable_fderiv_of_contDiff_two {f : E → ℝ} (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ (fderiv ℝ f) :=
  (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)

private lemma leviForm_add3 {f g : E → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (y v : E) :
    leviForm2 (fun z => f z + g z) y v = leviForm2 f y v + leviForm2 g y v := by
  have h : (fderiv ℝ fun z => f z + g z) = fun z => fderiv ℝ f z + fderiv ℝ g z :=
    funext fun z => fderiv_add (hf.differentiable (by norm_num) z) (hg.differentiable (by norm_num) z)
  have h2 : fderiv ℝ (fun z => fderiv ℝ f z + fderiv ℝ g z) y =
      fderiv ℝ (fderiv ℝ f) y + fderiv ℝ (fderiv ℝ g) y :=
    fderiv_add (differentiable_fderiv_of_contDiff_two hf y) (differentiable_fderiv_of_contDiff_two hg y)
  simp only [leviForm2, h, h2, add_apply]
  ring

private lemma leviForm_const_mul2 {f : E → ℝ} (hf : ContDiff ℝ 2 f) (c : ℝ) (y v : E) :
    leviForm2 (fun z => c * f z) y v = c * leviForm2 f y v := by
  have h : (fderiv ℝ fun z => c * f z) = fun z => c • fderiv ℝ f z :=
    funext fun z => fderiv_const_mul (hf.differentiable (by norm_num) z) c
  have h2 : fderiv ℝ (fun z => c • fderiv ℝ f z) y = c • fderiv ℝ (fderiv ℝ f) y :=
    fderiv_const_smul (differentiable_fderiv_of_contDiff_two hf y) c
  simp only [leviForm2, h, h2, smul_apply, smul_eq_mul]
  ring

private lemma leviForm_add_const (f : E → ℝ) (c : ℝ) (y v : E) :
    leviForm2 (fun z => f z + c) y v = leviForm2 f y v := by
  have h : (fderiv ℝ fun z => f z + c) = fderiv ℝ f := funext fun z => fderiv_add_const c
  simp only [leviForm2, h]

private lemma re_eq_reCLM : (fun c : ℂ => c.re) = ⇑reCLM := funext fun c => (reCLM_apply c).symm

private lemma levi_re_eq_zero (x u : ℂ) : leviForm2 (fun c : ℂ => c.re) x u = 0 := by
  have h : fderiv ℝ (fun c : ℂ => c.re) = fun _ => reCLM := by
    rw [re_eq_reCLM]; exact funext fun _ => reCLM.fderiv
  simp [leviForm2, h]

end Auxiliary53

private lemma normSq_nonneg13 {ι : Type} [Fintype ι] (u : ι → ℂ) : 0 ≤ normSq2 u :=
  Finset.sum_nonneg fun i _ => by positivity

private lemma norm_sq_le_normSq4 {n : ℕ} (u : ComplexVec n) : ‖u‖ ^ 2 ≤ normSq2 u := by
  have h : ‖u‖ ≤ Real.sqrt (normSq2 u) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    refine Real.le_sqrt_of_sq_le ?_
    exact Finset.single_le_sum (f := fun k => ‖u k‖ ^ 2) (fun k _ => by positivity) (Finset.mem_univ i)
  calc ‖u‖ ^ 2 ≤ Real.sqrt (normSq2 u) ^ 2 := by gcongr
    _ = normSq2 u := Real.sq_sqrt (normSq_nonneg13 u)

private lemma sq_norm_fin_one (c : ℂ) : normSq2 (fun _ : Fin 1 => c) = ‖c‖ ^ 2 := by
  simp [normSq2]

private lemma contDiff_normSq6 {ι : Type} [Fintype ι] : ContDiff ℝ ∞ (normSq2 : (ι → ℂ) → ℝ) := by
  unfold normSq2
  refine ContDiff.sum fun i _ => ?_
  exact (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)


private lemma two_le_top2 : (2 : WithTop ℕ∞) ≤ ∞ := by
  exact WithTop.coe_le_coe.2 le_top

theorem viscosity_psh_le_polynomial_on_disk (hL : leviFormCalculus) {n : ℕ} {Ω : Set (ComplexVec n)} {w : ComplexVec n → ℝ}
    (hOpen32 : IsOpen Ω) (hw : IsExpBounded2 Ω w) (ht : isViscosityPsh Ω w) {y v : ComplexVec n} (hWitness : v ≠ 0)
    (hD : ∀ ζ ∈ closedBall (0 : ℂ) 1, y + ζ • v ∈ Ω) (P : Polynomial ℂ)
    (hP : ∀ ζ ∈ sphere (0 : ℂ) 1, w (y + ζ • v) ≤ (P.eval ζ).re) : w y ≤ (P.eval 0).re := by
  by_contra hlt
  replace hlt := lt_of_not_ge hlt
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra h
    exact hWitness (funext fun i => not_not.1 fun hi => h ⟨i, hi⟩)
  set L : ComplexVec n →L[ℂ] ℂ := (v j)⁻¹ • ContinuousLinearMap.proj j with hLDef
  have hLv : L v = 1 := by simp [hLDef, hj]
  set T : ComplexVec n →L[ℂ] ComplexVec n := ContinuousLinearMap.id ℂ (ComplexVec n) - L.smulRight v with hTDef
  have hTv : T v = 0 := by simp [hTDef, hLv]
  set Lp : ComplexVec n →L[ℂ] ComplexVec 1 := ContinuousLinearMap.pi fun _ => L with hLpDef
  have hsub : ∀ z, z - y = (L z - L y) • v + (T z - T y) := by
    intro z
    simp only [hTDef, sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, sub_smul]
    abel
  have hdist : ∀ z, dist z (y + (L z - L y) • v) = ‖T z - T y‖ := by
    intro z
    rw [dist_eq_norm]
    congr 1
    rw [sub_add_eq_sub_sub, hsub z]
    abel
  have hLp : ∀ z, normSq2 (Lp z - Lp y) = ‖L z - L y‖ ^ 2 := by
    intro z
    have : Lp z - Lp y = fun _ => L z - L y := funext fun _ => by simp [hLpDef]
    rw [this, sq_norm_fin_one]
  set m := (w y - (P.eval 0).re) / 2 with hm
  have hm0 : 0 < m := by rw [hm]; linarith
  have hDiskCompact : IsCompact ((fun ζ : ℂ => y + ζ • v) '' closedBall 0 1) :=
    (isCompact_closedBall 0 1).image (by fun_prop)
  have hDiskSub : (fun ζ : ℂ => y + ζ • v) '' closedBall 0 1 ⊆ Ω := by
    rintro _ ⟨ζ, hζ, rfl⟩
    exact hD ζ hζ
  obtain ⟨δ0, hDiskRadPos, hDiskThickSub⟩ := hDiskCompact.exists_thickening_subset_open hOpen32 hDiskSub
  set G : ComplexVec n → ℝ := fun z => (P.eval (L z - L y)).re with hG
  have hGCont : Continuous G := Complex.continuous_re.comp (P.continuous.comp (by fun_prop))
  have hUscSubG : UpperSemicontinuousOn (fun z => w z + -G z) Ω :=
    hw.1.add hGCont.neg.continuousOn.upperSemicontinuousOn
  obtain ⟨u, hu, huEq⟩ := upperSemicontinuousOn_iff_preimage_Iio.1 hUscSubG m
  have hSphereCompact : IsCompact ((fun ζ : ℂ => y + ζ • v) '' sphere 0 1) :=
    (isCompact_sphere 0 1).image (by fun_prop)
  have hSphereSub : (fun ζ : ℂ => y + ζ • v) '' sphere 0 1 ⊆ Ω ∩ u := by
    rintro _ ⟨ζ, hζ, rfl⟩
    rw [← huEq]
    refine ⟨hD ζ (sphere_subset_closedBall hζ), ?_⟩
    have hLShift : L (y + ζ • v) - L y = ζ := by simp [hLv]
    show w _ + -G _ < m
    simp only [hG, hLShift]
    linarith [hP ζ hζ]
  obtain ⟨sphereRad, hδ1, hSphereThickSub⟩ := hSphereCompact.exists_thickening_subset_open (hOpen32.inter hu) hSphereSub
  set η := min δ0 sphereRad / 2 with hEtaDef
  have hEtaPos : 0 < η := by rw [hEtaDef]; exact half_pos (lt_min hDiskRadPos hδ1)
  have hEtaLtDiskRad : η < δ0 := by rw [hEtaDef]; linarith [min_le_left δ0 sphereRad]
  have hEtaLtSphereRad : η < sphereRad := by rw [hEtaDef]; linarith [min_le_right δ0 sphereRad]
  set K := {z : ComplexVec n | ‖L z - L y‖ ≤ 1 ∧ ‖T z - T y‖ ≤ η} with hKDef
  have hyMemK : y ∈ K := by simp [hKDef, hEtaPos.le]
  have hKSubOmega : K ⊆ Ω := by
    intro z hz
    apply hDiskThickSub
    rw [mem_thickening_iff]
    exact ⟨y + (L z - L y) • v, ⟨L z - L y, by simpa using hz.1, rfl⟩, by rw [hdist]; linarith [hz.2]⟩
  have hKc : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · show IsClosed ({z : ComplexVec n | ‖L z - L y‖ ≤ 1} ∩ {z : ComplexVec n | ‖T z - T y‖ ≤ η})
      exact (isClosed_le (by fun_prop) continuous_const).inter (isClosed_le (by fun_prop) continuous_const)
    · refine (isBounded_closedBall (x := y) (r := ‖v‖ + η)).subset fun z hz => ?_
      rw [mem_closedBall, dist_eq_norm, hsub z]
      calc ‖(L z - L y) • v + (T z - T y)‖ ≤ ‖L z - L y‖ * ‖v‖ + ‖T z - T y‖ :=
            (norm_add_le _ _).trans (by rw [norm_smul])
        _ ≤ 1 * ‖v‖ + η := by gcongr; exacts [hz.1, hz.2]
        _ = ‖v‖ + η := by ring
  obtain ⟨q, hqMemK, hq⟩ := UpperSemicontinuousOn.exists_isMaxOn ⟨y, hyMemK⟩ hKc (hw.1.mono hKSubOmega)
  obtain ⟨R, hR⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    P.continuous.continuousOn
  have hGK : ∀ z ∈ K, -R ≤ G z := by
    intro z hz
    have h1 := hR (L z - L y) (by simpa using hz.1)
    have h2 := Complex.abs_re_le_norm (P.eval (L z - L y))
    simp only [hG]
    linarith [neg_abs_le (P.eval (L z - L y)).re]
  set ε := m / 2 with hε
  set A := (|w q| + |R| + m) / η ^ 2 with hA
  have hANonneg : 0 ≤ A := by rw [hA]; positivity
  have hAMulEtaSq : A * η ^ 2 = |w q| + |R| + m := by rw [hA]; field_simp
  set f2 : ComplexVec n → ℝ := fun z => normSq2 (Lp z - Lp y) with hf2
  set normSqT : ComplexVec n → ℝ := fun z => normSq2 (T z - T y) with hFDef7
  set ψ : ComplexVec n → ℝ := fun z => G z + -ε * f2 z + A * normSqT z + ε with hψ
  have hPs : ContDiff ℝ ∞ (fun c : ℂ => P.eval c) := (P.differentiable.contDiff).restrict_scalars ℝ
  have hGSmooth : ContDiff ℝ ∞ G := by
    have h1 : ContDiff ℝ ∞ (fun z : ComplexVec n => L z - L y) :=
      (L.restrictScalars ℝ).contDiff.sub contDiff_const
    exact reCLM.contDiff.comp (hPs.comp h1)
  have hSmoothLp : ContDiff ℝ ∞ f2 := contDiff_normSq6.comp ((Lp.restrictScalars ℝ).contDiff.sub contDiff_const)
  have hSmoothT : ContDiff ℝ ∞ normSqT := contDiff_normSq6.comp ((T.restrictScalars ℝ).contDiff.sub contDiff_const)
  have hψs : ContDiff ℝ ∞ ψ := ((hGSmooth.add (contDiff_const.mul hSmoothLp)).add (contDiff_const.mul hSmoothT)).add
    contDiff_const
  have hLeviPsi : ∀ p, leviForm2 ψ p v = -ε := by
    intro p
    have two : ∀ f : ComplexVec n → ℝ, ContDiff ℝ ∞ f → ContDiff ℝ 2 f := fun f hf => hf.of_le two_le_top2
    have hLeviG : leviForm2 G p v = 0 := by
      have hga : AnalyticAt ℂ ((fun c => P.eval c) ∘ fun z : ComplexVec n => L z - L y) p :=
        (P.differentiable.analyticAt _).comp ((L.analyticAt p).sub analyticAt_const)
      have := hL.2.1 (ComplexVec n) ℂ (fun c : ℂ => c.re) (fun z => P.eval (L z - L y)) p v
        (reCLM.contDiff.contDiffAt.of_le two_le_top2 |>.congr_of_eventuallyEq
          (Eventually.of_forall fun c => (reCLM_apply c))) hga
      rw [levi_re_eq_zero] at this
      exact this
    have hLeviLp : leviForm2 f2 p v = 1 := by
      change leviForm2 (normSq2 ∘ fun z => Lp z - Lp y) p v = 1
      have hga : AnalyticAt ℂ (fun z : ComplexVec n => Lp z - Lp y) p := (Lp.analyticAt p).sub analyticAt_const
      have := hL.2.1 (ComplexVec n) (ComplexVec 1) normSq2 (fun z => Lp z - Lp y) p v
        ((contDiff_normSq6.of_le two_le_top2).contDiffAt) hga
      have hd : fderiv ℂ (fun z : ComplexVec n => Lp z - Lp y) p v = fun _ => 1 := by
        rw [fderiv_sub_const, Lp.fderiv]
        funext i
        simp [hLpDef, hLv]
      rw [hd, (hL.2.2.2 1 _ _).1, sq_norm_fin_one] at this
      simpa using this
    have hLeviT : leviForm2 normSqT p v = 0 := by
      change leviForm2 (normSq2 ∘ fun z => T z - T y) p v = 0
      have hga : AnalyticAt ℂ (fun z : ComplexVec n => T z - T y) p := (T.analyticAt p).sub analyticAt_const
      have := hL.2.1 (ComplexVec n) (ComplexVec n) normSq2 (fun z => T z - T y) p v
        ((two _ contDiff_normSq6).contDiffAt) hga
      have hd : fderiv ℂ (fun z : ComplexVec n => T z - T y) p v = 0 := by
        rw [fderiv_sub_const, T.fderiv, hTv]
      rw [hd, (hL.2.2.2 n _ _).1] at this
      simpa [normSq2] using this
    rw [hψ, leviForm_add_const, leviForm_add3 (two _ (hGSmooth.add (contDiff_const.mul hSmoothLp))) (two _ (contDiff_const.mul hSmoothT)),
      leviForm_add3 (two _ hGSmooth) (two _ (contDiff_const.mul hSmoothLp)), leviForm_const_mul2 (two _ hSmoothLp),
      leviForm_const_mul2 (two _ hSmoothT), hLeviG, hLeviLp, hLeviT]
    ring
  have hSubPsiEq : (w - ψ) = fun z => w z + -ψ z := funext fun z => by simp [sub_eq_add_neg]
  have hUscSubPsi : UpperSemicontinuousOn (fun z => w z + -ψ z) K :=
    (hw.1.mono hKSubOmega).add hψs.continuous.neg.continuousOn.upperSemicontinuousOn
  obtain ⟨p, hpMemK, hp⟩ := UpperSemicontinuousOn.exists_isMaxOn ⟨y, hyMemK⟩ hKc hUscSubPsi
  have hPsiY : ψ y = (P.eval 0).re + ε := by simp [hψ, hG, hf2, hFDef7, normSq2]
  have hpy : w y + -ψ y ≤ w p + -ψ p := isMaxOn_iff.1 hp y hyMemK
  have hPsiP : G p + -ε * ‖L p - L y‖ ^ 2 + A * normSq2 (T p - T y) + ε = ψ p := by simp [hψ, hf2, hFDef7, hLp]
  have hNormSqNonneg := normSq_nonneg13 (T p - T y)
  have hζ1 : ‖L p - L y‖ < 1 := by
    refine lt_of_le_of_ne hpMemK.1 fun heq => ?_
    have hpV : p ∈ Ω ∩ u := by
      apply hSphereThickSub
      rw [mem_thickening_iff]
      exact ⟨y + (L p - L y) • v, ⟨L p - L y, by simpa using heq, rfl⟩, by rw [hdist]; linarith [hpMemK.2]⟩
    have hlt' : w p + -G p < m := by
      have : p ∈ Ω ∩ (fun z => w z + -G z) ⁻¹' Iio m := by rw [huEq]; exact hpV
      exact this.2
    rw [heq, one_pow, mul_one] at hPsiP
    have hProdNonneg := mul_nonneg hANonneg hNormSqNonneg
    linarith
  have hTNormLtEta : ‖T p - T y‖ < η := by
    refine lt_of_le_of_ne hpMemK.2 fun heq => ?_
    have h1 : η ^ 2 ≤ normSq2 (T p - T y) := heq ▸ norm_sq_le_normSq4 _
    have h2 : A * η ^ 2 ≤ A * normSq2 (T p - T y) := mul_le_mul_of_nonneg_left h1 hANonneg
    have h3 : ‖L p - L y‖ ^ 2 ≤ 1 := by
      have := hpMemK.1
      nlinarith [norm_nonneg (L p - L y)]
    have h4 := hGK p hpMemK
    have h5 : w p ≤ w q := isMaxOn_iff.1 hq p hpMemK
    have hwqLeAbs := le_abs_self (w q)
    have h7 := le_abs_self R
    have hEpsMulLe : ε * ‖L p - L y‖ ^ 2 ≤ ε * 1 := mul_le_mul_of_nonneg_left h3 (by rw [hε]; linarith)
    rw [neg_mul] at hPsiP
    linarith
  have hKMemNhds : K ∈ 𝓝 p := by
    have hUo : IsOpen ({z : ComplexVec n | ‖L z - L y‖ < 1} ∩ {z : ComplexVec n | ‖T z - T y‖ < η}) :=
      (isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt (by fun_prop) continuous_const)
    exact Filter.mem_of_superset (hUo.mem_nhds ⟨hζ1, hTNormLtEta⟩) fun z hz => ⟨hz.1.le, hz.2.le⟩
  have hloc : IsLocalMax (w - ψ) p := by rw [hSubPsiEq]; exact hp.isLocalMax hKMemNhds
  have := ht p (hKSubOmega hpMemK) ψ hψs hloc v
  rw [hLeviPsi p] at this
  linarith

end ArithmeticCore.Hyperbolic2.ViscosityPolynomialDiskBound
