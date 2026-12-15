/- Reading edition
Transports Laurent series along a complex embedding and combines convergence, injectivity
near zero and mean value estimates to bound the complex size of the scaled constant
coefficient by 50 to the power m.
-/

import P.GeometricBounds.G.GenusDiskHeightProofSkeleton

noncomputable section

open NumberField MeasureTheory Metric
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.Approximation3
open Genus2 Genus2.LaurentFiltrations

variable {E : Type} [Field E]

private def mapSeriesToComplex (σ : E →+* ℂ) : E⸨X⸩ →+* ℂ⸨X⸩ where
  toFun f := f.map σ
  map_one' := by
    ext n
    simp only [HahnSeries.map_coeff, HahnSeries.coeff_one]
    split_ifs <;> simp
  map_mul' f f' := by
    ext n
    exact congrArg (fun x : ℂ⸨X⸩ => x.coeff n) (HahnSeries.map_mul (x := f) (y := f') σ.toNonUnitalRingHom)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

private lemma coeff_applyCoeffFunctional (σ : E →+* ℂ) (f : E⸨X⸩) (n : ℤ) : (mapSeriesToComplex σ f).coeff n = σ (f.coeff n) := rfl

private lemma applyCoeffFunctional_injective (σ : E →+* ℂ) : Function.Injective (mapSeriesToComplex σ) := by
  intro f f' h
  ext n
  exact σ.injective (by simpa [coeff_applyCoeffFunctional] using congrArg (fun x : ℂ⸨X⸩ => x.coeff n) h)

private lemma applyCoeffFunctional_algebraMap (σ : E →+* ℂ) (e : E) :
    mapSeriesToComplex σ (algebraMap E E⸨X⸩ e) = algebraMap ℂ ℂ⸨X⸩ (σ e) := by
  rw [LaurentSeries.algebraMap_apply, LaurentSeries.algebraMap_apply]
  ext n
  by_cases h : n = 0 <;> simp [h, HahnSeries.C_apply, coeff_applyCoeffFunctional]

private lemma algebraMap_laurent_eq_comp {F : Type} [Field F] [Algebra F E] (c : F) :
    algebraMap F E⸨X⸩ c = algebraMap E E⸨X⸩ (algebraMap F E c) := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C,
    LaurentSeries.algebraMap_apply]

private lemma derivative_applyCoeffFunctional (σ : E →+* ℂ) (f : E⸨X⸩) :
    LaurentSeries.derivative ℂ (mapSeriesToComplex σ f) = mapSeriesToComplex σ (LaurentSeries.derivative E f) := by
  ext n
  simp [LaurentSeries.derivative_apply, coeff_applyCoeffFunctional]

private lemma isMonicPole_applyCoeffFunctional (σ : E →+* ℂ) {k : ℕ} {y : E⸨X⸩} (hy : IsMonicPole k y) : IsMonicPole k (mapSeriesToComplex σ y) :=
  ⟨by simp [coeff_applyCoeffFunctional, hy.1], fun n hn => by simp [coeff_applyCoeffFunctional, hy.2 n hn]⟩

private lemma applyCoeffFunctional_mem_of_mem_adjoin (σ : E →+* ℂ) (B : Subalgebra ℂ ℂ⸨X⸩) {S : Set E⸨X⸩}
    (hS : ∀ x ∈ S, mapSeriesToComplex σ x ∈ B) {f : E⸨X⸩} (hf : f ∈ Algebra.adjoin E S) : mapSeriesToComplex σ f ∈ B := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap e => rw [applyCoeffFunctional_algebraMap]; exact B.algebraMap_mem _
  | add x x' _ _ hx hx' => rw [map_add]; exact B.add_mem hx hx'
  | mul x x' _ _ hx hx' => rw [map_mul]; exact B.mul_mem hx hx'

private lemma applyCoeffFunctional_mem_of_planeModelPair (σ : E →+* ℂ) (B : Subalgebra ℂ ℂ⸨X⸩)
    (hConvAux : ∀ f, SupportedIn {a | ‖a‖ ≤ 1} f → f ∈ B)
    (hEvalConv : ∀ f, IsIntegral B f → (∃ c ∈ B, c ≠ 0 ∧ c * f ∈ B) → f ∈ B)
    {R : Subalgebra E E⸨X⸩} {k : ℕ} {y z : E⸨X⸩} (hp : IsPlaneModelPair R {a | ‖σ a‖ ≤ 1} k y z) {f : E⸨X⸩}
    (hf : f ∈ R) : mapSeriesToComplex σ f ∈ B := by
  obtain ⟨-, -, -, -, hyAux8, hzMem3, hint⟩ := hp
  have hy : mapSeriesToComplex σ y ∈ B := hConvAux _ fun n => hyAux8 n
  have hz : mapSeriesToComplex σ z ∈ B := hConvAux _ fun n => hzMem3 n
  have hyMem : ∀ x ∈ Algebra.adjoin E {y}, mapSeriesToComplex σ x ∈ B := fun x hx =>
    applyCoeffFunctional_mem_of_mem_adjoin σ B (fun x' hx' => by rw [Set.mem_singleton_iff.mp hx']; exact hy) hx
  have hAdjoinMem5 : ∀ x ∈ Algebra.adjoin E {y, z}, mapSeriesToComplex σ x ∈ B := fun x hx =>
    applyCoeffFunctional_mem_of_mem_adjoin σ B (by rintro _ (rfl | rfl); exacts [hy, hz]) hx
  obtain ⟨hfi, c, hc, hc0, hcf⟩ := hint f hf
  refine hEvalConv _ ?_ ⟨mapSeriesToComplex σ c, hyMem c hc,
    fun h0 => hc0 (applyCoeffFunctional_injective σ (h0.trans (map_zero _).symm)), by rw [← map_mul]; exact hAdjoinMem5 _ hcf⟩
  exact IsIntegral.map_of_comp_eq
    (RingHom.codRestrict ((mapSeriesToComplex σ).comp (Algebra.adjoin E {y}).val.toRingHom) B (fun x => hyMem x.1 x.2))
    (mapSeriesToComplex σ) (by ext x; rfl) hfi

private lemma algHom_eq_on_adjoin_of_eq_on_generators (σ : E →+* ℂ) (B : Subalgebra ℂ ℂ⸨X⸩) (e e' : B →ₐ[ℂ] ℂ) {S : Set E⸨X⸩}
    (hmem : ∀ f ∈ Algebra.adjoin E S, mapSeriesToComplex σ f ∈ B)
    (hS : ∀ (x : E⸨X⸩) (hx : x ∈ S), e ⟨mapSeriesToComplex σ x, hmem x (Algebra.subset_adjoin hx)⟩ =
      e' ⟨mapSeriesToComplex σ x, hmem x (Algebra.subset_adjoin hx)⟩)
    {f : E⸨X⸩} (hf : f ∈ Algebra.adjoin E S) : e ⟨mapSeriesToComplex σ f, hmem f hf⟩ = e' ⟨mapSeriesToComplex σ f, hmem f hf⟩ := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap r =>
    have hr : (⟨mapSeriesToComplex σ (algebraMap E E⸨X⸩ r), hmem _ (Subalgebra.algebraMap_mem _ r)⟩ : B) =
        algebraMap ℂ B (σ r) := Subtype.ext (applyCoeffFunctional_algebraMap σ r)
    rw [hr, AlgHom.commutes, AlgHom.commutes]
  | add x x' hx hx' ihx ihy2 =>
    have hsum : (⟨mapSeriesToComplex σ (x + x'), hmem _ (add_mem hx hx')⟩ : B) =
        ⟨mapSeriesToComplex σ x, hmem x hx⟩ + ⟨mapSeriesToComplex σ x', hmem x' hx'⟩ := Subtype.ext (map_add _ _ _)
    rw [hsum, map_add, map_add, ihx, ihy2]
  | mul x x' hx hx' ihx ihy2 =>
    have hProdBound : (⟨mapSeriesToComplex σ (x * x'), hmem _ (mul_mem hx hx')⟩ : B) =
        ⟨mapSeriesToComplex σ x, hmem x hx⟩ * ⟨mapSeriesToComplex σ x', hmem x' hx'⟩ := Subtype.ext (map_mul _ _ _)
    rw [hProdBound, map_mul, map_mul, ihx, ihy2]

private lemma map_mul_pow_mem_of_span_prod_derivative {F : Type} [Field F] [Algebra F E] {A : Subalgebra F F⸨X⸩} (σ : E →+* ℂ)
    (B : Subalgebra ℂ ℂ⸨X⸩) (hderiv : ∀ f ∈ B, LaurentSeries.derivative ℂ f ∈ B) (ι : A →ₐ[F] E⸨X⸩)
    (hι : ∀ a : A, mapSeriesToComplex σ (ι a) ∈ B) (Ψ : F⸨X⸩ →+* E⸨X⸩) (J : E⸨X⸩) (hΨ : ∀ a : A, Ψ a.1 = ι a)
    (hchain : ∀ f, LaurentSeries.derivative E (Ψ f) = Ψ (LaurentSeries.derivative F f) * J) (m : ℕ)
    {η : F⸨X⸩} (hη : η ∈ Submodule.span A (Set.range fun a : Fin m → A => ∏ i, LaurentSeries.derivative F (a i).1)) :
    mapSeriesToComplex σ (Ψ η * J ^ m) ∈ B := by
  induction hη using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    have hIndexJ : J ^ m = ∏ _i : Fin m, J := by simp
    rw [map_prod, hIndexJ, ← Finset.prod_mul_distrib, map_prod]
    refine prod_mem fun i _ => ?_
    rw [← hchain, hΨ, ← derivative_applyCoeffFunctional]
    exact hderiv _ (hι _)
  | zero => simp
  | add x x' _ _ hx hx' =>
    rw [map_add, add_mul, map_add]
    exact B.add_mem hx hx'
  | smul r x _ hx =>
    have hSmulCompat : Ψ (r • x) * J ^ m = ι r * (Ψ x * J ^ m) := by
      rw [Subalgebra.smul_def, smul_eq_mul, map_mul, hΨ, mul_assoc]
    rw [hSmulCompat, map_mul]
    exact B.mul_mem (hι r) hx

private lemma norm_le_fifty_pow_of_enorm_rpow_bound {c : ℂ} {m : ℕ} (hm : 0 < m)
    (h : ‖c‖ₑ ^ (2 / m : ℝ) * ENNReal.ofReal ((1 / 50 : ℝ) ^ 2) ≤ 1) : ‖c‖ ≤ 50 ^ m := by
  by_contra hle
  have hlt := not_le.mp hle
  have hpos : (0 : ℝ) < 2 / m := by positivity
  have hHalfBound : (m : ℝ) * (2 / m) = 2 := by field_simp
  have key : (2500 : ℝ) < ‖c‖ ^ (2 / m : ℝ) := by
    have hlt' := Real.rpow_lt_rpow (by positivity) hlt hpos
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), hHalfBound] at hlt'
    norm_num at hlt'
    exact hlt'
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hpos.le,
    ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_one] at h
  norm_num at h
  linarith

theorem arch_bound_from_model : ArchBoundFromModel := by
  intro pull convergent momentData hMoment3 F E _ _ _ g m A σ ι μ η hg hm hData3 hdisc hLabelBound hMass
  obtain ⟨Ψ, J, y, z, hΨ, hchain, hVal2, hNondeg⟩ := pull F E g A (InfinitePlace.mk σ).1 ι μ hg hData3 hdisc
  obtain ⟨B, ev, hConvAux, hEvalConv, hB⟩ := convergent
  obtain ⟨φ, a, b, hb, hrel, hMass⟩ := hMass
  have hProfile : IsPlaneModelPair (Algebra.adjoin E (Set.range ι)) {x | ‖σ x‖ ≤ 1} (2 * g) y z := by
    have hWitness : {x | (InfinitePlace.mk σ).1 x ≤ 1} = {x | ‖σ x‖ ≤ 1} := by
      ext x
      exact Iff.of_eq (congrArg (· ≤ (1 : ℝ)) (InfinitePlace.apply σ x))
    exact hWitness ▸ hNondeg
  have hR : ∀ f ∈ Algebra.adjoin E (Set.range ι), mapSeriesToComplex σ f ∈ B :=
    fun f hf => applyCoeffFunctional_mem_of_planeModelPair σ B hConvAux hEvalConv hProfile hf
  have hι : ∀ x : A, mapSeriesToComplex σ (ι x) ∈ B := fun x => hR _ (Algebra.subset_adjoin ⟨x, rfl⟩)
  have hderiv : ∀ f ∈ B, LaurentSeries.derivative ℂ f ∈ B := by
    intro f hf
    obtain ⟨f', hf', -⟩ := (hB ⟨f, hf⟩).2.1
    exact hf' ▸ f'.2
  let χ : ℂ → A →+* ℂ := fun s =>
    (ev s : B →+* ℂ).comp (RingHom.codRestrict ((mapSeriesToComplex σ).comp (ι : A →+* E⸨X⸩)) B hι)
  have hχ : ∀ s x, χ s x = ev s ⟨mapSeriesToComplex σ (ι x), hι x⟩ := fun _ _ => rfl
  have hChiSpec6 : ∀ s, (χ s).comp (algebraMap F A) = σ.comp (algebraMap F E) := by
    intro s
    ext c
    have : (⟨mapSeriesToComplex σ (ι (algebraMap F A c)), hι _⟩ : B) = algebraMap ℂ B (σ (algebraMap F E c)) := by
      apply Subtype.ext
      change mapSeriesToComplex σ (ι (algebraMap F A c)) = algebraMap ℂ ℂ⸨X⸩ (σ (algebraMap F E c))
      rw [AlgHom.commutes, algebraMap_laurent_eq_comp, applyCoeffFunctional_algebraMap]
    show ev s ⟨mapSeriesToComplex σ (ι (algebraMap F A c)), hι _⟩ = σ (algebraMap F E c)
    rw [this, AlgHom.commutes]
    rfl
  set U : Set ℂ := ball (0 : ℂ) (1 / 50) \ {0} with hU
  have hUopen : IsOpen U := isOpen_ball.sdiff isClosed_singleton
  have hUSub : U ⊆ ball (0 : ℂ) 1 \ {0} :=
    Set.sdiff_subset_sdiff_left (ball_subset_ball (by norm_num))
  have hinj : ∀ s ∈ U, ∀ s' ∈ U, χ s = χ s' → s = s' := by
    intro s hs s' hs' hss
    have hAgree : ∀ f (hf : f ∈ Algebra.adjoin E (Set.range ι)),
        ev s ⟨mapSeriesToComplex σ f, hR f hf⟩ = ev s' ⟨mapSeriesToComplex σ f, hR f hf⟩ := by
      intro f hf
      refine algHom_eq_on_adjoin_of_eq_on_generators σ B (ev s) (ev s') hR ?_ hf
      rintro _ ⟨x, rfl⟩
      exact (hχ s x).symm.trans ((congrArg (fun χ' : A →+* ℂ => χ' x) hss).trans (hχ s' x))
    refine momentData (2 * g) (mapSeriesToComplex σ y) (mapSeriesToComplex σ z) s s' (ev s ⟨_, hR y hProfile.1⟩)
      (ev s ⟨_, hR z hProfile.2.1⟩) (isMonicPole_applyCoeffFunctional σ hProfile.2.2.1) (isMonicPole_applyCoeffFunctional σ hProfile.2.2.2.1)
      (fun n => hProfile.2.2.2.2.1 n) (fun n => hProfile.2.2.2.2.2.1 n) ?_
    intro t ht
    rcases ht with rfl | rfl
    · exact ⟨hs, (hB ⟨_, hR y hProfile.1⟩).1 t (hUSub hs), (hB ⟨_, hR z hProfile.2.1⟩).1 t (hUSub hs)⟩
    · refine ⟨hs', ?_, ?_⟩
      · rw [hAgree y hProfile.1]
        exact (hB ⟨_, hR y hProfile.1⟩).1 t (hUSub hs')
      · rw [hAgree z hProfile.2.1]
        exact (hB ⟨_, hR z hProfile.2.1⟩).1 t (hUSub hs')
  obtain ⟨φ', hPhiSpec14, hHasDeriv3⟩ := (hB ⟨mapSeriesToComplex σ (ι φ), hι φ⟩).2.1
  set ϕ : ℂ → ℂ := fun s => χ s φ with hϕ
  have hDerivEval5 : ∀ s ∈ ball (0 : ℂ) 1 \ {0}, deriv ϕ s = ev s φ' := fun s hs => (hHasDeriv3 s hs).deriv
  have hH : mapSeriesToComplex σ (Ψ η * J ^ m) ∈ B :=
    map_mul_pow_mem_of_span_prod_derivative σ B hderiv ι hι Ψ J hΨ hchain m hLabelBound.2
  let H : B := ⟨_, hH⟩
  have hCrossMul : (⟨mapSeriesToComplex σ (ι b), hι b⟩ : B) * H = ⟨mapSeriesToComplex σ (ι a), hι a⟩ * φ' ^ m := by
    have hProdBound : Ψ b.1 * (Ψ η * J ^ m) = Ψ a.1 * (Ψ (LaurentSeries.derivative F φ.1) * J) ^ m := by
      rw [← mul_assoc, ← map_mul, hrel, map_mul, map_pow, mul_pow, mul_assoc]
    apply Subtype.ext
    change mapSeriesToComplex σ (ι b) * mapSeriesToComplex σ (Ψ η * J ^ m) = mapSeriesToComplex σ (ι a) * (φ' : ℂ⸨X⸩) ^ m
    rw [hPhiSpec14, ← hΨ a, ← hΨ b, derivative_applyCoeffFunctional, ← hΨ φ, hchain, ← map_pow, ← map_mul, ← map_mul, hProdBound]
  have hbBound : (⟨mapSeriesToComplex σ (ι b), hι b⟩ : B) ≠ 0 := by
    intro h0
    have h1 : ι b = 0 := applyCoeffFunctional_injective σ ((congrArg Subtype.val h0).trans (map_zero _).symm)
    have h2 := (hdisc.2.1 b).2
    rw [h1, HahnSeries.leadingCoeff_zero] at h2
    have h3 : μ ^ (b : F⸨X⸩).order = 0 ∨ b = 0 := by simpa using h2.symm
    exact hb (h3.resolve_left (zpow_ne_zero _ hdisc.1))
  have hDataZ := (hB ⟨mapSeriesToComplex σ (ι b), hι b⟩).2.2.1 hbBound
  obtain ⟨hLowerCoeffsZero, hHNonneg⟩ := hVal2 m η hLabelBound.1
  have hFunctionAux := (hB H).2.2.2 (fun n hn => show σ _ = 0 by rw [hLowerCoeffsZero n hn, map_zero])
  let G : ℂ → ENNReal := fun s => ‖χ s a / χ s b‖ₑ ^ (2 / m : ℝ)
  let h : ℂ → ℂ := Function.update (fun s => ev s H) 0 ((H : ℂ⸨X⸩).coeff 0)
  have hPoint4 : ∀ s ∈ U, s ∉ {s | s ∈ ball (0 : ℂ) 1 \ {0} ∧ ev s ⟨mapSeriesToComplex σ (ι b), hι b⟩ = 0} →
      ‖h s‖ₑ ^ (2 / m : ℝ) = G s * ‖deriv ϕ s‖ₑ ^ 2 := by
    intro s hs hSizeRelation
    have hNonneg6 : ev s ⟨mapSeriesToComplex σ (ι b), hι b⟩ ≠ 0 := fun h0 => hSizeRelation ⟨hUSub hs, h0⟩
    have hEvalIdentity2 := congrArg (ev s) hCrossMul
    simp only [map_mul, map_pow] at hEvalIdentity2
    have hHs : ev s H = ev s ⟨mapSeriesToComplex σ (ι a), hι a⟩ / ev s ⟨mapSeriesToComplex σ (ι b), hι b⟩ * (ev s φ') ^ m := by
      rw [div_mul_eq_mul_div, eq_div_iff hNonneg6, mul_comm]
      exact hEvalIdentity2
    have hHalfBound : (m : ℝ) * (2 / m) = 2 := by field_simp
    simp only [h, G, Function.update_of_ne (show s ≠ 0 from hs.2), hHs, hDerivEval5 s (hUSub hs)]
    rw [enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), enorm_pow, ← ENNReal.rpow_natCast,
      ← ENNReal.rpow_mul, hHalfBound, ENNReal.rpow_two]
    rfl
  have hPhiDiff2 : DifferentiableOn ℂ ϕ U :=
    fun s hs => (hHasDeriv3 s (hUSub hs)).differentiableAt.differentiableWithinAt
  have hAEMeasurable : AEMeasurable G (volume.restrict U) := by
    have hcont : ∀ x : A, ContinuousOn (fun s => χ s x) U := fun x s hs =>
      ((hB ⟨_, hι x⟩).2.1.choose_spec.2 s (hUSub hs)).continuousAt.continuousWithinAt
    exact (((hcont a).aemeasurable hUopen.measurableSet).div
      ((hcont b).aemeasurable hUopen.measurableSet)).enorm.pow_const _
  have hsum : ∀ T, ∑' s : {s // s ∈ U ∧ ϕ s = T}, G s ≤
      ∑' x : {x : A →+* ℂ // x.comp (algebraMap F A) = σ.comp (algebraMap F E) ∧ x φ = T},
        ‖x.1 a / x.1 b‖ₑ ^ (2 / m : ℝ) := by
    intro T
    have hInjective : Function.Injective (fun s : {s // s ∈ U ∧ ϕ s = T} =>
        (⟨χ s.1, hChiSpec6 s.1, s.2.2⟩ :
          {x : A →+* ℂ // x.comp (algebraMap F A) = σ.comp (algebraMap F E) ∧ x φ = T})) :=
      fun s s' hss => Subtype.ext (hinj s.1 s.2.1 s'.1 s'.2.1 (congrArg Subtype.val hss))
    exact ENNReal.tsum_comp_le_tsum_of_injective hInjective (fun x => ‖x.1 a / x.1 b‖ₑ ^ (2 / m : ℝ))
  have hStepLe2 : ∫⁻ s in U, G s * ‖deriv ϕ s‖ₑ ^ 2 ≤ 1 :=
    (hMoment3.2 ϕ G U hUopen hPhiDiff2 hAEMeasurable).trans ((lintegral_mono hsum).trans hMass)
  have hIntegralZero := hMoment3.1 h (1 / 50) (2 / m) (by norm_num) (by positivity)
    (hFunctionAux.mono (ball_subset_ball (by norm_num)))
  have hae : U =ᵐ[volume] ball (0 : ℂ) (1 / 50) := sdiff_null_ae_eq_self (measure_singleton 0)
  have hball : ∫⁻ s in ball (0 : ℂ) (1 / 50), ‖h s‖ₑ ^ (2 / m : ℝ) = ∫⁻ s in U, G s * ‖deriv ϕ s‖ₑ ^ 2 := by
    rw [← setLIntegral_congr hae]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem hUopen.measurableSet, ae_restrict_of_ae (hDataZ.ae_notMem volume)] with s hs hSizeRelation
    exact hPoint4 s hs hSizeRelation
  have h0 : h 0 = σ (μ ^ m * algebraMap F E (η.coeff 0)) := by
    simp only [h, Function.update_self]
    exact congrArg σ hHNonneg
  rw [hball, h0] at hIntegralZero
  exact norm_le_fifty_pow_of_enorm_rpow_bound hm (hIntegralZero.trans hStepLe2)

end ArithmeticCore.MilnorWood2.Approximation3
