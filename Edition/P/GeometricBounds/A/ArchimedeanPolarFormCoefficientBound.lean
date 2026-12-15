/- Reading edition
Combines convergence, local injectivity of a plane model, denominator clearing and area
mean estimates to bound the scaled constant coefficient of a unit mass polar form by 50ᵐ.
-/

import P.GeometricBounds.D.DifferentialHeightReductionFramework

noncomputable section

open NumberField MeasureTheory Metric
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.StepBounds.LocalGermData
open Genus2 (IsMonicPole SupportedIn)
open Approximation3 (IsGenusGapAlgebra IsPlaneModelPair AuxiliaryBounds3 ConvergentLaurentAlgebra PlaneModelInjectiveNearZero AreaMeanValueInequalities)

variable {E : Type} [Field E]

private def mapLaurentSeries4 (σ : E →+* ℂ) : E⸨X⸩ →+* ℂ⸨X⸩ where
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

private lemma coeff_map_laurent_series2 (σ : E →+* ℂ) (f : E⸨X⸩) (n : ℤ) : (mapLaurentSeries4 σ f).coeff n = σ (f.coeff n) := rfl

private lemma map_laurent_series_injective2 (σ : E →+* ℂ) : Function.Injective (mapLaurentSeries4 σ) := by
  intro f f' h
  ext n
  exact σ.injective (by simpa [coeff_map_laurent_series2] using congrArg (fun x : ℂ⸨X⸩ => x.coeff n) h)

private lemma map_laurent_series_algebra_map (σ : E →+* ℂ) (e : E) :
    mapLaurentSeries4 σ (algebraMap E E⸨X⸩ e) = algebraMap ℂ ℂ⸨X⸩ (σ e) := by
  rw [LaurentSeries.algebraMap_apply, LaurentSeries.algebraMap_apply]
  ext n
  by_cases h : n = 0 <;> simp [h, HahnSeries.C_apply, coeff_map_laurent_series2]

private lemma algebra_map_laurent_series_tower {F : Type} [Field F] [Algebra F E] (c : F) :
    algebraMap F E⸨X⸩ c = algebraMap E E⸨X⸩ (algebraMap F E c) := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C,
    LaurentSeries.algebraMap_apply]

private lemma derivative_map_laurent_series (σ : E →+* ℂ) (f : E⸨X⸩) :
    LaurentSeries.derivative ℂ (mapLaurentSeries4 σ f) = mapLaurentSeries4 σ (LaurentSeries.derivative E f) := by
  ext n
  simp [LaurentSeries.derivative_apply, coeff_map_laurent_series2]

private lemma is_monic_pole_map (σ : E →+* ℂ) {k : ℕ} {y : E⸨X⸩} (hy : IsMonicPole k y) : IsMonicPole k (mapLaurentSeries4 σ y) :=
  ⟨by simp [coeff_map_laurent_series2, hy.1], fun n hn => by simp [coeff_map_laurent_series2, hy.2 n hn]⟩

private lemma map_mem_of_mem_adjoin2 (σ : E →+* ℂ) (B : Subalgebra ℂ ℂ⸨X⸩) {S : Set E⸨X⸩}
    (hS : ∀ x ∈ S, mapLaurentSeries4 σ x ∈ B) {f : E⸨X⸩} (hf : f ∈ Algebra.adjoin E S) : mapLaurentSeries4 σ f ∈ B := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap e => rw [map_laurent_series_algebra_map]; exact B.algebraMap_mem _
  | add x x' _ _ hx hx' => rw [map_add]; exact B.add_mem hx hx'
  | mul x x' _ _ hx hx' => rw [map_mul]; exact B.mul_mem hx hx'

private lemma map_mem_of_plane_model_pair (σ : E →+* ℂ) (B : Subalgebra ℂ ℂ⸨X⸩)
    (hConvAux : ∀ f, SupportedIn {a | ‖a‖ ≤ 1} f → f ∈ B)
    (hEvalConv : ∀ f, IsIntegral B f → (∃ c ∈ B, c ≠ 0 ∧ c * f ∈ B) → f ∈ B)
    {R : Subalgebra E E⸨X⸩} {k : ℕ} {y z : E⸨X⸩} (hp : IsPlaneModelPair R {a | ‖σ a‖ ≤ 1} k y z) {f : E⸨X⸩}
    (hf : f ∈ R) : mapLaurentSeries4 σ f ∈ B := by
  obtain ⟨-, -, -, -, hyAux8, hzMem3, hint⟩ := hp
  have hy : mapLaurentSeries4 σ y ∈ B := hConvAux _ fun n => hyAux8 n
  have hz : mapLaurentSeries4 σ z ∈ B := hConvAux _ fun n => hzMem3 n
  have hyMem : ∀ x ∈ Algebra.adjoin E {y}, mapLaurentSeries4 σ x ∈ B := fun x hx =>
    map_mem_of_mem_adjoin2 σ B (fun x' hx' => by rw [Set.mem_singleton_iff.mp hx']; exact hy) hx
  have hAdjoinMem5 : ∀ x ∈ Algebra.adjoin E {y, z}, mapLaurentSeries4 σ x ∈ B := fun x hx =>
    map_mem_of_mem_adjoin2 σ B (by rintro _ (rfl | rfl); exacts [hy, hz]) hx
  obtain ⟨hfi, c, hc, hc0, hcf⟩ := hint f hf
  refine hEvalConv _ ?_ ⟨mapLaurentSeries4 σ c, hyMem c hc,
    fun h0 => hc0 (map_laurent_series_injective2 σ (h0.trans (map_zero _).symm)), by rw [← map_mul]; exact hAdjoinMem5 _ hcf⟩
  exact IsIntegral.map_of_comp_eq
    (RingHom.codRestrict ((mapLaurentSeries4 σ).comp (Algebra.adjoin E {y}).val.toRingHom) B (fun x => hyMem x.1 x.2))
    (mapLaurentSeries4 σ) (by ext x; rfl) hfi

private lemma eval_eq_on_mapped_adjoin (σ : E →+* ℂ) (B : Subalgebra ℂ ℂ⸨X⸩) (e e' : B →ₐ[ℂ] ℂ) {S : Set E⸨X⸩}
    (hmem : ∀ f ∈ Algebra.adjoin E S, mapLaurentSeries4 σ f ∈ B)
    (hS : ∀ (x : E⸨X⸩) (hx : x ∈ S), e ⟨mapLaurentSeries4 σ x, hmem x (Algebra.subset_adjoin hx)⟩ =
      e' ⟨mapLaurentSeries4 σ x, hmem x (Algebra.subset_adjoin hx)⟩)
    {f : E⸨X⸩} (hf : f ∈ Algebra.adjoin E S) : e ⟨mapLaurentSeries4 σ f, hmem f hf⟩ = e' ⟨mapLaurentSeries4 σ f, hmem f hf⟩ := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap r =>
    have hr : (⟨mapLaurentSeries4 σ (algebraMap E E⸨X⸩ r), hmem _ (Subalgebra.algebraMap_mem _ r)⟩ : B) =
        algebraMap ℂ B (σ r) := Subtype.ext (map_laurent_series_algebra_map σ r)
    rw [hr, AlgHom.commutes, AlgHom.commutes]
  | add x x' hx hx' ihx ihy2 =>
    have hsum : (⟨mapLaurentSeries4 σ (x + x'), hmem _ (add_mem hx hx')⟩ : B) =
        ⟨mapLaurentSeries4 σ x, hmem x hx⟩ + ⟨mapLaurentSeries4 σ x', hmem x' hx'⟩ := Subtype.ext (map_add _ _ _)
    rw [hsum, map_add, map_add, ihx, ihy2]
  | mul x x' hx hx' ihx ihy2 =>
    have hProdBound : (⟨mapLaurentSeries4 σ (x * x'), hmem _ (mul_mem hx hx')⟩ : B) =
        ⟨mapLaurentSeries4 σ x, hmem x hx⟩ * ⟨mapLaurentSeries4 σ x', hmem x' hx'⟩ := Subtype.ext (map_mul _ _ _)
    rw [hProdBound, map_mul, map_mul, ihx, ihy2]

private lemma map_mul_pow_mem_of_mem_derivative_span {F : Type} [Field F] [Algebra F E] {A : Subalgebra F F⸨X⸩} (σ : E →+* ℂ)
    (B : Subalgebra ℂ ℂ⸨X⸩) (hderiv : ∀ f ∈ B, LaurentSeries.derivative ℂ f ∈ B) (ι : A →ₐ[F] E⸨X⸩)
    (hR : ∀ f ∈ Algebra.adjoin E (Set.range ι), mapLaurentSeries4 σ f ∈ B) (Ψ : F⸨X⸩ →+* E⸨X⸩) (J : E⸨X⸩)
    (hΨ : ∀ a : A, Ψ a.1 = ι a)
    (hchain : ∀ f, LaurentSeries.derivative E (Ψ f) = Ψ (LaurentSeries.derivative F f) * J) (m : ℕ) {x : E⸨X⸩}
    (hx : x ∈ Submodule.span (Algebra.adjoin E (Set.range ι))
      (Set.range fun a : Fin m → A => ∏ i, Ψ (LaurentSeries.derivative F (a i).1))) :
    mapLaurentSeries4 σ (x * J ^ m) ∈ B := by
  have hι : ∀ a : A, mapLaurentSeries4 σ (ι a) ∈ B := fun a => hR _ (Algebra.subset_adjoin ⟨a, rfl⟩)
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    have hIndexJ : J ^ m = ∏ _i : Fin m, J := by simp
    rw [hIndexJ, ← Finset.prod_mul_distrib, map_prod]
    refine prod_mem fun i _ => ?_
    rw [← hchain, hΨ, ← derivative_map_laurent_series]
    exact hderiv _ (hι _)
  | zero => simp
  | add x x' _ _ hx hx' =>
    rw [add_mul, map_add]
    exact B.add_mem hx hx'
  | smul r x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul, mul_assoc, map_mul]
    exact B.mul_mem (hR r r.2) hx

private lemma coeff_of_power_series_eq_zero_of_neg (p : PowerSeries ℂ) {n : ℤ} (hn : n < 0) :
    (HahnSeries.ofPowerSeries ℤ ℂ p).coeff n = 0 := by
  have := PowerSeries.coeff_coe (f := p) n
  rw [ite_eq_left hn] at this
  exact this

private lemma coeff_zero_of_power_series3 (p : PowerSeries ℂ) :
    (HahnSeries.ofPowerSeries ℤ ℂ p).coeff 0 = PowerSeries.constantCoeff p := by
  have := LaurentSeries.coeff_coe_powerSeries p 0
  simpa using this

private lemma of_power_series_mk_coeff_eq (x : ℂ⸨X⸩) (hx : ∀ n < 0, x.coeff n = 0) :
    HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.mk fun k => x.coeff k) = x := by
  ext n
  have := PowerSeries.coeff_coe (f := PowerSeries.mk fun k : ℕ => x.coeff k) n
  refine this.trans ?_
  split_ifs with hn
  · exact (hx n hn).symm
  · rw [PowerSeries.coeff_mk, Int.natAbs_of_nonneg (not_lt.mp hn)]

private lemma coeff_single_one_pow_mul (k : ℕ) (f : ℂ⸨X⸩) (n : ℤ) :
    (HahnSeries.single (1 : ℤ) (1 : ℂ) ^ k * f).coeff n = f.coeff (n - k) := by
  rw [HahnSeries.single_pow, HahnSeries.coeff_single_mul, one_pow, one_mul, nsmul_one]

private lemma coeff_algebra_map2 (r : ℂ) (n : ℤ) : (algebraMap ℂ ℂ⸨X⸩ r).coeff n = if n = 0 then r else 0 := by
  rw [LaurentSeries.algebraMap_apply, HahnSeries.C_apply, HahnSeries.coeff_single]
  by_cases hn : n = 0 <;> simp [hn]

private lemma has_sum_single_one2 (s : ℂ) :
    HasSum (fun n : ℤ => (HahnSeries.single (1 : ℤ) (1 : ℂ)).coeff n * s ^ n) s := by
  have h : (fun n : ℤ => (HahnSeries.single (1 : ℤ) (1 : ℂ)).coeff n * s ^ n) = fun n => if n = 1 then s else 0 := by
    ext n
    rw [HahnSeries.coeff_single]
    split_ifs with hn <;> simp [hn]
  rw [h]
  exact hasSum_ite_eq 1 s

private lemma norm_sum_ge_of_small_argument {c : ℤ → ℂ} {s w : ℂ} (hneg : ∀ n < 0, c n = 0) (h0 : c 0 = 1)
    (hle : ∀ n, ‖c n‖ ≤ 1) (hs : ‖s‖ < 1 / 50) (hw : HasSum (fun n => c n * s ^ n) w) : 48 / 49 ≤ ‖w‖ := by
  set r := ‖s‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  have hr1 : r < 1 := by linarith
  have hg : HasSum (fun n : ℤ => if 0 < n then r ^ n else 0) (r * (1 - r)⁻¹) := by
    have hGeom2 := (hasSum_geometric_of_lt_one hr0 hr1).mul_left r
    have hinj : Function.Injective (fun k : ℕ => (k : ℤ) + 1) := fun a b h => by simpa using h
    rw [← hinj.hasSum_iff]
    · convert hGeom2 using 1
      ext k
      simp only [Function.comp_apply]
      rw [ite_eq_left (by omega), ← Nat.cast_succ, zpow_natCast, pow_succ, mul_comm]
    · intro n hn
      rw [ite_eq_right]
      intro hpos
      exact hn ⟨(n - 1).toNat, by simp only; omega⟩
  have hdiff : HasSum (fun n => c n * s ^ n - if n = 0 then 1 else 0) (w - 1) := hw.sub (hasSum_ite_eq 0 1)
  have hbound := hdiff.norm_le_of_bounded hg fun n => by
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · rw [hneg n hn, ite_eq_right hn.ne, ite_eq_right (not_lt.mpr hn.le)]
      simp
    · simp [h0]
    · rw [ite_eq_right hn.ne', sub_zero, ite_eq_left hn, norm_mul, norm_zpow]
      exact mul_le_of_le_one_left (zpow_nonneg hr0 _) (hle n)
  have hq : r * (1 - r)⁻¹ ≤ 1 / 49 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]
    linarith
  have h1 := norm_sub_norm_le (1 : ℂ) w
  rw [norm_sub_rev] at h1
  norm_num at h1
  linarith

private lemma norm_le_pow_of_area_bound {c : ℂ} {m : ℕ} (hm : 0 < m)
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

theorem infinite_polar_bound_from_plane_model : InfinitePolarBoundFromPlaneModel := by
  intro pull convergent momentData hMoment3 clear F E _ _ _ g n m A periodPoints2 σ ι μ η hg hm hData3 hdisc mem_closure_int hMass
  have hWitness : ∀ x, (InfinitePlace.mk σ).1 x = ‖σ x‖ := fun x => InfinitePlace.apply σ x
  obtain ⟨hDiscStep, y, c, N, hClearBound, hyAux8, hc, hEvalFamily⟩ := clear F E g n m A periodPoints2 (InfinitePlace.mk σ).1 ι μ η hdisc mem_closure_int
  obtain ⟨Ψ, J, y₀, z₀, hΨ, hchain, hVal2, hNondeg⟩ := pull F E g A (InfinitePlace.mk σ).1 ι μ hg hData3 hDiscStep
  obtain ⟨B, ev, hConvAux, hEvalConv, hB⟩ := convergent
  obtain ⟨φ, a, b, hb, hrel, hMass⟩ := hMass
  have hProfile : IsPlaneModelPair (Algebra.adjoin E (Set.range ι)) {x | ‖σ x‖ ≤ 1} (2 * g) y₀ z₀ := by
    have hLevelSet : {x | (InfinitePlace.mk σ).1 x ≤ 1} = {x | ‖σ x‖ ≤ 1} := by
      ext x
      exact Iff.of_eq (congrArg (· ≤ (1 : ℝ)) (hWitness x))
    exact hLevelSet ▸ hNondeg
  have hR : ∀ f ∈ Algebra.adjoin E (Set.range ι), mapLaurentSeries4 σ f ∈ B :=
    fun f hf => map_mem_of_plane_model_pair σ B hConvAux hEvalConv hProfile hf
  have hι : ∀ x : A, mapLaurentSeries4 σ (ι x) ∈ B := fun x => hR _ (Algebra.subset_adjoin ⟨x, rfl⟩)
  have hderiv : ∀ f ∈ B, LaurentSeries.derivative ℂ f ∈ B := by
    intro f hf
    obtain ⟨f', hf', -⟩ := (hB ⟨f, hf⟩).2.1
    exact hf' ▸ f'.2
  let χ : ℂ → A →+* ℂ := fun s =>
    (ev s : B →+* ℂ).comp (RingHom.codRestrict ((mapLaurentSeries4 σ).comp (ι : A →+* E⸨X⸩)) B hι)
  have hχ : ∀ s x, χ s x = ev s ⟨mapLaurentSeries4 σ (ι x), hι x⟩ := fun _ _ => rfl
  have hChiSpec6 : ∀ s, (χ s).comp (algebraMap F A) = σ.comp (algebraMap F E) := by
    intro s
    ext c
    have : (⟨mapLaurentSeries4 σ (ι (algebraMap F A c)), hι _⟩ : B) = algebraMap ℂ B (σ (algebraMap F E c)) := by
      apply Subtype.ext
      change mapLaurentSeries4 σ (ι (algebraMap F A c)) = algebraMap ℂ ℂ⸨X⸩ (σ (algebraMap F E c))
      rw [AlgHom.commutes, algebra_map_laurent_series_tower, map_laurent_series_algebra_map]
    show ev s ⟨mapLaurentSeries4 σ (ι (algebraMap F A c)), hι _⟩ = σ (algebraMap F E c)
    rw [this, AlgHom.commutes]
    rfl
  set U : Set ℂ := ball (0 : ℂ) (1 / 50) \ {0} with hU
  have hUopen : IsOpen U := isOpen_ball.sdiff isClosed_singleton
  have hUSub : U ⊆ ball (0 : ℂ) 1 \ {0} :=
    Set.sdiff_subset_sdiff_left (ball_subset_ball (by norm_num))
  have hinj : ∀ s ∈ U, ∀ s' ∈ U, χ s = χ s' → s = s' := by
    intro s hs s' hs' hss
    have hAgree : ∀ f (hf : f ∈ Algebra.adjoin E (Set.range ι)),
        ev s ⟨mapLaurentSeries4 σ f, hR f hf⟩ = ev s' ⟨mapLaurentSeries4 σ f, hR f hf⟩ := by
      intro f hf
      refine eval_eq_on_mapped_adjoin σ B (ev s) (ev s') hR ?_ hf
      rintro _ ⟨x, rfl⟩
      exact (hχ s x).symm.trans ((congrArg (fun χ' : A →+* ℂ => χ' x) hss).trans (hχ s' x))
    refine momentData (2 * g) (mapLaurentSeries4 σ y₀) (mapLaurentSeries4 σ z₀) s s' (ev s ⟨_, hR y₀ hProfile.1⟩)
      (ev s ⟨_, hR z₀ hProfile.2.1⟩) (is_monic_pole_map σ hProfile.2.2.1) (is_monic_pole_map σ hProfile.2.2.2.1)
      (fun n => hProfile.2.2.2.2.1 n) (fun n => hProfile.2.2.2.2.2.1 n) ?_
    intro t ht
    rcases ht with rfl | rfl
    · exact ⟨hs, (hB ⟨_, hR y₀ hProfile.1⟩).1 t (hUSub hs), (hB ⟨_, hR z₀ hProfile.2.1⟩).1 t (hUSub hs)⟩
    · refine ⟨hs', ?_, ?_⟩
      · rw [hAgree y₀ hProfile.1]
        exact (hB ⟨_, hR y₀ hProfile.1⟩).1 t (hUSub hs')
      · rw [hAgree z₀ hProfile.2.1]
        exact (hB ⟨_, hR z₀ hProfile.2.1⟩).1 t (hUSub hs')
  obtain ⟨φ', hPhiSpec14, hHasDeriv3⟩ := (hB ⟨mapLaurentSeries4 σ (ι φ), hι φ⟩).2.1
  set ϕ : ℂ → ℂ := fun s => χ s φ with hϕ
  have hDerivEval5 : ∀ s ∈ ball (0 : ℂ) 1 \ {0}, deriv ϕ s = ev s φ' := fun s hs => (hHasDeriv3 s hs).deriv
  set Hc : ℂ⸨X⸩ := mapLaurentSeries4 σ (Ψ η * J ^ m) with hHEstimate
  obtain ⟨hLowerCoeffsZero, hHNonneg⟩ := hVal2 m η mem_closure_int.1
  have hNegCoeffZero : ∀ k < 0, Hc.coeff k = 0 := fun k hk => by
    rw [hHEstimate, coeff_map_laurent_series2, hLowerCoeffsZero k hk, map_zero]
  have hMulAux6 : mapLaurentSeries4 σ (ι b) * Hc = mapLaurentSeries4 σ (ι a) * (φ' : ℂ⸨X⸩) ^ m := by
    have hProdBound : Ψ b.1 * (Ψ η * J ^ m) = Ψ a.1 * (Ψ (LaurentSeries.derivative F φ.1) * J) ^ m := by
      rw [← mul_assoc, ← map_mul, hrel, map_mul, map_pow, mul_pow, mul_assoc]
    rw [hHEstimate, hPhiSpec14, ← hΨ a, ← hΨ b, derivative_map_laurent_series, ← hΨ φ, hchain, ← map_pow, ← map_mul, ← map_mul, hProdBound]
  set HasBoundedAlgCoords : ℂ⸨X⸩ := HahnSeries.single (1 : ℤ) (1 : ℂ) with hXs
  have hX : HasBoundedAlgCoords ∈ B := hConvAux _ fun k => by
    show ‖HasBoundedAlgCoords.coeff k‖ ≤ 1
    rw [hXs, HahnSeries.coeff_single]
    split_ifs <;> simp
  have hValLe : ∀ k, ‖σ (y.coeff k)‖ ≤ 1 := fun k => by
    have := hyAux8 k
    simp only [Set.mem_ofPred_eq, hWitness] at this
    exact this
  have hy : mapLaurentSeries4 σ y ∈ B := hConvAux _ fun k => hValLe k
  let modularRelationBound : B := ⟨HasBoundedAlgCoords, hX⟩
  let yCell : B := ⟨mapLaurentSeries4 σ y, hy⟩
  set K := 2 * g * n * N with hK
  let AlgNumbers : B := modularRelationBound ^ K * (∏ i, (yCell - algebraMap ℂ B (σ (c i)))) ^ N
  let S : Fin n → ℂ⸨X⸩ := fun i => HasBoundedAlgCoords ^ (2 * g) * (mapLaurentSeries4 σ y - algebraMap ℂ ℂ⸨X⸩ (σ (c i)))
  have hg0 : ((2 * g : ℕ) : ℤ) ≠ 0 := by omega
  have hNeg4 : ∀ i, ∀ k < 0, (S i).coeff k = 0 := by
    intro i k hk
    simp only [S]
    rw [coeff_single_one_pow_mul, HahnSeries.coeff_sub, coeff_algebra_map2, ite_eq_right (by omega), coeff_map_laurent_series2,
      hClearBound.2 _ (by omega), map_zero, sub_zero]
  have hS0 : ∀ i, (S i).coeff 0 = 1 := by
    intro i
    simp only [S]
    rw [coeff_single_one_pow_mul, HahnSeries.coeff_sub, coeff_algebra_map2, ite_eq_right (by omega), coeff_map_laurent_series2, zero_sub,
      hClearBound.1, map_one, sub_zero]
  let p : Fin n → PowerSeries ℂ := fun i => PowerSeries.mk fun k => (S i).coeff k
  have hp : ∀ i, HahnSeries.ofPowerSeries ℤ ℂ (p i) = S i := fun i => of_power_series_mk_coeff_eq _ (hNeg4 i)
  have hp0 : ∀ i, PowerSeries.constantCoeff (p i) = 1 := fun i => by
    rw [← coeff_zero_of_power_series3, hp, hS0]
  let hHAux2 : PowerSeries ℂ := PowerSeries.mk fun k => Hc.coeff k
  have hSeriesAux : HahnSeries.ofPowerSeries ℤ ℂ hHAux2 = Hc := of_power_series_mk_coeff_eq _ hNegCoeffZero
  have hQ : (AlgNumbers : ℂ⸨X⸩) = HahnSeries.ofPowerSeries ℤ ℂ ((∏ i, p i) ^ N) := by
    rw [map_pow, map_prod]
    simp only [hp, S, AlgNumbers, modularRelationBound, yCell]
    push_cast
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, ← pow_mul,
      ← pow_mul, hK, mul_assoc (2 * g) n N]
  have hQNonneg : (AlgNumbers : ℂ⸨X⸩).coeff 0 = 1 := by
    rw [hQ, coeff_zero_of_power_series3, map_pow, map_prod]
    simp [hp0]
  have hProductMem3 : mapLaurentSeries4 σ ((∏ i, (y - algebraMap E E⸨X⸩ (c i))) ^ N * Ψ η * J ^ m) ∈ B :=
    map_mul_pow_mem_of_mem_derivative_span σ B hderiv ι hR Ψ J hΨ hchain m (hEvalFamily Ψ hΨ)
  let numerator3 : B := modularRelationBound ^ K * ⟨_, hProductMem3⟩
  have hGrowth6 : (numerator3 : ℂ⸨X⸩) = (AlgNumbers : ℂ⸨X⸩) * Hc := by
    simp only [numerator3, AlgNumbers, modularRelationBound, yCell, hHEstimate]
    push_cast
    simp only [map_mul, map_pow, map_prod, map_sub, map_laurent_series_algebra_map]
    ring
  have hSeriesEq : (numerator3 : ℂ⸨X⸩) = HahnSeries.ofPowerSeries ℤ ℂ ((∏ i, p i) ^ N * hHAux2) := by
    rw [hGrowth6, hQ, map_mul, hSeriesAux]
  have hNumeratorCoeff : (numerator3 : ℂ⸨X⸩).coeff 0 = σ (μ ^ m * algebraMap F E (η.coeff 0)) := by
    rw [hSeriesEq, coeff_zero_of_power_series3, map_mul, ← coeff_zero_of_power_series3, ← coeff_zero_of_power_series3, ← hQ,
      hQNonneg, hSeriesAux, one_mul, hHEstimate, coeff_map_laurent_series2, hHNonneg]
  have hEvalFix : ∀ s ∈ U, ev s modularRelationBound = s := fun s hs => ((hB modularRelationBound).1 s (hUSub hs)).unique (has_sum_single_one2 s)
  have hLocalEstimateAux : ∀ s ∈ U, 1 < ‖ev s yCell‖ := by
    intro s hs
    have hsr : ‖s‖ < 1 / 50 := mem_ball_zero_iff.mp hs.1
    have hXY : ((modularRelationBound ^ (2 * g) * yCell : B) : ℂ⸨X⸩) = HasBoundedAlgCoords ^ (2 * g) * mapLaurentSeries4 σ y := rfl
    have hw := norm_sum_ge_of_small_argument (c := fun k => ((modularRelationBound ^ (2 * g) * yCell : B) : ℂ⸨X⸩).coeff k) (s := s)
      (fun k hk => by
        simp only [hXY]
        rw [coeff_single_one_pow_mul, coeff_map_laurent_series2, hClearBound.2 _ (by omega), map_zero])
      (by simp only [hXY]; rw [coeff_single_one_pow_mul, coeff_map_laurent_series2, zero_sub, hClearBound.1, map_one])
      (fun k => by simp only [hXY]; rw [coeff_single_one_pow_mul, coeff_map_laurent_series2]; exact hValLe _)
      hsr ((hB (modularRelationBound ^ (2 * g) * yCell)).1 s (hUSub hs))
    rw [map_mul, map_pow, hEvalFix s hs, norm_mul, norm_pow] at hw
    have hPowBound8 : ‖s‖ ^ (2 * g) ≤ ‖s‖ := pow_le_of_le_one (norm_nonneg _) (by linarith) (by omega)
    by_contra ht
    rw [not_lt] at ht
    have := mul_le_mul_of_nonneg_left ht (pow_nonneg (norm_nonneg s) (2 * g))
    linarith
  have hEvDenomNe : ∀ s ∈ U, ev s AlgNumbers ≠ 0 := by
    intro s hs
    simp only [AlgNumbers, map_mul, map_pow, map_prod, map_sub, AlgHom.commutes, hEvalFix s hs]
    refine mul_ne_zero (pow_ne_zero _ hs.2) (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun i _ => ?_))
    refine sub_ne_zero.mpr fun h => ?_
    have h1 := hLocalEstimateAux s hs
    have h2 : ‖σ (c i)‖ ≤ 1 := by rw [← hWitness]; exact hc i
    rw [h] at h1
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at h1
    linarith
  have hf₁ := (hB numerator3).2.2.2 (fun k hk => by rw [hSeriesEq]; exact coeff_of_power_series_eq_zero_of_neg _ hk)
  have hf₂ := (hB AlgNumbers).2.2.2 (fun k hk => by rw [hQ]; exact coeff_of_power_series_eq_zero_of_neg _ hk)
  let f₁ : ℂ → ℂ := Function.update (ev · numerator3) 0 ((numerator3 : ℂ⸨X⸩).coeff 0)
  let f₂ : ℂ → ℂ := Function.update (ev · AlgNumbers) 0 ((AlgNumbers : ℂ⸨X⸩).coeff 0)
  have hfTwoNe : ∀ s ∈ ball (0 : ℂ) (1 / 50), f₂ s ≠ 0 := by
    intro s hs
    by_cases h0 : s = 0
    · subst h0
      simp only [f₂, Function.update_self, hQNonneg]
      exact one_ne_zero
    · simp only [f₂, Function.update_of_ne h0]
      exact hEvDenomNe s ⟨hs, h0⟩
  let h : ℂ → ℂ := fun s => f₁ s / f₂ s
  have hsub : ball (0 : ℂ) (1 / 50) ⊆ ball 0 1 := ball_subset_ball (by norm_num)
  have hFunctionAux : DifferentiableOn ℂ h (ball (0 : ℂ) (1 / 50)) := (hf₁.mono hsub).div (hf₂.mono hsub) hfTwoNe
  have hbBound : (⟨mapLaurentSeries4 σ (ι b), hι b⟩ : B) ≠ 0 := by
    intro h0
    have h1 : ι b = 0 := map_laurent_series_injective2 σ ((congrArg Subtype.val h0).trans (map_zero _).symm)
    have h2 := (hDiscStep.2.1 b).2
    rw [h1, HahnSeries.leadingCoeff_zero] at h2
    have h3 : μ ^ (b : F⸨X⸩).order = 0 ∨ b = 0 := by simpa using h2.symm
    exact hb (h3.resolve_left (zpow_ne_zero _ hDiscStep.1))
  have hDataZ := (hB ⟨mapLaurentSeries4 σ (ι b), hι b⟩).2.2.1 hbBound
  have hCrossMul : (⟨mapLaurentSeries4 σ (ι b), hι b⟩ : B) * numerator3 = ⟨mapLaurentSeries4 σ (ι a), hι a⟩ * AlgNumbers * φ' ^ m := by
    apply Subtype.ext
    change mapLaurentSeries4 σ (ι b) * (numerator3 : ℂ⸨X⸩) = mapLaurentSeries4 σ (ι a) * (AlgNumbers : ℂ⸨X⸩) * (φ' : ℂ⸨X⸩) ^ m
    rw [hGrowth6, mul_left_comm, hMulAux6]
    ring
  let G : ℂ → ENNReal := fun s => ‖χ s a / χ s b‖ₑ ^ (2 / m : ℝ)
  have hPoint4 : ∀ s ∈ U, s ∉ {s | s ∈ ball (0 : ℂ) 1 \ {0} ∧ ev s ⟨mapLaurentSeries4 σ (ι b), hι b⟩ = 0} →
      ‖h s‖ₑ ^ (2 / m : ℝ) = G s * ‖deriv ϕ s‖ₑ ^ 2 := by
    intro s hs hSizeRelation
    have hNonneg6 : ev s ⟨mapLaurentSeries4 σ (ι b), hι b⟩ ≠ 0 := fun h0 => hSizeRelation ⟨hUSub hs, h0⟩
    have hQs := hEvDenomNe s hs
    have hEvalIdentity2 := congrArg (ev s) hCrossMul
    simp only [map_mul, map_pow] at hEvalIdentity2
    have hHs : h s = ev s ⟨mapLaurentSeries4 σ (ι a), hι a⟩ / ev s ⟨mapLaurentSeries4 σ (ι b), hι b⟩ * (ev s φ') ^ m := by
      simp only [h, f₁, f₂, Function.update_of_ne (show s ≠ 0 from hs.2)]
      rw [div_mul_eq_mul_div, div_eq_div_iff hQs hNonneg6]
      linear_combination hEvalIdentity2
    have hHalfBound : (m : ℝ) * (2 / m) = 2 := by field_simp
    simp only [G, hHs, hDerivEval5 s (hUSub hs)]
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
  have hIntegralZero := hMoment3.1 h (1 / 50) (2 / m) (by norm_num) (by positivity) hFunctionAux
  have hae : U =ᵐ[volume] ball (0 : ℂ) (1 / 50) := sdiff_null_ae_eq_self (measure_singleton 0)
  have hball : ∫⁻ s in ball (0 : ℂ) (1 / 50), ‖h s‖ₑ ^ (2 / m : ℝ) = ∫⁻ s in U, G s * ‖deriv ϕ s‖ₑ ^ 2 := by
    rw [← setLIntegral_congr hae]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem hUopen.measurableSet, ae_restrict_of_ae (hDataZ.ae_notMem volume)] with s hs hSizeRelation
    exact hPoint4 s hs hSizeRelation
  have h0 : h 0 = σ (μ ^ m * algebraMap F E (η.coeff 0)) := by
    simp only [h, f₁, f₂, Function.update_self, hQNonneg, hNumeratorCoeff, div_one]
  rw [hball, h0] at hIntegralZero
  exact norm_le_pow_of_area_bound hm (hIntegralZero.trans hStepLe2)

end ArithmeticCore.MilnorWood2.StepBounds.LocalGermData
