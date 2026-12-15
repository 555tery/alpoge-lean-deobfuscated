/- Reading edition
Establishes closure properties of test functions and uses integration by parts and
commutation of Wirtinger derivatives to prove an antisymmetric integral vanishes.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexConjugate

namespace ArithmeticCore.Hyperbolic2.WirtingerTestFunctionIntegration

variable {n : ℕ}

private lemma contDiff_of_tsupport_subset {Ω : Set (ComplexVec n)} {F : ComplexVec n → ℂ} {k : ℕ∞ω}
    (hF : ∀ y ∈ Ω, ContDiffAt ℝ k F y) (hs : tsupport F ⊆ Ω) : ContDiff ℝ k F := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ Ω
  · exact hF y hy
  · have h0 : F =ᶠ[𝓝 y] 0 := (notMem_tsupport_iff_eventuallyEq).1 (fun h => hy (hs h))
    exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq h0

private lemma continuous_mul_of_tsupport_subset {Ω : Set (ComplexVec n)} (hOpen28 : IsOpen Ω) {F G : ComplexVec n → ℂ}
    (hF : ContinuousOn F Ω) (hG : Continuous G) (hs : tsupport G ⊆ Ω) :
    Continuous fun y => F y * G y := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : y ∈ Ω
  · exact ((hF.continuousAt (hOpen28.mem_nhds hy)).mul hG.continuousAt)
  · have h0 : G =ᶠ[𝓝 y] 0 := (notMem_tsupport_iff_eventuallyEq).1 (fun h => hy (hs h))
    have : (fun y => F y * G y) =ᶠ[𝓝 y] fun _ => 0 := h0.mono fun z hz => by simp [hz]
    exact (continuousAt_const).congr this.symm

theorem test_function_mul_smooth_left {Ω : Set (ComplexVec n)} (hOpen28 : IsOpen Ω) {u θ : ComplexVec n → ℂ} (hu : ContDiffOn ℝ ∞ u Ω)
    (hθ : isTestFunctionOn Ω θ) : isTestFunctionOn Ω fun y => u y * θ y := by
  obtain ⟨h1, h2, h3⟩ := hθ
  have hs : tsupport (fun y => u y * θ y) ⊆ Ω :=
    (tsupport_mul_subset_right (f := u) (g := θ)).trans h3
  refine ⟨contDiff_of_tsupport_subset (fun y hy => ?_) hs, h2.mul_left, hs⟩
  exact (hu.contDiffAt (hOpen28.mem_nhds hy)).mul h1.contDiffAt

theorem test_function_conj {Ω : Set (ComplexVec n)} {θ : ComplexVec n → ℂ} (hθ : isTestFunctionOn Ω θ) :
    isTestFunctionOn Ω fun y => conj (θ y) := by
  obtain ⟨h1, h2, h3⟩ := hθ
  refine ⟨conjCLE.contDiff.comp h1, h2.comp_left (map_zero _), ?_⟩
  exact (tsupport_comp_subset (map_zero (starRingEnd ℂ)) θ).trans h3

theorem wirtinger_dz_conj {θ : ComplexVec n → ℂ} {y : ComplexVec n} (hθ : DifferentiableAt ℝ θ y) (v : ComplexVec n) :
    exists_conjugating (fun z => conj (θ z)) y v = conj (wirtingerDbar θ y v) := by
  have h : HasFDerivAt (fun z => conj (θ z)) (conjCLE.toContinuousLinearMap.comp (fderiv ℝ θ y)) y :=
    conjCLE.toContinuousLinearMap.hasFDerivAt.comp y hθ.hasFDerivAt
  simp only [exists_conjugating, wirtingerDbar, h.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    conjCLE_apply, map_div₀, map_add, map_mul, conj_I, map_ofNat]
  ring

private lemma integrable_fderiv_and_parts {Ω : Set (ComplexVec n)} (hOpen28 : IsOpen Ω) {g θ : ComplexVec n → ℂ}
    (hg : ContDiffOn ℝ 1 g Ω) (hθ : isTestFunctionOn Ω θ) (w : ComplexVec n) :
    Integrable (fun y => g y * fderiv ℝ θ y w) ∧ Integrable (fun y => fderiv ℝ g y w * θ y) ∧
    ∫ y, g y * fderiv ℝ θ y w = -∫ y, fderiv ℝ g y w * θ y := by
  obtain ⟨h1, h2, h3⟩ := hθ
  have hSign5 : ContinuousOn g Ω := hg.continuousOn
  have third_joint_of_generation_and_bounds : ContinuousOn (fun y => fderiv ℝ g y w) Ω :=
    ((hg.continuousOn_fderiv_of_isOpen hOpen28 le_rfl).clm_apply continuousOn_const)
  have hThetaLe : Continuous fun y => fderiv ℝ θ y w :=
    (h1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hs1 : tsupport (fun y => fderiv ℝ θ y w) ⊆ Ω := (tsupport_fderiv_apply_subset ℝ w).trans h3
  have hIntegrableRight : Integrable (fun y => g y * fderiv ℝ θ y w) :=
    (continuous_mul_of_tsupport_subset hOpen28 hSign5 hThetaLe hs1).integrable_of_hasCompactSupport
      ((h2.fderiv_apply (𝕜 := ℝ) w).mul_left)
  have hIntegrableLeft : Integrable (fun y => fderiv ℝ g y w * θ y) :=
    (continuous_mul_of_tsupport_subset hOpen28 third_joint_of_generation_and_bounds h1.continuous h3).integrable_of_hasCompactSupport h2.mul_left
  have one_le_second_constant : Integrable (fun y => g y * θ y) :=
    (continuous_mul_of_tsupport_subset hOpen28 hSign5 h1.continuous h3).integrable_of_hasCompactSupport h2.mul_left
  refine ⟨hIntegrableRight, hIntegrableLeft, integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hIntegrableLeft hIntegrableRight one_le_second_constant ?_ ?_⟩
  · intro x hx
    exact (hg.differentiableOn one_ne_zero).differentiableAt (hOpen28.mem_nhds (h3 hx))
  · intro x _
    exact h1.differentiable (by simp) x

theorem integral_mul_dbar_eq_neg {Ω : Set (ComplexVec n)} (hOpen28 : IsOpen Ω) {g θ : ComplexVec n → ℂ}
    (hg : ContDiffOn ℝ 1 g Ω) (hθ : isTestFunctionOn Ω θ) (v : ComplexVec n) :
    ∫ y, g y * wirtingerDbar θ y v = -∫ y, wirtingerDbar g y v * θ y := by
  obtain ⟨a1, a2, a3⟩ := integrable_fderiv_and_parts hOpen28 hg hθ v
  obtain ⟨hIntegrableA2, hIntegrableB2, hDerivEq25⟩ := integrable_fderiv_and_parts hOpen28 hg hθ (I • v)
  have e1 : (fun y => g y * wirtingerDbar θ y v) =
      fun y => (1 / 2 : ℂ) * (g y * fderiv ℝ θ y v) + (I / 2) * (g y * fderiv ℝ θ y (I • v)) := by
    funext y; simp only [wirtingerDbar]; ring
  have e2 : (fun y => wirtingerDbar g y v * θ y) =
      fun y => (1 / 2 : ℂ) * (fderiv ℝ g y v * θ y) + (I / 2) * (fderiv ℝ g y (I • v) * θ y) := by
    funext y; simp only [wirtingerDbar]; ring
  rw [e1, e2, integral_add (a1.const_mul _) (hIntegrableA2.const_mul _), integral_add (a2.const_mul _)
    (hIntegrableB2.const_mul _), integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    a3, hDerivEq25]
  ring

theorem integral_mul_dz_eq_neg {Ω : Set (ComplexVec n)} (hOpen28 : IsOpen Ω) {g θ : ComplexVec n → ℂ}
    (hg : ContDiffOn ℝ 1 g Ω) (hθ : isTestFunctionOn Ω θ) (v : ComplexVec n) :
    ∫ y, g y * exists_conjugating θ y v = -∫ y, exists_conjugating g y v * θ y := by
  obtain ⟨a1, a2, a3⟩ := integrable_fderiv_and_parts hOpen28 hg hθ v
  obtain ⟨hIntegrableA2, hIntegrableB2, hDerivEq25⟩ := integrable_fderiv_and_parts hOpen28 hg hθ (I • v)
  have e1 : (fun y => g y * exists_conjugating θ y v) =
      fun y => (1 / 2 : ℂ) * (g y * fderiv ℝ θ y v) + (-I / 2) * (g y * fderiv ℝ θ y (I • v)) := by
    funext y; simp only [exists_conjugating]; ring
  have e2 : (fun y => exists_conjugating g y v * θ y) =
      fun y => (1 / 2 : ℂ) * (fderiv ℝ g y v * θ y) + (-I / 2) * (fderiv ℝ g y (I • v) * θ y) := by
    funext y; simp only [exists_conjugating]; ring
  rw [e1, e2, integral_add (a1.const_mul _) (hIntegrableA2.const_mul _), integral_add (a2.const_mul _)
    (hIntegrableB2.const_mul _), integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    a3, hDerivEq25]
  ring

private lemma contDiffOn_wirtinger_dbar {Ω : Set (ComplexVec n)} (hOpen28 : IsOpen Ω) {g : ComplexVec n → ℂ}
    (hg : ContDiffOn ℝ ∞ g Ω) (v : ComplexVec n) : ContDiffOn ℝ ∞ (fun y => wirtingerDbar g y v) Ω := by
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ g) Ω := hg.fderiv_of_isOpen hOpen28 (by simp)
  have h1 := hd.clm_apply (contDiffOn_const (c := v))
  have h2 := hd.clm_apply (contDiffOn_const (c := I • v))
  simp only [wirtingerDbar]
  exact ((h1.add (contDiffOn_const.mul h2)).div_const _)

private lemma wirtinger_dbar_comm {Ω : Set (ComplexVec n)} (hOpen28 : IsOpen Ω) {g : ComplexVec n → ℂ}
    (hg : ContDiffOn ℝ ∞ g Ω) {y : ComplexVec n} (hy : y ∈ Ω) (a c : ComplexVec n) :
    wirtingerDbar (fun z => wirtingerDbar g z c) y a = wirtingerDbar (fun z => wirtingerDbar g z a) y c := by
  have hgy : ContDiffAt ℝ ∞ g y := hg.contDiffAt (hOpen28.mem_nhds hy)
  have hsymm := hgy.isSymmSndFDerivAt (by simp)
  have hDegreeLe : DifferentiableAt ℝ (fderiv ℝ g) y :=
    (hgy.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have key : ∀ u w : ComplexVec n, fderiv ℝ (fun z => fderiv ℝ g z u) y w = fderiv ℝ (fderiv ℝ g) y w u := by
    intro u w
    rw [fderiv_clm_apply hDegreeLe (differentiableAt_const u)]
    simp
  have hdu : ∀ u : ComplexVec n, DifferentiableAt ℝ (fun z => fderiv ℝ g z u) y :=
    fun u => hDegreeLe.clm_apply (differentiableAt_const u)
  have hf : ∀ u w : ComplexVec n,
      fderiv ℝ (fun z => (fderiv ℝ g z u + I * fderiv ℝ g z (I • u)) / 2) y w =
        (fderiv ℝ (fderiv ℝ g) y w u + I * fderiv ℝ (fderiv ℝ g) y w (I • u)) / 2 := by
    intro u w
    have h := ((hdu u).hasFDerivAt.add ((hdu (I • u)).hasFDerivAt.const_mul I)).const_mul (1 / 2 : ℂ)
    have e : (fun z => (fderiv ℝ g z u + I * fderiv ℝ g z (I • u)) / 2) = fun z =>
        (1 / 2 : ℂ) * (((fun z => fderiv ℝ g z u) + fun z => I * fderiv ℝ g z (I • u)) z) := by
      funext z; simp only [Pi.add_apply]; ring
    rw [e, h.fderiv]
    simp [key]
    ring
  simp only [wirtingerDbar]
  rw [hf c a, hf c (I • a), hf a c, hf a (I • c), hsymm a c, hsymm a (I • c), hsymm (I • a) c,
    hsymm (I • a) (I • c)]
  ring

theorem integral_dbar_antisymm_eq_zero {Ω : Set (ComplexVec n)} (hOpen28 : IsOpen Ω) {g θ : ComplexVec n → ℂ}
    (hg : ContDiffOn ℝ ∞ g Ω) (hθ : isTestFunctionOn Ω θ) (j k : Fin n) :
    ∫ y, (wirtingerDbar g y (restrictToVar k) * wirtingerDbar θ y (restrictToVar j) - wirtingerDbar g y (restrictToVar j) * wirtingerDbar θ y (restrictToVar k)) = 0 := by
  have hk := contDiffOn_wirtinger_dbar hOpen28 hg (restrictToVar k)
  have hj := contDiffOn_wirtinger_dbar hOpen28 hg (restrictToVar j)
  have hIntegrableRight : Integrable (fun y => wirtingerDbar g y (restrictToVar k) * wirtingerDbar θ y (restrictToVar j)) := by
    obtain ⟨a1, -, -⟩ := integrable_fderiv_and_parts hOpen28 (hk.of_le (by simp)) hθ (restrictToVar j)
    obtain ⟨hIntegrableA2, -, -⟩ := integrable_fderiv_and_parts hOpen28 (hk.of_le (by simp)) hθ (I • restrictToVar j)
    have : (fun y => wirtingerDbar g y (restrictToVar k) * wirtingerDbar θ y (restrictToVar j)) = fun y =>
        (1 / 2 : ℂ) * (wirtingerDbar g y (restrictToVar k) * fderiv ℝ θ y (restrictToVar j)) +
          (I / 2) * (wirtingerDbar g y (restrictToVar k) * fderiv ℝ θ y (I • restrictToVar j)) := by
      funext y; simp only [wirtingerDbar]; ring
    rw [this]; exact (a1.const_mul _).add (hIntegrableA2.const_mul _)
  have hIntegrableLeft : Integrable (fun y => wirtingerDbar g y (restrictToVar j) * wirtingerDbar θ y (restrictToVar k)) := by
    obtain ⟨a1, -, -⟩ := integrable_fderiv_and_parts hOpen28 (hj.of_le (by simp)) hθ (restrictToVar k)
    obtain ⟨hIntegrableA2, -, -⟩ := integrable_fderiv_and_parts hOpen28 (hj.of_le (by simp)) hθ (I • restrictToVar k)
    have : (fun y => wirtingerDbar g y (restrictToVar j) * wirtingerDbar θ y (restrictToVar k)) = fun y =>
        (1 / 2 : ℂ) * (wirtingerDbar g y (restrictToVar j) * fderiv ℝ θ y (restrictToVar k)) +
          (I / 2) * (wirtingerDbar g y (restrictToVar j) * fderiv ℝ θ y (I • restrictToVar k)) := by
      funext y; simp only [wirtingerDbar]; ring
    rw [this]; exact (a1.const_mul _).add (hIntegrableA2.const_mul _)
  rw [integral_sub hIntegrableRight hIntegrableLeft, integral_mul_dbar_eq_neg hOpen28 (hk.of_le (by simp)) hθ,
    integral_mul_dbar_eq_neg hOpen28 (hj.of_le (by simp)) hθ]
  have : (fun y => wirtingerDbar (fun z => wirtingerDbar g z (restrictToVar k)) y (restrictToVar j) * θ y) =
      fun y => wirtingerDbar (fun z => wirtingerDbar g z (restrictToVar j)) y (restrictToVar k) * θ y := by
    funext y
    by_cases hy : y ∈ Ω
    · rw [wirtinger_dbar_comm hOpen28 hg hy]
    · have : θ y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hy (hθ.2.2 h))
      simp [this]
  rw [this]; ring

end ArithmeticCore.Hyperbolic2.WirtingerTestFunctionIntegration
