/- Reading edition
Shows a nowhere vanishing entire function with exponential quasi periodicity under a
scaled period lattice equals the exponential of a quadratic polynomial, by proving its
logarithmic derivative is affine through midpoint identities.
-/

module
public import P.AbelianHeights.T.ThetaTransformationHypotheses
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Calculus.FDeriv.Measurable

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix

private def logDerivative2 {g : ℕ} (κ : (Fin g → ℂ) → ℂ) (v z : Fin g → ℂ) : ℂ :=
  fderiv ℂ κ z v / κ z

private lemma exists_fundamental_domain_rep {g K : ℕ} (hK : 0 < K) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : sourceSiegel τ) (z : Fin g → ℂ) :
    ∃ s t : Fin g → ℝ, s ∈ Set.Icc 0 1 ∧ t ∈ Set.Icc 0 1 ∧ ∃ p q : Fin g → ℤ,
      z = (K : ℂ) • (τ *ᵥ (fun j => (s j : ℂ)) + fun j => (t j : ℂ)) +
        (K : ℂ) • periodVector2 τ p q := by
  obtain ⟨-, hpos⟩ := hτ
  set u : Fin g → ℂ := (K : ℂ)⁻¹ • z with hu
  obtain ⟨S, hS⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hpos.isUnit (fun j => (u j).im)
  set T : Fin g → ℝ := fun j => (u j).re - ((τ.map Complex.re) *ᵥ S) j with hT
  have key : u = τ *ᵥ (fun j => (S j : ℂ)) + fun j => (T j : ℂ) := by
    funext j
    have h1 := congrFun hS j
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply] at h1
    apply Complex.ext
    · simp [hT, Matrix.mulVec, dotProduct, Complex.re_sum]
    · rw [← h1]; simp [Matrix.mulVec, dotProduct, Complex.im_sum]
  refine ⟨fun j => S j - ⌊S j⌋, fun j => T j - ⌊T j⌋, ?_, ?_, fun j => ⌊S j⌋, fun j => ⌊T j⌋, ?_⟩
  · exact ⟨fun j => by simp, fun j => by
      simp only [Pi.one_apply]; linarith [Int.lt_floor_add_one (S j)]⟩
  · exact ⟨fun j => by simp, fun j => by
      simp only [Pi.one_apply]; linarith [Int.lt_floor_add_one (T j)]⟩
  · have hK0 : (K : ℂ) ≠ 0 := by exact_mod_cast hK.ne'
    have hz : z = (K : ℂ) • u := by simp [hu, smul_smul, hK0]
    rw [hz, key, ← smul_add]
    congr 1
    funext j
    simp only [periodVector2, Pi.add_apply, Matrix.mulVec, dotProduct]
    push_cast
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring

private lemma isBounded_range_of_periodic {g K : ℕ} (hK : 0 < K)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ) {F : (Fin g → ℂ) → ℂ} (hF : Continuous F)
    (hper : ∀ (p q : Fin g → ℤ) z, F (z + (K : ℂ) • periodVector2 τ p q) = F z) :
    Bornology.IsBounded (Set.range F) := by
  set Φ : (Fin g → ℝ) × (Fin g → ℝ) → (Fin g → ℂ) := fun st =>
    (K : ℂ) • (τ *ᵥ (fun j => (st.1 j : ℂ)) + fun j => (st.2 j : ℂ)) with hΦ
  have hPhiCont : Continuous Φ := by
    simp only [hΦ]
    fun_prop
  have hC : IsCompact ((F ∘ Φ) '' (Set.Icc (0 : Fin g → ℝ) 1 ×ˢ Set.Icc (0 : Fin g → ℝ) 1)) :=
    (isCompact_Icc.prod isCompact_Icc).image (hF.comp hPhiCont)
  refine hC.isBounded.subset ?_
  rintro _ ⟨z, rfl⟩
  obtain ⟨s, t, hs, ht, p, q, hz⟩ := exists_fundamental_domain_rep hK hτ z
  exact ⟨(s, t), ⟨hs, ht⟩, by simp only [Function.comp_apply, hΦ, hz, hper]⟩

private lemma hasFDerivAt_comp_add {g : ℕ} {κ : (Fin g → ℂ) → ℂ} (hκ : Differentiable ℂ κ)
    (w z : Fin g → ℂ) : HasFDerivAt (fun y => κ (y + w)) (fderiv ℂ κ (z + w)) z :=
  (hasFDerivAt_comp_add_right w).mpr (hκ (z + w)).hasFDerivAt

private lemma hasFDerivAt_comp_sub2 {g : ℕ} {κ : (Fin g → ℂ) → ℂ} (hκ : Differentiable ℂ κ)
    (w z : Fin g → ℂ) : HasFDerivAt (fun y => κ (y - w)) (fderiv ℂ κ (z - w)) z := by
  simp only [sub_eq_add_neg]
  exact hasFDerivAt_comp_add hκ (-w) z

private lemma exists_const_mul_translate_eq_sq {g K : ℕ} (hK : 0 < K) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : sourceSiegel τ) {κ : (Fin g → ℂ) → ℂ} (hκ : Differentiable ℂ κ) (hQuad3 : ∀ z, κ z ≠ 0)
    (hq : ∀ p q : Fin g → ℤ, ∃ (a : Fin g → ℂ) (c : ℂ), ∀ z,
      κ (z + (K : ℂ) • periodVector2 τ p q) = Complex.exp (a ⬝ᵥ z + c) * κ z)
    (w : Fin g → ℂ) : ∃ C : ℂ, ∀ z, κ (z + w) * κ (z - w) = C * κ z ^ 2 := by
  set G : (Fin g → ℂ) → ℂ := fun z => κ (z + w) * κ (z - w) / κ z ^ 2 with hG
  have hGDiff4 : Differentiable ℂ G := by
    intro z
    simp only [hG]
    have h2 : κ z ^ 2 ≠ 0 := pow_ne_zero _ (hQuad3 z)
    fun_prop (disch := exact h2)
  have hper : ∀ (p q : Fin g → ℤ) z, G (z + (K : ℂ) • periodVector2 τ p q) = G z := by
    intro p q z
    obtain ⟨a, c, h⟩ := hq p q
    have e1 : z + (K : ℂ) • periodVector2 τ p q + w = (z + w) + (K : ℂ) • periodVector2 τ p q := by
      abel
    have e2 : z + (K : ℂ) • periodVector2 τ p q - w = (z - w) + (K : ℂ) • periodVector2 τ p q := by
      abel
    have hExpMul : Complex.exp (a ⬝ᵥ (z + w) + c) * Complex.exp (a ⬝ᵥ (z - w) + c) =
        Complex.exp (a ⬝ᵥ z + c) ^ 2 := by
      rw [← Complex.exp_add, sq, ← Complex.exp_add]
      congr 1
      simp only [dotProduct_add, dotProduct_sub]
      ring
    simp only [hG]
    rw [e1, e2, h, h, h, mul_pow, ← hExpMul]
    have h0 := Complex.exp_ne_zero (a ⬝ᵥ (z + w) + c)
    have hExpNeZero := Complex.exp_ne_zero (a ⬝ᵥ (z - w) + c)
    have h3 := hQuad3 z
    field_simp
  have hb := isBounded_range_of_periodic hK hτ hGDiff4.continuous hper
  refine ⟨G 0, fun z => ?_⟩
  have h := hGDiff4.apply_eq_apply_of_bounded hb z 0
  rw [← h]
  simp only [hG]
  have h3 := hQuad3 z
  field_simp

private lemma logDerivative_midpoint_identity {g : ℕ} {κ : (Fin g → ℂ) → ℂ} (hκ : Differentiable ℂ κ)
    (hQuad3 : ∀ z, κ z ≠ 0) {w : Fin g → ℂ} {C : ℂ}
    (hC : ∀ z, κ (z + w) * κ (z - w) = C * κ z ^ 2) (v z : Fin g → ℂ) :
    logDerivative2 κ v (z + w) + logDerivative2 κ v (z - w) = 2 * logDerivative2 κ v z := by
  have h1 := (hasFDerivAt_comp_add hκ w z).fun_mul (hasFDerivAt_comp_sub2 hκ w z)
  have hKappaFunctional : (fun y => κ (y + w) * κ (y - w)) = fun y => C * (κ y * κ y) := by
    funext y; rw [hC y, sq]
  rw [hKappaFunctional] at h1
  have h2 := ((hκ z).hasFDerivAt.fun_mul (hκ z).hasFDerivAt).const_mul C
  have E := congrArg (fun L => L v) (h1.unique h2)
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul] at E
  have hzw := hQuad3 (z + w)
  have hKappaSubPos := hQuad3 (z - w)
  have hz := hQuad3 z
  have hCAtZ := hC z
  simp only [logDerivative2]
  field_simp
  linear_combination (κ z) * E - 2 * fderiv ℂ κ z v * hCAtZ

private lemma additive_of_parallelogram {g : ℕ} {ℓ : (Fin g → ℂ) → ℂ}
    (hIndexJ : ∀ z w, ℓ (z + w) + ℓ (z - w) = 2 * ℓ z) (u v : Fin g → ℂ) :
    ℓ (u + v) - ℓ 0 = (ℓ u - ℓ 0) + (ℓ v - ℓ 0) := by
  set h : Fin g → ℂ := (2 : ℂ)⁻¹ • (u + v)
  set k : Fin g → ℂ := (2 : ℂ)⁻¹ • (u - v)
  have e1 : h + k = u := by simp only [h, k]; module
  have e2 : h - k = v := by simp only [h, k]; module
  have hDoubleEq : h + h = u + v := by simp only [h]; module
  have hBoundHK := hIndexJ h k
  have hBoundHH := hIndexJ h h
  rw [e1, e2] at hBoundHK
  rw [hDoubleEq, sub_self] at hBoundHH
  linear_combination hBoundHH - hBoundHK

private lemma logDerivative_real_homogeneous {g : ℕ} {κ : (Fin g → ℂ) → ℂ} (hκ : Differentiable ℂ κ)
    (v : Fin g → ℂ)
    (hIndexJ : ∀ z w, logDerivative2 κ v (z + w) + logDerivative2 κ v (z - w) = 2 * logDerivative2 κ v z)
    (r : ℝ) (y : Fin g → ℂ) :
    logDerivative2 κ v (r • y) - logDerivative2 κ v 0 = r * (logDerivative2 κ v y - logDerivative2 κ v 0) := by
  let f : (Fin g → ℂ) →+ ℂ := AddMonoidHom.mk' (fun z => logDerivative2 κ v z - logDerivative2 κ v 0)
    (additive_of_parallelogram hIndexJ)
  have hm : Measurable f :=
    ((measurable_fderiv_apply_const ℂ κ v).div hκ.continuous.measurable).sub_const _
  have h := map_real_smul f (MeasureTheory.Measure.AddMonoidHom.continuous_of_measurable f hm) r y
  simpa [f, Complex.real_smul] using h

private lemma logDerivative_complex_and_exp_formula {g : ℕ} {κ : (Fin g → ℂ) → ℂ} (hκ : Differentiable ℂ κ)
    (hQuad3 : ∀ z, κ z ≠ 0) (z : Fin g → ℂ)
    (hAdditive3 : ∀ y₁ y₂, logDerivative2 κ z (y₁ + y₂) - logDerivative2 κ z 0 =
      (logDerivative2 κ z y₁ - logDerivative2 κ z 0) + (logDerivative2 κ z y₂ - logDerivative2 κ z 0))
    (hRealHomog : ∀ (r : ℝ) y, logDerivative2 κ z (r • y) - logDerivative2 κ z 0 =
      r * (logDerivative2 κ z y - logDerivative2 κ z 0)) :
    logDerivative2 κ z (Complex.I • z) - logDerivative2 κ z 0 =
        Complex.I * (logDerivative2 κ z z - logDerivative2 κ z 0) ∧
      κ z = κ 0 *
        Complex.exp (logDerivative2 κ z 0 + (logDerivative2 κ z z - logDerivative2 κ z 0) / 2) := by
  set α := logDerivative2 κ z 0
  set m : (Fin g → ℂ) → ℂ := fun y => logDerivative2 κ z y - α with hm
  set β₁ := m z
  set β₂ := m (Complex.I • z)
  set h : ℂ → ℂ := fun s => κ (s • z) with hh
  have hHasDerivH : ∀ s, HasDerivAt h (fderiv ℂ κ (s • z) z) s := by
    intro s
    have := (hκ (s • z)).hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).smul_const z)
    rw [one_smul] at this
    exact this
  have hsplit : ∀ s : ℂ, m (s • z) = s.re * β₁ + s.im * β₂ := by
    intro s
    have e : s • z = (s.re : ℝ) • z + (s.im : ℝ) • (Complex.I • z) := by
      rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul, Complex.re_add_im]
    rw [e]
    simp only [hm] at hAdditive3 hRealHomog ⊢
    rw [hAdditive3, hRealHomog, hRealHomog]
  have hFderivEq : ∀ s, fderiv ℂ κ (s • z) z = h s * (α + (s.re * β₁ + s.im * β₂)) := by
    intro s
    rw [← hsplit s]
    have h0 := hQuad3 (s • z)
    simp only [hm, hh, α, logDerivative2]
    field_simp
    ring
  have hdiff : Differentiable ℂ h := fun s => (hHasDerivH s).differentiableAt
  have hLinearEq : (fun s : ℂ => s.re * β₁ + s.im * β₂) = fun s => deriv h s / h s - α := by
    funext s
    rw [(hHasDerivH s).deriv, hFderivEq s]
    have h0 : h s ≠ 0 := hQuad3 (s • z)
    field_simp
    ring
  have hGDiff4 : DifferentiableAt ℂ (fun s : ℂ => s.re * β₁ + s.im * β₂) 0 := by
    rw [hLinearEq]
    exact (((hdiff.analyticAt 0).deriv.differentiableAt).div (hdiff 0) (hQuad3 _)).sub_const α
  obtain hG := hGDiff4.hasDerivAt
  have hDerivLinear : HasDerivAt (fun t : ℝ => (t : ℂ).re * β₁ + (t : ℂ).im * β₂)
      (deriv (fun s : ℂ => s.re * β₁ + s.im * β₂) 0) 0 := by
    simpa using hG.comp_ofReal (z := 0)
  have hDerivRealLine : HasDerivAt (fun t : ℝ => (t : ℂ).re * β₁ + (t : ℂ).im * β₂) β₁ 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const β₁
    simpa using this
  have hDerivUnique := hDerivLinear.unique hDerivRealLine
  have hasDerivI : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const Complex.I
  have hDerivImagComp : HasDerivAt ((fun s : ℂ => s.re * β₁ + s.im * β₂) ∘ fun t : ℝ => (t : ℂ) * Complex.I)
      (deriv (fun s : ℂ => s.re * β₁ + s.im * β₂) 0 * Complex.I) 0 := by
    have hG' : HasDerivAt (fun s : ℂ => s.re * β₁ + s.im * β₂)
        (deriv (fun s : ℂ => s.re * β₁ + s.im * β₂) 0) (((0 : ℝ) : ℂ) * Complex.I) := by
      simpa using hG
    exact hG'.comp (0 : ℝ) hasDerivI
  have hDerivImagComp2 : HasDerivAt ((fun s : ℂ => s.re * β₁ + s.im * β₂) ∘ fun t : ℝ => (t : ℂ) * Complex.I)
      β₂ 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const β₂
    convert this using 1
    all_goals first | (funext t; simp) | simp
  have hImagDerivEq := hDerivImagComp.unique hDerivImagComp2
  have hβ : β₂ = Complex.I * β₁ := by rw [← hImagDerivEq, hDerivUnique, mul_comm]
  refine ⟨hβ, ?_⟩
  have hLinearCx : ∀ s : ℂ, s.re * β₁ + s.im * β₂ = s * β₁ := by
    intro s
    rw [hβ]
    conv_rhs => rw [← Complex.re_add_im s]
    ring
  set φ : ℂ → ℂ := fun s => h s * Complex.exp (-(α * s + β₁ * s ^ 2 / 2)) with hφ
  have hPhiDerivZero : ∀ s, HasDerivAt φ 0 s := by
    intro s
    have hp : HasDerivAt (fun s : ℂ => -(α * s + β₁ * s ^ 2 / 2)) (-(α + β₁ * s)) s := by
      have h1 := (hasDerivAt_id s).const_mul α
      have h2 := ((hasDerivAt_id s).mul (hasDerivAt_id s)).const_mul β₁
      have h3 := (h1.add (h2.div_const 2)).neg
      convert h3 using 1
      all_goals first | (funext x; simp only [id, Pi.neg_apply, Pi.add_apply, Pi.mul_apply]; ring) |
        (simp only [id]; ring)
    have := (hHasDerivH s).mul hp.cexp
    convert this using 1
    rw [hFderivEq s, hLinearCx s]
    ring
  have hc := is_const_of_deriv_eq_zero (fun s => (hPhiDerivZero s).differentiableAt)
    (fun s => (hPhiDerivZero s).deriv) 1 0
  have hPhiZero : φ 0 = κ 0 := by simp [hφ, hh]
  have hφ1 : φ 1 = κ z * Complex.exp (-(α + β₁ / 2)) := by
    simp only [hφ, hh, one_smul, one_pow, mul_one]
  rw [hPhiZero, hφ1] at hc
  have hx : -(α + β₁ / 2) + (α + (logDerivative2 κ z z - α) / 2) = 0 := by
    simp only [β₁, hm]; ring
  rw [← hc, mul_assoc, ← Complex.exp_add, hx, Complex.exp_zero, mul_one]

private lemma bilinear_I_left_of_diag {g : ℕ} {b : (Fin g → ℂ) → (Fin g → ℂ) → ℂ}
    (hl : ∀ y₁ y₂ x, b (y₁ + y₂) x = b y₁ x + b y₂ x)
    (hr : ∀ y x₁ x₂, b y (x₁ + x₂) = b y x₁ + b y x₂)
    (hs : ∀ (c : ℂ) y x, b y (c • x) = c * b y x)
    (hd : ∀ x, b (Complex.I • x) x = Complex.I * b x x) (x y : Fin g → ℂ) :
    b (Complex.I • y) x = Complex.I * b y x := by
  have h0 : ∀ x, b 0 x = 0 := by
    intro x
    have := hl 0 0 x
    rw [add_zero] at this
    linear_combination -this
  have hneg : ∀ y x, b (-y) x = -b y x := by
    intro y x
    have := hl y (-y) x
    rw [add_neg_cancel, h0] at this
    linear_combination -this
  have hISmulI : Complex.I • Complex.I • x = -x := by rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  have hdXAddY := hd (x + y)
  have E2 := hd (Complex.I • x + y)
  simp only [smul_add, hISmulI, hl, hr, hneg, hs] at hdXAddY E2
  have hx := hd x
  have hy := hd y
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination (1 / 2 : ℂ) * (hdXAddY - hx - hy) - (Complex.I / 2) * (E2 - hx - hy) +
    (1 / 2 : ℂ) * (b (Complex.I • y) x - b (Complex.I • x) y - Complex.I * b y x -
      Complex.I * b (Complex.I • x) x) * hI

private lemma bilinear_complex_smul_left {g : ℕ} {b : (Fin g → ℂ) → (Fin g → ℂ) → ℂ}
    (hl : ∀ y₁ y₂ x, b (y₁ + y₂) x = b y₁ x + b y₂ x)
    (hRealHomog : ∀ (r : ℝ) y x, b (r • y) x = r * b y x)
    (hI : ∀ y x, b (Complex.I • y) x = Complex.I * b y x) (c : ℂ) (y x : Fin g → ℂ) :
    b (c • y) x = c * b y x := by
  have e : c • y = (c.re : ℝ) • y + (c.im : ℝ) • (Complex.I • y) := by
    rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul, Complex.re_add_im]
  rw [e, hl, hRealHomog, hRealHomog, hI]
  conv_rhs => rw [← Complex.re_add_im c]
  ring

theorem nonvanishing_quasiperiodic_exp_quadratic : quasiperiodicUnitIsExpQuadratic := by
  intro g K τ κ hK hτ hκ hQuad3 hq
  choose C hC using exists_const_mul_translate_eq_sq hK hτ hκ hQuad3 hq
  have hIndexJ : ∀ v z w,
      logDerivative2 κ v (z + w) + logDerivative2 κ v (z - w) = 2 * logDerivative2 κ v z :=
    fun v z w => logDerivative_midpoint_identity hκ hQuad3 (hC w) v z
  set b : (Fin g → ℂ) → (Fin g → ℂ) → ℂ := fun y x => logDerivative2 κ x y - logDerivative2 κ x 0
    with hb
  have hl : ∀ y₁ y₂ x, b (y₁ + y₂) x = b y₁ x + b y₂ x := fun y₁ y₂ x =>
    additive_of_parallelogram (hIndexJ x) y₁ y₂
  have hRealHomog : ∀ (r : ℝ) y x, b (r • y) x = r * b y x := fun r y x =>
    logDerivative_real_homogeneous hκ x (hIndexJ x) r y
  have hr : ∀ y x₁ x₂, b y (x₁ + x₂) = b y x₁ + b y x₂ := by
    intro y x₁ x₂
    simp only [hb, logDerivative2, map_add, add_div]
    ring
  have hs : ∀ (c : ℂ) y x, b y (c • x) = c * b y x := by
    intro c y x
    simp only [hb, logDerivative2, map_smul, smul_eq_mul, mul_div_assoc]
    ring
  have hasDerivI := fun z => logDerivative_complex_and_exp_formula hκ hQuad3 z (fun y₁ y₂ => hl y₁ y₂ z) (fun r y => hRealHomog r y z)
  have hI : ∀ y x, b (Complex.I • y) x = Complex.I * b y x := fun y x =>
    bilinear_I_left_of_diag hl hr hs (fun x => (hasDerivI x).1) x y
  have hBilinear := bilinear_complex_smul_left hl hRealHomog hI
  let bilinForm : (Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ) →ₗ[ℂ] ℂ := LinearMap.mk₂ ℂ b hl
    (fun c y x => by rw [hBilinear, smul_eq_mul]) hr (fun c y x => by rw [hs, smul_eq_mul])
  set e : Fin g → Fin g → ℂ := fun i j => if i = j then 1 else 0 with he
  refine ⟨fun i j => b (e i) (e j) / 2, fun i => fderiv ℂ κ 0 (e i) / κ 0, Complex.log (κ 0),
    fun z => ?_⟩
  have h1 : b z z = ∑ j, z j * b z (e j) := by
    have := LinearMap.pi_apply_eq_sum_univ (bilinForm z) z
    simpa [bilinForm, he] using this
  have h2 : ∀ j, b z (e j) = ∑ i, z i * b (e i) (e j) := by
    intro j
    have := LinearMap.pi_apply_eq_sum_univ (bilinForm.flip (e j)) z
    simpa [bilinForm, he] using this
  have hQuadForm : z ⬝ᵥ (fun i j => b (e i) (e j) / 2) *ᵥ z = b z z / 2 := by
    rw [h1]
    simp only [h2, dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_div]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hFderivExpand : fderiv ℂ κ 0 z = ∑ i, z i * fderiv ℂ κ 0 (e i) := by
    have := LinearMap.pi_apply_eq_sum_univ (fderiv ℂ κ 0 : (Fin g → ℂ) →ₗ[ℂ] ℂ) z
    simpa [he] using this
  have ha : (fun i => fderiv ℂ κ 0 (e i) / κ 0) ⬝ᵥ z = logDerivative2 κ z 0 := by
    simp only [logDerivative2, hFderivExpand, dotProduct, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [(hasDerivI z).2, hQuadForm, ha]
  simp only [hb, Complex.exp_add, Complex.exp_log (hQuad3 0)]
  ring

end ArithmeticCore.AbelianHeights2
