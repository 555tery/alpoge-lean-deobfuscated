/- Reading edition
Constructs scale-invariant projective neighborhoods and combines derivative estimates for
holomorphic discs with a positive lower bound on chain lengths to establish amplified
growth.
-/

import P.Hyperbolicity.P.ProofStepInterfaceProps
import P.Hyperbolicity.C.ChainDistanceEstimates
import P.Hyperbolicity.H.HolomorphicDiscZeroRemoval

noncomputable section

open Metric Set Filter Topology

namespace ArithmeticCore.Hyperbolic2.Log2

open ChainDistanceEstimates HolomorphicDiscZeroRemoval

variable {N M : ℕ}

private theorem eval_smul_of_homogeneous27 {p : MvPolynomial (Fin N) ℂ} {d : ℕ} (hp : p.IsHomogeneous d)
    (c : ℂ) (x : ComplexVec N) : MvPolynomial.eval (c • x) p = c ^ d * MvPolynomial.eval x p := by
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  simp only [map_sum, Finset.mul_sum, MvPolynomial.eval_monomial]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hd : (m.sum fun _ k => k) = d := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hp (MvPolynomial.mem_support_iff.1 hm)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [Finsupp.prod_mul, ← hd, Finsupp.prod, Finsupp.sum, Finset.prod_pow_eq_pow_sum]
  ring

private theorem differentiable_polynomial_eval (p : MvPolynomial (Fin N) ℂ) :
    Differentiable ℂ fun x : ComplexVec N => MvPolynomial.eval x p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, MvPolynomial.eval_X]; exact hp.mul (differentiable_apply i)

private theorem sq_norm_pos {x : ComplexVec N} (hx : x ≠ 0) : 0 < normSq2 x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.2 hi) 2⟩

private theorem sq_norm_smul (c : ℂ) (v : ComplexVec N) : normSq2 (c • v) = ‖c‖ ^ 2 * normSq2 v := by
  simp [normSq2, mul_pow, Finset.mul_sum]

private theorem sq_norm_nonneg (v : ComplexVec N) : 0 ≤ normSq2 v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private def projectiveGauge (ρ : ℝ) (y x : ComplexVec N) : ℝ :=
  ρ * ‖star y ⬝ᵥ x‖ ^ 2 - normSq2 ((normSq2 y : ℂ) • x - (star y ⬝ᵥ x) • y)

private theorem continuous_projective_gauge (ρ : ℝ) (y : ComplexVec N) : Continuous (projectiveGauge ρ y) := by
  show Continuous fun x => projectiveGauge ρ y x
  simp only [projectiveGauge, normSq2, dotProduct]
  fun_prop

private theorem projective_gauge_smul (ρ : ℝ) (y x : ComplexVec N) (c : ℂ) :
    projectiveGauge ρ y (c • x) = ‖c‖ ^ 2 * projectiveGauge ρ y x := by
  have h1 : (normSq2 y : ℂ) • (c • x) - (star y ⬝ᵥ (c • x)) • y =
      c • ((normSq2 y : ℂ) • x - (star y ⬝ᵥ x) • y) := by
    rw [dotProduct_smul, smul_eq_mul, smul_sub, smul_comm c (normSq2 y : ℂ) x, mul_smul]
  rw [projectiveGauge, projectiveGauge, h1, sq_norm_smul, dotProduct_smul, smul_eq_mul, norm_mul]
  ring

private theorem projective_gauge_on_ray (ρ : ℝ) (y : ComplexVec N) (c : ℂ) :
    projectiveGauge ρ y (c • y) = ρ * ‖c‖ ^ 2 * normSq2 y ^ 2 := by
  have hDotSelfEqNormSq : star y ⬝ᵥ y = (normSq2 y : ℂ) := by
    simp [dotProduct, normSq2, Complex.conj_mul']
  have h0 : (normSq2 y : ℂ) • (c • y) - (star y ⬝ᵥ (c • y)) • y = 0 := by
    rw [dotProduct_smul, hDotSelfEqNormSq, smul_smul, smul_eq_mul, mul_comm c, sub_self]
  rw [projectiveGauge, h0, dotProduct_smul, hDotSelfEqNormSq, smul_eq_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (sq_norm_nonneg y)]
  simp [normSq2]
  ring

private theorem projective_gauge_mono {ρ ρ' : ℝ} (h : ρ ≤ ρ') (y x : ComplexVec N) : projectiveGauge ρ y x ≤ projectiveGauge ρ' y x := by
  unfold projectiveGauge
  gcongr

private theorem sq_norm_add_le (u v : ComplexVec N) : normSq2 (u + v) ≤ 2 * normSq2 u + 2 * normSq2 v := by
  unfold normSq2
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 := norm_add_le (u i) (v i)
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (‖u i‖ - ‖v i‖), norm_nonneg (u i), norm_nonneg (v i), norm_nonneg (u i + v i)]

private theorem sq_norm_le_dim_mul_norm_sq2 (v : ComplexVec N) : normSq2 v ≤ N * ‖v‖ ^ 2 := by
  unfold normSq2
  calc ∑ i, ‖v i‖ ^ 2 ≤ ∑ _i : Fin N, ‖v‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => by gcongr; exact norm_le_pi_norm v i
    _ = N * ‖v‖ ^ 2 := by simp

private theorem norm_le_sqrt_sq_norm (v : ComplexVec N) : ‖v‖ ≤ Real.sqrt (normSq2 v) := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
  refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
  exact Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)

private theorem normalized_bounds_of_gauge_pos {y x : ComplexVec N} (hy : 0 < normSq2 y) {ρ : ℝ} (hρ : ρ ≤ normSq2 y / 4)
    (hx : 0 < projectiveGauge ρ y x) : star y ⬝ᵥ x ≠ 0 ∧ normSq2 ((star y ⬝ᵥ x)⁻¹ • x) ≤ 3 / normSq2 y ∧
      1 / (4 * normSq2 y) ≤ normSq2 ((star y ⬝ᵥ x)⁻¹ • x) := by
  unfold projectiveGauge at hx
  set l := star y ⬝ᵥ x with hlDef
  have hl : l ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hx
    nlinarith [sq_norm_nonneg ((normSq2 y : ℂ) • x - (0 : ℂ) • y)]
  set Z := l⁻¹ • x
  set W := (normSq2 y : ℂ) • Z - y
  have hW : (normSq2 y : ℂ) • x - l • y = l • W := by
    ext i
    simp only [W, Z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
  have hNormSqPos : 0 < ‖l‖ ^ 2 := by positivity
  have hNormSqLtRho : normSq2 W < ρ := by
    rw [hW, sq_norm_smul] at hx
    nlinarith
  have hNormSqSmul : normSq2 ((normSq2 y : ℂ) • Z) = normSq2 y ^ 2 * normSq2 Z := by
    rw [sq_norm_smul, Complex.norm_real, Real.norm_of_nonneg hy.le]
  have hTriangleW := sq_norm_add_le W y
  have hlo := sq_norm_add_le ((normSq2 y : ℂ) • Z) (-W)
  rw [show W + y = (normSq2 y : ℂ) • Z by simp [W], hNormSqSmul] at hTriangleW
  rw [show (normSq2 y : ℂ) • Z + -W = y by simp [W], hNormSqSmul,
    show normSq2 (-W) = normSq2 W by simpa using sq_norm_smul (-1) W] at hlo
  have h0 := sq_norm_nonneg W
  refine ⟨hl, ?_, ?_⟩
  · rw [le_div_iff₀ hy]
    nlinarith
  · rw [div_le_iff₀ (by positivity)]
    nlinarith

private theorem disc_derivative_bound_of_gauge_pos (hG : GramExistenceAndDeterminantChange) {y : ComplexVec N} (hy : y ≠ 0) {ρ : ℝ}
    (hρ : ρ ≤ normSq2 y / 4) : ∃ K : ℝ, ∀ (X : ℂ → ComplexVec N) (s : ℝ), 0 < s → DifferentiableOn ℂ X (ball 0 s) →
      (∀ z ∈ ball (0 : ℂ) s, 0 < projectiveGauge ρ y (X z)) → projectiveMetricSq (X 0) (deriv X 0) ≤ K / s ^ 2 := by
  have hny : 0 < normSq2 y := sq_norm_pos hy
  refine ⟨48 * N, fun X s hs hX hGaugeSub => ?_⟩
  set l : ComplexVec N → ℂ := fun x => star y ⬝ᵥ x with hlDef
  have hLDiff : Differentiable ℂ l := by
    simp only [hlDef, dotProduct]
    fun_prop
  set Z : ℂ → ComplexVec N := fun z => (l (X z))⁻¹ • X z with hZDef
  have hb := fun z hz => normalized_bounds_of_gauge_pos hny hρ (hGaugeSub z hz)
  have h0s : (0 : ℂ) ∈ ball (0 : ℂ) s := mem_ball_self hs
  have hLXDiffOn : DifferentiableOn ℂ (fun z => l (X z)) (ball 0 s) := hLDiff.comp_differentiableOn hX
  have hZDiffOn : DifferentiableOn ℂ Z (ball 0 s) :=
    (hLXDiffOn.inv fun z hz => (hb z hz).1).smul hX
  have hZDiffAt : DifferentiableAt ℂ Z 0 := hZDiffOn.differentiableAt (isOpen_ball.mem_nhds h0s)
  have hLXDiffAt : DifferentiableAt ℂ (fun z => l (X z)) 0 := hLXDiffOn.differentiableAt (isOpen_ball.mem_nhds h0s)
  have heq : (fun z => l (X z) • Z z) =ᶠ[𝓝 0] X := by
    filter_upwards [isOpen_ball.mem_nhds h0s] with z hz
    simp only [Z]
    rw [smul_smul, mul_inv_cancel₀ (show l (X z) ≠ 0 from (hb z hz).1), one_smul]
  have hDerivX : deriv X 0 = l (X 0) • deriv Z 0 + deriv (fun z => l (X z)) 0 • Z 0 :=
    ((hLXDiffAt.hasDerivAt.smul hZDiffAt.hasDerivAt).congr_of_eventuallyEq heq.symm).deriv
  have hXZeroEq3 : X 0 = l (X 0) • Z 0 := heq.eq_of_nhds.symm
  obtain ⟨hl, hZ0Aux, hInitialLower⟩ := hb 0 h0s
  have hZPos2 : 0 < normSq2 (Z 0) := lt_of_lt_of_le (by positivity) hInitialLower
  have hZne : Z 0 ≠ 0 := fun h => by simp [h, normSq2] at hZPos2
  obtain ⟨-, -, hDerivEst, hinv⟩ := ((hG N 0).2 (Z 0) hZne).2 (deriv Z 0)
  have hf : projectiveMetricSq (X 0) (deriv X 0) = projectiveMetricSq (Z 0) (deriv Z 0) := by
    have h1 := hinv (l (X 0)) (deriv (fun z => l (X z)) 0) hl
    rw [← hXZeroEq3, ← hDerivX] at h1
    exact h1
  set T := Real.sqrt (3 / normSq2 y)
  have hHalfPos : 0 < s / 2 := half_pos hs
  have hClosedBallSub : closedBall (0 : ℂ) (s / 2) ⊆ ball 0 s := closedBall_subset_ball (half_lt_self hs)
  have hClosureSub : closure (ball (0 : ℂ) (s / 2)) ⊆ ball 0 s := by rwa [closure_ball _ hHalfPos.ne']
  have hC := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hHalfPos (hZDiffOn.mono hClosureSub).diffContOnCl
    (C := T) fun z hz => (norm_le_sqrt_sq_norm _).trans (Real.sqrt_le_sqrt
      (hb z (hClosedBallSub (sphere_subset_closedBall hz))).2.1)
  have hTSq : T ^ 2 = 3 / normSq2 y := Real.sq_sqrt (by positivity)
  have hDerivSqLe : ‖deriv Z 0‖ ^ 2 ≤ (T / (s / 2)) ^ 2 := by gcongr
  have hN := sq_norm_le_dim_mul_norm_sq2 (deriv Z 0)
  have hfd := hDerivEst
  rw [hf]
  calc projectiveMetricSq (Z 0) (deriv Z 0) ≤ normSq2 (deriv Z 0) / normSq2 (Z 0) := hfd
    _ ≤ normSq2 (deriv Z 0) * (4 * normSq2 y) := by
        rw [div_le_iff₀ hZPos2]
        have := sq_norm_nonneg (deriv Z 0)
        rw [div_le_iff₀ (by positivity)] at hInitialLower
        nlinarith
    _ ≤ N * (T / (s / 2)) ^ 2 * (4 * normSq2 y) := by
        gcongr
        exact hN.trans (by gcongr)
    _ = 48 * N / s ^ 2 := by
        rw [div_pow, hTSq]
        field_simp
        ring

private theorem eq_zero_of_sq_norm_eq_zero {x : ComplexVec N} (hx : normSq2 x = 0) : x = 0 := by
  funext i
  have h := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).1 hx i (Finset.mem_univ _)
  simpa using h

private theorem exists_normalized_cone_point (hConeAxiom : ConeGeometry3) {n : ℕ} {C : Cone N n} {x : ComplexVec N} (hx : x ∈ C.periodPoints2) :
    ∃ s : ℂ, s ≠ 0 ∧ s⁻¹ • x ∈ C.periodPoints2 ∧ normSq2 (s⁻¹ • x) = 1 ∧ x = s • (s⁻¹ • x) := by
  have hpos := sq_norm_pos hx.1
  have hs : (Real.sqrt (normSq2 x) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 hpos)
  refine ⟨Real.sqrt (normSq2 x), hs, (((hConeAxiom N n C).2.2 x hx).1 _ (inv_ne_zero hs)).1, ?_, ?_⟩
  · rw [sq_norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
      Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  · rw [smul_smul, mul_inv_cancel₀ hs, one_smul]

private theorem exists_gauge_avoiding_closed_set (hConeAxiom : ConeGeometry3) {n : ℕ} {C : Cone N n} {y : ComplexVec N} (hy : y ∈ C.periodPoints2)
    {Q : ComplexVec N → Prop} (hQ : IsClosed {x | Q x}) (hQs : ∀ x ∈ C.periodPoints2, ∀ c : ℂ, c ≠ 0 → Q (c • x) → Q x)
    (hNotScaled : ∀ c : ℂ, c ≠ 0 → ¬ Q (c • y)) : ∃ ρ > 0, ∀ x ∈ C.periodPoints2, 0 ≤ projectiveGauge ρ y x → ¬ Q x := by
  set Z := {x ∈ C.periodPoints2 | normSq2 x = 1} ∩ {x | Q x} with hZDef
  have hZCompact : IsCompact Z := (hConeAxiom N n C).1.inter_right hQ
  set g : ComplexVec N → ℝ := fun x => normSq2 ((normSq2 y : ℂ) • x - (star y ⬝ᵥ x) • y) with hgDef
  set f : ComplexVec N → ℝ := fun x => ‖star y ⬝ᵥ x‖ ^ 2 with hF4
  have hGaugeEq : ∀ ρ x, projectiveGauge ρ y x = ρ * f x - g x := fun ρ x => rfl
  have hGCont : Continuous g := by
    have h1 := continuous_projective_gauge 0 y
    have : g = fun x => - projectiveGauge 0 y x := by funext x; simp [hGaugeEq, f]
    rw [this]; exact h1.neg
  have hfc : Continuous f := by
    have h1 := (continuous_projective_gauge 1 y).add hGCont
    have : f = fun x => projectiveGauge 1 y x + g x := by funext x; simp [hGaugeEq]
    rw [this]; exact h1
  have hGPos : ∀ x ∈ Z, 0 < g x := by
    rintro x ⟨⟨hx, hx1⟩, hQx⟩
    rcases (show (0 : ℝ) ≤ g x from Finset.sum_nonneg fun _ _ => by positivity).lt_or_eq with h | h
    · exact h
    exfalso
    have h0 := eq_zero_of_sq_norm_eq_zero h.symm
    have hny : (normSq2 y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (sq_norm_pos hy.1).ne'
    have hxy : x = ((normSq2 y : ℂ)⁻¹ * (star y ⬝ᵥ x)) • y := by
      rw [mul_smul, ← sub_eq_zero.1 h0, smul_smul, inv_mul_cancel₀ hny, one_smul]
    have hc : (normSq2 y : ℂ)⁻¹ * (star y ⬝ᵥ x) ≠ 0 := by
      intro hc
      rw [hc, zero_smul] at hxy
      rw [hxy] at hx1
      simp [normSq2] at hx1
    exact hNotScaled _ hc (hxy ▸ hQx)
  obtain ⟨ρ, hρ, hGaugeNeg⟩ : ∃ ρ > 0, ∀ x ∈ Z, projectiveGauge ρ y x < 0 := by
    rcases Z.eq_empty_or_nonempty with hE | hNonzero
    · exact ⟨1, one_pos, by simp [hE]⟩
    obtain ⟨xMin, hxm, hMin⟩ := hZCompact.exists_isMinOn hNonzero hGCont.continuousOn
    obtain ⟨xM, hxMMem, hmax⟩ := hZCompact.exists_isMaxOn hNonzero hfc.continuousOn
    have hm := hGPos xMin hxm
    have hB : 0 ≤ f xM := by positivity
    refine ⟨g xMin / (f xM + 1), by positivity, fun x hx => ?_⟩
    rw [hGaugeEq]
    have h1 : f x ≤ f xM := hmax hx
    have h2 : g xMin ≤ g x := hMin hx
    have h3 : g xMin / (f xM + 1) * f x ≤ g xMin / (f xM + 1) * f xM := by gcongr
    have h4 : g xMin / (f xM + 1) * f xM < g xMin := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  refine ⟨ρ, hρ, fun x hx hw hQx => ?_⟩
  obtain ⟨s, hs, hx1, hn1, hxs⟩ := exists_normalized_cone_point hConeAxiom hx
  have hQScaled : Q (s⁻¹ • x) := hQs _ hx1 s hs (hxs ▸ hQx)
  have hw1 := hGaugeNeg _ ⟨⟨hx1, hn1⟩, hQScaled⟩
  rw [hxs, projective_gauge_smul] at hw
  have : 0 < ‖s‖ ^ 2 := by positivity
  nlinarith

private theorem chain_length_lower_bound_on_boundary (hConeAxiom : ConeGeometry3) {n : ℕ} {C : Cone N n} {S Δ : Set (ComplexVec M)}
    (hSmulMem12 : ∀ p ∈ S, ∀ c : ℂ, c ≠ 0 → c • p ∈ S) (hSeparated5 : importedHyperbolicModulo S Δ) {A : ComplexVec N → ComplexVec M} {d : ℕ}
    (hA : Differentiable ℂ A) (hAs : ∀ (c : ℂ) x, A (c • x) = c ^ d • A x) {U : Set (ComplexVec N)}
    (hU : IsOpen U) (hMapsTo14 : ∀ x ∈ C.periodPoints2 ∩ U, A x ∈ S) {y : ComplexVec N} (hy : y ∈ C.periodPoints2) (hyU : y ∈ U)
    (hAyNotMem : A y ∉ Δ) {ρ : ℝ} (hρ : 0 < ρ) (hGaugeSub : ∀ x ∈ C.periodPoints2, 0 ≤ projectiveGauge ρ y x → x ∈ U)
    (hinj : ∀ x ∈ C.periodPoints2, x ∈ U → ∀ c : ℂ, A x = c • A y → ∃ μ : ℂ, μ ≠ 0 ∧ x = μ • y) :
    ∃ δ > 0, ∀ x ∈ C.periodPoints2, projectiveGauge ρ y x = 0 → ∀ c : ℂ, c ≠ 0 → ∀ L, ImportedChain S L (A y) (c • A x) → δ ≤ L := by
  by_contra hcon
  simp only [not_exists, not_and, not_forall, not_le] at hcon
  set K := {x ∈ C.periodPoints2 | normSq2 x = 1} ∩ {x | projectiveGauge ρ y x = 0} with hKDef
  have hK : IsCompact K := (hConeAxiom N n C).1.inter_right (isClosed_eq (continuous_projective_gauge ρ y) continuous_const)
  have hseq : ∀ k : ℕ, ∃ u ∈ K, ∃ L < 1 / ((k : ℝ) + 1), ImportedChain S L (A y) (A u) := by
    intro k
    obtain ⟨x, hx, hw, c, hc, L, hL, hLChain⟩ := hcon (1 / ((k : ℝ) + 1)) (by positivity)
    obtain ⟨s, hs, hx1, hn1, hxs⟩ := exists_normalized_cone_point hConeAxiom hx
    refine ⟨s⁻¹ • x, ⟨⟨hx1, hn1⟩, ?_⟩, L, hLChain, ?_⟩
    · show projectiveGauge ρ y (s⁻¹ • x) = 0
      rw [projective_gauge_smul, hw, mul_zero]
    · have h2 := chain_smul_right hL (inv_ne_zero (mul_ne_zero hc (pow_ne_zero d hs)))
      have e1 : (c * s ^ d)⁻¹ * c * s ^ d = 1 := by
        rw [mul_assoc, inv_mul_cancel₀ (mul_ne_zero hc (pow_ne_zero d hs))]
      rwa [hxs, hAs, smul_smul, smul_smul, e1, one_smul] at h2
  choose u hu L hL hch using hseq
  obtain ⟨xs, hxs, φ, hφ, hlim⟩ := hK.tendsto_subseq hu
  have hxsPeriod : xs ∈ C.periodPoints2 := hxs.1.1
  have hxsU : xs ∈ U := hGaugeSub xs hxsPeriod (le_of_eq hxs.2.symm)
  have hTendsto : Filter.Tendsto (u ∘ φ) Filter.atTop (𝓝[C.periodPoints2] xs) :=
    tendsto_nhdsWithin_iff.2 ⟨hlim, Filter.Eventually.of_forall fun k => (hu (φ k)).1.1⟩
  have hSmallChain : ∀ ε > 0, ∃ L < ε, ImportedChain S L (A y) (A xs) := by
    intro ε hε
    have hEventually := hTendsto.eventually (eventually_short_chain_near hConeAxiom hSmulMem12 hA hAs hU hMapsTo14 hxsPeriod hxsU (half_pos hε))
    have hInvSmall : ∀ᶠ k in Filter.atTop, 1 / ((φ k : ℝ) + 1) < ε / 2 := by
      obtain ⟨k₀, hk₀⟩ := exists_nat_one_div_lt (half_pos hε)
      refine Filter.eventually_atTop.2 ⟨k₀, fun k hk => lt_of_le_of_lt ?_ hk₀⟩
      have : (k₀ : ℝ) ≤ φ k := by exact_mod_cast hk.trans (hφ.id_le k)
      gcongr
    obtain ⟨k, hEvalK, hUpperK⟩ := (hEventually.and hInvSmall).exists
    obtain ⟨L', hL', hLSmul⟩ := (hEvalK 1 one_ne_zero).2
    rw [one_smul] at hLSmul
    exact ⟨L (φ k) + L', by linarith [hL (φ k)], chain_trans (hch (φ k)) hLSmul⟩
  rcases hSeparated5 (A y) (hMapsTo14 y ⟨hy, hyU⟩) (A xs) (hMapsTo14 xs ⟨hxsPeriod, hxsU⟩) hSmallChain with ⟨c, hc⟩ | ⟨hMemDelta, -⟩
  · obtain ⟨μ, hμ, hMuEq⟩ := hinj xs hxsPeriod hxsU c hc
    have h1 : projectiveGauge ρ y xs = 0 := hxs.2
    rw [hMuEq, projective_gauge_on_ray] at h1
    have hny := sq_norm_pos hy.1
    have : 0 < ρ * ‖μ‖ ^ 2 * normSq2 y ^ 2 := by positivity
    linarith
  · exact hAyNotMem hMemDelta

private theorem exists_small_log_ratio {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ε < 1 ∧ ∀ s : ℝ, 0 ≤ s → s < ε → Real.log ((1 + s) / (1 - s)) < δ := by
  have hc : ContinuousAt (fun s : ℝ => Real.log ((1 + s) / (1 - s))) 0 := by
    refine ContinuousAt.log ?_ (by norm_num)
    exact (continuous_const.add continuous_id).continuousAt.div
      (continuous_const.sub continuous_id).continuousAt (by norm_num)
  obtain ⟨ε₀, hε₀, hε⟩ := Metric.continuousAt_iff.1 hc δ hδ
  refine ⟨min ε₀ (1 / 2), lt_min hε₀ (by norm_num), (min_le_right _ _).trans_lt (by norm_num),
    fun s hs0 hs => ?_⟩
  have h1 := hε (x := s) (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hs0]; exact hs.trans_le (min_le_left _ _))
  simp only [add_zero, sub_zero, div_one, Real.log_one, Real.dist_eq] at h1
  exact (le_abs_self _).trans_lt h1

private theorem smul_mem_open_locus (hConeAxiom : ConeGeometry3) {n : ℕ} (C : Pair N n) {x : ComplexVec N} (hx : x ∈ C.openLocus)
    {c : ℂ} (hc : c ≠ 0) : c • x ∈ C.openLocus := by
  have hcx : c • x ∈ C.periodPoints2 := (((hConeAxiom N n C.toCone).2.2 x hx.1).1 c hc).1
  refine ⟨hcx, ((C.fibre _ hcx).2.2.2.2).1 fun V hV => ?_⟩
  have hVx : C.IsTangent2 x V := by
    have := (((hConeAxiom N n C.toCone).2.2 (c • x) hcx).1 c⁻¹ (inv_ne_zero hc)).2 V hV
    rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
  obtain ⟨c', hc'⟩ := ((C.fibre x hx.1).2.2.2.2).2 hx.2 V hVx
  refine ⟨(c ^ C.e)⁻¹ • c', ?_⟩
  rw [← hc']
  funext l
  simp only [evalFieldCombination, Pi.smul_apply, smul_eq_mul, eval_smul_of_homogeneous27 (C.degrees.1 _ l)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hce : c ^ C.e ≠ 0 := pow_ne_zero _ hc
  field_simp

theorem amplified_growth : ConsequenceOfInitialAndIdempotence := by
  intro hG hConeAxiom N n M e e' C S Δ a₀ b h hS0 hSmulMem12 hSeparated5 he hb ha hloc hab y hy hhy hAyNotMem
  set A : ComplexVec N → ComplexVec M := fun x i => MvPolynomial.eval x (a₀ i) with hADef
  set B : ComplexVec M → ComplexVec N := fun q l => MvPolynomial.eval q (b l) with hBDef
  have hADiff : Differentiable ℂ A := differentiable_pi.2 fun i => differentiable_polynomial_eval (a₀ i)
  have hAs : ∀ (c : ℂ) x, A (c • x) = c ^ e' • A x := fun c x => funext fun i => by
    simp [A, eval_smul_of_homogeneous27 (ha i)]
  have hBs : ∀ (c : ℂ) q, B (c • q) = c ^ e • B q := fun c q => funext fun l => by
    simp [B, eval_smul_of_homogeneous27 (hb l)]
  have hBA : ∀ x ∈ C.periodPoints2, B (A x) = MvPolynomial.eval x h • x := fun x hx => funext fun l => by
    simpa [B, A] using hab x hx l
  have hB0 : B 0 = 0 := by
    have := hBs 0 0
    rwa [zero_smul, zero_pow he.ne', zero_smul] at this
  have hImageMemInsert : ∀ x ∈ C.openLocus, A x ∈ insert 0 S := by
    intro x hx
    obtain ⟨a, haS, hrel⟩ := hloc x hx
    by_cases h0 : A x = 0
    · exact Or.inl h0
    refine Or.inr (mem_of_proportional_ne_zero hS0 hSmulMem12 haS h0 fun i j => ?_)
    simpa [A] using hrel x hx.1 i j
  set U : Set (ComplexVec N) := {x | MvPolynomial.eval x h ≠ 0} ∩ {x | ∃ l, MvPolynomial.eval x (C.basePolys l) ≠ 0}
    with hUDef2
  have hU : IsOpen U := by
    refine (isOpen_ne_fun (MvPolynomial.continuous_eval h) continuous_const).inter ?_
    rw [Set.ofPred_exists]
    exact isOpen_iUnion fun l => isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const
  have hMapsTo14 : ∀ x ∈ C.periodPoints2 ∩ U, A x ∈ S := by
    rintro x ⟨hx, hxU⟩
    rcases hImageMemInsert x ⟨hx, hxU.2⟩ with h0 | h0
    · exfalso
      have h1 := hBA x hx
      rw [show A x = 0 from h0, hB0] at h1
      exact smul_ne_zero hxU.1 hx.1 h1.symm
    · exact h0
  have hPeriodSmul : ∀ x ∈ C.periodPoints2, ∀ c : ℂ, c ≠ 0 → c • x ∈ C.periodPoints2 := fun x hx c hc =>
    (((hConeAxiom N n C.toCone).2.2 x hx).1 c hc).1
  have hUs : ∀ x ∈ C.periodPoints2, ∀ c : ℂ, c ≠ 0 → x ∈ U → c • x ∈ U := by
    intro x hx c hc hxU
    refine ⟨fun hcx => ?_, (smul_mem_open_locus hConeAxiom C ⟨hx, hxU.2⟩ hc).2⟩
    have h1 := hBA (c • x) (hPeriodSmul x hx c hc)
    rw [hAs, hBs, hBA x hx] at h1
    have h2 : MvPolynomial.eval (c • x) h = 0 := hcx
    rw [h2, zero_smul, smul_smul] at h1
    exact smul_ne_zero (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hc)) hxU.1) hx.1 h1
  have hyU : y ∈ U := ⟨hhy, hy.2⟩
  obtain ⟨ρ₁, hRho1Pos, hRho1Avoid⟩ := exists_gauge_avoiding_closed_set hConeAxiom hy.1 (Q := fun x => x ∉ U) hU.isClosed_compl
    (fun x hx c hc hQ hxU => hQ (hUs x hx c hc hxU))
    (fun c hc hQ => hQ (hUs y hy.1 c hc hyU))
  have hny : 0 < normSq2 y := sq_norm_pos hy.1.1
  set ρ := min ρ₁ (normSq2 y / 4) with hRhoDef
  have hRhoPos : 0 < ρ := lt_min hRho1Pos (by positivity)
  have hGaugeSub : ∀ x ∈ C.periodPoints2, 0 ≤ projectiveGauge ρ y x → x ∈ U := fun x hx hw =>
    not_not.1 (hRho1Avoid x hx (hw.trans (projective_gauge_mono (min_le_left _ _) y x)))
  have hinj : ∀ x ∈ C.periodPoints2, x ∈ U → ∀ c : ℂ, A x = c • A y → ∃ μ : ℂ, μ ≠ 0 ∧ x = μ • y := by
    intro x hx hxU c hc
    have h1 := hBA x hx
    rw [hc, hBs, hBA y hy.1, smul_smul] at h1
    refine ⟨(MvPolynomial.eval x h)⁻¹ * (c ^ e * MvPolynomial.eval y h), ?_, ?_⟩
    · rintro h0
      apply hx.1
      have h3 : c ^ e * MvPolynomial.eval y h = 0 :=
        (mul_eq_zero.1 h0).resolve_left (inv_ne_zero hxU.1)
      have h2 : MvPolynomial.eval x h • x = 0 := by
        rw [← h1, h3, zero_smul]
      exact (smul_eq_zero.1 h2).resolve_left hxU.1
    · rw [mul_smul, h1, smul_smul, inv_mul_cancel₀ hxU.1, one_smul]
  obtain ⟨δ, hδ, hDeltaProp⟩ := chain_length_lower_bound_on_boundary hConeAxiom hSmulMem12 hSeparated5 hADiff hAs hU hMapsTo14 hy.1 hyU hAyNotMem hRhoPos hGaugeSub hinj
  obtain ⟨ε, hε0, hEpsSmall, hEpsBound⟩ := exists_small_log_ratio (half_pos hδ)
  obtain ⟨K, hK⟩ := disc_derivative_bound_of_gauge_pos hG hy.1.1 (min_le_right _ _)
  refine ⟨K / (ε / 2) ^ 2, ?_⟩
  have hwy : 0 < projectiveGauge ρ y y := by
    have h1 := projective_gauge_on_ray ρ y 1
    rw [one_smul, norm_one] at h1
    rw [h1]
    positivity
  have hGaugeEventually : ∀ᶠ x in 𝓝 y, 0 < projectiveGauge ρ y x :=
    (continuous_projective_gauge ρ y).continuousAt.eventually (lt_mem_nhds hwy)
  have hShortChain := eventually_short_chain_near hConeAxiom hSmulMem12 hADiff hAs hU hMapsTo14 hy.1 hyU (half_pos hδ)
  rw [eventually_nhdsWithin_iff] at hShortChain
  filter_upwards [hGaugeEventually, hShortChain] with x hx1 hx2
  intro X hX hXZeroEq3
  have hXPeriod : x ∈ C.periodPoints2 := hXZeroEq3 ▸ (hX.2 0 (mem_ball_self one_pos)).1
  set F : ℂ → ComplexVec M := fun z => A (X z) with hFDef
  have hF : DifferentiableOn ℂ F (ball 0 1) := hADiff.comp_differentiableOn hX.1
  have hFMem : ∀ z ∈ ball (0 : ℂ) 1, F z ∈ insert 0 S := fun z hz => hImageMemInsert _ (hX.2 z hz)
  have hLocalLift : ∀ z ∈ ball (0 : ℂ) 1, ∃ E : ℂ → ComplexVec M, ContinuousAt E z ∧ E z ∈ S ∧
      ∀ᶠ ζ in 𝓝 z, ∀ i j, E ζ i * F ζ j = E ζ j * F ζ i := by
    intro z hz
    obtain ⟨a, haS, hrel⟩ := hloc (X z) (hX.2 z hz)
    have hEvalDiff : Differentiable ℂ fun x : ComplexVec N => fun i => MvPolynomial.eval x (a i) :=
      differentiable_pi.2 fun i => differentiable_polynomial_eval (a i)
    refine ⟨fun ζ i => MvPolynomial.eval (X ζ) (a i),
      hEvalDiff.continuous.continuousAt.comp (hX.1.continuousOn.continuousAt (isOpen_ball.mem_nhds hz)), haS, ?_⟩
    filter_upwards [isOpen_ball.mem_nhds hz] with ζ hζ
    intro i j
    simpa [F, A] using hrel (X ζ) (hX.2 ζ hζ).1 i j
  have hDenNeZero : ∀ z ∈ ball (0 : ℂ) 1, X z ∈ U → F z ≠ 0 := fun z hz hXU h0 =>
    hS0 (h0 ▸ hMapsTo14 (X z) ⟨(hX.2 z hz).1, hXU⟩)
  have hxU : x ∈ U := hGaugeSub x hXPeriod hx1.le
  have hF0 : F 0 ≠ 0 := hDenNeZero 0 (mem_ball_self one_pos) (hXZeroEq3 ▸ hxU)
  obtain ⟨G, hG3, hGMem, hGBound⟩ := exists_nonvanishing_disc_lift hS0 hSmulMem12 hF hFMem hLocalLift hF0 (r := 1 / 2) (by norm_num)
  have hHalfEpsLt : ε / 2 < 1 / 2 := by linarith
  have hGaugePosBall : ∀ z ∈ ball (0 : ℂ) (ε / 2), 0 < projectiveGauge ρ y (X z) := by
    intro z hz
    by_contra hle'
    have hle := not_lt.1 hle'
    have hSegmentMem : ∀ t ∈ Icc (0 : ℝ) 1, ((t : ℂ) • z) ∈ ball (0 : ℂ) (ε / 2) := by
      intro t ht
      rw [mem_ball_zero_iff] at hz ⊢
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      calc t * ‖z‖ ≤ 1 * ‖z‖ := by gcongr; exact ht.2
        _ < ε / 2 := by rw [one_mul]; exact hz
    have hsub : ball (0 : ℂ) (ε / 2) ⊆ ball 0 1 := ball_subset_ball (by linarith)
    have hcont : ContinuousOn (fun t : ℝ => projectiveGauge ρ y (X ((t : ℂ) • z))) (Icc 0 1) := by
      refine (continuous_projective_gauge ρ y).comp_continuousOn ?_
      refine (hX.1.continuousOn.mono hsub).comp (by fun_prop : Continuous fun t : ℝ => (t : ℂ) • z).continuousOn
        (fun t ht => hSegmentMem t ht)
    have hZeroMemIcc : (0 : ℝ) ∈ Icc (projectiveGauge ρ y (X (((1 : ℝ) : ℂ) • z))) (projectiveGauge ρ y (X (((0 : ℝ) : ℂ) • z))) := by
      refine ⟨by simpa using hle, ?_⟩
      simpa [hXZeroEq3] using hx1.le
    obtain ⟨t, ht, hwt⟩ := intermediate_value_Icc' zero_le_one hcont hZeroMemIcc
    set w : ℂ := (t : ℂ) • z with hwDef
    have hw : w ∈ ball (0 : ℂ) (ε / 2) := hSegmentMem t ht
    have hw1 : w ∈ ball (0 : ℂ) 1 := hsub hw
    have hXwPeriod : X w ∈ C.periodPoints2 := (hX.2 w hw1).1
    have hUnitAt : X w ∈ U := hGaugeSub _ hXwPeriod (le_of_eq hwt.symm)
    obtain ⟨scaleFactor, hWeightLeFour, hGEq⟩ := hGBound w (ball_subset_ball hHalfEpsLt.le hw) (hDenNeZero w hw1 hUnitAt)
    obtain ⟨c0, hc0, hG0Eq⟩ := hGBound 0 (mem_ball_self (by norm_num)) hF0
    obtain ⟨L₁, hL₁, hch₁⟩ := (hx2 hXPeriod c0 hc0).1
    have hHalfMem : ∀ z' ∈ ball (0 : ℂ) 1, (1 / 2 : ℂ) * z' ∈ ball (0 : ℂ) (1 / 2) := by
      intro z' hz'
      rw [mem_ball_zero_iff] at hz' ⊢
      rw [norm_mul]
      norm_num
      linarith
    have hD : DifferentiableOn ℂ (fun z' => G ((1 / 2 : ℂ) * z')) (ball 0 1) :=
      hG3.comp (by fun_prop) hHalfMem
    have hGHalfMem : ∀ z' ∈ ball (0 : ℂ) 1, G ((1 / 2 : ℂ) * z') ∈ S := fun z' hz' => hGMem _ (hHalfMem z' hz')
    have hTwoWLt : ‖(2 : ℂ) * w‖ < ε := by
      rw [mem_ball_zero_iff] at hw
      rw [norm_mul]
      norm_num
      linarith
    have hch₂ := chain_of_disc_map (fun z' => G ((1 / 2 : ℂ) * z')) hD hGHalfMem (a := 2 * w) (c := 1)
      (hTwoWLt.trans hEpsSmall) one_ne_zero
    have hD0 : G ((1 / 2 : ℂ) * 0) = c0 • A x := by
      rw [mul_zero, hG0Eq]
      simp [F, hXZeroEq3]
    have hGScaleEq : (1 : ℂ) • G ((1 / 2 : ℂ) * (2 * w)) = scaleFactor • A (X w) := by
      rw [one_smul, show (1 / 2 : ℂ) * (2 * w) = w by ring, hGEq]
    rw [hD0, hGScaleEq] at hch₂
    have hch := chain_trans hch₁ hch₂
    have hChain := hDeltaProp (X w) hXwPeriod hwt scaleFactor hWeightLeFour _ hch
    have hEpsApplied := hEpsBound ‖(2 : ℂ) * w‖ (norm_nonneg _) hTwoWLt
    linarith
  have hXs : DifferentiableOn ℂ X (ball 0 (ε / 2)) := hX.1.mono (ball_subset_ball (by linarith))
  have := hK X (ε / 2) (by positivity) hXs hGaugePosBall
  rwa [hXZeroEq3] at this

end ArithmeticCore.Hyperbolic2.Log2
