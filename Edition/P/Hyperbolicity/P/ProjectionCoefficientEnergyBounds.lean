/- Reading edition
Bounds both Wirtinger derivative energies of the projection coefficient for bounded
analytic disks with a lower norm bound and establishes real analyticity of related
functions.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace ArithmeticCore.Hyperbolic2.JointInitialConditionStep.ProjectionCoefficientBounds

variable {N : ℕ}

theorem real_analyticAt_coord {X : ℂ → ComplexVec N} {z : ℂ} (hX : AnalyticAt ℂ X z) (i : Fin N) :
    AnalyticAt ℝ (fun t => X t i) z :=
  (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) i).analyticAt (X z)).comp hX).restrictScalars

theorem real_analyticAt_conj {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℝ f z) : AnalyticAt ℝ (fun t => star (f t)) z :=
  (Complex.conjCLE.toContinuousLinearMap.analyticAt (f z)).comp hf

theorem real_analyticAt_re {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℝ f z) : AnalyticAt ℝ (fun t => (f t).re) z :=
  (Complex.reCLM.analyticAt (f z)).comp hf

theorem real_analyticAt_im {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℝ f z) : AnalyticAt ℝ (fun t => (f t).im) z :=
  (Complex.imCLM.analyticAt (f z)).comp hf

theorem sq_norm_eq_sum_re_sq_add_im_sq (v : ComplexVec N) : normSq2 v = ∑ i, ((v i).re ^ 2 + (v i).im ^ 2) := by
  unfold normSq2; congr 1; ext i; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

theorem ofReal_normSq_eq_star_dotProduct (v : ComplexVec N) : (normSq2 v : ℂ) = star v ⬝ᵥ v := by
  unfold normSq2; simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
  congr 1; ext i; rw [Complex.star_def, Complex.conj_mul']; push_cast; ring

theorem real_analyticAt_sq_norm {X : ℂ → ComplexVec N} {z : ℂ} (hX : AnalyticAt ℂ X z) : AnalyticAt ℝ (fun t => normSq2 (X t)) z := by
  simp only [sq_norm_eq_sum_re_sq_add_im_sq]
  have : (fun t => ∑ i, ((X t i).re ^ 2 + (X t i).im ^ 2)) = ∑ i, fun t => ((X t i).re ^ 2 + (X t i).im ^ 2) := by
    ext t; simp
  rw [this]
  exact Finset.analyticAt_sum _ fun i _ => ((real_analyticAt_re (real_analyticAt_coord hX i)).pow 2).add ((real_analyticAt_im (real_analyticAt_coord hX i)).pow 2)

theorem real_analyticAt_star_dot {X V : ℂ → ComplexVec N} {z : ℂ} (hX : AnalyticAt ℂ X z) (hV : AnalyticAt ℂ V z) :
    AnalyticAt ℝ (fun t => star (X t) ⬝ᵥ V t) z := by
  have : (fun t => star (X t) ⬝ᵥ V t) = ∑ i, fun t => star (X t i) * V t i := by
    ext t; simp [dotProduct]
  rw [this]
  exact Finset.analyticAt_sum _ fun i _ => (real_analyticAt_conj (real_analyticAt_coord hX i)).mul (real_analyticAt_coord hV i)

theorem normSq_pos15 {v : ComplexVec N} (hWitness : v ≠ 0) : 0 < normSq2 v := by
  unfold normSq2
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by by_contra h; push Not at h; exact hWitness (funext h)
  exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2)
    (fun j _ => by positivity) (Finset.mem_univ i))

def HasFDerivBound (f : ℂ → ℂ) (z : ℂ) (M : ℝ) : Prop := ∃ f' : ℂ →L[ℝ] ℂ, HasFDerivAt f f' z ∧ ‖f'‖ ≤ M

theorem HasFDerivBound.mul {f g : ℂ → ℂ} {z : ℂ} {Mf derivBoundG : ℝ} (hf : HasFDerivBound f z Mf) (hg : HasFDerivBound g z derivBoundG) :
    HasFDerivBound (fun t => f t * g t) z (‖f z‖ * derivBoundG + ‖g z‖ * Mf) := by
  obtain ⟨f', hf', hfDerivBound⟩ := hf
  obtain ⟨g', hg', hFailure⟩ := hg
  refine ⟨f z • g' + g z • f', hf'.mul hg', ?_⟩
  calc ‖f z • g' + g z • f'‖ ≤ ‖f z • g'‖ + ‖g z • f'‖ := norm_add_le _ _
    _ ≤ ‖f z‖ * ‖g'‖ + ‖g z‖ * ‖f'‖ := add_le_add (norm_smul_le _ _) (norm_smul_le _ _)
    _ ≤ ‖f z‖ * derivBoundG + ‖g z‖ * Mf := by gcongr

theorem HasFDerivBound.conj {f : ℂ → ℂ} {z : ℂ} {M : ℝ} (hf : HasFDerivBound f z M) : HasFDerivBound (fun t => star (f t)) z M := by
  obtain ⟨f', hf', hfDerivBound⟩ := hf
  refine ⟨Complex.conjCLE.toContinuousLinearMap.comp f', ?_, ?_⟩
  · exact Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp z hf'
  · refine ContinuousLinearMap.opNorm_le_bound _ (le_trans (norm_nonneg _) hfDerivBound) fun h => ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
      Complex.norm_conj]
    exact (f'.le_opNorm h).trans (by gcongr)

theorem HasFDerivBound.finset_sum17 {ι : Type} (s : Finset ι) {f : ι → ℂ → ℂ} {z : ℂ} {M : ι → ℝ} (hf : ∀ i ∈ s, HasFDerivBound (f i) z (M i)) :
    HasFDerivBound (fun t => ∑ i ∈ s, f i t) z (∑ i ∈ s, M i) := by
  choose f' hf' hfDerivBound using hf
  refine ⟨∑ i ∈ s.attach, f' i.1 i.2, ?_, ?_⟩
  · have := HasFDerivAt.sum (u := s.attach) (A := fun i => f i.1) (A' := fun i => f' i.1 i.2)
      (x := z) (fun i _ => hf' i.1 i.2)
    convert this using 1
    ext t; simp only [Finset.sum_apply]; exact (Finset.sum_attach s (fun i => f i t)).symm
  · calc ‖∑ i ∈ s.attach, f' i.1 i.2‖ ≤ ∑ i ∈ s.attach, ‖f' i.1 i.2‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ s.attach, M i.1 := Finset.sum_le_sum fun i _ => hfDerivBound i.1 i.2
      _ = ∑ i ∈ s, M i := Finset.sum_attach s M


theorem HasFDerivBound.inv2 {f : ℂ → ℂ} {z : ℂ} {M : ℝ} (hf : HasFDerivBound f z M) (h0 : f z ≠ 0) :
    HasFDerivBound (fun t => (f t)⁻¹) z (M / ‖f z‖ ^ 2) := by
  obtain ⟨f', hf', hfDerivBound⟩ := hf
  have hd := ((hasFDerivAt_inv h0).restrictScalars ℝ).comp z hf'
  refine ⟨_, hd, ?_⟩
  have hp : 0 < ‖f z‖ ^ 2 := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg (le_trans (norm_nonneg _) hfDerivBound) hp.le) fun h => ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.toSpanSingleton_apply, norm_smul, norm_neg, norm_inv, norm_pow]
  rw [div_mul_eq_mul_div, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right ((f'.le_opNorm h).trans (by gcongr)) hp.le

theorem HasFDerivBound.apply {X : ℂ → ComplexVec N} {z : ℂ} (hX : DifferentiableAt ℂ X z) (i : Fin N) :
    HasFDerivBound (fun t => X t i) z ‖deriv X z‖ := by
  have h2 : HasDerivAt (fun t => X t i) (deriv X z i) z := hasDerivAt_pi.mp hX.hasDerivAt i
  refine ⟨_, h2.hasFDerivAt.restrictScalars ℝ, ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun h => ?_
  simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply, norm_smul]
  rw [mul_comm]; gcongr; exact norm_le_pi_norm (deriv X z) i

theorem HasFDerivBound.wirtinger_norms_le {f : ℂ → ℂ} {z : ℂ} {M : ℝ} (hf : HasFDerivBound f z M) : ‖exists_conjugating f z 1‖ ≤ M ∧ ‖wirtingerDbar f z 1‖ ≤ M := by
  obtain ⟨f', hf', hfDerivBound⟩ := hf
  have h1 : ‖f' 1‖ ≤ M := (f'.le_opNorm 1).trans (by simpa using hfDerivBound)
  have h2 : ‖f' (I • (1 : ℂ))‖ ≤ M := (f'.le_opNorm _).trans (by simpa using hfDerivBound)
  unfold exists_conjugating wirtingerDbar; rw [hf'.fderiv]
  constructor
  · rw [norm_div, Complex.norm_two]
    calc ‖f' 1 - I * f' (I • 1)‖ / 2 ≤ (‖f' 1‖ + ‖f' (I • 1)‖) / 2 := by
          gcongr; exact (norm_sub_le _ _).trans (by rw [norm_mul, Complex.norm_I, one_mul])
      _ ≤ M := by linarith
  · rw [norm_div, Complex.norm_two]
    calc ‖f' 1 + I * f' (I • 1)‖ / 2 ≤ (‖f' 1‖ + ‖f' (I • 1)‖) / 2 := by
          gcongr; exact (norm_add_le _ _).trans (by rw [norm_mul, Complex.norm_I, one_mul])
      _ ≤ M := by linarith

theorem HasFDerivBound.mono {f : ℂ → ℂ} {z : ℂ} {M M' : ℝ} (hf : HasFDerivBound f z M) (h : M ≤ M') : HasFDerivBound f z M' := by
  obtain ⟨f', hf', hfDerivBound⟩ := hf; exact ⟨f', hf', hfDerivBound.trans h⟩

theorem norm_sq_le_normSq5 (v : ComplexVec N) : ‖v‖ ^ 2 ≤ normSq2 v := by
  have h0 : 0 ≤ normSq2 v := Finset.sum_nonneg fun i _ => by positivity
  have : ‖v‖ ≤ Real.sqrt (normSq2 v) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => Real.le_sqrt_of_sq_le ?_
    exact Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)
  calc ‖v‖ ^ 2 ≤ Real.sqrt (normSq2 v) ^ 2 := by gcongr
    _ = normSq2 v := Real.sq_sqrt h0

theorem HasFDerivBound.star_dot_sum {X V : ℂ → ComplexVec N} {z : ℂ} (hX : DifferentiableAt ℂ X z) (hV : DifferentiableAt ℂ V z)
    {T : ℝ} (hXLe10 : ‖X z‖ ≤ T) (hVLe8 : ‖V z‖ ≤ T) :
    HasFDerivBound (fun t => ∑ i, star (X t i) * V t i) z (N * T * (‖deriv X z‖ + ‖deriv V z‖)) := by
  refine (HasFDerivBound.finset_sum17 Finset.univ fun i _ => (HasFDerivBound.apply hX i).conj.mul (HasFDerivBound.apply hV i)).mono ?_
  have : ∀ i ∈ Finset.univ, ‖star (X z i)‖ * ‖deriv V z‖ + ‖V z i‖ * ‖deriv X z‖ ≤
      T * (‖deriv X z‖ + ‖deriv V z‖) := by
    intro i _
    have a1 : ‖star (X z i)‖ ≤ T := by rw [norm_star]; exact (norm_le_pi_norm (X z) i).trans hXLe10
    have a2 : ‖V z i‖ ≤ T := (norm_le_pi_norm (V z) i).trans hVLe8
    nlinarith [norm_nonneg (deriv X z), norm_nonneg (deriv V z)]
  refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
  simp [Finset.sum_const, Finset.card_univ]; ring

theorem projection_coeff_eq_sum_mul_inv (X V : ℂ → ComplexVec N) :
    (fun t => star (X t) ⬝ᵥ V t / (normSq2 (X t) : ℂ)) =
      fun t => (∑ i, star (X t i) * V t i) * (∑ i, star (X t i) * X t i)⁻¹ := by
  funext t; rw [ofReal_normSq_eq_star_dotProduct, div_eq_mul_inv]; rfl

theorem HasFDerivBound.projection_coeff {X V : ℂ → ComplexVec N} {z : ℂ} (hX : DifferentiableAt ℂ X z) (hV : DifferentiableAt ℂ V z)
    {T : ℝ} (hXLe10 : ‖X z‖ ≤ T) (hVLe8 : ‖V z‖ ≤ T) (h1 : 1 ≤ T * ‖X z‖) :
    HasFDerivBound (fun t => star (X t) ⬝ᵥ V t / (normSq2 (X t) : ℂ)) z
      ((2 * N ^ 2 * T ^ 7 + N * T ^ 3) * (‖deriv X z‖ + ‖deriv V z‖)) := by
  rw [projection_coeff_eq_sum_mul_inv]
  have hT : 0 < T := by
    by_contra h; push Not at h; nlinarith [norm_nonneg (X z)]
  have hρ : (∑ i, star (X z i) * X z i) = (normSq2 (X z) : ℂ) := by rw [ofReal_normSq_eq_star_dotProduct]; rfl
  have hn : 1 / T ^ 2 ≤ normSq2 (X z) := by
    refine le_trans ?_ (norm_sq_le_normSq5 _)
    rw [div_le_iff₀ (by positivity)]; nlinarith [norm_nonneg (X z)]
  have hnp : 0 < normSq2 (X z) := lt_of_lt_of_le (by positivity) hn
  have hRhoBound3 : ‖∑ i, star (X z i) * X z i‖ = normSq2 (X z) := by
    rw [hρ, Complex.norm_real, Real.norm_of_nonneg hnp.le]
  have hRhoPos : (∑ i, star (X z i) * X z i) ≠ 0 := by
    intro h; rw [h, norm_zero] at hRhoBound3; linarith
  have hu := HasFDerivBound.star_dot_sum hX hV hXLe10 hVLe8
  have hr := (HasFDerivBound.star_dot_sum hX hX hXLe10 hXLe10).inv2 hRhoPos
  refine (hu.mul hr).mono ?_
  rw [hRhoBound3, norm_inv, hRhoBound3]
  have huAux : ‖∑ i, star (X z i) * V z i‖ ≤ N * T ^ 2 := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ i ∈ Finset.univ, ‖star (X z i) * V z i‖ ≤ T ^ 2 := by
      intro i _
      rw [norm_mul, norm_star, sq]
      exact mul_le_mul ((norm_le_pi_norm (X z) i).trans hXLe10) ((norm_le_pi_norm (V z) i).trans hVLe8)
        (norm_nonneg _) hT.le
    refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
    simp [Finset.sum_const, Finset.card_univ]
  set a := ‖deriv X z‖
  set b := ‖deriv V z‖
  set ρ := normSq2 (X z)
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have hinv : ρ⁻¹ ≤ T ^ 2 := by
    rw [inv_le_comm₀ hnp (by positivity)]; simpa using hn
  have hInvSqLe : (ρ ^ 2)⁻¹ ≤ T ^ 4 := by
    rw [← inv_pow]; calc (ρ⁻¹) ^ 2 ≤ (T ^ 2) ^ 2 := by gcongr
      _ = T ^ 4 := by ring
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have e1 : ‖∑ i, star (X z i) * V z i‖ * (N * T * (a + a) / ρ ^ 2) ≤ N * T ^ 2 * (N * T * (2 * a) * T ^ 4) := by
    rw [div_eq_mul_inv]
    have : N * T * (a + a) * (ρ ^ 2)⁻¹ ≤ N * T * (2 * a) * T ^ 4 := by
      rw [two_mul]; exact mul_le_mul_of_nonneg_left hInvSqLe (by positivity)
    exact mul_le_mul huAux this (by positivity) (by positivity)
  have e2 : ρ⁻¹ * (N * T * (a + b)) ≤ T ^ 2 * (N * T * (a + b)) :=
    mul_le_mul_of_nonneg_right hinv (by positivity)
  calc _ ≤ N * T ^ 2 * (N * T * (2 * a) * T ^ 4) + T ^ 2 * (N * T * (a + b)) := add_le_add e1 e2
    _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hN hN) (pow_nonneg hT.le 7), mul_nonneg hN (pow_nonneg hT.le 3)]


theorem integrableOn_deriv_norm_sq {X : ℂ → ComplexVec N} (hX : AnalyticOnNhd ℂ X (closedBall 0 1)) :
    IntegrableOn (fun z => ‖deriv X z‖ ^ 2) (ball (0 : ℂ) 1) :=
  (((hX.deriv.continuousOn).norm.pow 2).integrableOn_compact (isCompact_closedBall 0 1)).mono_set
    ball_subset_closedBall

theorem exists_projection_coeff_energy_bound (N : ℕ) (T : ℝ) : ∃ C, ∀ (X V : ℂ → ComplexVec N), isBoundedAnalyticDisk T X → isBoundedAnalyticDisk T V →
    (∀ z ∈ closedBall (0 : ℂ) 1, 1 ≤ T * ‖X z‖) →
    ∫ z in ball (0 : ℂ) 1, ‖exists_conjugating (fun t => star (X t) ⬝ᵥ V t / normSq2 (X t)) z 1‖ ^ 2 ≤ C ∧
    ∫ z in ball (0 : ℂ) 1, ‖wirtingerDbar (fun t => star (X t) ⬝ᵥ V t / normSq2 (X t)) z 1‖ ^ 2 ≤ C := by
  set K : ℝ := 2 * N ^ 2 * T ^ 7 + N * T ^ 3
  refine ⟨2 * K ^ 2 * (T + T), fun X V hX hV h1 => ?_⟩
  have hPoint4 : ∀ z ∈ ball (0 : ℂ) 1,
      ‖exists_conjugating (fun t => star (X t) ⬝ᵥ V t / normSq2 (X t)) z 1‖ ^ 2 ≤
        2 * K ^ 2 * (‖deriv X z‖ ^ 2 + ‖deriv V z‖ ^ 2) ∧
      ‖wirtingerDbar (fun t => star (X t) ⬝ᵥ V t / normSq2 (X t)) z 1‖ ^ 2 ≤
        2 * K ^ 2 * (‖deriv X z‖ ^ 2 + ‖deriv V z‖ ^ 2) := by
    intro z hz
    have hz' := ball_subset_closedBall hz
    have hb := (HasFDerivBound.projection_coeff ((hX.1 z hz').differentiableAt) ((hV.1 z hz').differentiableAt) (hX.2.1 z hz')
      (hV.2.1 z hz') (h1 z hz')).wirtinger_norms_le
    have key : ∀ w : ℝ, 0 ≤ w → w ≤ K * (‖deriv X z‖ + ‖deriv V z‖) →
        w ^ 2 ≤ 2 * K ^ 2 * (‖deriv X z‖ ^ 2 + ‖deriv V z‖ ^ 2) := by
      intro w hw hwK
      have hK : w ^ 2 ≤ (K * (‖deriv X z‖ + ‖deriv V z‖)) ^ 2 := pow_le_pow_left₀ hw hwK 2
      nlinarith [sq_nonneg (K * (‖deriv X z‖ - ‖deriv V z‖))]
    exact ⟨key _ (norm_nonneg _) hb.1, key _ (norm_nonneg _) hb.2⟩
  have hint : Integrable (fun z => 2 * K ^ 2 * (‖deriv X z‖ ^ 2 + ‖deriv V z‖ ^ 2))
      (volume.restrict (ball (0 : ℂ) 1)) :=
    ((integrableOn_deriv_norm_sq hX.1).add (integrableOn_deriv_norm_sq hV.1)).const_mul _
  have hVal2 : ∫ z in ball (0 : ℂ) 1, 2 * K ^ 2 * (‖deriv X z‖ ^ 2 + ‖deriv V z‖ ^ 2) ≤ 2 * K ^ 2 * (T + T) := by
    rw [integral_const_mul, integral_add (integrableOn_deriv_norm_sq hX.1) (integrableOn_deriv_norm_sq hV.1)]
    exact mul_le_mul_of_nonneg_left (add_le_add hX.2.2 hV.2.2) (by positivity)
  constructor
  · refine le_trans (integral_mono_of_nonneg (Eventually.of_forall fun z => by positivity) hint ?_) hVal2
    exact (ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun z hz => (hPoint4 z hz).1)
  · refine le_trans (integral_mono_of_nonneg (Eventually.of_forall fun z => by positivity) hint ?_) hVal2
    exact (ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun z hz => (hPoint4 z hz).2)


theorem real_analytic_projective_data {X V : ℂ → ComplexVec N} (hX : AnalyticOnNhd ℂ X (closedBall 0 1))
    (hV : AnalyticOnNhd ℂ V (closedBall 0 1)) (hXNeZero2 : ∀ z ∈ closedBall (0 : ℂ) 1, X z ≠ 0) :
    AnalyticOnNhd ℝ (fun t => star (X t) ⬝ᵥ V t / normSq2 (X t)) (closedBall 0 1) ∧
    AnalyticOnNhd ℝ (fun t => projectiveMetricSq (X t) (V t)) (closedBall 0 1) ∧
    AnalyticOnNhd ℝ (fun t => Real.log (normSq2 (X t))) (closedBall 0 1) := by
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · have hn := normSq_pos15 (hXNeZero2 z hz)
    exact (real_analyticAt_star_dot (hX z hz) (hV z hz)).div ((Complex.ofRealCLM.analyticAt _).comp (real_analyticAt_sq_norm (hX z hz)))
      (by exact_mod_cast hn.ne')
  · have hn := normSq_pos15 (hXNeZero2 z hz)
    have he : (fun t => projectiveMetricSq (X t) (V t)) = fun t => (normSq2 (X t) * normSq2 (V t) -
        ((star (X t) ⬝ᵥ V t).re ^ 2 + (star (X t) ⬝ᵥ V t).im ^ 2)) / normSq2 (X t) ^ 2 := by
      funext t; unfold projectiveMetricSq; rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [he]
    have hd := real_analyticAt_star_dot (hX z hz) (hV z hz)
    exact (((real_analyticAt_sq_norm (hX z hz)).mul (real_analyticAt_sq_norm (hV z hz))).sub (((real_analyticAt_re hd).pow 2).add ((real_analyticAt_im hd).pow 2))).div
      ((real_analyticAt_sq_norm (hX z hz)).pow 2) (by positivity)
  · exact AnalyticAt.comp (g := Real.log) (f := fun t => normSq2 (X t)) (analyticAt_log (normSq_pos15 (hXNeZero2 z hz)))
      (real_analyticAt_sq_norm (hX z hz))

end ArithmeticCore.Hyperbolic2.JointInitialConditionStep.ProjectionCoefficientBounds
