/- Reading edition
Proves a Harnack type comparison exp(−κ)‖X(0)‖² ≤ ‖X(z)‖² ≤ exp(κ)‖X(0)‖² on smaller discs
for nonvanishing holomorphic vector maps with bounded logarithmic energy, by
differentiating along radii.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace ArithmeticCore.Hyperbolic2.NormSqHarnackBound

variable {N : ℕ}

private lemma sum_norm_sq_nonneg26 (v : ComplexVec N) : 0 ≤ normSq2 v :=
  Finset.sum_nonneg fun i _ => by positivity

private lemma sum_norm_sq_pos2 {v : ComplexVec N} (hWitness : v ≠ 0) : 0 < normSq2 v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hWitness
  exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.2 hi) 2⟩

private lemma hasDerivAt_normSq_along_ray {X : ℂ → ComplexVec N} {z : ℂ} {t : ℝ} (hX : DifferentiableAt ℂ X (↑t * z)) :
    HasDerivAt (fun s : ℝ => normSq2 (X (↑s * z)))
      (∑ i, 2 * inner ℝ (X (↑t * z) i) ((z • deriv X (↑t * z)) i)) t := by
  have h1 : HasDerivAt (X ∘ fun w : ℂ => w * z) (z • deriv X (↑t * z)) (↑t) :=
    hX.hasDerivAt.scomp (↑t) (hasDerivAt_mul_const z)
  have h2 : HasDerivAt (fun s : ℝ => X (↑s * z)) (z • deriv X (↑t * z)) t := by
    have h3 := h1.scomp t (Complex.ofRealCLM.hasDerivAt (x := t))
    simpa [Function.comp_def] using h3
  unfold normSq2
  exact HasDerivAt.fun_sum fun i _ => ((hasDerivAt_pi.1 h2) i).norm_sq

private lemma abs_sum_two_inner_le (a b : ComplexVec N) (c : ℝ) (hc : 0 < c) (hb : ∑ i, ‖b i‖ ^ 2 ≤ c ^ 2 * normSq2 a) :
    |∑ i, 2 * inner ℝ (a i) (b i)| ≤ 2 * c * normSq2 a := by
  have key : ∀ i, |2 * inner ℝ (a i) (b i)| ≤ c * ‖a i‖ ^ 2 + ‖b i‖ ^ 2 / c := by
    intro i
    have h1 : |inner ℝ (a i) (b i)| ≤ ‖a i‖ * ‖b i‖ := abs_real_inner_le_norm _ _
    have h2 : c * ‖a i‖ ^ 2 + ‖b i‖ ^ 2 / c - 2 * (‖a i‖ * ‖b i‖) = (c * ‖a i‖ - ‖b i‖) ^ 2 / c := by
      field_simp
      ring
    have h3 : 0 ≤ (c * ‖a i‖ - ‖b i‖) ^ 2 / c := div_nonneg (sq_nonneg _) hc.le
    rw [abs_mul, abs_two]
    linarith
  calc |∑ i, 2 * inner ℝ (a i) (b i)| ≤ ∑ i, |2 * inner ℝ (a i) (b i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, (c * ‖a i‖ ^ 2 + ‖b i‖ ^ 2 / c) := Finset.sum_le_sum fun i _ => key i
    _ = c * normSq2 a + (∑ i, ‖b i‖ ^ 2) / c := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
      rfl
    _ ≤ c * normSq2 a + c ^ 2 * normSq2 a / c := by gcongr
    _ = 2 * c * normSq2 a := by
      field_simp
      ring

theorem exists_normSq_harnack_bound (hE : DiscEnergyMeanValueBound) (L r : ℝ) (hr : r < 1) :
    ∃ κ : ℝ, ∀ X : ℂ → ComplexVec N, DifferentiableOn ℂ X (ball 0 1) → (∀ z ∈ ball (0 : ℂ) 1, X z ≠ 0) →
      IntegrableOn (fun z => normSq2 (deriv X z) / normSq2 (X z)) (ball 0 1) → diskEnergy X ≤ L →
        ∀ z ∈ closedBall (0 : ℂ) r, Real.exp (-κ) * normSq2 (X 0) ≤ normSq2 (X z) ∧ normSq2 (X z) ≤ Real.exp κ * normSq2 (X 0) := by
  obtain ⟨b, hb⟩ := hE N L
  have hMaxLt : max r 0 < 1 := max_lt hr one_pos
  have hs0 : 0 < 1 - max r 0 := by linarith
  have hRatioNonneg : 0 ≤ |b| * |L| / (1 - max r 0) ^ 2 := by positivity
  have hc0 : 0 < Real.sqrt (|b| * |L| / (1 - max r 0) ^ 2 + 1) := Real.sqrt_pos.2 (by linarith)
  have hSqrtSq : Real.sqrt (|b| * |L| / (1 - max r 0) ^ 2 + 1) ^ 2 = |b| * |L| / (1 - max r 0) ^ 2 + 1 :=
    Real.sq_sqrt (by linarith)
  refine ⟨2 * Real.sqrt (|b| * |L| / (1 - max r 0) ^ 2 + 1), fun X hX hXZero hint hXProp z hz => ?_⟩
  have hz' : ‖z‖ ≤ max r 0 := (mem_closedBall_zero_iff.1 hz).trans (le_max_left _ _)
  have hDerivBound : ∀ a : ℂ, ‖a‖ ≤ max r 0 →
      normSq2 (deriv X a) ≤ |b| * |L| / (1 - max r 0) ^ 2 * normSq2 (X a) := by
    intro a ha
    have hsub : ball a (1 - max r 0) ⊆ ball (0 : ℂ) 1 := by
      intro w hw
      rw [mem_ball, dist_eq_norm] at hw
      rw [mem_ball_zero_iff]
      calc ‖w‖ = ‖(w - a) + a‖ := by rw [sub_add_cancel]
        _ ≤ ‖w - a‖ + ‖a‖ := norm_add_le _ _
        _ < 1 := by linarith
    have hnn : ∀ w, 0 ≤ normSq2 (deriv X w) / normSq2 (X w) := fun w => div_nonneg (sum_norm_sq_nonneg26 _) (sum_norm_sq_nonneg26 _)
    have hI : ∫ w in ball a (1 - max r 0), normSq2 (deriv X w) / normSq2 (X w) ≤ diskEnergy X := by
      unfold diskEnergy
      exact setIntegral_mono_set hint (ae_of_all _ hnn) hsub.eventuallyLE
    have hI0 : 0 ≤ ∫ w in ball a (1 - max r 0), normSq2 (deriv X w) / normSq2 (X w) :=
      setIntegral_nonneg measurableSet_ball fun w _ => hnn w
    have key := hb X a (1 - max r 0) hs0 (hX.mono hsub) (fun w hw => hXZero w (hsub hw)) (hint.mono_set hsub)
      (hI.trans hXProp)
    have hNormSqPos : 0 < normSq2 (X a) := sum_norm_sq_pos2 (hXZero a (by rw [mem_ball_zero_iff]; linarith))
    have h1 : (1 - max r 0) ^ 2 * (normSq2 (deriv X a) / normSq2 (X a)) ≤ |b| * |L| := by
      calc _ ≤ b * ∫ w in ball a (1 - max r 0), normSq2 (deriv X w) / normSq2 (X w) := key
        _ ≤ |b| * ∫ w in ball a (1 - max r 0), normSq2 (deriv X w) / normSq2 (X w) :=
          mul_le_mul_of_nonneg_right (le_abs_self b) hI0
        _ ≤ |b| * |L| := mul_le_mul_of_nonneg_left ((hI.trans hXProp).trans (le_abs_self L)) (abs_nonneg b)
    have h2 : normSq2 (deriv X a) / normSq2 (X a) ≤ |b| * |L| / (1 - max r 0) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    exact (div_le_iff₀ hNormSqPos).1 h2
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, ‖(↑t : ℂ) * z‖ ≤ max r 0 := by
    intro t ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    calc t * ‖z‖ ≤ 1 * max r 0 := mul_le_mul ht.2 hz' (norm_nonneg _) zero_le_one
      _ = max r 0 := one_mul _
  have hSegMem : ∀ t ∈ Icc (0 : ℝ) 1, (↑t : ℂ) * z ∈ ball (0 : ℂ) 1 := fun t ht => by
    rw [mem_ball_zero_iff]
    linarith [hmem t ht]
  have hSegPos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < normSq2 (X (↑t * z)) := fun t ht => sum_norm_sq_pos2 (hXZero _ (hSegMem t ht))
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => Real.log (normSq2 (X (↑s * z))))
      ((∑ i, 2 * inner ℝ (X (↑t * z) i) ((z • deriv X (↑t * z)) i)) / normSq2 (X (↑t * z))) t := by
    intro t ht
    have hd : DifferentiableAt ℂ X (↑t * z) := hX.differentiableAt (isOpen_ball.mem_nhds (hSegMem t ht))
    exact (hasDerivAt_normSq_along_ray hd).log (hSegPos t ht).ne'
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1,
      ‖(∑ i, 2 * inner ℝ (X (↑t * z) i) ((z • deriv X (↑t * z)) i)) / normSq2 (X (↑t * z))‖ ≤
        2 * Real.sqrt (|b| * |L| / (1 - max r 0) ^ 2 + 1) := by
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self ht
    have hPosT := hSegPos t ht'
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hPosT, div_le_iff₀ hPosT]
    apply abs_sum_two_inner_le _ _ _ hc0
    have hzNormLe2 : ‖z‖ ≤ 1 := by linarith
    calc ∑ i, ‖(z • deriv X (↑t * z)) i‖ ^ 2 ≤ normSq2 (deriv X (↑t * z)) := by
          unfold normSq2
          gcongr with i
          rw [Pi.smul_apply, smul_eq_mul, norm_mul]
          calc ‖z‖ * ‖deriv X (↑t * z) i‖ ≤ 1 * ‖deriv X (↑t * z) i‖ := by gcongr
            _ = _ := one_mul _
      _ ≤ |b| * |L| / (1 - max r 0) ^ 2 * normSq2 (X (↑t * z)) := hDerivBound _ (hmem t ht')
      _ ≤ Real.sqrt (|b| * |L| / (1 - max r 0) ^ 2 + 1) ^ 2 * normSq2 (X (↑t * z)) := by
          rw [hSqrtSq]
          gcongr
          linarith
  have hSegBound := norm_image_sub_le_of_norm_deriv_le_segment' (fun t ht => (hderiv t ht).hasDerivWithinAt) hbound 1
    (right_mem_Icc.2 zero_le_one)
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, sub_zero, mul_one] at hSegBound
  rw [Real.norm_eq_abs, abs_le] at hSegBound
  have h0 : 0 < normSq2 (X 0) := sum_norm_sq_pos2 (hXZero 0 (by simp))
  have hzNormLe2 : 0 < normSq2 (X z) := by simpa using hSegPos 1 (right_mem_Icc.2 zero_le_one)
  constructor
  · have := Real.exp_le_exp.2 (show -(2 * Real.sqrt (|b| * |L| / (1 - max r 0) ^ 2 + 1)) + Real.log (normSq2 (X 0)) ≤
      Real.log (normSq2 (X z)) by linarith)
    rwa [Real.exp_add, Real.exp_log h0, Real.exp_log hzNormLe2] at this
  · have := Real.exp_le_exp.2 (show Real.log (normSq2 (X z)) ≤
      2 * Real.sqrt (|b| * |L| / (1 - max r 0) ^ 2 + 1) + Real.log (normSq2 (X 0)) by linarith)
    rwa [Real.exp_add, Real.exp_log h0, Real.exp_log hzNormLe2] at this

end ArithmeticCore.Hyperbolic2.NormSqHarnackBound
