/- Reading edition
Combines approximate polynomial Bézout identities with closure under inversion to obtain
an exact identity while preserving square integrability of derivatives.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex Polynomial

namespace ArithmeticCore.Hyperbolic2

private lemma integrable_on_sq_norm_deriv_of_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {u : ℂ → E} {b : ℂ → ℝ} (hb : IntegrableOn b (ball 0 1))
    (hle : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv u z‖ ^ 2 ≤ b z) :
    IntegrableOn (fun z => ‖deriv u z‖ ^ 2) (ball 0 1) :=
  Integrable.mono' hb ((stronglyMeasurable_deriv u).aestronglyMeasurable.norm.pow 2)
    (ae_restrict_of_forall_mem measurableSet_ball fun z hz => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hle z hz)

private lemma disk_regular_const (c : ℂ) : IsAdmissibleFunction (fun _ : ℂ => c) := by
  refine ⟨continuousOn_const, differentiableOn_const c, ?_⟩
  simp

private lemma finite_energy_disc_add {f g : ℂ → ℂ} (hf : IsAdmissibleFunction f) (hg : IsAdmissibleFunction g) :
    IsAdmissibleFunction (fun z => f z + g z) := by
  refine ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, integrable_on_sq_norm_deriv_of_le ((hf.2.2.const_mul 2).add
    (hg.2.2.const_mul 2)) fun z hz => ?_⟩
  have hz' := isOpen_ball.mem_nhds hz
  rw [((hf.2.1.differentiableAt hz').hasDerivAt.fun_add (hg.2.1.differentiableAt hz').hasDerivAt).deriv,
    Pi.add_apply]
  have := norm_add_le (deriv f z) (deriv g z)
  nlinarith [norm_nonneg (deriv f z + deriv g z), norm_nonneg (deriv f z), norm_nonneg (deriv g z),
    sq_nonneg (‖deriv f z‖ - ‖deriv g z‖)]

private lemma finite_energy_disc_mul {f g : ℂ → ℂ} (hf : IsAdmissibleFunction f) (hg : IsAdmissibleFunction g) :
    IsAdmissibleFunction (fun z => f z * g z) := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hf.1
  obtain ⟨N, hN⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hg.1
  refine ⟨hf.1.mul hg.1, hf.2.1.mul hg.2.1, integrable_on_sq_norm_deriv_of_le ((hf.2.2.const_mul (2 * N ^ 2)).add
    (hg.2.2.const_mul (2 * M ^ 2))) fun z hz => ?_⟩
  have hz' := isOpen_ball.mem_nhds hz
  rw [((hf.2.1.differentiableAt hz').hasDerivAt.fun_mul (hg.2.1.differentiableAt hz').hasDerivAt).deriv,
    Pi.add_apply]
  have hfz := hM z (ball_subset_closedBall hz)
  have hzSpec3 := hN z (ball_subset_closedBall hz)
  have h1 := norm_add_le (deriv f z * g z) (f z * deriv g z)
  rw [norm_mul, norm_mul] at h1
  have ha : ‖deriv f z‖ * ‖g z‖ ≤ ‖deriv f z‖ * N := mul_le_mul_of_nonneg_left hzSpec3 (norm_nonneg _)
  have hb : ‖f z‖ * ‖deriv g z‖ ≤ M * ‖deriv g z‖ := mul_le_mul_of_nonneg_right hfz (norm_nonneg _)
  have hNBound : 0 ≤ N := (norm_nonneg _).trans hzSpec3
  have hMBound : 0 ≤ M := (norm_nonneg _).trans hfz
  have hs : ‖deriv f z * g z + f z * deriv g z‖ ≤ ‖deriv f z‖ * N + M * ‖deriv g z‖ := by linarith
  have hs0 := norm_nonneg (deriv f z * g z + f z * deriv g z)
  nlinarith [mul_nonneg (norm_nonneg (deriv f z)) hNBound, mul_nonneg hMBound (norm_nonneg (deriv g z)),
    sq_nonneg (‖deriv f z‖ * N - M * ‖deriv g z‖)]

private lemma finite_energy_disc_finset_sum {κ : Type} (s : Finset κ) {F : κ → ℂ → ℂ} (hF : ∀ i, IsAdmissibleFunction (F i)) :
    IsAdmissibleFunction (fun z => ∑ i ∈ s, F i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using disk_regular_const 0
  | insert a s ha ih =>
    simpa [Finset.sum_insert ha] using finite_energy_disc_add (hF a) ih

private lemma finite_energy_disc_polynomial (q : ℂ[X]) : IsAdmissibleFunction (fun z => q.eval z) := by
  refine ⟨q.continuous.continuousOn, q.differentiable.differentiableOn, ?_⟩
  have : (fun z => ‖deriv (fun z => q.eval z) z‖ ^ 2) = fun z => ‖(derivative q).eval z‖ ^ 2 := by
    funext z; rw [Polynomial.deriv]
  rw [this]
  exact ((derivative q).continuous.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall 0 1)
    |>.mono_set ball_subset_closedBall

private lemma finite_energy_disc_inv_of_half_le {h : ℂ → ℂ} (hh : IsAdmissibleFunction h)
    (hLowerBound42 : ∀ z ∈ closedBall (0 : ℂ) 1, 1 / 2 ≤ ‖h z‖) : IsAdmissibleFunction (fun z => (h z)⁻¹) := by
  have hNonzero : ∀ z ∈ closedBall (0 : ℂ) 1, h z ≠ 0 := fun z hz h0 => by
    have := hLowerBound42 z hz; rw [h0, norm_zero] at this; norm_num at this
  refine ⟨hh.1.inv₀ hNonzero, hh.2.1.inv fun z hz => hNonzero z (ball_subset_closedBall hz),
    integrable_on_sq_norm_deriv_of_le (hh.2.2.const_mul 16) fun z hz => ?_⟩
  have hz' := isOpen_ball.mem_nhds hz
  have hd := hh.2.1.differentiableAt hz'
  have hZero := hNonzero z (ball_subset_closedBall hz)
  rw [(hd.hasDerivAt.fun_inv hZero).deriv, norm_div, norm_neg, norm_pow]
  have hl := hLowerBound42 z (ball_subset_closedBall hz)
  have hq : 1 / 4 ≤ ‖h z‖ ^ 2 := by nlinarith
  have hpos : 0 < ‖h z‖ ^ 2 := by positivity
  rw [div_pow, div_le_iff₀ (by positivity)]
  have h4 : (1 / 4) ^ 2 ≤ (‖h z‖ ^ 2) ^ 2 := pow_le_pow_left₀ (by norm_num) hq 2
  nlinarith [sq_nonneg ‖deriv h z‖]

private lemma finite_energy_disc_coord {ι : Type} [Fintype ι] {f : ℂ → ι → ℂ} (hf : IsAdmissibleFunction f) (i : ι) :
    IsAdmissibleFunction (fun z => f z i) := by
  refine ⟨(continuous_apply i).comp_continuousOn hf.1, differentiableOn_pi.1 hf.2.1 i,
    integrable_on_sq_norm_deriv_of_le hf.2.2 fun z hz => ?_⟩
  have hz' := isOpen_ball.mem_nhds hz
  have hd : ∀ j, DifferentiableAt ℂ (fun z => f z j) z := fun j =>
    (differentiableOn_pi.1 hf.2.1 j).differentiableAt hz'
  have : deriv (fun z => f z i) z = deriv f z i := by rw [deriv_pi hd]
  rw [this]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (deriv f z) i) 2

private lemma finite_energy_disc_of_coords {ι : Type} [Fintype ι] {g : ℂ → ι → ℂ} (hg : ∀ i, IsAdmissibleFunction (fun z => g z i)) :
    IsAdmissibleFunction g := by
  refine ⟨continuousOn_pi.2 fun i => (hg i).1, differentiableOn_pi.2 fun i => (hg i).2.1,
    integrable_on_sq_norm_deriv_of_le (integrable_finsetSum Finset.univ fun i _ => (hg i).2.2) fun z hz => ?_⟩
  have hz' := isOpen_ball.mem_nhds hz
  rw [deriv_pi fun j => ((hg j).2.1).differentiableAt hz']
  set v : ι → ℂ := fun i => deriv (fun z => g z i) z
  have hS : 0 ≤ ∑ i, ‖v i‖ ^ 2 := Finset.sum_nonneg fun i _ => by positivity
  have hle : ‖v‖ ≤ Real.sqrt (∑ i, ‖v i‖ ^ 2) := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2
    fun i => Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2)
      (fun i _ => by positivity) (Finset.mem_univ i))
  calc ‖v‖ ^ 2 ≤ Real.sqrt (∑ i, ‖v i‖ ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = ∑ i, ‖v i‖ ^ 2 := Real.sq_sqrt hS

private lemma exists_uniform_polynomial_approx {h : ℂ → ℂ} (hc : ContinuousOn h (closedBall 0 1))
    (hd : DifferentiableOn ℂ h (ball 0 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℂ[X], ∀ z ∈ closedBall (0 : ℂ) 1, ‖h z - q.eval z‖ < ε := by
  obtain ⟨δ, hδ, hunif⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous hc) (ε / 2) (by positivity)
  set r : ℝ := 1 - min (δ / 2) (1 / 2) with hr
  have hm0 : 0 < min (δ / 2) (1 / 2) := lt_min (by positivity) (by norm_num)
  have hm1 : min (δ / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
  have hmDelta : min (δ / 2) (1 / 2) < δ := (min_le_left _ _).trans_lt (by linarith)
  have hr0 : 0 < r := by linarith
  have hr1 : r < 1 := by linarith
  set R : NNReal := Real.toNNReal (2 / (1 + r)) with hR
  have hREq : (R : ℝ) = 2 / (1 + r) := Real.coe_toNNReal _ (by positivity)
  have hR1 : 1 < (R : ℝ) := by rw [hREq, lt_div_iff₀ (by linarith)]; linarith
  have hrR : r * R < 1 := by
    rw [hREq, mul_div_assoc', div_lt_one (by linarith)]; linarith
  have hRescale4 : DifferentiableOn ℂ (fun z => h (r * z)) (closedBall 0 R) := by
    intro z hz
    have hz' : (r : ℂ) * z ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
      rw [mem_closedBall_zero_iff] at hz
      calc r * ‖z‖ ≤ r * R := by gcongr
        _ < 1 := hrR
    exact ((hd.differentiableAt (isOpen_ball.mem_nhds hz')).comp z
      ((differentiable_id.const_mul (r : ℂ)) z)).differentiableWithinAt
  have hps := hRescale4.hasFPowerSeriesOnBall (by exact_mod_cast (zero_lt_one.trans hR1))
  set ρ : NNReal := (1 + R) / 2 with hρ
  have hRhoAux : (ρ : ENNReal) < R := by
    rw [ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, hρ, NNReal.coe_div, NNReal.coe_add]
    push_cast; linarith
  have hRhoIneq : (1 : ℝ) < ρ := by
    rw [hρ, NNReal.coe_div, NNReal.coe_add]; push_cast; linarith
  obtain ⟨N, hN⟩ := (Metric.tendstoUniformlyOn_iff.1 (hps.tendstoUniformlyOn hRhoAux) (ε / 2)
    (by positivity)).exists
  refine ⟨∑ k ∈ Finset.range N, C ((cauchyPowerSeries (fun z => h (r * z)) 0 R).coeff k) * X ^ k,
    fun z hz => ?_⟩
  have hzρ : z ∈ ball (0 : ℂ) ρ := by
    rw [mem_closedBall_zero_iff] at hz; rw [mem_ball_zero_iff]; linarith
  have h1 := hN z hzρ
  have hZEstimate : (r : ℂ) * z ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    rw [mem_closedBall_zero_iff] at hz; nlinarith [norm_nonneg z]
  have h2 := hunif z hz _ hZEstimate (by
    rw [dist_eq_norm, show z - (r : ℂ) * z = ((1 - r : ℝ) : ℂ) * z by push_cast; ring, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    rw [mem_closedBall_zero_iff] at hz
    calc (1 - r) * ‖z‖ ≤ (1 - r) * 1 := by gcongr
      _ < δ := by rw [hr]; linarith)
  have heval : eval z (∑ k ∈ Finset.range N,
      C ((cauchyPowerSeries (fun z => h (r * z)) 0 R).coeff k) * X ^ k) =
      (cauchyPowerSeries (fun z => h (r * z)) 0 R).partialSum N z := by
    rw [eval_finsetSum, FormalMultilinearSeries.partialSum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul, eval_mul, eval_C, eval_pow, eval_X,
      mul_comm]
  rw [zero_add, dist_eq_norm] at h1
  rw [heval]
  rw [dist_eq_norm] at h2
  calc ‖h z - (cauchyPowerSeries (fun z => h (r * z)) 0 R).partialSum N z‖
      ≤ ‖h z - h (r * z)‖ + ‖h (r * z) - (cauchyPowerSeries (fun z => h (r * z)) 0 R).partialSum N z‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add h2 h1
    _ = ε := by ring

private abbrev discAlgebra : Subalgebra ℂ C(closedBall (0 : ℂ) 1, ℂ) :=
  (polynomialFunctions (closedBall (0 : ℂ) 1)).topologicalClosure

private theorem disc_algebra_complete : CompleteSpace discAlgebra :=
  (Subalgebra.isClosed_topologicalClosure _).completeSpace_coe

attribute [local instance] disc_algebra_complete

private lemma disc_algebra_character_eq_eval (φ : WeakDual.characterSpace ℂ discAlgebra) :
    ∃ w : closedBall (0 : ℂ) 1, ∀ a : discAlgebra, φ a = (a : C(closedBall (0 : ℂ) 1, ℂ)) w := by
  set K := closedBall (0 : ℂ) 1
  have hmem : ∀ q : ℂ[X], q.toContinuousMapOn K ∈ discAlgebra := fun q =>
    (polynomialFunctions K).le_topologicalClosure ⟨q, trivial, rfl⟩
  let coord : discAlgebra := ⟨(X : ℂ[X]).toContinuousMapOn K, hmem X⟩
  have hbound : ∀ a : discAlgebra, ‖φ a‖ ≤ ‖a‖ := by
    intro a
    have hOne11 : ‖(1 : discAlgebra)‖ ≤ 1 :=
      (ContinuousMap.norm_le (1 : C(K, ℂ)) zero_le_one).2 fun x => by simp
    calc ‖φ a‖ ≤ ‖a‖ * ‖(1 : discAlgebra)‖ := AlgHom.norm_apply_le_self_mul_norm_one φ a
      _ ≤ ‖a‖ * 1 := by gcongr
      _ = ‖a‖ := mul_one _
  have hw : φ coord ∈ K := by
    rw [mem_closedBall, dist_zero_right]
    refine (hbound coord).trans ?_
    refine (ContinuousMap.norm_le _ zero_le_one).2 fun x => ?_
    have hx : ‖(x : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 x.2
    show ‖((X : ℂ[X]).toContinuousMapOn K) x‖ ≤ 1
    simpa using hx
  have hPolyBound4 : ∀ q : ℂ[X], φ ⟨q.toContinuousMapOn K, hmem q⟩ = q.eval (φ coord) := by
    intro q
    have : (⟨q.toContinuousMapOn K, hmem q⟩ : discAlgebra) = Polynomial.aeval coord q := by
      apply Subtype.ext
      ext x
      rw [Polynomial.aeval_subalgebra_coe, Polynomial.aeval_continuousMap_apply]
      simp [coord]
    rw [this, ← Polynomial.aeval_algHom_apply, Polynomial.coe_aeval_eq_eval]
  refine ⟨⟨φ coord, hw⟩, fun a => ?_⟩
  refine eq_of_forall_dist_le fun ε hε => ?_
  have ha : (a : C(K, ℂ)) ∈ closure (polynomialFunctions K : Set C(K, ℂ)) := a.2
  obtain ⟨b, ⟨q, -, rfl⟩, hb⟩ := Metric.mem_closure_iff.1 ha (ε / 2) (by positivity)
  have h1 : ‖φ a - φ ⟨q.toContinuousMapOn K, hmem q⟩‖ ≤ ε / 2 := by
    rw [← map_sub]
    refine (hbound _).trans ?_
    rw [← dist_eq_norm]
    exact hb.le
  have h2 : ‖(q.toContinuousMapOn K) ⟨φ coord, hw⟩ - (a : C(K, ℂ)) ⟨φ coord, hw⟩‖ ≤ ε / 2 := by
    rw [← ContinuousMap.sub_apply]
    refine (ContinuousMap.norm_coe_le_norm _ _).trans ?_
    rw [← dist_eq_norm, dist_comm]
    exact hb.le
  rw [hPolyBound4] at h1
  rw [dist_eq_norm]
  have h3 : (q.toContinuousMapOn K) ⟨φ coord, hw⟩ = q.eval (φ coord) := rfl
  rw [h3] at h2
  calc ‖φ a - (a : C(K, ℂ)) ⟨φ coord, hw⟩‖
      ≤ ‖φ a - q.eval (φ coord)‖ + ‖q.eval (φ coord) - (a : C(K, ℂ)) ⟨φ coord, hw⟩‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add h1 h2
    _ = ε := by ring

private lemma exists_polynomial_approx_bezout {ι : Type} [Fintype ι] {f : ℂ → ι → ℂ}
    (hc : ∀ i, ContinuousOn (fun z => f z i) (closedBall 0 1))
    (hd : ∀ i, DifferentiableOn ℂ (fun z => f z i) (ball 0 1))
    (h0 : ∀ z ∈ closedBall (0 : ℂ) 1, f z ≠ 0) :
    ∃ q : ι → ℂ[X], ∀ z ∈ closedBall (0 : ℂ) 1, ‖(∑ i, (q i).eval z * f z i) - 1‖ < 1 / 2 := by
  classical
  set F : ι → C(closedBall (0 : ℂ) 1, ℂ) := fun i => ⟨fun z => f z i, (continuousOn_iff_continuous_domRestrict.1 (hc i))⟩ with hFDef
  have hCoordEq5 : ∀ i (z : closedBall (0 : ℂ) 1), F i z = f z i := fun _ _ => rfl
  have hF : ∀ i, F i ∈ discAlgebra := by
    intro i
    rw [← SetLike.mem_coe, Subalgebra.topologicalClosure_coe, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨q, hq⟩ := exists_uniform_polynomial_approx (hc i) (hd i) (half_pos hε)
    refine ⟨q.toContinuousMapOnAlgHom _, by rw [polynomialFunctions_coe]; exact ⟨q, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (half_pos hε).le).2 fun z => ?_) (half_lt_self hε)
    simpa [hCoordEq5] using (hq z z.2).le
  set v : ι → discAlgebra := fun i => ⟨F i, hF i⟩ with hWitness
  have htop : Ideal.span (Set.range v) = ⊤ := by
    by_contra hNonzero
    obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal _ hNonzero
    obtain ⟨w, hw⟩ := disc_algebra_character_eq_eval M.toCharacterSpace
    apply h0 w w.2
    funext i
    have := M.toCharacterSpace_apply_eq_zero_of_mem (hIM (Ideal.subset_span ⟨i, rfl⟩))
    rw [hw] at this
    simpa [hWitness, hCoordEq5] using this
  have hOne11 : (1 : discAlgebra) ∈ Ideal.span (Set.range v) := by rw [htop]; exact Submodule.mem_top
  obtain ⟨c, hcSpec⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hOne11
  set S : ℝ := ∑ i, ‖F i‖ with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => norm_nonneg _
  set δ : ℝ := 1 / (4 * (S + 1)) with hδ
  have hDeltaNonneg : 0 < δ := by positivity
  have hDominates3 : ∀ i, ∃ q : ℂ[X], ‖(c i : C(closedBall (0 : ℂ) 1, ℂ)) - q.toContinuousMapOnAlgHom _‖ < δ := by
    intro i
    have hmem := (c i).2
    rw [← SetLike.mem_coe, Subalgebra.topologicalClosure_coe, Metric.mem_closure_iff] at hmem
    obtain ⟨p, hp, hdist⟩ := hmem δ hDeltaNonneg
    rw [polynomialFunctions_coe] at hp
    obtain ⟨q, rfl⟩ := hp
    exact ⟨q, by rwa [← dist_eq_norm]⟩
  choose q hq using hDominates3
  refine ⟨q, fun z hz => ?_⟩
  have auxiliaryBlockCompatibility : ∑ i, (c i : C(closedBall (0 : ℂ) 1, ℂ)) ⟨z, hz⟩ * f z i = 1 := by
    have := congrArg (fun a : discAlgebra => (a : C(closedBall (0 : ℂ) 1, ℂ)) ⟨z, hz⟩) hcSpec
    simpa [hWitness, hCoordEq5] using this
  have hdiff : (∑ i, (q i).eval z * f z i) - 1 =
      ∑ i, ((q i).eval z - (c i : C(closedBall (0 : ℂ) 1, ℂ)) ⟨z, hz⟩) * f z i := by
    rw [← auxiliaryBlockCompatibility, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hdiff]
  have hPointwise : ∀ i, ‖((q i).eval z - (c i : C(closedBall (0 : ℂ) 1, ℂ)) ⟨z, hz⟩) * f z i‖ ≤ δ * ‖F i‖ := by
    intro i
    rw [norm_mul]
    have h1 : ‖(q i).eval z - (c i : C(closedBall (0 : ℂ) 1, ℂ)) ⟨z, hz⟩‖ ≤ δ := by
      have := ContinuousMap.norm_coe_le_norm
        ((c i : C(closedBall (0 : ℂ) 1, ℂ)) - (q i).toContinuousMapOnAlgHom _) ⟨z, hz⟩
      rw [norm_sub_rev]
      simpa using this.trans (hq i).le
    have h2 : ‖f z i‖ ≤ ‖F i‖ := ContinuousMap.norm_coe_le_norm (F i) ⟨z, hz⟩
    exact mul_le_mul h1 h2 (norm_nonneg _) hDeltaNonneg.le
  calc ‖∑ i, ((q i).eval z - (c i : C(closedBall (0 : ℂ) 1, ℂ)) ⟨z, hz⟩) * f z i‖
      ≤ ∑ i, δ * ‖F i‖ := (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hPointwise i)
    _ = δ * S := by rw [hS, Finset.mul_sum]
    _ < 1 / 2 := by
      rw [hδ, div_mul_eq_mul_div, one_mul, div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith

theorem finite_energy_disc_bezout : DiscBezoutIdentity := by
  intro ι _ f hf h0
  have hfi := finite_energy_disc_coord hf
  obtain ⟨q, hq⟩ := exists_polynomial_approx_bezout (fun i => (hfi i).1) (fun i => (hfi i).2.1) h0
  have hsum : IsAdmissibleFunction (fun z => ∑ i, (q i).eval z * f z i) :=
    finite_energy_disc_finset_sum Finset.univ fun i => finite_energy_disc_mul (finite_energy_disc_polynomial (q i)) (hfi i)
  have hLowerBound42 : ∀ z ∈ closedBall (0 : ℂ) 1, 1 / 2 ≤ ‖∑ i, (q i).eval z * f z i‖ := by
    intro z hz
    have h1 := norm_sub_norm_le (1 : ℂ) (∑ i, (q i).eval z * f z i)
    rw [norm_sub_rev] at h1
    have h2 := hq z hz
    simp only [norm_one] at h1
    linarith
  refine ⟨fun z i => (q i).eval z * (∑ j, (q j).eval z * f z j)⁻¹,
    finite_energy_disc_of_coords fun i => finite_energy_disc_mul (finite_energy_disc_polynomial (q i)) (finite_energy_disc_inv_of_half_le hsum hLowerBound42), ?_⟩
  intro z hz
  have hNonzero : (∑ j, (q j).eval z * f z j) ≠ 0 := by
    intro h; have := hLowerBound42 z hz; rw [h, norm_zero] at this; norm_num at this
  simp only [dotProduct]
  calc ∑ i, (q i).eval z * (∑ j, (q j).eval z * f z j)⁻¹ * f z i
      = (∑ i, (q i).eval z * f z i) * (∑ j, (q j).eval z * f z j)⁻¹ := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
    _ = 1 := mul_inv_cancel₀ hNonzero

end ArithmeticCore.Hyperbolic2
