/- Reading edition
Computes derivatives of theta series along tangent curves, expresses theta values at
division points as root-of-unity multiples, and compares logarithmic heights of these
algebraic values.
-/

import P.Periods.T.ThetaSectionsAndTorsionNonvanishing

section

open ArithBounds.CoordinateBoundParameters
namespace Reduction24

open MvPolynomial Matrix

theorem hasDerivAt_eval_comp {σ : Type} [Fintype σ] {x : ℝ → σ → ℂ} {x' : σ → ℂ} {t : ℝ}
    (hx : ∀ v, HasDerivAt (fun s => x s v) (x' v) t) (Q : MvPolynomial σ ℂ) :
    HasDerivAt (fun s => eval (x s) Q) (∑ v, eval (x t) (pderiv v Q) * x' v) t := by
  classical
  induction Q using MvPolynomial.induction_on with
  | C c => simpa using hasDerivAt_const t c
  | add p q hp hq => simpa [add_mul, Finset.sum_add_distrib] using hp.fun_add hq
  | mul_X p v hp =>
    simp only [map_mul, eval_X]
    convert hp.fun_mul (hx v) using 1
    simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, map_mul, eval_X, add_mul,
      Finset.sum_add_distrib,
      Finset.sum_mul]
    rw [Finset.sum_eq_single v (fun u _ hu => by simp [hu.symm]) (by simp), add_comm]
    simp only [Pi.single_eq_same, map_one, mul_one]
    exact congrArg (· + _) (Finset.sum_congr rfl fun u _ => by ring)

theorem eval_smul_of_isHomogeneous {σ : Type} {k : ℕ} {Q : MvPolynomial σ ℂ}
    (hQ : Q.IsHomogeneous k) (c : ℂ)
    (x : σ → ℂ) : eval (c • x) Q = c ^ k * eval x Q := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have e : ∑ v ∈ d.support, d v = k := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hQ (mem_support_iff.1 hd)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, e]
  ring

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ}

theorem hasDerivAt_thetaSeries_jets (h : IsPeriodMatrix Ω) (a : RealCoordinatePair ν) (i : ν) :
    HasDerivAt (fun s : ℂ => ∑' l : ν → ℤ, expPiI ((fun i => (l i : ℂ) + a.1 i) ⬝ᵥ Ω *ᵥ (fun i =>
      (l i : ℂ) + a.1 i) +
      (fun i => 2 * (l i : ℂ) + a.1 i) ⬝ᵥ complexifyVector a.2 + 2 * ((l i : ℂ) + a.1 i) * s))
      (2 * Real.pi * Complex.I * jets2 Ω a (some i)) 0 := by
  obtain ⟨c, c₀, hc⟩ := exists_pos_def_l1_lower_bound h.2
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (f := fun s => expPiI (complexifyVector a.1 ⬝ᵥ periodMap Ω a + 2 * a.1 i * s))
    (differentiable_exp_pi_i.continuous.comp (by fun_prop)).continuousOn
  set f : (ν → ℤ) → ℂ → ℂ :=
    fun l s => expPiI ((fun i => (l i : ℂ) + a.1 i) ⬝ᵥ Ω *ᵥ (fun i => (l i : ℂ) + a.1 i) +
      (fun i => 2 * (l i : ℂ) + a.1 i) ⬝ᵥ complexifyVector a.2 + 2 * ((l i : ℂ) + a.1 i) * s) with hf
  have d : ∀ l s, HasDerivAt (f l) (Real.pi * Complex.I * (2 * ((l i : ℂ) + a.1 i) * 1) * f l s)
    s := fun l s =>
    has_deriv_at_exp_pi_i_comp (((hasDerivAt_id s).const_mul _).const_add _)
  have hu := (summable_exp_neg_lattice_l1 (n := ν)).mul_left
    (B * Real.exp (Real.pi * ((2 * (‖periodMap Ω a‖ + 1) + 1) ^ 2 / (4 * (c / 2)))))
  have bound : ∀ l, ∀ s ∈ Metric.ball (0 : ℂ) 1, ‖f l s‖ ≤ B * Real.exp (Real.pi *
      ((2 * (‖periodMap Ω a‖ + 1) + 1) ^ 2 / (4 * (c / 2)))) * Real.exp (-∑ i, |(l i : ℝ)|) :=
        fun l s hs => by
    have e : f l s = expPiI (complexifyVector a.1 ⬝ᵥ periodMap Ω a + 2 * a.1 i * s) *
        expPiI ((fun i => (l i : ℂ)) ⬝ᵥ (Ω *ᵥ (fun i =>
          (l i : ℂ)) + 2 • (periodMap Ω a + Pi.single i s))) := by
      rw [hf, ← exp_pi_i_add]
      simp only [dotProduct_shift_expand h.1 a fun i => l i, two_smul, dotProduct_add, dotProduct_single]
      congr 1
      ring
    have hs' := hB s (Metric.ball_subset_closedBall hs)
    rw [e, norm_mul, mul_assoc B]
    refine mul_le_mul hs' (theta_term_norm_le_exp_decay (Y := Ω.map Complex.im) (by
      positivity) (fun y => ?_) (fun u v => ?_)
      (fun u => ?_) l) (norm_nonneg _) ((norm_nonneg _).trans hs')
    · rw [show 2 * (c / 2) = c by ring]
      exact hc y
    · simpa using (half_pos c₀).le
    · refine (Complex.abs_im_le_norm _).trans ((norm_le_pi_norm _ u).trans
        ((norm_add_le _ _).trans ?_))
      rw [Pi.norm_single]
      exact add_le_add_right (mem_ball_zero_iff.1 hs).le _
  have d' : ∀ l, DifferentiableOn ℂ (f l) (Metric.ball 0 1) := fun l s _ =>
    (d l s).differentiableAt.differentiableWithinAt
  have m : (0 : ℂ) ∈ Metric.ball 0 1 := Metric.mem_ball_self one_pos
  convert ((Complex.differentiableOn_tsum_of_summable_norm hu d' Metric.isOpen_ball
    bound).differentiableAt
    (Metric.isOpen_ball.mem_nhds m)).hasDerivAt using 1
  rw [← (Complex.hasSum_deriv_of_summable_norm hu d' Metric.isOpen_ball bound m).tsum_eq, jets2,
    ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  rw [(d l 0).deriv, hf]
  simp only [Option.elim, mul_zero, add_zero]
  ring

theorem exists_curve_hasDerivAt_theta (h : IsPeriodMatrix Ω) (N : ℕ) (a : RealCoordinatePair ν) (j : Option ν) :
    ∃ (κ : ℂ) (c : ℝ → ℂ) (γ : ℝ → RealCoordinatePair ν), κ ≠ 0 ∧
    c 0 = 1 ∧ γ 0 = a ∧ ∀ b, HasDerivAt (fun s =>
      c s * thetaCoordinate2 N Ω (γ s) b) (κ * thetaJetMatrix N Ω a b j) 0 := by
  obtain _ | i := j
  · exact ⟨1, fun s => 1 + s, fun _ => a, one_ne_zero, by simp, rfl, fun b =>
      ((Complex.ofRealCLM.hasDerivAt (x := 0)).const_add 1).mul_const _⟩
  refine ⟨2 * Real.pi * Complex.I, fun s => expPiI (a.1 i * s), fun s => a + (0, Pi.single i s),
    Complex.two_pi_I_ne_zero, by simp [exp_pi_i_zero], by simp, fun b => ?_⟩
  have d := hasDerivAt_thetaSeries_jets h (a + boundedToRealPair b) i
  rw [← Complex.ofReal_zero] at d
  convert d.comp_ofReal.const_mul (expPiI (symplecticPairing3 (boundedToRealPair b) a)) using 1
  · funext s
    have e : complexifyVector (Pi.single i s) = Pi.single i (s : ℂ) := funext fun u => by
      simp only [complexifyVector, Pi.single_apply]
      split_ifs <;> simp
    simp only [thetaCoordinate2, thetaJetMatrix, of_apply, jets2, Option.elim, one_mul, ← tsum_mul_left,
      ← exp_pi_i_add]
    refine tsum_congr fun l => congrArg expPiI ?_
    simp only [symplecticPairing3, Prod.fst_add, Prod.snd_add, add_zero, complexify_vector_add, e,
      dotProduct_add, dotProduct_single,
      Pi.add_apply]
    push_cast
    ring
  · simp only [thetaJetMatrix, of_apply]
    ring

theorem relation_gradient_kernel : VanishingDerivativeRelation := by
  intro g N k Ω Q h hQ Q₀ a j
  obtain ⟨κ, c, γ, hNonzero55, c₀, γ₀, d⟩ := exists_curve_hasDerivAt_theta h N a j
  have e := hasDerivAt_eval_comp (x := fun s => c s • thetaCoordinate2 N Ω (γ s)) d Q
  simp only [eval_smul_of_isHomogeneous hQ, Q₀, mul_zero, c₀, γ₀, one_smul] at e
  refine mul_left_cancel₀ hNonzero55 ?_
  rw [mul_zero, ← e.unique (hasDerivAt_const _ _), Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

end Reduction24

end

section

open ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix Height

theorem log_height_eq_of_abs_eq {L ι : Type} [Field L] [NumberField L] {x y : ι → L}
    (h : ∀ (v : AbsoluteValue L ℝ) i, v (x i) = v (y i)) : logHeight x = logHeight y := by
  classical
  have e : x = 0 ↔ y = 0 := by
    simp only [funext_iff, Pi.zero_apply, ← (AbsoluteValue.trivial (R := L) (S := ℝ)).eq_zero, h]
  by_cases hx : x = 0
  · rw [hx, e.1 hx]
  · simp only [logHeight_eq_log_mulHeight, mulHeight_eq hx, mulHeight_eq (mt e.2 hx), h]

theorem expPiI_intCast_mul (n : ℤ) (t : ℂ) : expPiI (n * t) = expPiI t ^ n := by
  rw [expPiI, expPiI, ← Complex.exp_int_mul, mul_left_comm]

theorem exists_theta_torsion_eq_thetaNull {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ}
    (h : IsPeriodMatrix Ω) {N M : ℕ} (M₀ : M ≠ 0)
    (hM : N ∣ M) (l : (ν → ℤ) × (ν → ℤ)) (b : BoundedCoordinatePair ν N) :
    ∃ (n : ℤ) (r : BoundedCoordinatePair ν M),
      thetaCoordinate2 N Ω (scaledLatticePoint M l) b = expPiI (1 / M ^ 2) ^ n * thetaNullValue M Ω r := by
  have := NeZero.mk M₀
  obtain ⟨j, hj⟩ := hM
  have N₀ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (left_ne_zero_of_mul (hj ▸ M₀))
  have j₀ : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul (hj ▸ M₀))
  have M₁ : (M : ℂ) ≠ 0 := NeZero.ne _
  obtain ⟨u, hu⟩ : ∃ u, boundedToRealPair b = (M : ℝ)⁻¹ • integerToRealPair u :=
    ⟨(j : ℤ) • integerRepresentatives b, by
    rw [torsion_point_eq_inv_smul_lattice, lattice_cast_zsmul, smul_smul, hj]
    congr 1
    push_cast
    field_simp⟩
  obtain ⟨r, hr⟩ := exists_residue_translation (m := M) (l + u)
  obtain ⟨q, hq⟩ := hr 0
  rw [show integerRepresentatives (0 : BoundedCoordinatePair ν M) = 0 from rfl, zero_add, zero_add] at hq
  have e : scaledLatticePoint M l + boundedToRealPair b = boundedToRealPair r + integerToRealPair q := by
    rw [scaledLatticePoint, hu, ← smul_add, ← lattice_cast_add, hq, lattice_cast_add, lattice_cast_zsmul,
      smul_add, Int.cast_natCast,
      inv_smul_smul₀ (NeZero.ne _), ← torsion_point_eq_inv_smul_lattice]
  refine ⟨u.1 ⬝ᵥ l.2 - u.2 ⬝ᵥ l.1 + M ^ 2 * (q.1 ⬝ᵥ q.2) - M * (q.1 ⬝ᵥ (integerRepresentatives r).2 - q.2 ⬝ᵥ
    (integerRepresentatives r).1), r, ?_⟩
  rw [theta_coord_eq_translate h, twisted_translate, e, theta_add_integral_pair h,
    ← exp_pi_i_int, ← exp_pi_i_add, ← mul_assoc, ← exp_pi_i_add, ← expPiI_intCast_mul, thetaNullValue]
  congr 2
  rw [hu, torsion_point_eq_inv_smul_lattice r, scaledLatticePoint, symplectic_smul_left,
    symplectic_smul_right, symplectic_smul_right, symplectic_lattice_pair,
    symplectic_lattice_pair]
  push_cast
  field_simp
  ring

theorem theta_height_at_division_points : TorsionValueHeightBound := by
  intro g N M L _ _ z M₀ hM l
  obtain ⟨ζ, hζ⟩ := z.root
  obtain ⟨κ, hNonzero55, hκ⟩ := z.hMatches
  choose n r hr using exists_theta_torsion_eq_thetaNull z.isPeriodMatrix M₀ hM l
  have ζ₁ : ζ ^ (2 * M ^ 2) = 1 := z.i.injective (by
    have M₁ : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M₀
    rw [map_pow, hζ, map_one, ← zpow_natCast, ← expPiI_intCast_mul, exp_pi_i_eq_of_add_two_int (t := 0) 1 (by
      push_cast; field_simp; ring),
      exp_pi_i_zero])
  refine ⟨fun b => ζ ^ n b * z.y (r b), ⟨κ, hNonzero55, funext fun b => ?_⟩, ?_⟩
  · simp only [hr, hκ, Pi.smul_apply, Function.comp_apply, map_mul, map_zpow₀, hζ, smul_eq_mul]
    ring
  · refine (log_height_eq_of_abs_eq fun v b => ?_).trans_le (logHeight_comp_le r z.y)
    have : v ζ = 1 := (pow_eq_one_iff_of_nonneg (v.nonneg _) (n := 2 * M ^ 2) (by positivity)).1 (by
      rw [← v.map_pow, ζ₁, v.map_one])
    simp [this]

end Reduction24

end
