/- Reading edition
Parametrizes symmetric matrices by Sym2 coordinates, proves the scaled theta-null map is
analytic with injective derivative when 4 divides r, and bounds theta characteristic norms
by theta constants.
-/

import P.ExplicitBounds.T.ThetaTranslateNormComparison
import P.ExplicitBounds.T.ThetaConeRelationsAndCompactness
import P.ExplicitBounds.T.ThetaProductReflectionIdentities

section
open ArithBounds.HolomorphicDivision
open Module Matrix
noncomputable section
namespace ArithBounds.CoordinateBoundParameters.oddChar.Cone

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem symMatrix_isSymm (u : ScalarSymmetricCoords g) : (symmetricPeriodMatrix u).IsSymm :=
  IsSymm.ext fun i j => by simp [symmetricPeriodMatrix, Sym2.eq_swap]

theorem siegel_iff_posDef_im {u : ScalarSymmetricCoords g} :
    IsPeriodMatrix (symmetricPeriodMatrix u) ↔ ∀ x : Fin g → ℝ, x ≠ 0 →
    0 < x ⬝ᵥ (symmetricPeriodMatrix u).map Complex.im *ᵥ x :=
  ⟨fun h x hx => by simpa using h.2.dotProduct_mulVec_pos hx, fun h => ⟨symMatrix_isSymm u,
    .of_dotProduct_mulVec_pos (IsHermitian.ext fun i j => by
      simp [symmetricPeriodMatrix, Sym2.eq_swap]) fun x hx => by
      simpa using h x hx⟩⟩

theorem differentiable_symMatrix_entry (i j : Fin g) :
    Differentiable ℂ fun u : ScalarSymmetricCoords g => symmetricPeriodMatrix u i j := by
  simp only [symmetricPeriodMatrix, of_apply]; fun_prop

theorem exists_param_of_isSymm (h : Ω.IsSymm) (c : ℂ) :
    ∃ u : ScalarSymmetricCoords g, u.1 = c ∧ symmetricPeriodMatrix u = Ω :=
  ⟨(c, Sym2.lift ⟨fun i j => Ω i j, fun i j => (h.apply i j).symm⟩), rfl, by
    ext i j; simp [symmetricPeriodMatrix]⟩

theorem siegelParam_open_preconnected_nonempty :
    IsOpen {u : ScalarSymmetricCoords g | IsPeriodMatrix (symmetricPeriodMatrix u)} ∧
    IsPreconnected {u : ScalarSymmetricCoords g | IsPeriodMatrix (symmetricPeriodMatrix u)} ∧
    {u : ScalarSymmetricCoords g | IsPeriodMatrix (symmetricPeriodMatrix u)}.Nonempty := by
  refine ⟨isOpen_iff_mem_nhds.2 fun u hu => ?_, Convex.isPreconnected fun u hu v hWitness a b a0 prodB exists_fourth_roots =>
    ?_, ?_⟩
  · obtain ⟨c, c0, hc⟩ := exists_pos_def_l1_lower_bound hu.2
    have h1 : ∀ᶠ x in nhds u, ∀ i j,
      |((symmetricPeriodMatrix x).map Complex.im - (symmetricPeriodMatrix u).map Complex.im) i j| ≤ c / 2 := by
      simp only [Filter.eventually_all]
      intro i j
      have := Metric.tendsto_nhds.1
        ((Complex.continuous_im.comp (differentiable_symMatrix_entry i j).continuous).tendsto u)
          (c / 2) (by positivity)
      filter_upwards [this] with x hx
      exact le_of_lt (by simpa [Real.dist_eq] using hx)
    filter_upwards [h1] with v hWitness
    refine siegel_iff_posDef_im.2 fun x hx => ?_
    have h2 : |x ⬝ᵥ ((symmetricPeriodMatrix v).map Complex.im - (symmetricPeriodMatrix u).map Complex.im) *ᵥ x| ≤ c /
      2 * (∑ i, |x i|) * ∑ i, |x i| := by
      refine abs_dot_product_le_l1_mul _ _ fun i => ?_
      change |((symmetricPeriodMatrix v).map Complex.im - (symmetricPeriodMatrix u).map Complex.im) i ⬝ᵥ x| ≤ _
      rw [dotProduct_comm]
      exact abs_dot_product_le_l1_mul _ _ fun j => hWitness i j
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    have s : 0 < ∑ i, |x i| := (abs_pos.2 hi).trans_le
      (Finset.single_le_sum (f := fun i => |x i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
    rw [sub_mulVec, dotProduct_sub] at h2
    have := hc x
    have := mul_pos c0 (mul_pos s s)
    nlinarith [neg_abs_le (x ⬝ᵥ (symmetricPeriodMatrix v).map Complex.im *ᵥ x - x ⬝ᵥ
      (symmetricPeriodMatrix u).map Complex.im *ᵥ x)]
  · refine siegel_iff_posDef_im.2 fun x hx => ?_
    have e : (symmetricPeriodMatrix (a • u + b • v)).map Complex.im = a • (symmetricPeriodMatrix u).map Complex.im +
      b • (symmetricPeriodMatrix v).map Complex.im := by
      ext i j; simp [symmetricPeriodMatrix]
    have h1 := siegel_iff_posDef_im.1 hu x hx
    have h2 := siegel_iff_posDef_im.1 hWitness x hx
    rw [e, add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul,
      smul_eq_mul,
      smul_eq_mul]
    rcases a0.eq_or_lt with rfl | a1
    · obtain rfl : b = 1 := by linarith
      simpa using h2
    · positivity
  · obtain ⟨u, -, hu⟩ :=
      exists_param_of_isSymm (Ω := diagonal fun _ : Fin g => Complex.I) (isSymm_diagonal _) 0
    refine ⟨u, symMatrix_isSymm u, ?_⟩
    rw [hu, diagonal_map (by simp)]
    simpa using PosDef.one

theorem thetaMap_image_eq :
    thetaConeParametrization r '' {u : ScalarSymmetricCoords g | IsPeriodMatrix (symmetricPeriodMatrix u)} = thetaCone g r := by
  ext y
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨_, _, hu, Complex.exp_ne_zero _, rfl⟩
  · rintro ⟨W, c, h, c0, rfl⟩
    obtain ⟨u, h1, rfl⟩ := exists_param_of_isSymm h.1 (Complex.log c)
    exact ⟨u, h, by rw [thetaConeParametrization, h1, Complex.exp_log c0]⟩

theorem analyticOnNhd_thetaMap :
    AnalyticOnNhd ℂ (thetaConeParametrization r) {u : ScalarSymmetricCoords g | IsPeriodMatrix (symmetricPeriodMatrix u)} := by
  rw [analyticOnNhd_pi_iff]
  intro b
  have hp : ∀ i, Differentiable ℂ fun u : ScalarSymmetricCoords g =>
    periodMap (symmetricPeriodMatrix u) (rationalToRealPair (boundedToRationalPair b)) i := by
    intro i
    simp only [periodMap, dotProduct, mulVec, Pi.add_apply]
    exact (Differentiable.fun_sum fun j _ =>
      (differentiable_symMatrix_entry i j).mul_const _).add_const _
  simp only [thetaConeParametrization, thetaValueVector, theta7, Pi.smul_apply, smul_eq_mul]
  refine AnalyticOnNhd.mul
    (analytic_on_nhd_of_differentiable_on siegelParam_open_preconnected_nonempty.1 (by fun_prop))
    (AnalyticOnNhd.mul
      (analytic_on_nhd_of_differentiable_on siegelParam_open_preconnected_nonempty.1 ?_)
      (analytic_theta_series siegelParam_open_preconnected_nonempty.1
      (fun i j => (differentiable_symMatrix_entry i j).differentiableOn)
        (differentiable_pi.2 hp).differentiableOn fun _ h => h))
  refine differentiable_exp_pi_i.comp_differentiableOn ?_
  simp only [dotProduct]
  exact (Differentiable.fun_sum fun i _ => (hp i).const_mul _).differentiableOn

theorem nsmul_rationalPoint_mem_lattice {m : ℕ} (b : BoundedCoordinatePair (Fin g) m) :
    m • boundedToRationalPair b ∈ integerLattice2 (Fin g) := by
  refine mem_lattice_iff_exists_int_pair.2 ⟨(fun i => (b.1 i : ℕ), fun i => (b.2 i : ℕ)), ?_⟩
  ext i
  · have : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (b.1 i).pos.ne'
    simp [boundedToRationalPair, intPairToRat3]; field_simp
  · have : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (b.1 i).pos.ne'
    simp [boundedToRationalPair, intPairToRat3]; field_simp

theorem hasDerivAt_mul_cube_zero {θ : ℂ → RationalCoordinatePair (Fin g) → ℂ} (t : ∀ᶠ s in nhds 0,
    QuarticThetaLaws (fun t : ℚ => expPiI t) (θ s)) {j : ℕ}
    (h : ∀ a, 2 ^ (j + 2) • a ∈ integerLattice2 _ →
      HasDerivAt (θ · a) 0 0) {x e : RationalCoordinatePair (Fin g)} (hx : 2 ^ (j + 3) • x ∈ integerLattice2 _)
    (he : 2 • e ∈ integerLattice2 _) : HasDerivAt (fun s => θ s x * θ s (x + e) ^ 3) 0 0 := by
  let a : Fin 4 → RationalCoordinatePair (Fin g) :=
    ![(2 : ℚ) • x + (3 / 2 : ℚ) • e, (1 / 2 : ℚ) • e, (1 / 2 : ℚ) • e, (1 / 2 : ℚ) • e]
  have m : ∀ i (b : BoundedCoordinatePair (Fin g) 2),
    2 ^ (j + 2) • (a i + boundedToRationalPair b) ∈ integerLattice2 _ := fun i b => by
    have hEval65 : 2 ^ (j + 2) • boundedToRationalPair b ∈ integerLattice2 _ := by
      rw [pow_succ, mul_smul]; exact nsmul_mem (nsmul_rationalPoint_mem_lattice b) _
    have hApplied8 : 2 ^ (j + 2) • (1 / 2 : ℚ) • e ∈ integerLattice2 _ := by
      convert nsmul_mem he (2 ^ j) using 1
      simp only [← Nat.cast_smul_eq_nsmul ℚ]; push_cast; module
    rw [smul_add]
    refine add_mem ?_ hEval65
    fin_cases i
    · convert add_mem hx (nsmul_mem hApplied8 3) using 1
      simp only [← Nat.cast_smul_eq_nsmul ℚ, a]; simp; module
    all_goals exact hApplied8
  have d : HasDerivAt (fun s => ((2 : ℂ) ^ g)⁻¹ * ∑ b : BoundedCoordinatePair (Fin g) 2,
    expPiI (rationalSymplecticPairing (boundedToRationalPair b) (∑ j, a j) : ℚ) *
      ∏ i, θ s (a i + boundedToRationalPair b)) 0 0 := by
    have := (HasDerivAt.fun_sum (u := Finset.univ) fun (b : BoundedCoordinatePair (Fin g) 2) _ =>
      (HasDerivAt.fun_finsetProd (u := Finset.univ) fun i _ => h _ (m i b)).const_mul
        (expPiI (rationalSymplecticPairing (boundedToRationalPair b) (∑ j, a j) : ℚ))).const_mul ((2 : ℂ) ^ g)⁻¹
    simpa using this
  refine d.congr_of_eventuallyEq ?_
  filter_upwards [t] with s hs
  have e0 : a 0 - (2 : ℚ)⁻¹ • ∑ j, a j = x := by simp [a, Fin.sum_univ_four]; module
  have e1 : (1 / 2 : ℚ) • e - (2 : ℚ)⁻¹ • ∑ j, a j = -(x + e) := by
    simp [a, Fin.sum_univ_four]; module
  rw [← hs.hSixProd a, Fin.prod_univ_four, e0]
  change _ = _ * (_ * (_ * θ s ((1 / 2 : ℚ) • e - _) * θ s ((1 / 2 : ℚ) • e - _) * θ s
    ((1 / 2 : ℚ) • e - _)))
  rw [e1, hs.hThetaRel2.even, Fintype.card_fin]
  field_simp

theorem deriv_zero_of_quarter_point_deriv_zero {θ : ℂ → RationalCoordinatePair (Fin g) → ℂ} (t : ∀ᶠ s in nhds 0,
    QuarticThetaLaws (fun t : ℚ => expPiI t) (θ s))
    (p : hasNonvanishingTorsionShift 2 (θ 0)) (a : ∀ a, DifferentiableAt ℂ (θ · a) 0)
    (h : ∀ a, 4 • a ∈ integerLattice2 _ → deriv (θ · a) 0 = 0) :
      ∀ a, IsDyadicTorsion a → deriv (θ · a) 0 = 0 := by
  have key : ∀ (j : ℕ) x, 2 ^ (j + 2) • x ∈ integerLattice2 _ → HasDerivAt (θ · x) 0 0 := by
    intro j
    induction j with
    | zero => exact fun x hx => (a x).hasDerivAt.congr_deriv (h x hx)
    | succ j ih =>
      intro x hx
      obtain ⟨e, he, ne⟩ := p x
      have hy : 2 ^ (j + 3) • (x + e) ∈ integerLattice2 _ := by
        rw [smul_add, pow_succ 2 (j + 2), mul_smul _ _ e]
        exact add_mem hx (nsmul_mem he _)
      have d1 := hasDerivAt_mul_cube_zero t ih hy (e := 0) (by simp)
      have d2 := hasDerivAt_mul_cube_zero t ih hx he
      simp only [add_zero] at d1
      have u1 := (((a (x + e)).hasDerivAt.mul ((a (x + e)).hasDerivAt.fun_pow 3))).unique d1
      have hOneLeZ2 : deriv (θ · (x + e)) 0 = 0 := by
        have : 4 * θ 0 (x + e) ^ 3 * deriv (θ · (x + e)) 0 = 0 := by
          refine Eq.trans ?_ u1; push_cast; ring
        simpa [ne] using this
      have hDerivUnique := (((a x).hasDerivAt.mul ((a (x + e)).hasDerivAt.fun_pow 3))).unique d2
      have hDerivZero : deriv (θ · x) 0 = 0 := by simpa [hOneLeZ2, ne] using hDerivUnique
      exact (a x).hasDerivAt.congr_deriv hDerivZero
  rintro x ⟨j, hj⟩
  refine (key j x ?_).deriv
  rw [pow_add, mul_comm, mul_smul]
  exact nsmul_mem hj _

end ArithBounds.CoordinateBoundParameters.oddChar.Cone

end

end

section
open Module Matrix
noncomputable section
namespace ArithBounds.CoordinateBoundParameters.oddChar.Cone

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem nsmul_mem_of_dvd {m k : ℕ} (d : m ∣ k) {a : RationalCoordinatePair (Fin g)}
    (h : m • a ∈ integerLattice2 _) : k • a ∈ integerLattice2 _ := by
  obtain ⟨c, rfl⟩ := d
  rw [mul_comm, mul_smul]
  exact nsmul_mem h _

theorem norm_thetaChar_add_integer (s : IsPeriodMatrix Ω) (x : RealCoordinatePair (Fin g)) (l) :
    ‖theta7 Ω (x + integerToRealPair l)‖ = ‖theta7 Ω x‖ := by
  rw [theta_add_lattice2 s, norm_mul, ← Complex.ofReal_intCast, ← Complex.ofReal_sub,
    norm_exp_pi_i_real, one_mul]

theorem thetaNull_nonvanishing_nearby (d : 2 ∣ r) (z : r ≠ 0) (s : IsPeriodMatrix Ω) :
    MeetsEveryFourTorsionCoset (thetaValueVector r Ω · ≠ 0) := by
  intro b
  obtain ⟨c, hc⟩ :=
    Function.ne_iff.1 (s.theta_coordinates_ne_zero even_two two_ne_zero ((2 : ℝ)⁻¹ • rationalToRealPair
    (boundedToRationalPair b)))
  have h1 : theta7 Ω (rationalToRealPair (boundedToRationalPair b + boundedToRationalPair c)) ≠ 0 := by
    simp only [thetaCoordinates, twisted_translate, Pi.zero_apply, Nat.cast_ofNat] at hc
    rw [smul_inv_smul₀ two_ne_zero] at hc
    rw [real_pair_cast_add, real_cast_torsion_representative c]
    exact right_ne_zero_of_mul hc
  obtain ⟨i, l, e⟩ :=
    exists_torsion_rep_add_lattice z (b := boundedToRationalPair b + boundedToRationalPair c) (by
    rw [smul_add]; exact add_mem (nsmul_rationalPoint_mem_lattice b) (nsmul_mem_of_dvd d
      (nsmul_rationalPoint_mem_lattice c)))
  refine ⟨i, ?_, ?_⟩
  · rw [show boundedToRationalPair i - boundedToRationalPair b = boundedToRationalPair c - intPairToRat3 l by
      rw [sub_eq_sub_iff_add_eq_add, ← e, add_comm], smul_sub]
    exact sub_mem (nsmul_mem_of_dvd (by
      norm_num) (nsmul_rationalPoint_mem_lattice c))
        (nsmul_mem (mem_lattice_iff_exists_int_pair.2 ⟨l, rfl⟩) _)
  · rw [e, real_pair_cast_add, real_cast_int_pair_to_rat, ← norm_ne_zero_iff,
      norm_thetaChar_add_integer s, norm_ne_zero_iff] at h1
    exact h1

theorem norm_thetaChar_le_thetaNull (z : r ≠ 0) (s : IsPeriodMatrix Ω) {a : RationalCoordinatePair (Fin g)}
    (h : r • a ∈ integerLattice2 _) : ‖theta7 Ω (rationalToRealPair a)‖ ≤ ‖thetaValueVector r Ω‖ := by
  obtain ⟨i, l, rfl⟩ := exists_torsion_rep_add_lattice z h
  rw [real_pair_cast_add, real_cast_int_pair_to_rat, norm_thetaChar_add_integer s]
  exact norm_le_pi_norm (thetaValueVector r Ω) i

theorem exists_max_norm_thetaChar (s : IsPeriodMatrix Ω) :
    ∃ x, 1 ≤ ‖theta7 Ω x‖ ∧ ∀ y, ‖theta7 Ω y‖ ≤ ‖theta7 Ω x‖ := by
  obtain ⟨K, hEval65, hApplied8⟩ := exists_compact_lattice_representatives (n := Fin g)
  obtain ⟨x, -, hx⟩ := hEval65.exists_isMaxOn ((hApplied8 0).imp fun _ h => h.1)
    s.theta_is_theta_form.continuous2.norm.continuousOn
  have all : ∀ y, ‖theta7 Ω y‖ ≤ ‖theta7 Ω x‖ := fun y => by
    obtain ⟨u, hu, l, rfl⟩ := hApplied8 y
    rw [norm_thetaChar_add_integer s]
    exact hx hu
  refine ⟨x, ?_, all⟩
  have h := theta_zero_fourier_coeff s 0
  have z : intVectorComplex (0 : Fin g → ℤ) = 0 := funext fun i => by simp [intVectorComplex]
  simp only [twistedFourierCoeff, real_vector_cast_zero, z, zero_dotProduct, mul_zero, add_zero,
    neg_zero, exp_pi_i_zero,
    one_mul] at h
  have := MeasureTheory.norm_setIntegral_le_of_norm_le_const (μ := MeasureTheory.volume)
    (s := unitBox (0 : Fin g → ℝ)) (f := fun y => theta7 Ω (0, y)) (C := ‖theta7 Ω x‖)
    (by rw [volume_unit_box_zero]; simp) fun y _ => all _
  rw [h] at this
  simpa [MeasureTheory.measureReal_def, volume_unit_box_zero] using this

theorem one_le_pow_mul_norm_thetaNull (d : 2 ∣ r) (z : r ≠ 0) (s : IsPeriodMatrix Ω) :
    1 ≤ 2 ^ g * ‖thetaValueVector r Ω‖ := by
  obtain ⟨x, x1, hx⟩ := exists_max_norm_thetaChar s
  obtain ⟨c, hc⟩ := (theta_satisfies_addition_law s two_ne_zero).hSixProd
  have hPos13 := norm_nonneg (thetaValueVector r Ω)
  set N := ‖thetaValueVector r Ω‖ with hN
  set S := ‖theta7 Ω x‖
  have key : ∀ a : RationalCoordinatePair (Fin g), 2 ^ g * ‖theta7 Ω (rationalToRealPair a)‖ ^ 4 ≤ 2 ^ g *
    (2 ^ g * (N ^ 3 * S)) := fun a => by
    have h := congrArg norm (hc ![0, (2 : ℚ) • a, 0, 0])
    have e : ((2 : ℕ) : ℚ)⁻¹ • ∑ j : Fin (2 * 2), ![0, (2 : ℚ) • a, 0, 0] j = a := by
      simp [Fin.sum_univ_four, smul_smul]
    have ev := (theta_satisfies_addition_law s two_ne_zero).even a
    rw [e, Fin.prod_univ_four] at h
    simp only [Matrix.cons_val, zero_sub, two_smul, add_sub_cancel_right, ev, norm_mul, norm_pow,
      Fintype.card_fin, Nat.cast_ofNat, Complex.norm_ofNat] at h
    refine (le_of_eq (by rw [← h]; ring)).trans ((norm_sum_le _ _).trans
      ((Finset.sum_le_card_nsmul _ _ (N ^ 3 * S) fun b _ => ?_).trans (le_of_eq ?_)))
    · have t := norm_thetaChar_le_thetaNull z s (nsmul_mem_of_dvd d
        (nsmul_rationalPoint_mem_lattice b))
      rw [norm_mul, ← Complex.ofReal_ratCast, norm_exp_pi_i_real, one_mul, Fin.prod_univ_four]
      simp only [Matrix.cons_val, zero_add, norm_mul]
      have := hx (rationalToRealPair (a + a + boundedToRationalPair b))
      calc _ ≤ N * S * N * N := by gcongr
        _ = _ := by ring
    · simp [mul_assoc]
  have cl : IsClosed {y : RealCoordinatePair (Fin g) | 2 ^ g * ‖theta7 Ω y‖ ^ 4 ≤ 2 ^ g *
    (2 ^ g * (N ^ 3 * S))} :=
    isClosed_le (continuous_const.mul (s.theta_is_theta_form.continuous2.norm.pow 4))
      continuous_const
  have h1 : 2 ^ g * S ^ 4 ≤ 2 ^ g * (2 ^ g * (N ^ 3 * S)) :=
    (cl.closure_subset_iff.2 (by rintro _ ⟨a, -, rfl⟩; exact key a)) (dense_pow_division_points le_rfl x)
  have h2 := le_of_mul_le_mul_left h1 (by positivity)
  rw [← mul_assoc, pow_succ] at h2
  have h3 := (one_le_pow₀ x1).trans (le_of_mul_le_mul_right h2 (by positivity))
  have p : (1 : ℝ) ≤ 2 ^ g := one_le_pow₀ one_le_two
  by_contra! H
  have : N ≤ 1 := by nlinarith
  have : N ^ 3 ≤ N := pow_le_of_le_one hPos13 this (by norm_num)
  nlinarith

end ArithBounds.CoordinateBoundParameters.oddChar.Cone

end

end

section
open ArithBounds.HolomorphicDivision
open Module Matrix
noncomputable section
namespace ArithBounds.CoordinateBoundParameters.oddChar.Cone

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem thetaChar_satisfies_relations (s : IsPeriodMatrix Ω) (c : ℂ) :
    QuarticThetaLaws (fun t : ℚ => expPiI t) fun a => c * theta7 Ω (rationalToRealPair a) := by
  have t := theta_satisfies_addition_law s (r := 2) two_ne_zero
  have k : ∀ a : Fin 4 → RationalCoordinatePair (Fin g),
      2 ^ Fintype.card (Fin g) * ∏ i, c * theta7 Ω (rationalToRealPair (a i - (2 : ℚ)⁻¹ • ∑ j, a j)) =
      ∑ b : BoundedCoordinatePair (Fin g) 2, expPiI (rationalSymplecticPairing (boundedToRationalPair b) (∑ j, a j) : ℚ) * ∏ i,
        c * theta7 Ω (rationalToRealPair (a i + boundedToRationalPair b)) := fun a => by
    have e : 2 • (2 : ℚ)⁻¹ • ∑ j, a j = ∑ j, a j := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_ofNat, smul_inv_smul₀ two_ne_zero]
    have := theta_matrix_reflection_identity s (r := 2) (m := 4) two_ne_zero (fun _ => 1)
      (by simp) (fun _ => by simp) a ((2 : ℚ)⁻¹ • ∑ j, a j)
      (by simp only [matrix_pair_action_one, e])
    simp only [matrix_pair_action_one, e, Nat.cast_ofNat] at this
    simp only [Finset.prod_mul_distrib, Finset.prod_const, mul_left_comm _ (c ^ _),
      ← Finset.mul_sum, this]
  refine ⟨⟨t.add, t.one, fun a => congrArg _ (t.even a), fun a l h => ?_, 0, fun a => ?_⟩, k⟩
  · exact (congrArg _ (t.hPeriodic18 a l h)).trans (mul_left_comm _ _ _)
  · simpa only [Pi.zero_apply, zero_add, Nat.cast_ofNat] using k a

theorem thetaChar_nonvanishing_shift (s : IsPeriodMatrix Ω) {c : ℂ} (h : c ≠ 0) :
    hasNonvanishingTorsionShift 2 fun a => c * theta7 Ω (rationalToRealPair a) := fun a => by
  obtain ⟨b, hb⟩ :=
    Function.ne_iff.1 (s.theta_coordinates_ne_zero even_two two_ne_zero ((2 : ℝ)⁻¹ • rationalToRealPair a))
  refine ⟨boundedToRationalPair b, mem_lattice_iff_exists_int_pair.2 ⟨(fun i => (b.1 i : ℕ),
    fun i => (b.2 i : ℕ)), ?_⟩, mul_ne_zero h ?_⟩
  · ext i <;> simp [boundedToRationalPair, intPairToRat3] <;> ring
  · rw [thetaCoordinates, twisted_translate, Nat.cast_ofNat, smul_inv_smul₀ two_ne_zero] at hb
    rw [real_pair_cast_add, real_cast_torsion_representative]
    exact right_ne_zero_of_mul hb

theorem exists_continuous_deriv_thetaChar {U : Set ℂ} (hU : IsOpen U) {W : ℂ →
    Matrix (Fin g) (Fin g) ℂ}
    (hW : ∀ i j, Differentiable ℂ fun u => W u i j) (h : ∀ u ∈ U, IsPeriodMatrix (W u)) {τ : ℂ}
      (hτ : τ ∈ U) :
    ∃ D : RealCoordinatePair (Fin g) → ℂ, Continuous D ∧ ∀ a, HasDerivAt (fun u =>
      theta7 (W u) a) (D a) τ := by
  let Φ : ℂ × (Fin g → ℂ) × (Fin g → ℂ) → ℂ := fun z =>
    expPiI (z.2.1 ⬝ᵥ (W z.1 *ᵥ z.2.1 + z.2.2)) * thetaSeries3 (W z.1) (W z.1 *ᵥ z.2.1 + z.2.2)
  have o : IsOpen (U ×ˢ (Set.univ : Set ((Fin g → ℂ) × (Fin g → ℂ)))) := hU.prod isOpen_univ
  have w (i j) : DifferentiableOn ℂ (fun z : ℂ × (Fin g → ℂ) × (Fin g → ℂ) => W z.1 i j)
      (U ×ˢ Set.univ) := ((hW i j).comp differentiable_fst).differentiableOn
  have hOneLeZ2 : DifferentiableOn ℂ (fun z : ℂ × (Fin g → ℂ) × (Fin g → ℂ) => W z.1 *ᵥ z.2.1 + z.2.2)
      (U ×ˢ Set.univ) := differentiableOn_pi.2 fun i => by
    simp only [Pi.add_apply, mulVec, dotProduct]
    exact (DifferentiableOn.fun_sum fun j _ => (w i j).fun_mul (by fun_prop)).fun_add (by fun_prop)
  have hAnalytic2 : AnalyticOnNhd ℂ Φ (U ×ˢ Set.univ) :=
    (analytic_on_nhd_of_differentiable_on o (differentiable_exp_pi_i.comp_differentiableOn
      (DifferentiableOn.fun_sum fun j _ => DifferentiableOn.fun_mul (by fun_prop)
        (differentiableOn_pi.1 hOneLeZ2 j)))).mul (analytic_theta_series o w hOneLeZ2 fun z hz => h _ hz.1)
  exact ⟨fun a => fderiv ℂ Φ (τ, complexifyVector a.1, complexifyVector a.2) (1, 0),
    (continuousOn_first_partial hAnalytic2).comp_continuous
    (f := fun a : RealCoordinatePair (Fin g) => (τ, complexifyVector a.1, complexifyVector a.2)) (by
      fun_prop) fun _ => ⟨hτ, trivial⟩,
    fun a => hasDerivAt_first_variable2 hAnalytic2 hτ (complexifyVector a.1, complexifyVector a.2)⟩

theorem fderiv_thetaMap_injective (d : 4 ∣ r) (z : r ≠ 0) {u : ScalarSymmetricCoords g}
    (s : IsPeriodMatrix (symmetricPeriodMatrix u)) :
    Function.Injective (fderiv ℂ (thetaConeParametrization r) u) := by
  refine (injective_iff_map_eq_zero _).2 fun t ht => ?_
  let W : ℂ → Matrix (Fin g) (Fin g) ℂ := fun x => symmetricPeriodMatrix (u + x • t)
  have hExponentPos : W 0 = symmetricPeriodMatrix u := by simp [W]
  have inverseScale3 (i j) (x : ℂ) : HasDerivAt (fun x => W x i j) (t.2 s(i, j)) x := by
    simpa [W, symmetricPeriodMatrix] using ((hasDerivAt_id x).mul_const (t.2 s(i, j))).const_add (u.2 s(i, j))
  have hW (i j) : Differentiable ℂ fun x => W x i j := fun x => (inverseScale3 i j x).differentiableAt
  have o : IsOpen {x : ℂ | IsPeriodMatrix (W x)} :=
    siegelParam_open_preconnected_nonempty.1.preimage (f := fun x : ℂ => u + x • t) (by fun_prop)
  have m : (0 : ℂ) ∈ {x : ℂ | IsPeriodMatrix (W x)} := show IsPeriodMatrix (W 0) from hExponentPos ▸ s
  obtain ⟨D, c, hD⟩ := exists_continuous_deriv_thetaChar o hW (fun _ => id) m
  have hDelta5 (a) : HasDerivAt (fun x : ℂ => Complex.exp (u.1 + x * t.1) * theta7 (W x) a)
      (Complex.exp u.1 * (t.1 * theta7 (symmetricPeriodMatrix u) a + D a)) 0 := by
    refine ((((hasDerivAt_id (0 : ℂ)).mul_const t.1).const_add u.1).cexp.fun_mul (hD a)).congr_deriv
      ?_
    simp only [id, zero_mul, add_zero, hExponentPos]
    ring
  have l : HasDerivAt (fun x : ℂ => thetaConeParametrization r (u + x • t)) 0 0 :=
    ht ▸ (analyticOnNhd_thetaMap u s).differentiableAt.hasFDerivAt.hasLineDerivAt t
  have k := deriv_zero_of_quarter_point_deriv_zero (θ := fun x a =>
    Complex.exp (u.1 + x * t.1) * theta7 (W x) (rationalToRealPair a))
    (Filter.mem_of_superset (o.mem_nhds m) fun x hx => thetaChar_satisfies_relations hx _)
    (thetaChar_nonvanishing_shift m (Complex.exp_ne_zero _)) (fun a =>
      (hDelta5 _).differentiableAt) fun a ha => by
      obtain ⟨q, rfl⟩ := d
      obtain ⟨b, y, rfl⟩ := exists_torsion_rep_add_lattice z (b := a) (by
        rw [mul_comm, mul_smul]; exact nsmul_mem ha _)
      have := (hasDerivAt_pi.1 l b).const_mul (expPiI ((y.1 ⬝ᵥ y.2 : ℤ) - symplecticPairing3
        (integerToRealPair y) (rationalToRealPair (boundedToRationalPair b))))
      rw [Pi.zero_apply, mul_zero] at this
      refine (this.congr_of_eventuallyEq (Filter.mem_of_superset (o.mem_nhds m) fun x hx =>
        ?_)).deriv
      simp only [Set.mem_ofPred_eq]
      rw [real_pair_cast_add, real_cast_int_pair_to_rat, theta_add_lattice2 hx, mul_left_comm]
      rfl
  have e : (fun a => t.1 * theta7 (symmetricPeriodMatrix u) a + D a) = fun _ => 0 :=
    Continuous.ext_on (dense_pow_division_points le_rfl)
      ((s.theta_is_theta_form.continuous2.const_mul _).add c) continuous_const (by
      rintro _ ⟨a, ha, rfl⟩
      exact (mul_eq_zero.1 ((hDelta5 _).deriv.symm.trans (k a ha))).resolve_left (Complex.exp_ne_zero _))
  have t2 : t.2 = 0 := funext fun i => Sym2.inductionOn i fun i j => (inverseScale3 i j 0).deriv.symm.trans
    (period_deriv_zero_of_theta_scaling (c := -t.1) o (fun i j => (hW i j).differentiableOn) (fun _ =>
      id) m
      (fun a _ => by rw [(hD a).deriv, hExponentPos]; linear_combination congrFun e a) i j)
  obtain ⟨a, ha⟩ := Function.ne_iff.1 s.theta_ne_zero
  have BlockIndex : W = fun _ => symmetricPeriodMatrix u := by
    funext x
    ext i j
    simp [W, symmetricPeriodMatrix, t2]
  have D_one_pos : D a = 0 := by
    have := hD a
    rw [BlockIndex] at this
    exact this.unique (hasDerivAt_const _ _)
  have := congrFun e a
  rw [D_one_pos, add_zero] at this
  exact Prod.ext ((mul_eq_zero.1 this).resolve_right ha) t2

end ArithBounds.CoordinateBoundParameters.oddChar.Cone

end

end
