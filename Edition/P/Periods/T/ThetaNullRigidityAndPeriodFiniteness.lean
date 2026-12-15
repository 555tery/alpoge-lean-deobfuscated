/- Reading edition
Uses level-two theta coordinates and torsion evaluations to recover equivalent period
lattices from proportional theta constants at suitable levels and bounds the number of
representatives.
-/

import P.Periods.C.ClosedConeOfProjectiveEmbedding
import P.Periods.H.HeightBoundsForThetaRelations
import P.Periods.T.ThetaHeightBoundsAndLatticeRealization

section

open ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix MvPolynomial Filter Topology

variable {g M : ℕ} {ι : Type} [Fintype ι] {f f' : (Fin g → ℂ) → ι → ℂ} {Λ Λ' : AddSubgroup (Fin g →
    ℂ)}
  {Ω Ω' : Matrix (Fin g) (Fin g) ℂ}

private theorem mem_period_lattice_iff_exists_pair {z : Fin g → ℂ} :
    z ∈ periodLattice3 Ω ↔ ∃ l, periodMap Ω (integerToRealPair l) = z := by
  have e : ∀ v : Fin g ⊕ Fin g → ℤ, fromCols Ω (1 : Matrix (Fin g) (Fin g) ℂ) *ᵥ (fun i =>
    (v i : ℂ)) =
      periodMap Ω (integerToRealPair (v ∘ Sum.inl, v ∘ Sum.inr)) := fun v => by
    funext i
    simp [periodMap, integerToRealPair, complexifyVector, mulVec, dotProduct, one_apply]
  exact ⟨fun ⟨v, hWitness⟩ => ⟨_, (e v).symm.trans hWitness⟩, fun ⟨l, hl⟩ => ⟨Sum.elim l.1 l.2, (e _).trans hl⟩⟩

private theorem differentiable_holomorphicThetaCoords (h : IsPeriodMatrix Ω) :
    Differentiable ℂ (holomorphicThetaCoordinates 2 Ω) :=
  differentiableOn_univ.1 (analytic_theta_coordinates (E := Fin g →
    ℂ) isOpen_univ (Ω := fun _ => Ω) (z := fun z => z)
    (fun _ _ => differentiableOn_const _) differentiableOn_id (fun _ _ => h) 2).differentiableOn

theorem level_two_theta_lattice_property (h : IsPeriodMatrix Ω) :
    IsProjectiveLatticeEmbedding (holomorphicThetaCoordinates 2 Ω) (periodLattice3 Ω) := by
  obtain ⟨P, hP⟩ := h.exists_period_map_equiv
  have e : ∀ a,
    holomorphicThetaCoordinates 2 Ω (P a) = expPiI
    (-((2 : ℕ) ^ 2 * (complexifyVector a.1 ⬝ᵥ periodMap Ω a))) • thetaCoordinates 2 Ω a := fun a => by
    rw [h.theta_coords_eq_phase_smul, smul_smul, ← exp_pi_i_add, neg_add_cancel,
      exp_pi_i_zero, one_smul, hP]
  refine ⟨differentiable_holomorphicThetaCoords h, fun z => ?_, fun _ _ _ =>
    h.eq_zero_of_theta_two_deriv_smul, fun z w => ?_,
    P '' Metric.closedBall 0 1, (isCompact_closedBall 0 1).image P.continuous, fun z => ?_⟩
  · obtain ⟨a, rfl⟩ := P.surjective z
    rw [e]
    exact smul_ne_zero (exp_pi_i_ne_zero _) (h.theta_coordinates_ne_zero even_two two_ne_zero a)
  · obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨a', rfl⟩ := P.surjective w
    rw [mem_period_lattice_iff_exists_pair, e, e]
    constructor
    · rintro ⟨c, hc⟩
      rw [← eq_inv_smul_iff₀ (exp_pi_i_ne_zero _), smul_smul, smul_smul] at hc
      obtain ⟨l, rfl⟩ := h.lattice_congruent_of_theta_two_smul hc
      exact ⟨l, by rw [map_add, add_sub_cancel_left, hP]⟩
    · rintro ⟨l, hl⟩
      rw [← hP, ← map_sub, P.injective.eq_iff, eq_sub_iff_add_eq'] at hl
      rw [← hl, h.theta_coords_add_lattice_of_even even_two, smul_smul]
      exact ⟨_, by rw [smul_smul, div_mul_cancel₀ _ (exp_pi_i_ne_zero _)]⟩
  · obtain ⟨a, rfl⟩ := P.surjective z
    refine ⟨P (fun i => Int.fract (a.1 i), fun i => Int.fract (a.2 i)), ⟨_, ?_, rfl⟩,
      mem_period_lattice_iff_exists_pair.2 ⟨(fun i => ⌊a.1 i⌋, fun i => ⌊a.2 i⌋), ?_⟩⟩
    · have hx : ∀ x : Fin g → ℝ, ‖fun i => Int.fract (x i)‖ ≤ 1 := fun x =>
        (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
          rw [Real.norm_of_nonneg (Int.fract_nonneg _)]
          exact (Int.fract_lt_one _).le
      exact mem_closedBall_zero_iff.2 (max_le (hx _) (hx _))
    · rw [← hP, ← map_sub]
      congr 1
      ext i <;> simp [integerToRealPair]

theorem exists_smul_level_two_theta (h : IsPeriodMatrix Ω) (a : RealCoordinatePair (Fin g)) :
    ∃ c : ℂ, c ≠ 0 ∧ thetaCoordinate2 2 Ω ((2 : ℝ) • a) = c • holomorphicThetaCoordinates 2 Ω (periodMap Ω a) := by
  refine ⟨_, exp_pi_i_ne_zero _, Eq.trans (funext fun b =>
    ?_) (h.theta_coords_eq_phase_smul 2 a)⟩
  rw [theta_coord_eq_translate h, thetaCoordinates, Nat.cast_ofNat]

private theorem exists_kernel_of_maximal_minors_zero {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    {A : Matrix α β ℂ}
    (h : ∀ I : β → α, (A.submatrix I id).det = 0) : ∃ v ≠ 0, A *ᵥ v = 0 := by
  classical
  by_contra hn
  push Not at hn
  obtain ⟨L, hL⟩ := A.toLin'.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun v hWitness => by_contra fun v0 => hn v v0 hWitness)
  have e : LinearMap.toMatrix' L * A = 1 := by
    rw [← LinearMap.toMatrix'_toLin' A, ← LinearMap.toMatrix'_comp, hL, LinearMap.toMatrix'_id]
  have e' : (LinearMap.toMatrix' L * A).det =
      detRowAlternating.toMultilinearMap fun k => ∑ b, LinearMap.toMatrix' L k b • A b := by
    refine congrArg det ?_
    ext k j
    simp [mul_apply]
  rw [e, det_one, MultilinearMap.map_sum] at e'
  refine one_ne_zero (e'.trans (Finset.sum_eq_zero fun I _ => ?_))
  rw [MultilinearMap.map_smul_univ]
  exact smul_eq_zero_of_right _ (h I)

private theorem thetaCoordinate_deriv_eq_holomorphic (h : IsPeriodMatrix Ω) (a : RealCoordinatePair (Fin g))
    (b : BoundedCoordinatePair (Fin g) 2) (i : Fin g) :
    2 * Real.pi * Complex.I * thetaJetMatrix 2 Ω a b (some i) = expPiI (complexifyVector a.1 ⬝ᵥ periodMap Ω a)
      *
      (2 * Real.pi * Complex.I * a.1 i * holomorphicThetaCoordinates 2 Ω ((2 : ℂ)⁻¹ • periodMap Ω a) b +
        fderiv ℂ (holomorphicThetaCoordinates 2 Ω) ((2 : ℂ)⁻¹ • periodMap Ω a)
          (Pi.single i 2⁻¹) b) := by
  have d₁ := (hasDerivAt_thetaSeries_jets h (a + boundedToRealPair b) i).const_mul
    (expPiI (symplecticPairing3 (boundedToRealPair b) a))
  have d₂ := (has_deriv_at_exp_pi_i_comp
    ((((hasDerivAt_id (0 : ℂ)).const_mul (2 * (a.1 i : ℂ))).const_add
    (complexifyVector a.1 ⬝ᵥ periodMap Ω a)))).fun_mul
      (hasDerivAt_pi.1 (hasDerivAt_affine_line_zero (differentiable_holomorphicThetaCoords h)
        ((2 : ℂ)⁻¹ • periodMap Ω a) 0 (Pi.single i 2⁻¹)) b)
  have e := HasDerivAt.unique (d₁.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)) d₂
  · simp only [id, mul_zero, add_zero, zero_smul, mul_one] at e
    simp only [thetaJetMatrix, of_apply]
    linear_combination e
  · have e₁ : ((2 : ℕ) : ℂ) • ((2 : ℂ)⁻¹ • periodMap Ω a + s • (Pi.single i 2⁻¹ : Fin g →
      ℂ) + 0) =
        periodMap Ω a + Pi.single i s := by
      funext j
      simp only [Pi.smul_apply, Pi.add_apply, Pi.zero_apply, Pi.single_apply, smul_eq_mul]
      split_ifs <;> push_cast <;> ring
    have e₂ := period_dot_swap_of_symm h.1 a (boundedToRealPair b)
    simp only [holomorphicThetaCoordinates, thetaSeries3, id, mul_smul, e₁, ← tsum_mul_left, ← exp_pi_i_add]
    refine tsum_congr fun l => congrArg expPiI ?_
    rw [dotProduct_shift_expand h.1 (a + boundedToRealPair b) fun i => l i,
      symplectic_pairing_swap a (boundedToRealPair b)]
    simp only [period_map_add, Prod.fst_add, complexify_vector_add, two_smul, dotProduct_add,
      add_dotProduct, dotProduct_single,
      Pi.add_apply, e₂, complexifyVector]
    push_cast
    ring

theorem level_two_tangent_criterion (g : ℕ) : JetMinorsNonvanishing g 2 := by
  intro Ω h a h0
  obtain ⟨v, v0, hWitness⟩ := exists_kernel_of_maximal_minors_zero (A := thetaJetMatrix 2 Ω a) (congrFun h0)
  set z : Fin g → ℂ := (2 : ℂ)⁻¹ • periodMap Ω a with hz
  set E : ℂ := expPiI (complexifyVector a.1 ⬝ᵥ periodMap Ω a) with hE
  have hCastNonneg2 : E ≠ 0 := exp_pi_i_ne_zero _
  have hn : ∀ b, thetaJetMatrix 2 Ω a b none = E * holomorphicThetaCoordinates 2 Ω z b := fun b => by
    have e := congrFun (h.theta_coords_eq_phase_smul 2 ((2 : ℝ)⁻¹ • a)) b
    rw [thetaCoordinates, Nat.cast_ofNat, smul_inv_smul₀ two_ne_zero, ← theta_coord_eq_translate h,
      period_map_smul, Prod.smul_fst,
      complexify_vector_smul] at e
    rw [hz, hE]
    refine e.trans ?_
    push_cast
    rw [Pi.smul_apply, smul_eq_mul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    congr 2
    ring
  have hb : ∀ b, v none * (E * holomorphicThetaCoordinates 2 Ω z b) + ∑ i,
    thetaJetMatrix 2 Ω a b (some i) * v (some i) = 0 := fun b => by
    have e := congrFun hWitness b
    rwa [mulVec, dotProduct, Fintype.sum_option, hn, mul_comm] at e
  have ht : (fun i => v (some i) * 2⁻¹) = ∑ i, v (some i) • (Pi.single i 2⁻¹ : Fin g → ℂ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  have h1 : (fun i => v (some i) * 2⁻¹) = 0 := by
    refine h.eq_zero_of_theta_two_deriv_smul (z := z)
      (c := -(2 * Real.pi * Complex.I * (v none + ∑ i, v (some i) * a.1 i))) ?_
    funext b
    refine mul_left_cancel₀ hCastNonneg2 ?_
    have e : E * ∑ i, v (some i) * fderiv ℂ (holomorphicThetaCoordinates 2 Ω) z (Pi.single i 2⁻¹) b =
        2 * Real.pi * Complex.I * ∑ i, thetaJetMatrix 2 Ω a b (some i) * v (some i) -
          2 * Real.pi * Complex.I * (E * holomorphicThetaCoordinates 2 Ω z b) * ∑ i,
            v (some i) * a.1 i := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by linear_combination -v (some i) * thetaCoordinate_deriv_eq_holomorphic h a b i
    rw [ht, map_sum]
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination e + 2 * Real.pi * Complex.I * hb b
  have h2 : ∀ i, v (some i) = 0 := fun i => by simpa using congrFun h1 i
  obtain ⟨b, prodB⟩ := Function.ne_iff.1 ((level_two_theta_lattice_property h).ne_zero z)
  refine v0 (funext fun j => ?_)
  obtain _ | i := j
  · simpa [h2, hCastNonneg2, show holomorphicThetaCoordinates 2 Ω z b ≠ 0 from prodB] using hb b
  · exact h2 i

end Reduction24

end

section

open ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix MvPolynomial Filter Topology

variable {g M : ℕ} {ι : Type} [Fintype ι] {f f' : (Fin g → ℂ) → ι → ℂ} {Λ Λ' : AddSubgroup (Fin g →
    ℂ)}
  {Ω Ω' : Matrix (Fin g) (Fin g) ℂ}

private theorem torsion_values_smul_of_theta_null {N : ℕ} (h : IsPeriodMatrix Ω) (h' : IsPeriodMatrix Ω')
    (M₀ : M ≠ 0) (hN : N ∣ M) {κ : ℂ}
    (k : thetaNullValue M Ω = κ • thetaNullValue M Ω') (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    thetaCoordinate2 N Ω (scaledLatticePoint M l) = κ • thetaCoordinate2 N Ω' (scaledLatticePoint M l) := by
  have e (W : Matrix (Fin g) (Fin g) ℂ) : thetaCoordinates M W 0 = thetaNullValue M W :=
    funext fun b => by simp [thetaCoordinates, twisted_translate, symplecticPairing3, exp_pi_i_zero, thetaNullValue]
  have key := (h.theta_origin_smul_iff_lattice_values h' M₀ κ).1 (by rwa [e, e])
  obtain ⟨j, hj⟩ := hN
  have N₀ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (left_ne_zero_of_mul (hj ▸ M₀))
  have j₀ : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul (hj ▸ M₀))
  funext b
  obtain ⟨u, hu⟩ : ∃ u, boundedToRealPair b = (M : ℝ)⁻¹ • integerToRealPair u :=
    ⟨(j : ℤ) • integerRepresentatives b, by
    rw [torsion_point_eq_inv_smul_lattice, lattice_cast_zsmul, smul_smul, hj]
    congr 1
    push_cast
    field_simp⟩
  have sum : scaledLatticePoint M l + boundedToRealPair b = (M : ℝ)⁻¹ • integerToRealPair (l + u) := by
    rw [scaledLatticePoint, hu, ← smul_add, ← lattice_cast_add]
  rw [Pi.smul_apply, theta_coord_eq_translate h, theta_coord_eq_translate h', twisted_translate,
    twisted_translate, sum, key, smul_eq_mul, mul_left_comm]

omit [Fintype ι] in
private theorem exists_torsion_eval_ne_zero_of_homogeneous {N n : ℕ} (h : IsPeriodMatrix Ω) (hN : Even N) (M₀ : M ≠ 0)
    (T : Finset ι)
    (hM : N * (T.card * n).factorial ∣ M) {P : ι → MvPolynomial (BoundedCoordinatePair (Fin g) N) ℂ}
    (hP : ∀ b ∈ T, (P b).IsHomogeneous n ∧ ∃ a, eval (thetaCoordinate2 N Ω a) (P b) ≠ 0) :
    ∃ l, ∀ b ∈ T, eval (thetaCoordinate2 N Ω (scaledLatticePoint M l)) (P b) ≠ 0 := by
  classical
  obtain ⟨l, hl⟩ :=
    simultaneous_torsion_nonvanishing g N M (T.card * n) 1 Ω (T.image fun b => rename (Prod.mk 0) (P b)) h hN M₀ hM
    ((Finset.sum_image_le_of_nonneg fun _ _ =>
      Nat.zero_le _).trans ((Finset.sum_le_card_nsmul _ _ n fun b hb =>
      (hP b hb).1.rename_isHomogeneous.totalDegree_le).trans_eq (smul_eq_mul ..)))
    fun H hH => by
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hH
      obtain ⟨hom, a, ha⟩ := hP b hb
      refine ⟨⟨fun _ => n, fun d hd => funext fun j => ?_⟩, fun _ => a, by rwa [eval_rename]⟩
      rw [← hom.rename_isHomogeneous hd]
      simp [Finsupp.weight_apply, Finsupp.sum, Pi.single_apply, eq_iff_true_of_subsingleton]
  refine ⟨l 0, fun b hb => ?_⟩
  have := hl _ (Finset.mem_image_of_mem _ hb)
  rwa [eval_rename] at this

private theorem eval_level_two_theta_eq_zero (h : IsPeriodMatrix Ω) {n : ℕ}
    {Q : MvPolynomial (BoundedCoordinatePair (Fin g) 2) ℂ} (hQ : Q.IsHomogeneous n)
    (k : ∀ a, eval (thetaCoordinate2 2 Ω a) Q = 0) (w : Fin g → ℂ) :
      eval (holomorphicThetaCoordinates 2 Ω w) Q = 0 := by
  obtain ⟨P, hP⟩ := h.exists_period_map_equiv
  obtain ⟨a, rfl⟩ := hP ▸ P.surjective w
  obtain ⟨c, c₀, hc⟩ := exists_smul_level_two_theta h a
  simpa [hc, eval_smul_of_isHomogeneous hQ, c₀] using k ((2 : ℝ) • a)

theorem exists_linear_equiv_matching_theta {L : Type} [Field L] [NumberField L] (z : AlgebraicThetaPoint g M L) (M₀ : M ≠ 0)
    (hM : twiceFactorialPeriodBound g ∣ M)
    (h : IsPeriodMatrix Ω') {κ : ℂ} (k : thetaNullValue M z.Ω = κ • thetaNullValue M Ω') :
    ∃ T : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ), (∀ v, T v ∈ periodLattice3 Ω' ↔ v ∈ periodLattice3 z.Ω) ∧
      ∀ w, ∃ a : ℂ, holomorphicThetaCoordinates 2 z.Ω w = a • holomorphicThetaCoordinates 2 Ω' (T w) := by
  have hOmegaPos := z.isPeriodMatrix
  have level {n : ℕ} (hn : n ≤ (4 ^ g + 1) * projectionBoundConstant g 2) : 2 * n.factorial ∣ M :=
    (mul_dvd_mul_left 2 (Nat.factorial_dvd_factorial hn)).trans hM
  have target_matches := torsion_values_smul_of_theta_null hOmegaPos h M₀ ((dvd_mul_right _ _).trans hM : 2 ∣ M) k
  have hNonzero55 : κ ≠ 0 := fun q => thetaCoordinates_ne_zero hOmegaPos even_two two_ne_zero _ (by rw [target_matches 0, q, zero_smul])
  have cellsFromWires (l) :
    ∃ a, (2 : ℝ) • a = scaledLatticePoint M l ∧ ∃ c : ℂ,
    holomorphicThetaCoordinates 2 z.Ω (periodMap z.Ω a) = c • holomorphicThetaCoordinates 2 Ω'
    (periodMap Ω' a) ∧
      (l = 0 → a = 0) := by
    obtain ⟨c, c₀, hc⟩ := exists_smul_level_two_theta hOmegaPos ((2 : ℝ)⁻¹ • scaledLatticePoint M l)
    obtain ⟨c', -, hc'⟩ := exists_smul_level_two_theta h ((2 : ℝ)⁻¹ • scaledLatticePoint M l)
    rw [smul_inv_smul₀ two_ne_zero] at hc hc'
    refine ⟨_, smul_inv_smul₀ two_ne_zero _, c⁻¹ * (κ * c'), ?_, fun q => by
      simp [q, scaledLatticePoint, lattice_cast_zero]⟩
    rw [mul_smul, mul_smul, ← hc', ← target_matches, hc, inv_smul_smul₀ c₀]
  obtain ⟨e, d, ρ, hd, free, -, hρ⟩ :=
    projective_chart_bounds_hold relation_gradient_kernel theta_height_at_division_points simultaneous_torsion_nonvanishing g 2 M L z even_two
    (level_two_tangent_criterion g) M₀ (level (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  have he : Function.Injective e := fun s t q => X_injective (R := ℂ) (sub_eq_zero.1
    (free _ 1 ((isHomogeneous_X ℂ s).sub (isHomogeneous_X ℂ t)) fun a => by simp [q]))
  let Q (b : BoundedCoordinatePair (Fin g) 2) : MvPolynomial (BoundedCoordinatePair (Fin g) 2) ℂ :=
    ∑ m, C (z.i (ρ b m)) * ∏ j, X ((m j).elim b e)
  have hom (b) : (Q b).IsHomogeneous d := IsHomogeneous.sum _ _ _ fun m _ => IsHomogeneous.C_mul (by
    simpa using IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ =>
      isHomogeneous_X ℂ ((m j).elim b e)) _
  classical
  obtain ⟨l, hl⟩ := exists_torsion_eval_ne_zero_of_homogeneous (n := d - 1) hOmegaPos even_two M₀ {b | b ∉ Set.range e}
    (level (Nat.mul_le_mul ((Finset.card_le_univ _).trans (by
      simp [← mul_pow])) (d.sub_le 1 |>.trans hd)))
    (P := fun b => pderiv b (Q b)) fun b hb => ⟨(hom b).pderiv, (hρ b (Finset.mem_filter.1 hb).2).2⟩
  obtain ⟨a, ha, c, hc, -⟩ := cellsFromWires l
  obtain ⟨a₀, -, c₀, hc₀, zero⟩ := cellsFromWires 0
  have controlled_approx_of_same_point := (level_two_theta_lattice_property hOmegaPos).eventually_proportional_of_common_eqns
    (level_two_theta_lattice_property h) he (d := d) (Q := Q) hc fun b hb => by
    refine ⟨hom b, fun i hi => ?_, eval_level_two_theta_eq_zero hOmegaPos (hom b) (hρ b hb).1,
      eval_level_two_theta_eq_zero h (hom b) fun a => ?_, ?_⟩
    · rw [show Q b = rename (·.elim b e) (∑ m, C (z.i (ρ b m)) * ∏ j, X (m j)) by simp [Q]] at hi
      obtain ⟨_ | o, -, rfl⟩ := mem_vars_rename _ _ hi
      exacts [Or.inl rfl, Or.inr ⟨o, rfl⟩]
    · have := BoxCounting.relation_extends_from_torsion simultaneous_torsion_nonvanishing h even_two M₀
        (level (hd.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))) (fun o =>
          o.elim b e) (fun m => z.i (ρ b m))
        (fun l => by
          have q : eval _ (Q b) = 0 := (hρ b hb).1 (scaledLatticePoint M l)
          rw [target_matches, eval_smul_of_isHomogeneous (hom b),
            mul_eq_zero_iff_left (pow_ne_zero _ hNonzero55)] at q
          simpa [Q] using q) a
      simpa [Q] using this
    · obtain ⟨t, -, ht⟩ := exists_smul_level_two_theta hOmegaPos a
      have := hl b (Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩)
      rw [← ha, ht, eval_smul_of_isHomogeneous (hom b).pderiv] at this
      exact right_ne_zero_of_mul this
  exact (level_two_theta_lattice_property hOmegaPos).exists_linear_transfer (level_two_theta_lattice_property h)
    ((level_two_theta_lattice_property hOmegaPos).proportional_of_eventually_proportional (level_two_theta_lattice_property h) controlled_approx_of_same_point) ⟨c₀, by
      have origin (W : Matrix (Fin g) (Fin g) ℂ) : periodMap W 0 = 0 := by
        funext i
        simp [periodMap, complexifyVector, mulVec, dotProduct]
      rwa [zero rfl, origin, origin] at hc₀⟩

theorem equivalent_of_thetaNull_proportional {L : Type} [Field L] [NumberField L] (z : AlgebraicThetaPoint g M L) (M₀ : M ≠ 0)
    (hM : twiceFactorialPeriodBound g ∣ M)
    (h : IsPeriodMatrix Ω') {κ : ℂ} (k : thetaNullValue M z.Ω = κ • thetaNullValue M Ω') :
      ComplexLinearlyEquivalent (periodLattice3 z.Ω) (periodLattice3 Ω') :=
  (exists_linear_equiv_matching_theta z M₀ hM h k).imp fun _ hT => hT.1

end Reduction24

end

section

open ArithBounds.EffectiveBounds ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix Module Height

variable {g M H k : ℕ} {Λ Λ' sublattice : AddSubgroup (Fin g → ℂ)} {Ω : Matrix (Fin g) (Fin g) ℂ}

open Polynomial in
theorem exists_finset_roots (R : List (List ℤ)) : ∃ Z : Finset ℂ, Z.card ≤ (R.map List.length).sum ∧
    ∀ x : ℂ, ∀ l ∈ R, (∃ a ∈ l, a ≠ 0) → l.foldr (fun (a : ℤ) s => a + x * s) 0 = 0 → x ∈ Z := by
  classical
  have one (l : List ℤ) : ∃ P : ℂ[X], P.natDegree ≤ l.length ∧ (P = 0 → ∀ a ∈ l, a = 0) ∧
      ∀ x, P.eval x = l.foldr (fun (a : ℤ) s => a + x * s) 0 := by
    induction l with
    | nil => exact ⟨0, le_rfl, by simp, by simp⟩
    | cons a l ih =>
      obtain ⟨P, d, z, e⟩ := ih
      refine ⟨C (a : ℂ) + X * P, ?_, fun o => ?_, fun x => by simp [e]⟩
      · rw [natDegree_C_add, List.length_cons, add_comm]
        exact natDegree_mul_le.trans (add_le_add natDegree_X_le d)
      · obtain rfl : a = 0 := by simpa using congrArg (eval 0) o
        exact List.forall_mem_cons.2 ⟨rfl, z (by simpa using o)⟩
  induction R with
  | nil => exact ⟨∅, le_rfl, by simp⟩
  | cons l R ih =>
    obtain ⟨Z, c, m⟩ := ih
    obtain ⟨P, d, z, e⟩ := one l
    refine ⟨P.roots.toFinset ∪ Z, (Finset.card_union_le _ _).trans (add_le_add
      ((Multiset.toFinset_card_le _).trans ((card_roots' P).trans d)) c), fun x =>
        List.forall_mem_cons.2
        ⟨fun ⟨a, h, o⟩ r => ?_, fun l h o r => Finset.mem_union_right _ (m x l h o r)⟩⟩
    exact Finset.mem_union_left _ (Multiset.mem_toFinset.2 ((mem_roots fun q =>
      o (z q a h)).2 ((e x).trans r)))

theorem exists_finite_period_representatives (M₀ : M ≠ 0) (hBound104 : 8 ∣ M) (level : twiceFactorialPeriodBound g ∣ M) (H : ℕ) :
    ∃ S : Finset (Matrix (Fin g) (Fin g) ℂ),
      S.card ≤ ((boundedIntegerLists ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1)).map
      List.length).sum ^ (M ^ g * M ^ g * (M ^ g * M ^ g)) ∧ ∀ (L : Type) [Field L] [NumberField L]
      (z : AlgebraicThetaPoint g M L), finrank ℚ L ≤ H → mulHeight z.y ≤ H → ∃ Ω ∈ S,
        ComplexLinearlyEquivalent (periodLattice3 z.Ω) (periodLattice3 Ω) := by
  classical
  obtain ⟨Z, c, m⟩ := exists_finset_roots (boundedIntegerLists ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1))
  let code (Ω : {Ω : Matrix (Fin g) (Fin g) ℂ // IsPeriodMatrix Ω})
    (b : BoundedCoordinatePair (Fin g) M × BoundedCoordinatePair (Fin g) M) :=
    thetaNullValue M Ω.1 b.1 / thetaNullValue M Ω.1 b.2
  refine ⟨(Fintype.piFinset fun _ => Z).image fun x => if h : ∃ Ω,
    code Ω = x then h.choose.1 else 0,
    Finset.card_image_le.trans ?_, fun L _ _ z hd hy => ?_⟩
  · simpa using Nat.pow_le_pow_left c _
  have h : ∃ Ω, code Ω = code ⟨_, z.isPeriodMatrix⟩ := ⟨_, rfl⟩
  refine ⟨h.choose.1, Finset.mem_image.2 ⟨_, Fintype.mem_piFinset.2 fun b => ?_, dite_eq_left h⟩,
    ?_⟩
  · obtain ⟨κ, hNonzero55, e⟩ := z.hMatches
    obtain ⟨l, a, o, r⟩ := exists_bounded_annihilating_list z.i hd ((mul_height_ratio_le z.y b.1 b.2).trans hy)
    refine m _ l a o ?_
    simpa only [code, e, map_div₀, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hNonzero55,
      Function.comp_apply] using r
  obtain ⟨b, hb⟩ :=
    Function.ne_iff.1 (thetaCoordinates_ne_zero z.isPeriodMatrix (even_iff_two_dvd.2 (.trans (by decide) hBound104)) M₀ 0)
  replace hb : thetaNullValue M z.Ω b ≠ 0 := fun q => hb (by
    rw [theta_coord_eq_translate z.isPeriodMatrix, twisted_translate, zero_add, show theta7 _ _ = 0 from q,
      mul_zero, Pi.zero_apply])
  refine equivalent_of_thetaNull_proportional z M₀ level h.choose.2 (κ := thetaNullValue M z.Ω b / thetaNullValue M h.choose.1 b) (funext fun a =>
    ?_)
  rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, show _ / _ = _ / _ from congrFun h.choose_spec (a,
    b),
    div_mul_cancel₀ _ hb]

end Reduction24

end
