/- Reading edition
Uses compactness, density of torsion points, and polynomial equations for projective theta
coordinates to bound higher-level translates by nonzero lower-level translates in normed
fields.
-/

import P.ExplicitBounds.A.AlgebraicityOfAnalyticCones
import P.ExplicitBounds.A.AlgebraicClosureOfRationalsGaloisFacts
import P.ExplicitBounds.T.ThetaCoordinateSeparationAndImmersion
import P.ExplicitBounds.P.PeriodMapsAndRationalComplexStructures

open ArithBounds.IsDecidableDiophantine ArithBounds.Embedding6
namespace ArithBounds.CoordinateBoundParameters

open Matrix MvPolynomial
variable {n : Type} [Fintype n] [DecidableEq n] {Ω : Matrix n n ℂ}

def HasThetaTranslateNormBound {k : Type} [NormedField k] (r : ℕ) (θ : RationalCoordinatePair n → k) : Prop :=
  ∃ (j : ℕ) (C : ℝ), ∀ a b, r ^ (j + 1) • b ∈ integerLattice2 n →
    ∃ b', r ^ j • b' ∈ integerLattice2 n ∧ θ (a + b') ≠ 0 ∧ ‖θ (a + b)‖ ≤ C * ‖θ (a + b')‖

theorem exists_polynomial_bound_on_unit_ball {σ F k : Type} [Field F] [NormedField k] (e : F →+* k)
    (Q : MvPolynomial σ F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : σ → F, (∀ i, ‖e (x i)‖ ≤ 1) → ‖e (aeval x Q)‖ ≤ C := by
  refine ⟨∑ d ∈ Q.support, ‖e (Q.coeff d)‖, Finset.sum_nonneg fun _ _ => norm_nonneg _,
    fun x hx => ?_⟩
  rw [aeval_def, eval₂_eq, map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [map_mul, norm_mul, map_prod, norm_prod]
  refine mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    fun i _ => ?_)
  rw [map_pow, norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (hx i)

theorem exists_coordinate_bound_on_cone {σ A F k : Type} [Fintype σ] [CommRing A]
    [Field F] [IsAlgClosed F]
    [NormedField k] (e : F →+* k) (e₀ : A →+* F) (S : Finset (MvPolynomial σ A)) (J : σ → Prop)
    (h : ∀ x : σ → F, (∀ c : F, ∀ m ∈ S, eval₂ e₀ (fun i => c * x i) m = 0) →
      (∀ j, J j → x j = 0) → x = 0) :
    ∃ C : ℝ, ∀ x : σ → F, (∀ c : F, ∀ m ∈ S, eval₂ e₀ (fun i => c * x i) m = 0) → x ≠ 0 →
      ∀ i, ∃ j, J j ∧ x j ≠ 0 ∧ ‖e (x i)‖ ≤ C * ‖e (x j)‖ := by
  classical
  let Z : Set (σ → F) := {x | ∀ c : F, ∀ m ∈ S, eval₂ e₀ (fun i => c * x i) m = 0}
  let g : σ → MvPolynomial σ F := fun j => if J j then X j else 0
  have key : ∀ i, ∃ (E : ℕ) (Q : σ → MvPolynomial σ F), ∀ x ∈ Z,
      x i ^ E = ∑ j, aeval x (Q j) * if J j then x j else 0 := fun i => by
    have : (X i : MvPolynomial σ F) ∈ (vanishingIdeal F Z ⊔ Ideal.span (Set.range g)).radical := by
      rw [← vanishingIdeal_zeroLocus_eq_radical (K := F)]
      intro x hx
      rw [h x (fun c m hm => ?_) fun j hj => ?_]
      · simp
      · have e1 : ∀ (m : MvPolynomial σ A) (y : σ → F),
          aeval y (eval₂ (C.comp e₀) (fun i => C c * X i) m :
            MvPolynomial σ F) = eval₂ e₀ (fun i => c * y i) m := fun m y => by
          induction m using MvPolynomial.induction_on with
          | C a => simp
          | add p q a b => simp only [eval₂_add, map_add, a, b]
          | mul_X p i a => simp only [eval₂_mul, eval₂_X, map_mul, a, aeval_C, aeval_X,
              Algebra.algebraMap_self, RingHom.id_apply]
        rw [← e1]
        exact hx _ (Ideal.mem_sup_left fun y hy => (e1 m y).trans (hy c m hm))
      · simpa [g, hj] using hx _ (Ideal.mem_sup_right (Ideal.subset_span ⟨j, rfl⟩))
    obtain ⟨E, hE⟩ := this
    obtain ⟨β, hβ, y, hy, e1⟩ := Submodule.mem_sup.1 hE
    obtain ⟨Q, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hy
    refine ⟨E, Q, fun x hx => ?_⟩
    have := congrArg (aeval x) e1
    rw [map_add, hβ x hx, zero_add, map_sum, map_pow, aeval_X] at this
    rw [← this]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [map_mul, g]
    split_ifs <;> simp
  choose E Q hQ using key
  choose c c0 hc using fun i j => exists_polynomial_bound_on_unit_ball e (Q i j)
  refine ⟨∑ i, ∑ j, c i j, fun x hx x0 i => ?_⟩
  have : Nonempty σ := ⟨i⟩
  obtain ⟨i₀, hi⟩ := Finite.exists_max fun i => ‖e (x i)‖
  obtain ⟨j₀, hj⟩ := Finite.exists_max fun j => ‖e (if J j then x j else 0)‖
  have n0 : 0 < ‖e (x i₀)‖ := by
    obtain ⟨a, ha⟩ := Function.ne_iff.1 x0
    exact (norm_pos_iff.2 ((map_ne_zero e).2 ha)).trans_le (hi a)
  have x1 : x i₀ ≠ 0 := (map_ne_zero e).1 (norm_pos_iff.1 n0)
  have h1 := hQ i₀ (fun a => (x i₀)⁻¹ * x a) fun c m hm => by
    simpa only [mul_assoc] using hx (c * (x i₀)⁻¹) m hm
  simp only [inv_mul_cancel₀ x1, one_pow] at h1
  have h2 : ‖e (x i₀)‖ ≤ (∑ j, c i₀ j) * ‖e (if J j₀ then x j₀ else 0)‖ := by
    have := congrArg (fun z => ‖e (x i₀ * z)‖) h1
    simp only [mul_one, Finset.mul_sum, map_sum] at this
    rw [this, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [mul_left_comm, map_mul, norm_mul]
    refine mul_le_mul (hc _ _ _ fun a => ?_) (le_trans (le_of_eq ?_) (hj j)) (norm_nonneg _)
      (c0 _ _)
    · rw [map_mul, norm_mul, map_inv₀, norm_inv, inv_mul_le_iff₀ n0, mul_one]
      exact hi a
    · split_ifs
      · rw [mul_inv_cancel_left₀ x1]
      · rw [mul_zero]
  by_cases hIndexJ : J j₀
  · rw [ite_eq_left hIndexJ] at h2
    refine ⟨j₀, hIndexJ, fun k => ?_, (hi i).trans (h2.trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := fun i => ∑ j, c i j)
        (fun a _ => Finset.sum_nonneg fun b _ => c0 a b) (Finset.mem_univ i₀)) (norm_nonneg _)))⟩
    rw [k, map_zero, norm_zero, mul_zero] at h2
    exact h2.not_gt n0
  · rw [ite_eq_right hIndexJ, map_zero, norm_zero, mul_zero] at h2
    exact absurd n0 h2.not_gt

def intPairToRat3 (l : (n → ℤ) × (n → ℤ)) : RationalCoordinatePair n := (fun i => l.1 i, fun i => l.2 i)

omit [Fintype n] [DecidableEq n] in
theorem mem_lattice_iff_exists_int_pair {a : RationalCoordinatePair n} :
    a ∈ integerLattice2 n ↔ ∃ l, a = intPairToRat3 l := by
  constructor
  · rintro ⟨h1, h2⟩
    choose u hu using fun i => AddSubgroup.mem_zmultiples_iff.1 (h1 i trivial)
    choose v hWitness using fun i => AddSubgroup.mem_zmultiples_iff.1 (h2 i trivial)
    exact ⟨(u, v), Prod.ext (funext fun i => by simp [intPairToRat3, ← hu])
      (funext fun i => by simp [intPairToRat3, ← hWitness])⟩
  · rintro ⟨l, rfl⟩
    exact ⟨fun i _ => ⟨l.1 i, by simp [intPairToRat3]⟩, fun i _ => ⟨l.2 i, by simp [intPairToRat3]⟩⟩

omit [Fintype n] [DecidableEq n] in
theorem cast_rat_pair_nsmul (m : ℕ) (a : RationalCoordinatePair n) :
    rationalToRealPair (m • a) = (m : ℝ) • rationalToRealPair a := by
  ext i <;> simp [rationalToRealPair]

omit [Fintype n] [DecidableEq n] in
theorem real_cast_int_pair_to_rat (l : (n → ℤ) × (n → ℤ)) :
    rationalToRealPair (intPairToRat3 l) = integerToRealPair l := by
  ext i <;> simp [rationalToRealPair, intPairToRat3, integerToRealPair]

omit [Fintype n] [DecidableEq n] in
theorem real_cast_torsion_representative {m : ℕ} (b : BoundedCoordinatePair n m) :
    rationalToRealPair (boundedToRationalPair b) = boundedToRealPair b := by
  ext i <;> simp [rationalToRealPair, boundedToRationalPair, boundedToRealPair]

omit [DecidableEq n] in
theorem real_symplectic_cast_rat (a b : RationalCoordinatePair n) :
    symplecticPairing3 (rationalToRealPair a) (rationalToRealPair b) = rationalSymplecticPairing a b := by
  simp [symplecticPairing3, rationalSymplecticPairing, rationalToRealPair, dotProduct]

omit [Fintype n] [DecidableEq n] in
theorem exists_torsion_rep_add_lattice {m : ℕ} (hm : m ≠ 0) {b : RationalCoordinatePair n}
    (h : m • b ∈ integerLattice2 n) :
    ∃ (i : BoundedCoordinatePair n m) (l : (n → ℤ) × (n → ℤ)), b = boundedToRationalPair i + intPairToRat3 l := by
  obtain ⟨l, hl⟩ := mem_lattice_iff_exists_int_pair.1 h
  have m0 : (0 : ℤ) < m := by omega
  have m1 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm
  have key : ∀ (q : ℚ) (z : ℤ), m * q = z → ∃ (i : Fin m) (w : ℤ), q = (i : ℚ) / m + w := by
    intro q z e
    have h1 := Int.emod_nonneg z m0.ne'
    have h2 := Int.emod_lt_of_pos z m0
    refine ⟨⟨(z % m).toNat, by omega⟩, z / m, ?_⟩
    have h3 : (((z % m).toNat : ℕ) : ℚ) = (z % m : ℤ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg h1]
    have h4 : ((z % m : ℤ) : ℚ) + m * (z / m : ℤ) = z := by exact_mod_cast Int.emod_add_mul_ediv z m
    simp only [h3]
    field_simp
    linear_combination e - h4
  choose u u' hu using fun i => key (b.1 i) (l.1 i) (by
    simpa [intPairToRat3] using congrFun (congrArg Prod.fst hl) i)
  choose v v' hWitness using fun i => key (b.2 i) (l.2 i) (by
    simpa [intPairToRat3] using congrFun (congrArg Prod.snd hl) i)
  exact ⟨(u, v), (u', v'), Prod.ext (funext hu) (funext hWitness)⟩

theorem theta_add_lattice2 (h : IsPeriodMatrix Ω) (x : RealCoordinatePair n) (l : (n → ℤ) × (n → ℤ)) :
    theta7 Ω (x + integerToRealPair l) = expPiI ((l.1 ⬝ᵥ l.2 : ℤ) - symplecticPairing3
      (integerToRealPair l) x) * theta7 Ω x := by
  have := congrFun (h.theta_lattice_translation l) x
  simp only [twisted_translate, Pi.smul_apply, smul_eq_mul, Complex.ofReal_one, one_mul] at this
  refine mul_left_cancel₀ (exp_pi_i_ne_zero (symplecticPairing3 (integerToRealPair l) x)) ?_
  rw [this, ← mul_assoc, ← exp_pi_i_add, add_sub_cancel, exp_pi_i_int2]

theorem exists_exp_pi_i_lift_norm_one (ι : RationalAlgebraicClosure →+* ℂ) {k : Type} [NormedField k]
    (e : RationalAlgebraicClosure →+* k) (q : ℚ) :
    ∃ w, ι w = expPiI q ∧ ‖e w‖ = 1 := by
  have n0 : 2 * q.den ≠ 0 := mul_ne_zero two_ne_zero q.den_nz
  have h1 : expPiI q ^ (2 * q.den) = 1 := by
    rw [← exp_pi_i_two_mul_int q.num, expPiI, expPiI, ← Complex.exp_nat_mul]
    congr 1
    have : (q.num : ℂ) = q * q.den := by exact_mod_cast (Rat.mul_den_eq_num q).symm
    rw [this]; push_cast; ring
  obtain ⟨w, hw⟩ := algebraic_complex_in_range_of_embedding ι (IsAlgebraic.of_pow (Nat.pos_of_ne_zero n0)
    (h1 ▸ isAlgebraic_one) : IsAlgebraic ℚ (expPiI q))
  refine ⟨w, hw, (pow_eq_one_iff_of_nonneg (norm_nonneg _) n0).1 ?_⟩
  rw [← norm_pow, ← map_pow, show w ^ (2 * q.den) = 1 from ι.injective (by
    rw [map_pow, hw, h1, map_one]), map_one,
    norm_one]

omit [DecidableEq n] in
theorem exists_compact_lattice_representatives : ∃ K : Set (RealCoordinatePair n), IsCompact K ∧ ∀ a, ∃ x ∈ K,
    ∃ l, a = x + integerToRealPair l := by
  refine ⟨Metric.closedBall 0 1, isCompact_closedBall _ _, fun a =>
    ⟨(fun i => Int.fract (a.1 i), fun i => Int.fract (a.2 i)), ?_,
      (fun i => ⌊a.1 i⌋, fun i => ⌊a.2 i⌋), by ext i <;> simp [integerToRealPair]⟩⟩
  have k : ∀ x : ℝ, ‖Int.fract x‖ ≤ 1 := fun x => by
    rw [Real.norm_of_nonneg (Int.fract_nonneg x)]; exact (Int.fract_lt_one x).le
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
  exact ⟨(pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => k _,
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => k _⟩

omit [DecidableEq n] in
theorem dense_pow_division_points {r : ℕ} (hr : 2 ≤ r) :
    Dense (rationalToRealPair '' {b : RationalCoordinatePair n | ∃ j, r ^ j • b ∈ integerLattice2 n}) := by
  rw [Metric.dense_iff]
  intro a ε ε0
  have r1 : (1 : ℝ) < r := by exact_mod_cast hr
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt ε⁻¹ r1
  have m0 : (0 : ℝ) < (r : ℝ) ^ j := by positivity
  have hrNe : (r : ℚ) ≠ 0 := by positivity
  have key : ∀ x : ℝ, dist ((((⌊(r : ℝ) ^ j * x⌋ : ℚ) / r ^ j : ℚ) : ℝ)) x < ε := by
    intro x
    have h1 := Int.floor_le ((r : ℝ) ^ j * x)
    have h2 := Int.lt_floor_add_one ((r : ℝ) ^ j * x)
    push_cast
    rw [Real.dist_eq, show (⌊(r : ℝ) ^ j * x⌋ : ℝ) / r ^ j - x =
      (⌊(r : ℝ) ^ j * x⌋ - r ^ j * x) / r ^ j by field_simp, abs_div, abs_of_pos m0, div_lt_iff₀ m0]
    have := (inv_lt_iff_one_lt_mul₀' ε0).1 hj
    refine lt_of_le_of_lt (abs_le.2 ⟨?_, ?_⟩) this <;> linarith
  refine ⟨_, ?_, (fun i => (⌊(r : ℝ) ^ j * a.1 i⌋ : ℚ) / r ^ j,
    fun i => (⌊(r : ℝ) ^ j * a.2 i⌋ : ℚ) / r ^ j), ⟨j, mem_lattice_iff_exists_int_pair.2
      ⟨(fun i => ⌊(r : ℝ) ^ j * a.1 i⌋, fun i => ⌊(r : ℝ) ^ j * a.2 i⌋), ?_⟩⟩, rfl⟩
  · rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨(dist_pi_lt_iff ε0).2 fun i => key _, (dist_pi_lt_iff ε0).2 fun i => key _⟩
  · ext i <;> simp [intPairToRat3] <;> field_simp

theorem exists_uniform_nonzero_theta_shift (h : IsPeriodMatrix Ω) {r : ℕ} (hr : 2 ≤ r) :
    ∃ j, ∀ a : RealCoordinatePair n, ∃ b : RationalCoordinatePair n, r ^ j • b ∈ integerLattice2 n ∧
      theta7 Ω (a + rationalToRealPair b) ≠ 0 := by
  obtain ⟨K, hEval65, hApplied8⟩ := exists_compact_lattice_representatives (n := n)
  have height_bound_of_offdiag := h.theta_is_theta_form.continuous2
  have up : ∀ {i j : ℕ} {b : RationalCoordinatePair n}, i ≤ j → r ^ i • b ∈ integerLattice2 n →
    r ^ j • b ∈ integerLattice2 n := by
    intro i j b e hb
    rw [← Nat.sub_add_cancel e, pow_add, mul_smul]
    exact nsmul_mem hb _
  obtain ⟨j, hj⟩ := hEval65.elim_directed_family_closed
    (fun j : ℕ => {a | ∀ b : RationalCoordinatePair n, r ^ j • b ∈ integerLattice2 n →
      theta7 Ω (a + rationalToRealPair b) = 0})
    (fun j => by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun b => isClosed_iInter fun _ =>
        isClosed_eq (height_bound_of_offdiag.comp (continuous_id.add continuous_const)) continuous_const)
    (Set.disjoint_left.2 fun a _ ha => h.theta_ne_zero (by
      have := Continuous.ext_on (dense_pow_division_points (n := n) hr) (height_bound_of_offdiag.comp (continuous_const_add a))
        (continuous_const (y := 0)) (by
          rintro _ ⟨b, ⟨j, hb⟩, rfl⟩
          exact Set.mem_iInter.1 ha j b hb)
      funext x
      simpa using congrFun this (x - a)))
    (directed_of_isDirected_le fun i j e a ha b hb => ha b (up e hb))
  refine ⟨j, fun a => ?_⟩
  obtain ⟨x, hx, l, rfl⟩ := hApplied8 a
  by_contra! H
  refine Set.disjoint_left.1 hj hx fun b hb => ?_
  have := H b hb
  rw [add_right_comm, theta_add_lattice2 h] at this
  exact (mul_eq_zero.1 this).resolve_left (exp_pi_i_ne_zero _)

theorem theta_coords_eq_phase_smul_translates (h : IsPeriodMatrix Ω) (m : ℕ) (a : RealCoordinatePair n) :
    holomorphicThetaCoordinates m Ω (periodMap Ω a) =
      (expPiI (m ^ 2 * (complexifyVector a.1 ⬝ᵥ periodMap Ω a)))⁻¹ • thetaCoordinates m Ω a := by
  rw [h.theta_coords_eq_phase_smul, smul_smul,
    inv_mul_cancel₀ (exp_pi_i_ne_zero _), one_smul]

theorem exists_projective_theta_equations (h : IsPeriodMatrix Ω) {m : ℕ} (hm : Even m)
    (m0 : m ≠ 0) (ι : RationalAlgebraicClosure →+* ℂ)
    (ha : ∀ a : RationalCoordinatePair n, ∃ (c : ℂ) (w : BoundedCoordinatePair n m → RationalAlgebraicClosure),
      holomorphicThetaCoordinates m Ω (periodMap Ω (rationalToRealPair a)) = c • fun i => ι (w i)) :
    ∃ S : Finset (MvPolynomial (Σ _ : Unit, BoundedCoordinatePair n m) AlgebraicIntegers2), ∀ P : Unit →
      BoundedCoordinatePair n m → ℂ, (∀ j, P j ≠ 0) →
      (vanishesUnderScaling (ι.comp (algebraMap AlgebraicIntegers2 RationalAlgebraicClosure)) S P ↔
        ∃ u ∈ Set.univ, ∀ j, ∃ c : ℂ, P j = c • holomorphicThetaCoordinates m Ω u) := by
  obtain ⟨P, hP⟩ := h.exists_period_map_equiv
  obtain ⟨K, hEval65, hApplied8⟩ := exists_compact_lattice_representatives (n := n)
  have hAnalytic2 : ∀ m, AnalyticOnNhd ℂ (holomorphicThetaCoordinates m Ω) Set.univ := fun m =>
    analytic_theta_coordinates (Ω := fun _ => Ω) (z := fun z => z) isOpen_univ (fun _ _ =>
      differentiableOn_const _)
      differentiableOn_id (fun _ _ => h) m
  have ne : ∀ m, Even m → m ≠ 0 → ∀ u, holomorphicThetaCoordinates m Ω u ≠ 0 := fun m e e0 u => by
    obtain ⟨a, rfl⟩ := P.surjective u
    rw [hP, theta_coords_eq_phase_smul_translates h]
    exact smul_ne_zero (inv_ne_zero (exp_pi_i_ne_zero _)) (h.theta_coordinates_ne_zero e e0 a)
  have normalize_permutation_endpoints : ∀ m, Even m → ∀ x l, ∃ c : ℂ,
    holomorphicThetaCoordinates m Ω (P (x + integerToRealPair l)) = c • holomorphicThetaCoordinates m Ω (P x) :=
    fun m e x l => ⟨_, by
      rw [hP, theta_coords_eq_phase_smul_translates h, h.theta_coords_add_lattice_of_even e,
        h.theta_coords_eq_phase_smul, smul_smul, smul_smul]⟩
  have cp : ∃ C, IsCompact C ∧ C ⊆ Set.univ ∧ ∀ u ∈ Set.univ, ∃ x ∈ C,
      (∀ _ : Unit, ∃ c : ℂ, holomorphicThetaCoordinates m Ω u = c • holomorphicThetaCoordinates m Ω x) ∧
        ∀ _ : Unit, ∃ c : ℂ, holomorphicThetaCoordinates 2 Ω u = c • holomorphicThetaCoordinates 2 Ω x :=
    ⟨P '' K, hEval65.image P.continuous, Set.subset_univ _, fun u _ => by
      obtain ⟨a, rfl⟩ := P.surjective u
      obtain ⟨x, hx, l, rfl⟩ := hApplied8 a
      exact ⟨_, ⟨x, hx, rfl⟩, fun _ => normalize_permutation_endpoints m hm x l, fun _ => normalize_permutation_endpoints 2 even_two x l⟩⟩
  obtain ⟨S, hS⟩ :=
    AnalyticConeFamilies.exists_defining_set_with_auxiliary (K := Unit) (J := Unit) (g := fun _ =>
    holomorphicThetaCoordinates 2 Ω)
    (f := fun _ => holomorphicThetaCoordinates m Ω) ⟨isOpen_univ, isPreconnected_univ, fun _ => hAnalytic2 2,
      fun u _ _ => ne 2 even_two two_ne_zero u,
      cp.imp fun C k => ⟨k.1, k.2.1, fun u hu => (k.2.2 u hu).imp fun x hx => ⟨hx.1, hx.2.2⟩⟩,
      fun u _ t k => (k ()).elim fun c hc => h.eq_zero_of_theta_two_deriv_smul hc⟩ (fun _ => hAnalytic2 m)
    (fun u _ _ => ne m hm m0 u) cp
  exact vanishesUnderScaling.exists_integral_defining_set (fun _ => hAnalytic2 m) (fun u _ _ => ne m hm m0 u) hS ι
    (T := P '' (rationalToRealPair '' {b : RationalCoordinatePair n | ∃ j, 2 ^ j • b ∈ integerLattice2 n}))
      (Set.subset_univ _)
    (fun g hg z y _ => congrFun (Continuous.ext_on
      (P.surjective.denseRange.dense_image P.continuous (dense_pow_division_points le_rfl))
      (continuousOn_univ.1 hg.continuousOn) continuous_const z) y) (by
      rintro _ ⟨_, ⟨a, -, rfl⟩, rfl⟩ _
      rw [hP]
      exact ha a)

theorem scaled_vanishing_iff_complex_image {I : Type} (ι : RationalAlgebraicClosure →+* ℂ)
    (S : Finset (MvPolynomial (Σ _ : Unit, I) AlgebraicIntegers2))
    (x : (Σ _ : Unit, I) → RationalAlgebraicClosure) : (∀ c : RationalAlgebraicClosure, ∀ p ∈ S,
      eval₂ (algebraMap AlgebraicIntegers2 RationalAlgebraicClosure) (fun i => c * x i) p = 0) ↔
      vanishesUnderScaling (ι.comp (algebraMap AlgebraicIntegers2 RationalAlgebraicClosure)) S fun u i => ι (x ⟨u, i⟩) := by
  rw [vanishesUnderScaling.map ι (P := fun u i => x ⟨u, i⟩)]
  exact ⟨fun k c => k (c ()), fun k c => k fun _ => c⟩

theorem theta_translate_norm_bound_of_model (h : IsPeriodMatrix Ω) {r : ℕ} (hr : 2 ≤ r)
    (ι : RationalAlgebraicClosure →+* ℂ) {θ : RationalCoordinatePair n → RationalAlgebraicClosure} {c : ℂ}
    (hθ : ∀ a, theta7 Ω (rationalToRealPair a) = c * ι (θ a)) {k : Type} [NormedField k]
      (e : RationalAlgebraicClosure →+* k) :
    HasThetaTranslateNormBound r fun a => e (θ a) := by
  obtain ⟨j, hj⟩ := exists_uniform_nonzero_theta_shift h hr
  obtain ⟨m, hm⟩ : ∃ m, m = 2 * r ^ (j + 1) := ⟨_, rfl⟩
  have m0 : m ≠ 0 := hm ▸ mul_ne_zero two_ne_zero (pow_ne_zero _ (by omega))
  have hmEven : Even m := hm ▸ even_two_mul _
  have c0 : c ≠ 0 := by
    obtain ⟨b, -, hb⟩ := hj 0
    rw [zero_add, hθ] at hb
    exact left_ne_zero_of_mul hb
  have up : ∀ b : RationalCoordinatePair n, r ^ (j + 1) • b ∈ integerLattice2 n → m • b ∈ integerLattice2 n :=
    fun b hb => by
    rw [hm, mul_smul]; exact nsmul_mem hb _
  have periodPoints2 : ∀ a : RationalCoordinatePair n, ∃ (d : ℂ) (w : BoundedCoordinatePair n m → RationalAlgebraicClosure), d ≠ 0 ∧
    (∀ i, ‖e (w i)‖ = 1) ∧
      holomorphicThetaCoordinates m Ω (periodMap Ω (rationalToRealPair a)) = d • fun i =>
        ι (w i * θ (m • a + boundedToRationalPair i)) := fun a => by
    choose w hWidthBound hNotMemRange using fun i : BoundedCoordinatePair n m =>
      exists_exp_pi_i_lift_norm_one ι e (rationalSymplecticPairing (boundedToRationalPair i) (m • a))
    refine ⟨_, w, mul_ne_zero (inv_ne_zero (exp_pi_i_ne_zero
      (m ^ 2 * (complexifyVector (rationalToRealPair a).1 ⬝ᵥ periodMap Ω (rationalToRealPair a))))) c0, hNotMemRange, ?_⟩
    rw [theta_coords_eq_phase_smul_translates h, mul_smul]
    congr 1
    funext i
    simp only [thetaCoordinates, twisted_translate, Pi.smul_apply, smul_eq_mul]
    rw [← cast_rat_pair_nsmul, ← real_cast_torsion_representative, ← real_pair_cast_add, hθ,
      real_symplectic_cast_rat, map_mul, hWidthBound]
    simp only [Complex.ofReal_one, one_mul, Complex.ofReal_ratCast]
    ring
  obtain ⟨S, hS⟩ := exists_projective_theta_equations h hmEven m0 ι fun a => by
    obtain ⟨d, w, -, -, k⟩ := periodPoints2 a
    exact ⟨d, _, k⟩
  have hMemSet : ∀ x : (Σ _ : Unit, BoundedCoordinatePair n m) → RationalAlgebraicClosure, (∀ c : RationalAlgebraicClosure, ∀ p ∈ S,
      eval₂ (algebraMap AlgebraicIntegers2 RationalAlgebraicClosure) (fun i => c * x i) p = 0) ↔
      vanishesUnderScaling (ι.comp (algebraMap AlgebraicIntegers2 RationalAlgebraicClosure)) S fun u i => ι (x ⟨u, i⟩) :=
        scaled_vanishing_iff_complex_image ι S
  have nz : ∀ x : (Σ _ : Unit, BoundedCoordinatePair n m) → RationalAlgebraicClosure, x ≠ 0 →
      ∀ u : Unit, (fun i => ι (x ⟨u, i⟩)) ≠ 0 := fun x x0 u k =>
    x0 (funext fun i => (map_eq_zero ι).1 (congrFun k i.2))
  obtain ⟨C, hC⟩ :=
    exists_coordinate_bound_on_cone e (algebraMap AlgebraicIntegers2 RationalAlgebraicClosure) S (fun i =>
    r ^ j • boundedToRationalPair i.2 ∈ integerLattice2 n)
    fun x hx hIndexJ => by_contra fun x0 => by
      obtain ⟨u, -, k⟩ := (hS _ (nz x x0)).1 ((hMemSet x).1 hx)
      obtain ⟨d, hd⟩ := k ()
      obtain ⟨P, hP⟩ := h.exists_period_map_equiv
      obtain ⟨a, rfl⟩ := P.surjective u
      obtain ⟨b, b1, b2⟩ := hj ((m : ℝ) • a)
      obtain ⟨i, l, rfl⟩ :=
        exists_torsion_rep_add_lattice m0 (up b (by
          rw [pow_succ', mul_smul]; exact nsmul_mem b1 _))
      rw [real_pair_cast_add, real_cast_int_pair_to_rat, real_cast_torsion_representative, ← add_assoc,
        theta_add_lattice2 h] at b2
      rw [smul_add] at b1
      have hEval65 := congrFun hd i
      rw [hIndexJ ⟨(), i⟩ ((add_mem_cancel_right (nsmul_mem (mem_lattice_iff_exists_int_pair.2 ⟨l,
        rfl⟩) _)).1 b1), map_zero, hP,
        theta_coords_eq_phase_smul_translates h] at hEval65
      simp only [Pi.smul_apply, smul_eq_mul, thetaCoordinates, twisted_translate, zero_eq_mul,
        mul_eq_zero, inv_eq_zero,
        exp_pi_i_ne_zero, right_ne_zero_of_mul b2, or_false] at hEval65
      exact nz x x0 () (by rw [hd, hEval65, zero_smul])
  refine ⟨j, C, fun a b hb => ?_⟩
  obtain ⟨i, l, rfl⟩ := exists_torsion_rep_add_lattice m0 (up b hb)
  obtain ⟨d, w, d0, hWidthBound, k⟩ := periodPoints2 ((m : ℚ)⁻¹ • a)
  rw [← Nat.cast_smul_eq_nsmul ℚ m, smul_inv_smul₀ (Nat.cast_ne_zero.2 m0)] at k
  have x0 : (fun i : Σ _ : Unit, BoundedCoordinatePair n m => w i.2 * θ (a + boundedToRationalPair i.2)) ≠ 0 :=
    fun z => by
    have hEval65 := h.theta_coordinates_ne_zero hmEven m0 (rationalToRealPair ((m : ℚ)⁻¹ • a))
    rw [h.theta_coords_eq_phase_smul, k] at hEval65
    refine hEval65 (funext fun i => ?_)
    have : w i * θ (a + boundedToRationalPair i) = 0 := congrFun z ⟨(), i⟩
    simp only [Pi.smul_apply, this, map_zero, smul_zero, Pi.zero_apply]
  have x1 := (hS _ (nz _ x0)).2 ⟨periodMap Ω (rationalToRealPair ((m : ℚ)⁻¹ • a)), trivial, fun _ =>
    ⟨d⁻¹, by rw [k, inv_smul_smul₀ d0]⟩⟩
  obtain ⟨i', h1, h2, h3⟩ :=
    hC (fun i : Σ _ : Unit, BoundedCoordinatePair n m => w i.2 * θ (a + boundedToRationalPair i.2))
    ((hMemSet _).2 x1) x0 ⟨(), i⟩
  refine ⟨boundedToRationalPair i'.2, h1, (map_ne_zero e).2 (right_ne_zero_of_mul h2), ?_⟩
  simp only [map_mul, norm_mul, hWidthBound, one_mul] at h3
  obtain ⟨v, v1, v2⟩ :=
    exists_exp_pi_i_lift_norm_one ι e ((l.1 ⬝ᵥ l.2 : ℤ) - rationalSymplecticPairing (intPairToRat3 l)
    (a + boundedToRationalPair i))
  have : θ (a + (boundedToRationalPair i + intPairToRat3 l)) = v * θ (a + boundedToRationalPair i) :=
    ι.injective (mul_left_cancel₀ c0 (by
    rw [← hθ, ← add_assoc, real_pair_cast_add, real_cast_int_pair_to_rat, theta_add_lattice2 h, hθ,
      map_mul, v1, ← real_cast_int_pair_to_rat, real_symplectic_cast_rat]
    push_cast
    ring))
  simpa only [this, map_mul, norm_mul, v2, one_mul] using h3

end ArithBounds.CoordinateBoundParameters
