/- Reading edition
Proves that the level N theta map is differentiable and gives a projective embedding with
the expected period lattice. Studies lattice preimages under compatible maps to bound
relative indices of vanishing subgroups.
-/

import P.Periods.T.ThetaCertificatesForPeriodRepresentations
import P.Periods.L.LinearFiberBoundsAndSymplecticImages
import P.Periods.D.DiscreteSubgroupsAndThetaDimension

section

open ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix

variable {g c N q δ : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin c) (Fin c) ℂ}
  {e : RealCoordinatePair (Fin g) →ₗ[ℝ] RealCoordinatePair (Fin g)} {T : RealCoordinatePair (Fin c) →ₗ[ℝ] RealCoordinatePair
    (Fin g)} {Λ : AddSubgroup (RealCoordinatePair (Fin g))}

private theorem differentiable_levelTheta (h : IsPeriodMatrix Ω) (N : ℕ) :
    Differentiable ℂ (holomorphicThetaCoordinates N Ω) :=
  differentiableOn_univ.1 (analytic_theta_coordinates (E := Fin g →
    ℂ) isOpen_univ (Ω := fun _ => Ω) (z := fun z => z)
    (fun _ _ => differentiableOn_const _) differentiableOn_id (fun _ _ => h) N).differentiableOn

private theorem expPi_mul_pow_rearrange (t x y : ℂ) (m : ℕ) :
    expPiI t * x * (expPiI t * y) ^ m = expPiI ((m + 1) * t) * (x * y ^ m) := by
  rw [mul_pow, add_mul, exp_pi_i_add, one_mul, expPiI, expPiI, ← Complex.exp_nat_mul,
    mul_left_comm (m : ℂ)]
  ring

private theorem exists_product_in_level_span (h : IsPeriodMatrix Ω) (hN : Even N) (N₀ : N ≠ 0) :
    ∃ m : ℕ, ∀ b b', ∃ u : BoundedCoordinatePair (Fin g) N → ℂ,
    ∀ z, holomorphicThetaCoordinates 2 Ω z b * holomorphicThetaCoordinates 2 Ω z b' ^ m = ∑ i,
      u i * holomorphicThetaCoordinates N Ω z i := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ((m : ℂ) + 1) * 2 ^ 2 = N ^ 2 := by
    obtain ⟨k, rfl⟩ := hN
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero 2 (show k ≠ 0 by omega))
    refine ⟨m, ?_⟩
    rw [← Nat.cast_succ, ← hm]
    push_cast
    ring
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have N₂ : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have e (a b b') : thetaCoordinates 2 Ω a b * thetaCoordinates 2 Ω a b' ^ m =
      expPiI (N ^ 2 * (complexifyVector a.1 ⬝ᵥ periodMap Ω a)) * (holomorphicThetaCoordinates 2 Ω
        (periodMap Ω a) b * holomorphicThetaCoordinates 2 Ω (periodMap Ω a) b' ^ m) := by
    simp only [h.theta_coords_eq_phase_smul, Pi.smul_apply, smul_eq_mul,
      expPi_mul_pow_rearrange]
    rw [← mul_assoc (_ + _ : ℂ), Nat.cast_ofNat, hm]
  refine ⟨m, fun b b' => ?_⟩
  have d (b) : Differentiable ℂ fun z => holomorphicThetaCoordinates 2 Ω ((N : ℂ)⁻¹ • z) b :=
    differentiable_pi.1 ((differentiable_levelTheta h 2).comp (by fun_prop)) b
  obtain ⟨u, hu⟩ :=
    h.exists_theta_translate_expansion (F := fun x =>
    thetaCoordinates 2 Ω ((N : ℝ)⁻¹ • x) b * thetaCoordinates 2 Ω ((N : ℝ)⁻¹ • x) b' ^ m) hN N₀
    ⟨_, (d b).mul ((d b').pow m), fun a => by
      simp only [e, period_map_smul, Prod.smul_fst, complexify_vector_smul, smul_dotProduct,
        dotProduct_smul, smul_eq_mul,
        Pi.mul_apply, Pi.pow_apply]
      push_cast
      congr 2
      field_simp⟩ fun l => funext fun a => by
      simp only [twisted_translate, smul_add, inv_smul_smul₀ N₁,
        h.theta_coords_add_lattice_of_even even_two, Pi.smul_apply, smul_eq_mul, expPi_mul_pow_rearrange]
      rw [← mul_assoc, ← exp_pi_i_add, ← mul_assoc (_ + _ : ℂ), Nat.cast_ofNat, hm,
        symplectic_smul_left, symplectic_smul_left,
        symplectic_skew]
      convert one_mul _
      convert exp_pi_i_zero
      push_cast
      field_simp
      ring
  obtain ⟨P, hP⟩ := h.exists_period_map_equiv
  refine ⟨u, fun z => ?_⟩
  obtain ⟨a, rfl⟩ := P.surjective z
  have k := congrFun hu ((N : ℝ) • a)
  simp only [inv_smul_smul₀ N₁, e, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at k
  refine mul_left_cancel₀ (exp_pi_i_ne_zero _) (hP ▸ k.trans ?_)
  rw [Finset.mul_sum, hP]
  exact Finset.sum_congr rfl fun i _ =>
    (congrArg _ (congrFun (h.theta_coords_eq_phase_smul N a) i)).trans
      (mul_left_comm _ _ _)

theorem levelTheta_isLatticeEmbedding (h : IsPeriodMatrix Ω) (hN : Even N) (N₀ : N ≠ 0) :
    IsProjectiveLatticeEmbedding (holomorphicThetaCoordinates N Ω) (periodLattice3 Ω) := by
  obtain ⟨P, hP⟩ := h.exists_period_map_equiv
  have e : ∀ a,
    holomorphicThetaCoordinates N Ω (P a) = expPiI
    (-((N : ℂ) ^ 2 * (complexifyVector a.1 ⬝ᵥ periodMap Ω a))) • thetaCoordinates N Ω a := fun a => by
    rw [h.theta_coords_eq_phase_smul, smul_smul, ← exp_pi_i_add, neg_add_cancel,
      exp_pi_i_zero, one_smul, hP]
  have ne : ∀ z, holomorphicThetaCoordinates N Ω z ≠ 0 := fun z => by
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [e]
    exact smul_ne_zero (exp_pi_i_ne_zero _) (h.theta_coordinates_ne_zero hN N₀ a)
  obtain ⟨m, hm⟩ := exists_product_in_level_span h hN N₀
  refine ⟨differentiable_levelTheta h N, ne, fun z t κ k => ?_, fun z w =>
    ⟨fun ⟨κ, k⟩ => ?_, fun k => ?_⟩,
    (level_two_theta_lattice_property h).compact⟩
  · obtain ⟨b', b₀⟩ := Function.ne_iff.1 ((level_two_theta_lattice_property h).ne_zero z)
    have b₁ : holomorphicThetaCoordinates 2 Ω z b' ^ m ≠ 0 := pow_ne_zero _ b₀
    refine h.eq_zero_of_theta_two_deriv_smul (z := z)
      (c := κ - m * holomorphicThetaCoordinates 2 Ω z b' ^ (m - 1) * fderiv ℂ
      (holomorphicThetaCoordinates 2 Ω) z t b' / holomorphicThetaCoordinates 2 Ω z b' ^ m)
      (funext fun b => ?_)
    obtain ⟨u, hu⟩ := hm b b'
    have d₁ := hasDerivAt_pi.1 (hasDerivAt_affine_line_zero (differentiable_levelTheta h 2) z 0
      t)
    have d₂ := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      (hasDerivAt_pi.1 (hasDerivAt_affine_line_zero (differentiable_levelTheta h N) z 0 t)
        i).const_mul (u i)
    simp only [← hu] at d₂
    have d₃ := d₂.unique ((d₁ b).fun_mul ((d₁ b').fun_pow m))
    simp only [add_zero, zero_smul, k, Pi.smul_apply, smul_eq_mul, mul_left_comm _ κ,
      ← Finset.mul_sum, ← hu] at d₃
    rw [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination -d₃
  · obtain ⟨b', b₀⟩ := Function.ne_iff.1 ((level_two_theta_lattice_property h).ne_zero w)
    have key (b) :
      holomorphicThetaCoordinates 2 Ω z b * holomorphicThetaCoordinates 2 Ω z b' ^ m = κ *
      (holomorphicThetaCoordinates 2 Ω w b * holomorphicThetaCoordinates 2 Ω w b' ^ m) := by
      obtain ⟨u, hu⟩ := hm b b'
      simp only [hu, k, Pi.smul_apply, smul_eq_mul, mul_left_comm _ κ, Finset.mul_sum]
    have b₁ : holomorphicThetaCoordinates 2 Ω z b' ^ m ≠ 0 := right_ne_zero_of_mul (key b' ▸ mul_ne_zero
      (fun o => ne z (by rw [k, o, zero_smul])) (mul_ne_zero b₀ (pow_ne_zero _ b₀)))
    refine ((level_two_theta_lattice_property h).fibre z w).1
      ⟨κ * holomorphicThetaCoordinates 2 Ω w b' ^ m / holomorphicThetaCoordinates 2 Ω z b' ^ m, funext fun b =>
      ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff b₁, key]
    ring
  · obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨a', rfl⟩ := P.surjective w
    obtain ⟨l, hl⟩ := mem_periodLattice_iff2.1 k
    rw [← hP, ← map_sub, P.injective.eq_iff, eq_sub_iff_add_eq'] at hl
    rw [e, e, ← hl, h.theta_coords_add_lattice_of_even hN, smul_smul]
    exact ⟨_, by rw [smul_smul, div_mul_cancel₀ _ (exp_pi_i_ne_zero _)]⟩

theorem IsPrimitiveSymplecticEmbedding.exists_projective_embedding (hPeriod12 : IsPeriodMatrix Ω) (h : IsPrimitiveSymplecticEmbedding Ω Ω' T) (hN : Even N)
    (N₀ : N ≠ 0) (δ₀ : δ ≠ 0)
    (exponent : ∀ l, ∃ l', T (δ • integerToRealPair l) = integerToRealPair l') : ∃ f L, IsProjectiveLatticeEmbedding f L ∧
      (∀ a, periodMap Ω' a ∈ L ↔ ∃ l, T a = (N : ℝ) • integerToRealPair l) ∧ ∀ a, ∃ κ : ℂ, κ ≠ 0 ∧
        f (periodMap Ω' a) = κ • thetaCoordinate2 N Ω (T a) := by
  obtain ⟨P, hP⟩ := hPeriod12.exists_period_map_equiv
  obtain ⟨Q, hQ⟩ := h.isPeriodMatrix.exists_period_map_equiv
  obtain ⟨A, hA⟩ := h.linear
  have E := levelTheta_isLatticeEmbedding hPeriod12 hN N₀
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  let B : (Fin c → ℂ) →L[ℂ] (Fin g → ℂ) := (N : ℂ)⁻¹ • A.mulVecLin.toContinuousLinearMap
  have hB (a) : B (periodMap Ω' a) = periodMap Ω ((N : ℝ)⁻¹ • T a) := by
    rw [period_map_smul, hA]
    simp [B]
  have mem (a) : B (periodMap Ω' a) ∈ periodLattice3 Ω ↔ ∃ l, T a = (N : ℝ) • integerToRealPair l := by
    rw [hB, mem_periodLattice_iff2, ← hP]
    exact exists_congr fun l => by rw [P.injective.eq_iff, eq_inv_smul_iff₀ N₁, eq_comm]
  refine ⟨holomorphicThetaCoordinates N Ω ∘ B, (periodLattice3 Ω).comap B.toLinearMap.toAddMonoidHom,
    ⟨E.differentiable.comp B.differentiable, fun z => E.ne_zero _, fun z t κ k => ?_, fun z w => ?_,
      Q '' Metric.closedBall 0 (N * δ), (isCompact_closedBall _ _).image Q.continuous, fun z => ?_⟩,
        mem,
    fun a => ⟨(expPiI ((N : ℂ) ^ 2 * (complexifyVector ((N : ℝ)⁻¹ • T a).1 ⬝ᵥ periodMap Ω
      ((N : ℝ)⁻¹ • T a))))⁻¹,
      inv_ne_zero (exp_pi_i_ne_zero _), ?_⟩⟩
  · rw [fderiv_comp z (E.differentiable _) B.differentiableAt, B.fderiv] at k
    obtain ⟨a, rfl⟩ := Q.surjective t
    have e : B (Q a) = 0 := E.hDerivNondeg _ _ _ k
    rw [hQ, hB, ← hP, P.map_eq_zero_iff, smul_eq_zero_iff_right (inv_ne_zero N₁)] at e
    have e' := h.form a (-a.2, a.1)
    rw [e] at e'
    simp only [symplecticPairing3, Prod.fst_zero, Prod.snd_zero, zero_dotProduct, dotProduct_neg,
      sub_neg_eq_add, sub_zero] at e'
    have h₁ : 0 ≤ a.1 ⬝ᵥ a.1 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have h₂ : 0 ≤ a.2 ⬝ᵥ a.2 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    exact Q.map_eq_zero_iff.2 (Prod.ext (dotProduct_self_eq_zero.1 (by linarith))
      (dotProduct_self_eq_zero.1 (by linarith)))
  · exact (E.fibre _ _).trans (by rw [← map_sub]; rfl)
  · obtain ⟨a, rfl⟩ := Q.surjective z
    have p : (0 : ℝ) < N * δ := by positivity
    obtain ⟨a, rfl⟩ : ∃ a', ((N : ℝ) * δ) • a' = a := ⟨_, smul_inv_smul₀ p.ne' a⟩
    refine ⟨Q (((N : ℝ) * δ) • (fun i => Int.fract (a.1 i), fun i => Int.fract (a.2 i))),
      ⟨_, ?_, rfl⟩, ?_⟩
    · have hx : ∀ x : Fin c → ℝ, ‖fun i => Int.fract (x i)‖ ≤ 1 := fun x =>
        (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
          rw [Real.norm_of_nonneg (Int.fract_nonneg _)]
          exact (Int.fract_lt_one _).le
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg p.le]
      exact mul_le_of_le_one_right p.le (max_le (hx _) (hx _))
    · obtain ⟨l, hl⟩ := exponent (fun i => ⌊a.1 i⌋, fun i => ⌊a.2 i⌋)
      rw [← map_sub, hQ]
      refine (mem _).2 ⟨l, ?_⟩
      rw [← hl, ← map_smul, ← smul_sub, mul_smul, Nat.cast_smul_eq_nsmul ℝ δ]
      refine congrArg (fun y => T ((N : ℝ) • δ • y)) ?_
      ext i <;> simp [integerToRealPair]
  · rw [Function.comp_apply, hB, eq_inv_smul_iff₀ (exp_pi_i_ne_zero _),
      ← hPeriod12.theta_coords_eq_phase_smul]
    funext b
    rw [theta_coord_eq_translate hPeriod12, thetaCoordinates, smul_inv_smul₀ N₁]

end Reduction24

end

section

open ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix MvPolynomial

variable {g c N δ : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin c) (Fin c) ℂ}
  {e : RealCoordinatePair (Fin g) →ₗ[ℝ] RealCoordinatePair (Fin g)} {T : RealCoordinatePair (Fin c) →ₗ[ℝ] RealCoordinatePair
    (Fin g)}

noncomputable def latticePreimage (T : RealCoordinatePair (Fin c) →ₗ[ℝ] RealCoordinatePair (Fin g)) :
    AddSubgroup (RealCoordinatePair (Fin c)) :=
  (integerLattice3 g).comap T.toAddMonoidHom

theorem mem_latticePreimage_iff {a : RealCoordinatePair (Fin c)} :
    a ∈ latticePreimage T ↔ ∃ l, T a = integerToRealPair l :=
  exists_congr fun _ => eq_comm

namespace IsPrimitiveSymplecticEmbedding

theorem latticePreimage_le_integral (h : IsPrimitiveSymplecticEmbedding Ω Ω' T) : latticePreimage T ≤ integerLattice3 c :=
  fun a ⟨l, hl⟩ =>
  (h.integral a l hl.symm).imp fun _ => Eq.symm

theorem latticePreimage_of_projection (h : IsPrimitiveSymplecticEmbedding Ω Ω' T) (he : IsSymplecticProjection Ω e) (δ₀ : δ ≠ 0)
    (hLattice15 : ∀ l, ∃ l', δ • e (integerToRealPair l) = integerToRealPair l')
      (range : LinearMap.range T = LinearMap.range e) :
    (∀ l, δ • integerToRealPair l ∈ latticePreimage T) ∧ ∀ b ∈ symplecticDual (latticePreimage T), ∃ l,
      T b = e (integerToRealPair l) := by
  let D := ((integerLattice3 g).map (δ • e).toAddMonoidHom).comap T.toAddMonoidHom
  have le (y) (hy : y ∈ D) : ∃ l, y = integerToRealPair l := by
    obtain ⟨_, ⟨l, rfl⟩, hl⟩ := hy
    exact (hLattice15 l).elim fun l' hl' => h.integral y l' (hl.symm.trans hl')
  have key {x} (hx : IsInDualLattice D x) : δ • x ∈ latticePreimage T := by
    refine mem_latticePreimage_iff.2 (exists_int_pair_of_integral_symp2 fun l => ?_)
    obtain ⟨a, ha⟩ := range.ge ⟨δ • integerToRealPair l, rfl⟩
    obtain ⟨y, hy⟩ := range.le ⟨x, rfl⟩
    obtain ⟨n, hn⟩ := hx a ⟨_, ⟨l, rfl⟩, (map_nsmul e δ _).symm.trans ha.symm⟩
    refine ⟨-n, ?_⟩
    rw [← h.form, ha, ← he.adjoint, ← hy, he.idempotent, hy, ← Nat.cast_smul_eq_nsmul ℝ,
      symplectic_smul_right] at hn
    rw [symplectic_skew, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, symplectic_smul_left,
      hn, Int.cast_neg]
  refine ⟨fun l => key fun y hy => (le y hy).elim fun l' k =>
    ⟨_, k ▸ symplectic_lattice_pair l l'⟩, fun b hb => ?_⟩
  obtain ⟨_, ⟨l, rfl⟩, hl⟩ :=
    mem_of_pairing_dual_integral le (x := δ • b) fun x hx => (hb _ (key hx)).elim fun n hn => ⟨-n, by
    rw [← Nat.cast_smul_eq_nsmul ℝ, symplectic_smul_right] at hn ⊢
    rw [symplectic_skew, mul_neg, hn, Int.cast_neg]⟩
  exact ⟨l, nsmul_right_injective δ₀ (hl.trans (map_nsmul T δ b)).symm⟩

theorem exists_homogeneous_chart_numerator (hPeriod12 : IsPeriodMatrix Ω) (h : IsPrimitiveSymplecticEmbedding Ω Ω' T) (hN : Even N) (N₀ : N ≠ 0)
    (δ₀ : δ ≠ 0)
    (exponent : ∀ l, δ • integerToRealPair l ∈ latticePreimage T) (L : (BoundedCoordinatePair (Fin g) N →
      ℂ) →ₗ[ℂ] (Option (Option (Fin c)) → ℂ)) :
    ∃ Q : MvPolynomial _ ℂ, Q ≠ 0 ∧
      Q.IsHomogeneous (relationDegree2 c N * (integerLattice3 c).relIndex
        (symplecticDual (latticePreimage T))) ∧
      ∀ a, eval (L (thetaCoordinate2 N Ω (T a))) Q = 0 := by
  have J₀ := (relIndex_dual_sq_le δ₀ h.latticePreimage_le_integral exponent).1
  obtain ⟨R, hR, hi⟩ := BoxCounting.exists_independent_homogeneous_family (κ := Option (Fin c))
    (((c + 1) * N ^ 2) ^ c * (integerLattice3 c).relIndex (symplecticDual (latticePreimage T)))
  rw [Fintype.card_option, Fintype.card_fin] at hR
  rw [relationDegree2, mul_assoc]
  refine BoxCounting.exists_relation_of_dependent_evals (fun a => L (thetaCoordinate2 N Ω (T a))) hR hi fun hi => ?_
  have form (u) :=
    PeriodicThetaForm.eval (N := N) (Ω := Ω) (x := fun a => L (thetaCoordinate2 N Ω a)) (w := 1) (fun v => by
    have e : (fun a => L (thetaCoordinate2 N Ω a) v) =
        ∑ b, (fun _ => L (fun j => if b = j then 1 else 0) v) * fun a => thetaCoordinate2 N Ω a b := by
      funext x
      rw [LinearMap.pi_apply_eq_sum_univ]
      simp [mul_comm]
    rw [e]
    exact Finset.sum_induction _ _ (fun _ _ => PeriodicThetaForm.add) PeriodicThetaForm.topPath fun b _ =>
      (PeriodicThetaForm.const _).mul (periodicThetaForm_thetaCoordinate hPeriod12 hN b)) (hR u)
  obtain ⟨A, hA⟩ := h.linear
  have e := card_le_of_linearIndependent_thetaForms h.isPeriodMatrix hN N₀ (mul_ne_zero c.succ_ne_zero (mul_ne_zero
    (by positivity : ((c + 1) * N ^ 2) ^ c ≠ 0) J₀)) δ₀ h.latticePreimage_le_integral exponent
    (fun u => by
      simpa only [Fintype.prod_unique] using IsThetaForm.abelianProd h.isPeriodMatrix (α := Unit)
        (fun _ => hPeriod12) (fun _ => (form u).hTranslate6)
        (fun _ => T) (fun _ => A) (fun _ => hA) fun a b => by rw [Fintype.sum_unique, h.form])
    (fun u l hl => funext fun a => by
      obtain ⟨m, hm⟩ := mem_latticePreimage_iff.1 hl
      rw [← congrFun ((form u).period m) (T a)]
      simp only [twisted_translate, map_add, map_smul, hm, ← h.form]) hi
  rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin, Fintype.card_fin,
    mul_right_comm c.succ,
    mul_pow _ (_ * _), mul_right_comm, ← pow_succ'] at e
  exact e.not_gt (Nat.pow_lt_pow_left (Nat.lt_succ_self _) c.succ_ne_zero)

theorem relIndex_le_relationDegree_mul (hPeriod12 : IsPeriodMatrix Ω) (h : IsPrimitiveSymplecticEmbedding Ω Ω' T) (hN : Even N) (N₀ : N ≠ 0)
    (δ₀ : δ ≠ 0)
    (exponent : ∀ l, δ • integerToRealPair l ∈ latticePreimage T) {S : Set (RealCoordinatePair (Fin g) →
      ℂ)} (hS : ∀ F ∈ S, PeriodicThetaForm N Ω 1 F)
    {H : AddSubgroup (RealCoordinatePair (Fin c))} (hH : ∀ a, a ∈ H ↔ ∀ F ∈ S,
      F (T ((N : ℝ) • a)) = 0) (le : latticePreimage T ≤ H)
    (finite : (latticePreimage T).relIndex H ≠ 0) : (latticePreimage T).relIndex H ≤
      relationDegree2 c N * (integerLattice3 c).relIndex (symplecticDual (latticePreimage T)) := by
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  obtain ⟨f, L, embeds, hL, hf⟩ :=
    h.exists_projective_embedding hPeriod12 hN N₀ δ₀ fun l => mem_latticePreimage_iff.1 (exponent l)
  obtain ⟨P, hP⟩ := h.isPeriodMatrix.exists_period_map_equiv
  let φ : RealCoordinatePair (Fin c) →+ (Fin c → ℂ) ⧸ L := (QuotientAddGroup.mk' L).comp
    (P.toLinearEquiv.toAddMonoidHom.comp (DistribSMul.toAddMonoidHom _ (N : ℝ)))
  have hφ (a) : φ a = (periodMap Ω' ((N : ℝ) • a) : (Fin c → ℂ) ⧸ L) := hP ▸ rfl
  have ker : φ.ker = latticePreimage T := AddSubgroup.ext fun a => by
    simp only [AddMonoidHom.mem_ker, hφ, QuotientAddGroup.eq_zero_iff, hL, map_smul,
      mem_latticePreimage_iff,
      smul_right_inj N₁]
  have jet_block_map_eq_top (z) : ∃ a, z = periodMap Ω' ((N : ℝ) • a) :=
    ⟨(N : ℝ)⁻¹ • P.symm z, by simp [N₁, ← hP]⟩
  have card : (latticePreimage T).relIndex H = Nat.card (H.map φ) :=
    ker ▸ AddSubgroup.relIndex_ker ..
  have fin : (H.map φ : Set ((Fin c → ℂ) ⧸ L)).Finite := Nat.finite_of_card_ne_zero (card ▸ finite)
  refine (card.trans (Set.ncard_eq_toFinset_card _ fin)).trans_le (embeds.card_le_of_linearIndependent3 (fun M => ?_)
    (S := {s | (fun a => s ⬝ᵥ thetaCoordinate2 N Ω a) ∈ S}) fun z => ?_)
  · refine (h.exists_homogeneous_chart_numerator hPeriod12 hN N₀ δ₀ exponent M).imp fun Q hQ => ⟨hQ.1, hQ.2.1, fun z => ?_⟩
    obtain ⟨a, rfl⟩ := jet_block_map_eq_top z
    obtain ⟨κ, -, hκ⟩ := hf ((N : ℝ) • a)
    rw [hκ, map_smul, eval_smul_of_isHomogeneous hQ.2.1, hQ.2.2, mul_zero]
  · obtain ⟨a, rfl⟩ := jet_block_map_eq_top z
    obtain ⟨κ, kappa, hκ⟩ := hf ((N : ℝ) • a)
    rw [Set.Finite.mem_toFinset, ← hφ, SetLike.mem_coe, ← AddSubgroup.mem_comap,
      AddSubgroup.comap_map_eq, ker,
      sup_eq_left.2 le, hH, hκ]
    simp only [dotProduct_smul, smul_eq_zero_iff_right kappa]
    refine ⟨fun k s hs => k _ hs, fun k F hF => ?_⟩
    obtain ⟨s, hs⟩ := hPeriod12.exists_theta_translate_expansion hN N₀ (F := F) (by
      simpa using (hS F hF).hTranslate6) (by simpa using (hS F hF).period)
    obtain rfl : F = fun a => s ⬝ᵥ thetaCoordinate2 N Ω a :=
      hs.trans (funext fun a => by simp [dotProduct, theta_coord_eq_translate hPeriod12])
    exact k s hF

end IsPrimitiveSymplecticEmbedding

theorem theta_vanishing_subgroup_near_rational : ThetaZeroLocusProjection := by
  intro g N Ω H S hPeriod12 hN N₀ hS hH
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have closed : IsClosed (H : Set (RealCoordinatePair (Fin g))) := by
    rw [show (H : Set _) = ⋂ F ∈ S, {x | F x = 0} from Set.ext fun x => by simp [hH]]
    exact isClosed_biInter fun F hF => isClosed_eq (hS F hF).hTranslate6.continuous2 continuous_const
  have period (l) : (N : ℝ) • integerToRealPair l ∈ H := (hH _).2 fun F hF => by
    simpa [twisted_translate, exp_pi_i_ne_zero, (hH _).1 H.zero_mem F hF] using congrFun
      ((hS F hF).period l) 0
  let W : Submodule ℝ (RealCoordinatePair (Fin g)) :=
    { carrier := {v | ∀ t : ℝ, t • v ∈ H}
      add_mem' := fun {a b} ha hb t => smul_add t a b ▸ add_mem (ha t) (hb t)
      zero_mem' := fun t => by simp
      smul_mem' := fun s v hWitness t => (smul_smul t s v).symm ▸ hWitness _ }
  obtain ⟨e, he, hW⟩ := exists_projection_of_complex_stable hPeriod12 W fun v hWitness w hw t => (hH _).2 fun F hF =>
    IsHolomorphicAtIdentity.zero_on_imaginary_line_of_zero_on_line (hS F hF).hTranslate6 hw (fun s => (hH _).1 (hWitness s) F hF) t
  have mem (x) : e x ∈ H := one_smul ℝ (e x) ▸ (hW _).1 (he.idempotent x) 1
  have low (l) : (N : ℝ) • (integerToRealPair l - e (integerToRealPair l)) ∈ H := by
    rw [smul_sub, ← map_smul]
    exact sub_mem (period l) (mem _)
  obtain ⟨δ, δ₀, hδ⟩ := he.exists_denominator_integral2 fun K hK => by
    refine ((finite_inter_compact_of_no_lines (H := H ⊓ e.ker.toAddSubgroup)
      (closed.inter e.ker.closed_of_finiteDimensional) (fun v hWitness =>
        ((hW v).2 fun t => (hWitness t).1).symm.trans ?_)
      (hK.image (continuous_const_smul (N : ℝ)))).preimage (smul_right_injective _ N₁).injOn).subset
        ?_
    · simpa using (hWitness 1).2
    · rintro _ ⟨k, l, rfl⟩
      exact ⟨⟨low l, by simp [he.idempotent]⟩, _, k, rfl⟩
  have hLattice15 (l) :
    ∃ l', δ • (LinearMap.id - e : _ →ₗ[ℝ] _) (integerToRealPair l) = integerToRealPair l' :=
    (hδ l).elim fun l' hl =>
    ⟨(δ : ℤ) • l + (-1 : ℤ) • l', by
      rw [lattice_cast_add, lattice_cast_zsmul, lattice_cast_zsmul, ← hl]
      simp [sub_eq_add_neg, Nat.cast_smul_eq_nsmul]⟩
  obtain ⟨c, hc, Ω', T, hT, range⟩ := he.id_sub.exists_integral_embedding_same_range hPeriod12 δ₀ hLattice15
  obtain ⟨exponent, dual⟩ := hT.latticePreimage_of_projection he.id_sub δ₀ hLattice15 range
  let H' := H.comap ((N : ℝ) • T).toAddMonoidHom
  have le : latticePreimage T ≤ H' := fun a ⟨l, hl⟩ => (congrArg ((N : ℝ) • · ∈ H) hl).mp (period l)
  have finite := rel_index_ne_zero_of_lattice_multiple δ₀ (H := H')
    (closed.preimage ((N : ℝ) • T).continuous_of_finiteDimensional) (fun v hWitness => by
      obtain ⟨y, hy⟩ := range.le ⟨v, rfl⟩
      have zero : T v = 0 :=
        ((hW _).2 fun t => by simpa [H', smul_smul, N₁] using hWitness (t * (N : ℝ)⁻¹)).symm.trans
        (by simp [← hy, he.idempotent])
      have form (b) : symplecticPairing3 v b = 0 := by
        rw [← hT.form, zero, symplectic_skew, real_symplectic_zero_right, neg_zero]
      ext i
      · simpa [symplecticPairing3] using form (0, Pi.single i 1)
      · simpa [symplecticPairing3] using form (Pi.single i 1, 0)) le exponent
  have upper := hT.relIndex_le_relationDegree_mul hPeriod12 hN N₀ δ₀ exponent hS (H := H') (fun a => by
    rw [map_smul]; exact hH _) le finite
  obtain ⟨J₀, lower⟩ := relIndex_dual_sq_le δ₀ hT.latticePreimage_le_integral exponent
  replace lower := lower.trans (AddSubgroup.relIndex_le_of_le_right (L := H')
    (fun b hb => (dual b hb).elim fun l hl => (congrArg ((N : ℝ) • · ∈ H) hl).mpr (low l)) finite)
  have bound : (latticePreimage T).relIndex H' ≤ relationDegree2 g N ^ 2 := by
    refine upper.trans
      ((Nat.mul_le_mul_left _ (Nat.le_of_mul_le_mul_right ((sq _).symm.trans_le (lower.trans upper))
      (Nat.pos_of_ne_zero J₀))).trans ((sq _).symm.trans_le ?_))
    unfold relationDegree2
    gcongr
    exact Nat.one_le_iff_ne_zero.2 (by positivity)
  refine ⟨e, he, mem, fun x hx => ?_⟩
  obtain ⟨a, ha⟩ := range.ge ⟨(N : ℝ)⁻¹ • x, rfl⟩
  replace ha : (N : ℝ) • T a = x - e x := by simp [ha, smul_sub, N₁]
  obtain ⟨d, hd⟩ := Nat.dvd_factorial (Nat.pos_of_ne_zero finite) bound
  obtain ⟨l, hl⟩ :=
    mem_latticePreimage_iff.1 (nsmul_mem ((latticePreimage T).nsmul_relIndex_mem (K := H')
    ((congrArg (· ∈ H) ha).mpr (sub_mem hx (mem x)))) d)
  exact ⟨l, by rw [← ha, ← hl, hd, mul_nsmul, map_nsmul, map_nsmul, smul_comm (N : ℝ),
    smul_comm (N : ℝ)]⟩

end Reduction24

end
