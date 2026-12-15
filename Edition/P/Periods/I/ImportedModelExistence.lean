/- Reading edition
Writes translated theta functions with torsion characteristics as linear combinations of
the generating functions. Uses this to build an imported model for any invariant
homogeneous system of a period representation.
-/

import P.Periods.L.LatticeThetaGaloisTransport
import P.Periods.T.TransformedThetaCoordinateBounds
import P.Periods.T.ThetaNullRigidityAndPeriodFiniteness

section

open ArithBounds.ThetaAlgebraization ArithBounds.CoordinateBoundParameters
namespace Reduction24

open MvPolynomial

variable {g k M B B' : ℕ} {C ι : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)}
    {X : GaloisThetaSystem2 g k C Γ}
  {F F' F'' G G' : RealCoordinatePair (Fin g) → ℂ} {σ τ : Γ} {ω : ℂ} {ψ : ι → RealCoordinatePair (Fin g) →
    ℂ} {f : (Fin g → ℂ) → ι → ℂ}
  {Λ : AddSubgroup (Fin g → ℂ)}

private theorem IsProjectiveLatticeEmbedding.exists_homogeneous_separating_coordinates [Fintype ι] (h : IsProjectiveLatticeEmbedding f Λ) (hp : BoxCounting.HasSimultaneousNonvanishing f) :
    ∃ e : Option (Fin g) → ι, ∀ (Q : MvPolynomial (Option (Fin g)) ℂ) n, Q.IsHomogeneous n →
      (∀ z, eval (f z ∘ e) Q = 0) → Q = 0 := by
  refine BoxCounting.exists_coordinates_algebraically_independent2 (fun z => Matrix.of fun b j => j.elim (f z b) fun i =>
    fderiv ℂ f z (Pi.single i 1) b) hp
    (fun n Q hQ Q₀ z j => ?_) fun z => exists_submatrix_det_ne_zero_of_injective2 fun v hvMem => ?_
  · obtain _ | i := j
    · have e := hasDerivAt_eval_comp (x := fun s : ℝ => (1 + s : ℂ) • f z) (x' := f z) (t := 0)
        (fun b => by simpa using ((Complex.ofRealCLM.hasDerivAt (x := 0)).const_add 1).mul_const (f
          z b)) Q
      simp only [eval_smul_of_isHomogeneous hQ, Q₀, mul_zero] at e
      simpa using e.unique (hasDerivAt_const _ _)
    · have d := hasDerivAt_affine_line_zero h.differentiable z 0 (Pi.single i 1)
      rw [← Complex.ofReal_zero] at d
      have e := hasDerivAt_eval_comp (fun b => (hasDerivAt_pi.1 d b).comp_ofReal) Q
      simp only [Q₀] at e
      simpa using e.unique (hasDerivAt_const _ _)
  · have hb : v none • f z + fderiv ℂ f z (fun i => v (some i)) = 0 := by
      rw [← hvMem, ← Finset.univ_sum_single fun i => v (some i), map_sum]
      funext b
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_option, Matrix.of_apply, Option.elim,
        Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Finset.sum_apply, mul_comm (f z b)]
      refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
      rw [← mul_one (v (some i)), ← smul_eq_mul, Pi.single_smul, map_smul, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul,
        mul_one, mul_comm]
    have h1 := h.hDerivNondeg z _ (-v none) (by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hb)
    rw [h1, map_zero, add_zero] at hb
    funext j
    obtain _ | i := j
    · exact (smul_eq_zero.1 hb).resolve_right (h.ne_zero z)
    · exact congrFun h1 i

private theorem GaloisThetaSystem2.ProjectiveEmbedding2.vanishes_on_model_iff_on_functions [Fintype ι] (h : X.ProjectiveEmbedding2 ψ f Λ) {κ : Type}
    (L : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) {Q : MvPolynomial κ ℂ} {n : ℕ} (hQ : Q.IsHomogeneous n) :
    (∀ z, eval (L (f z)) Q = 0) ↔ ∀ x, eval (L fun i => ψ i x) Q = 0 := by
  obtain ⟨P, hP⟩ := X.isPeriodMatrix.exists_period_map_equiv
  have e : ∀ a, eval (L (f (P a))) Q = 0 ↔ eval (L fun i => ψ i (16 • a)) Q = 0 := fun a => by
    obtain ⟨c, c₀, hc⟩ := h.value a
    rw [hP, hc, map_smul, eval_smul_of_isHomogeneous hQ, mul_eq_zero_iff_left (pow_ne_zero n c₀)]
  refine ⟨fun H x => ?_, fun H z => ?_⟩
  · have := (e ((16 : ℝ)⁻¹ • x)).1 (H _)
    rwa [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat, smul_inv_smul₀ (by norm_num)] at this
  · obtain ⟨a, rfl⟩ := P.surjective z
    exact (e a).2 (H _)

private theorem GaloisThetaSystem2.IsAdapted6.isSection_eval_linear [Fintype ι] (s : X.IsAdapted6 ψ) {κ : Type} (L : (ι →
    ℂ) →ₗ[ℂ] (κ → ℂ))
    {Q : MvPolynomial κ ℂ} {n : ℕ} (hQ : Q.IsHomogeneous n) :
    PeriodicThetaForm (16 * k) X.Ω n fun x => eval (L fun i => ψ i x) Q := by
  classical
  refine PeriodicThetaForm.eval (w := 1) (fun v => ?_) hQ
  have e : (fun x => L (fun i => ψ i x) v) = ∑ i,
    (fun _ => L (fun j => if i = j then 1 else 0) v) * ψ i := by
    funext x
    rw [LinearMap.pi_apply_eq_sum_univ]
    simp [mul_comm]
  rw [e]
  exact Finset.sum_induction _ _ (fun _ _ => PeriodicThetaForm.add) PeriodicThetaForm.topPath fun i _ =>
    (PeriodicThetaForm.const _).mul (s.isTheta i).isSection_eval_linear

theorem GaloisThetaSystem2.ProjectiveEmbedding2.exists_homogeneous_chart_numerator [Fintype ι] (h : X.ProjectiveEmbedding2 ψ f Λ) (s : X.IsAdapted6 ψ) {y : ι →
    ℂ} (y₀ : y ≠ 0)
    (off : ∀ z (c : ℂ), y ≠ c • f z) :
      ∃ Q : MvPolynomial ι ℂ, Q.IsHomogeneous (relationDegree2 g (16 * k)) ∧
      (∀ x, eval (fun i => ψ i x) Q = 0) ∧ eval y Q ≠ 0 := by
  have N₀ : 16 * k ≠ 0 := mul_ne_zero (by norm_num) X.ne_zero
  have hN : Even (16 * k) := Even.mul_right (by norm_num) k
  have T : ThetaParametrization (RingHom.id ℂ) Λ f :=
    ⟨h.embeds.differentiable, h.embeds.ne_zero, h.embeds.fibre,
    h.embeds.hDerivNondeg, h.embeds.compact, fun z _ _ _ => ⟨1, f z, (one_smul _ _).symm⟩⟩
  obtain ⟨P, d, hP, zero, ne⟩ : ∃ (P : MvPolynomial ι ℂ) (d : ℕ), P.IsHomogeneous d ∧
    (∀ z, eval (f z) P = 0) ∧
      eval y P ≠ 0 := by
    by_contra! H
    obtain ⟨z, c, hz⟩ := T.exists_smul_of_homogeneous_equations y₀ H
    exact off z c hz
  obtain ⟨e, free⟩ := h.embeds.exists_homogeneous_separating_coordinates fun τ _ H hH => by
    have := Fintype.ofFinite τ
    choose n hn using fun t => (hH t).1
    have hProdHomog : (∏ t, H t).IsHomogeneous (∑ t, n t) := IsHomogeneous.prod _ _ _ fun t _ => hn t
    obtain ⟨x, hx⟩ := Function.ne_iff.1 (PeriodicThetaForm.prod_ne_zero3 X.isPeriodMatrix Finset.univ
      (fun t _ => s.isSection_eval_linear LinearMap.id (hn t)) fun t _ => Function.ne_iff.2
        (not_forall.1 fun H₀ => not_forall.2 (hH t).2 ((h.vanishes_on_model_iff_on_functions LinearMap.id (hn t)).2 H₀)))
    obtain ⟨z, hz⟩ :=
      not_forall.1 fun H₀ => hx (by simpa using (h.vanishes_on_model_iff_on_functions LinearMap.id hProdHomog).1 H₀ x)
    rw [map_prod] at hz
    exact ⟨z, fun t => Finset.prod_ne_zero_iff.1 hz t (Finset.mem_univ t)⟩
  obtain ⟨Q, hQ, Q₀, Q₁⟩ :=
    exists_homogeneous_degree_witness (p := f) (r := relationDegree2 g (16 * k)) 0 (fun Q Q' H => by
    by_contra! H'
    obtain ⟨z, _, c, _, _, hz⟩ := T.exists_torsion_mul_eval_ne_zero2 H'.1 H'.2
    exact hz (H z c)) free (fun L => by
    obtain ⟨R, hR, hi⟩ :=
      BoxCounting.exists_independent_homogeneous_family (κ := Option (Fin g)) (((g + 1) * (16 * k) ^ 2) ^ g)
    rw [Fintype.card_option, Fintype.card_fin] at hR
    obtain ⟨Q, Q₀, hQ, Q₁⟩ :=
      BoxCounting.exists_relation_of_dependent_evals (fun x => L fun i => ψ i x) hR hi fun hi => by
      have e := PeriodicThetaForm.card_le_of_linearIndependent3 X.isPeriodMatrix hN N₀ (by positivity) (fun u => s.isSection_eval_linear L (hR u)) hi
      rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin, Fintype.card_fin, mul_right_comm,
        mul_pow _ (_ ^ g), ← pow_succ'] at e
      exact e.not_gt (Nat.pow_lt_pow_left (Nat.lt_succ_self _) g.succ_ne_zero)
    exact ⟨Q, Q₀, hQ, (h.vanishes_on_model_iff_on_functions L hQ).2 Q₁⟩) hP zero ne
  exact ⟨Q, hQ, (h.vanishes_on_model_iff_on_functions LinearMap.id hQ).1 Q₀, Q₁⟩

end Reduction24

end

section

open ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix

variable {g k M B B' : ℕ} {C ι : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)}
    {X : GaloisThetaSystem2 g k C Γ}
  {F F' F'' G G' : RealCoordinatePair (Fin g) → ℂ} {σ τ : Γ} {ω : ℂ} {ψ : ι → RealCoordinatePair (Fin g) →
    ℂ} {f : (Fin g → ℂ) → ι → ℂ}
  {Λ : AddSubgroup (Fin g → ℂ)}

theorem GaloisThetaSystem2.IsAdapted6.exists_linear_combination_of_translate [Fintype ι] (h : X.IsAdapted6 ψ)
    {t : RealCoordinatePair (Fin g)}
    (ht : IsInDualLattice X.map.ker ((16 : ℝ) • t)) :
      ∃ c : ι → ℂ, ∀ y, twisted_translate 1 t (theta7 X.Ω) y = c ⬝ᵥ fun i => ψ i y := by
  have k₀ : 16 * k ≠ 0 := mul_ne_zero (by decide) X.ne_zero
  obtain ⟨l, hl⟩ := exists_int_pair_of_integral_symp2 (x := ((16 * k : ℕ) : ℝ) • t) fun l => by
    obtain ⟨n, hn⟩ := ht _ (X.exponent l)
    rw [← Nat.cast_smul_eq_nsmul ℝ, symplectic_smul_left, symplectic_smul_right] at hn
    exact ⟨-n, by rw [symplectic_smul_right, symplectic_skew]; push_cast; linarith⟩
  obtain ⟨b, l', e⟩ :=
    (reduces_to_zero_iff.2 ⟨l,
    (eq_inv_smul_iff₀ (Nat.cast_ne_zero.2 k₀)).2 hl⟩).exists_torsion_translate_mod_lattice k₀
  obtain rfl : t = boundedToRealPair b + integerToRealPair l' := by
    simpa [scaledLatticePoint, sub_eq_iff_eq_add'] using e
  have hb : IsInDualLattice X.map.ker ((16 : ℝ) • boundedToRealPair b) := fun y hy => by
    obtain ⟨n, hn⟩ := ht y hy
    obtain ⟨m, rfl⟩ := X.integral y hy
    rw [symplectic_smul_left, symplectic_add_left,
      symplectic_lattice_pair] at hn
    generalize l'.1 ⬝ᵥ m.2 - l'.2 ⬝ᵥ m.1 = z at hn
    exact ⟨n - 16 * z, by rw [symplectic_smul_left]; push_cast; linarith⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (h.hSpanning4 b)
  have e' := twisted_translate_comp 1 (boundedToRealPair b) (integerToRealPair l')
    (theta7 X.Ω)
  rw [X.isPeriodMatrix.theta_lattice_translation, twisted_translate_smul,
    ← inv_smul_eq_iff₀ (exp_pi_i_ne_zero _), smul_smul] at e'
  rw [GaloisThetaSystem2.translatedTheta, ite_eq_left hb] at hc
  exact ⟨(_ : ℂ) • c, fun y => by
    rw [← e', ← hc, smul_dotProduct, Pi.smul_apply, Finset.sum_apply]; rfl⟩

theorem GaloisThetaSystem2.IsAdapted6.exists_importedModel [Fintype ι] (h : X.IsAdapted6 ψ) : ∃ f Λ, X.ProjectiveEmbedding2 ψ f Λ := by
  obtain ⟨P, hP⟩ := X.isPeriodMatrix.exists_period_map_equiv
  choose φ hφ val using fun i => (h.isTheta i).1
  have e (a : RealCoordinatePair (Fin g)) : (16 : ℝ) • a = 16 • a := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat]
  let f (z : Fin g → ℂ) (i : ι) := φ i (16 • z)
  let E (a : RealCoordinatePair (Fin g)) :=
    expPiI ((1 : ℝ) * (complexifyVector (16 • a).1 ⬝ᵥ periodMap X.Ω (16 • a)))
  have value (a) : (fun i => ψ i (16 • a)) = E a • f (P a) := funext fun i =>
    (val i _).trans (congrArg (E a * φ i ·) (by rw [← hP, map_nsmul]))
  have value' (a) : f (P a) = (E a)⁻¹ • fun i => ψ i (16 • a) := by
    rw [value, inv_smul_smul₀ (exp_pi_i_ne_zero _)]
  have diff : Differentiable ℂ f :=
    differentiable_pi.2 fun i => (hφ i).comp (differentiable_id.const_smul 16)
  choose L hL using fun b : BoundedCoordinatePair (Fin g) 2 =>
    h.exists_linear_combination_of_translate (sixteen_smul_half_point_mem_dual2 (Λ := X.map.ker) X.integral b)
  have two (z) :
    holomorphicThetaCoordinates 2 X.Ω ((8 : ℂ) • z) = (of L).mulVecLin.toContinuousLinearMap (f z) := by
    obtain ⟨a, rfl⟩ := P.surjective z
    have h₁ := X.isPeriodMatrix.theta_coords_eq_phase_smul 2 ((8 : ℝ) • a)
    have h₂ : expPiI ((2 : ℕ) ^ 2 * (complexifyVector ((8 : ℝ) • a).1 ⬝ᵥ periodMap X.Ω
      ((8 : ℝ) • a))) = E a := by
      simp only [E, ← e, Prod.smul_fst, complexify_vector_smul, period_map_smul, smul_dotProduct,
        dotProduct_smul, smul_eq_mul]
      congr 1
      push_cast
      ring
    rw [h₂, period_map_smul, ← inv_smul_eq_iff₀ (exp_pi_i_ne_zero _), Complex.ofReal_ofNat] at h₁
    rw [value', ContinuousLinearMap.map_smul, hP, ← h₁]
    refine congrArg _ (funext fun b => ?_)
    rw [thetaCoordinates, hL, smul_smul, ← e]
    norm_num [mulVec, dotProduct]
  have mem (a) : P a ∈ X.map.ker.map (P : _ →+ _) ↔ X.map a = 0 :=
    AddSubgroup.mem_map_iff_mem P.injective
  refine ⟨f, X.map.ker.map (P : _ →+ _), ⟨diff, fun z o => ?_, fun z t c o => ?_, fun z w => ?_,
    P '' Metric.closedBall 0 k, (isCompact_closedBall _ _).image P.continuous, fun z => ?_⟩,
      hP ▸ mem,
    fun a => ⟨_, inv_ne_zero (exp_pi_i_ne_zero _), hP ▸ value' a⟩⟩
  · exact (level_two_theta_lattice_property X.isPeriodMatrix).ne_zero _ ((two z).trans (by rw [o, map_zero]))
  · have h₁ := (((level_two_theta_lattice_property X.isPeriodMatrix).differentiable _).hasFDerivAt.comp z
      ((hasFDerivAt_id z).const_smul (8 : ℂ))).unique
        (((of L).mulVecLin.toContinuousLinearMap.hasFDerivAt.comp z
          (diff z).hasFDerivAt).congr_of_eventuallyEq
          (.of_forall two))
    have h₂ := DFunLike.congr_fun h₁ t
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, o, map_smul, ← two] at h₂
    simpa using (level_two_theta_lattice_property X.isPeriodMatrix).hDerivNondeg _ _ _ h₂
  · obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨a', rfl⟩ := P.surjective w
    rw [← map_sub, mem]
    refine ⟨fun ⟨c, hc⟩ =>
      sub_mem_of_twisted_theta_proportional (Λ := X.map.ker) (c := E a * c * (E a')⁻¹) X.isPeriodMatrix X.integral
      fun t ht => ?_, fun o =>
        ⟨(E a)⁻¹ * (expPiI ((1 : ℝ) * symplecticPairing3 (16 • (a - a')) (16 • a')))⁻¹ * E a', ?_⟩⟩
    · obtain ⟨u, hu⟩ := h.exists_linear_combination_of_translate ht
      rw [hu, hu, e, e, value, hc, value', smul_smul, smul_smul, dotProduct_smul, smul_eq_mul]
    · rw [mul_smul, ← value, mul_smul, value']
      refine congrArg _ ((eq_inv_smul_iff₀ (exp_pi_i_ne_zero _)).2 (funext fun i => ?_))
      rw [← congrFun ((h.isTheta i).2 _ o) (16 • a'), twisted_translate, ← smul_add, add_sub_cancel]
      rfl
  · obtain ⟨a, rfl⟩ := P.surjective z
    have k₀ : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero X.ne_zero)
    refine ⟨P (a - k • integerToRealPair (fun i => ⌊a.1 i / k⌋, fun i => ⌊a.2 i / k⌋)), ⟨_, ?_, rfl⟩,
      ?_⟩
    · have hx (x : ℝ) : ‖x - k * ⌊x / k⌋‖ ≤ k := by
        rw [mul_comm, Real.norm_of_nonneg (Int.sub_floor_div_mul_nonneg x k₀)]
        exact (Int.sub_floor_div_mul_lt x k₀).le
      exact mem_closedBall_zero_iff.2 (max_le ((pi_norm_le_iff_of_nonneg k₀.le).2 fun i => by
        simpa [integerToRealPair] using hx _)
        ((pi_norm_le_iff_of_nonneg k₀.le).2 fun i => by simpa [integerToRealPair] using hx _))
    · rw [← map_sub, sub_sub_cancel, mem, X.exponent]

end Reduction24

end
