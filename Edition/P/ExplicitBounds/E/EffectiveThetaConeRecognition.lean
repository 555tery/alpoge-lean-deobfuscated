/- Reading edition
Combines bounded-degree polynomial relations and a support condition to obtain a
computable criterion for realizing coordinate vectors as scaled complex theta values.
-/

import P.ExplicitBounds.G.GaloisActionsOnThetaTorsion
import P.ExplicitBounds.E.EffectiveThetaNullVanishingBounds

section

open ArithBounds.ThetaUniformization ArithBounds.Embedding6
namespace ArithBounds.CoordinateBoundParameters.Torsion7

open Matrix Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {Ω H : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {σ : RingAut ℂ}
    {M : AlgebraicIntermediateField}
  {e : RationalAlgebraicClosure →+* ℂ} {A : Type} [AddCommGroup A] {K : AddSubgroup (RealCoordinatePair (Fin g))}
  {G : AddSubgroup ((Fin g → ℂ) × RealCoordinatePair (Fin g))}

theorem exists_finset_fixing_rational_torsion {j : RealCoordinatePair (Fin g) →+ A}
    {φ : pointwiseFixingSubgroup (e '' M) →* Module.End ℤ A} (h : ThetaAction Ω j φ)
    {n : ℕ} (hn : n ≠ 0) : ∃ S : Finset RationalAlgebraicClosure, ∀ σ : pointwiseFixingSubgroup (e '' M),
      (∀ z ∈ S, σ.1 (e z) = e z) →
      ∀ a : RationalCoordinatePair (Fin g), n • a ∈ integerLattice2 _ →
        φ σ (j (rationalToRealPair a)) = j (rationalToRealPair a) := by
  classical
  obtain ⟨-, m, m0, k₂⟩ := h.ker
  have n0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  let f : ((Fin g → ℤ) × (Fin g → ℤ)) →+ A :=
    AddMonoidHom.mk' (fun l => j ((n : ℝ)⁻¹ • integerToRealPair l))
    fun a b => by
      rw [← map_add, ← smul_add]
      congr 2
      ext <;> simp [integerToRealPair]
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ) (M := (Fin g → ℤ) × (Fin g → ℤ))
  choose S hS using fun l => h.tor (m * n) (f l) (mul_ne_zero m0 hn) (by
    change (m * n) • j _ = 0
    rw [← map_nsmul, mul_smul, ← Nat.cast_smul_eq_nsmul ℝ n, smul_inv_smul₀ n0]
    exact k₂ _ (mem_lattice_iff_eq_int_pair.2 ⟨l, rfl⟩))
  refine ⟨s.biUnion S, fun σ hσ a ha => ?_⟩
  obtain ⟨l, hl⟩ := mem_lattice_iff_eq_int_pair.1 (nsmul_rat_pair_mem_lattice_iff.2 ha)
  have e₁ : (φ σ).comp f.toIntLinearMap = f.toIntLinearMap := LinearMap.ext_on hs fun x hx =>
    hS x σ fun z hz => hσ z (Finset.mem_biUnion.2 ⟨x, hx, hz⟩)
  have e₂ : f l = j (rationalToRealPair a) := by
    change j _ = _
    rw [← hl, ← Nat.cast_smul_eq_nsmul ℝ n, inv_smul_smul₀ n0]
  rw [← e₂]
  exact LinearMap.congr_fun e₁ l

theorem ThetaAction.exists_algebraic_theta_action [NumberField M] {j : RealCoordinatePair (Fin g) →+ A}
    {φ : pointwiseFixingSubgroup (e '' M) →* Module.End ℤ A}
    (h : ThetaAction Ω j φ) : ∃ (c : ℂ) (E θ : _) (M' : AlgebraicIntermediateField) (_ : NumberField M')
      (Φ : absoluteFixingGroup M' →* AddMonoid.End (RationalCoordinatePair (Fin g) ⧸ integerLattice2 (Fin g))), M ≤ M' ∧
        c ≠ 0 ∧ ComplexThetaRealization e Ω c E θ ∧
      AlgebraicThetaAction E θ Φ ∧ ∀ (γ : absoluteFixingGroup M') (σ : pointwiseFixingSubgroup (e '' M)),
        (∀ z, σ.1 (e z) = e (γ.1 z)) →
        ∀ a a' : RationalCoordinatePair (Fin g), φ σ (j (rationalToRealPair a)) = j (rationalToRealPair a') →
          Φ γ a = a' := by
  classical
  have : Algebra.IsAlgebraic ℚ RationalAlgebraicClosure := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨S₀, law⟩ := h.exists_finset_theta_torsion_lifts
  have k₁ := h.ker.1
  let π : RationalCoordinatePair (Fin g) →+ A := j.comp (ratPairToRealHom g)
  have hπ : ∀ a, π a = j (rationalToRealPair a) := fun _ => rfl
  have hSymForm : ∀ a b : RationalCoordinatePair (Fin g), (symplecticPairing3 (rationalToRealPair a) (rationalToRealPair b) : ℂ) =
    (rationalSymplecticPairing a b : ℚ) := fun a b => by
    simp [symplecticPairing3, rationalSymplecticPairing, rationalToRealPair, dotProduct]
  have key : ∀ σ : pointwiseFixingSubgroup (e '' M), (∀ z ∈ S₀, σ.1 (e z) = e z) →
      ∀ K n : ℕ, K ≠ 0 → n ≠ 0 → (∀ b, (2 * K ^ 2) • b ∈ integerLattice2 _ → φ σ (π b) = π b) →
      ∃ (U : RationalCoordinatePair (Fin g) →ₗ[ℚ] RationalCoordinatePair (Fin g)) (d : ℂ), (∀ l ∈ integerLattice2 _,
        U l ∈ integerLattice2 _) ∧
        (∀ a, K • a ∈ integerLattice2 _ → σ.1 (theta7 Ω (rationalToRealPair a)) = d * theta7 Ω
          (rationalToRealPair a)) ∧ ∀ a, n • a ∈ integerLattice2 _ →
          φ σ (π a) = π (U a) ∧ σ.1 (theta7 Ω (rationalToRealPair a)) = d * theta7 Ω
            (rationalToRealPair (U a)) ∧
            ∀ b, n • b ∈ integerLattice2 _ →
              σ.1 (expPiI (rationalSymplecticPairing a b)) = expPiI (rationalSymplecticPairing (U a) (U b)) :=
              fun σ h₁ K n K0 n0 h₃ => by
    obtain ⟨U, d, u₁, secondVolume⟩ := law σ h₁ (n * (2 * K ^ 2)) (by positivity)
    obtain ⟨U', v₁, v₂⟩ := exists_rational_lattice_restriction u₁
    have u₃ : ∀ a, (n * (2 * K ^ 2)) • a ∈ integerLattice2 _ → φ σ (π a) = π (U' a) :=
      fun a ha => by
      rw [hπ, hπ, v₁, (secondVolume _ (nsmul_rat_pair_mem_lattice_iff.2 ha)).1]
    have up : ∀ {c : ℕ} {a : RationalCoordinatePair (Fin g)}, c ∣ n * (2 * K ^ 2) → c • a ∈ integerLattice2 _ →
        (n * (2 * K ^ 2)) • a ∈ integerLattice2 _ := fun ⟨x, hx⟩ ha => by
      rw [hx, mul_comm, mul_smul]
      exact nsmul_mem ha _
    refine ⟨U', d, v₂, fun a ha => ?_, fun a ha => ⟨u₃ a (up (dvd_mul_right _ _) ha),
      v₁ a ▸ (secondVolume _ (nsmul_rat_pair_mem_lattice_iff.2 (up (dvd_mul_right _ _) ha))).2.1, fun b hb => ?_⟩⟩
    · rw [(secondVolume _ (nsmul_rat_pair_mem_lattice_iff.2 (up ⟨n * 2 * K, by ring⟩ ha))).2.1, ← v₁,
        theta_eq_of_torsion_congruence2 h.sg K0 (fun b hb => ?_) ha]
      refine rat_pair_mem_lattice_iff.1 (k₁ (AddMonoidHom.mem_ker.2 ?_))
      rw [← hπ, map_sub, ← u₃ b (up (dvd_mul_left _ _) hb), h₃ b hb, sub_self]
    · rw [← hSymForm, ← hSymForm, v₁, v₁]
      exact (secondVolume _ (nsmul_rat_pair_mem_lattice_iff.2 (up (dvd_mul_right _ _) ha))).2.2 _
        (nsmul_rat_pair_mem_lattice_iff.2 (up (dvd_mul_right _ _) hb))
  have triv : ∀ σ : pointwiseFixingSubgroup (e '' M), (∀ z, σ.1 (e z) = e z) → ∀ a, φ σ (π a) = π a :=
    fun σ hσ a => by
      obtain ⟨n, n0, hn⟩ := exists_nsmul_mem_lattice a
      obtain ⟨S, hS⟩ := exists_finset_fixing_rational_torsion h n0
      exact hS σ (fun z _ => hσ z) a hn
  obtain ⟨x₀, x1, scaled_C_zero_add_beta_le_C_zero_aux⟩ :=
    dense_torsion_pairs.exists_mem_open
    (isOpen_ne_fun h.sg.theta_is_theta_form.continuous2
    continuous_const) (Function.ne_iff.1 h.sg.theta_ne_zero)
  obtain ⟨a₀, rfl⟩ := exists_rational_pair_of_torsion x1
  replace scaled_C_zero_add_beta_le_C_zero_aux : theta7 Ω (rationalToRealPair a₀) ≠ 0 := scaled_C_zero_add_beta_le_C_zero_aux
  obtain ⟨n₀, n0, hn⟩ := exists_nsmul_mem_lattice a₀
  choose θ hθ using fun a : RationalCoordinatePair (Fin g) =>
    mem_range_of_fixed_by_complex_auts e (x := theta7 Ω (rationalToRealPair a) / theta7 Ω
      (rationalToRealPair a₀)) fun σ hσ => by
    obtain ⟨k, hK6, hk⟩ := exists_nsmul_mem_lattice a
    let σ' : pointwiseFixingSubgroup (e '' M) := ⟨σ, by rintro _ ⟨z, -, rfl⟩; exact hσ z⟩
    obtain ⟨U, d, -, u, -⟩ := key σ' (fun z _ => hσ z) (k * n₀) 1 (mul_ne_zero hK6 n0) one_ne_zero
      fun b _ => triv σ' hσ b
    have k1_2 : σ _ = _ := u a (by rw [mul_comm, mul_smul]; exact nsmul_mem hk _)
    have k2 : σ _ = _ := u a₀ (by rw [mul_smul]; exact nsmul_mem hn _)
    have d0 : d ≠ 0 := fun c => (map_ne_zero σ).2 scaled_C_zero_add_beta_le_C_zero_aux (by rw [k2, c, zero_mul])
    rw [map_div₀, k1_2, k2, mul_div_mul_left _ _ d0]
  choose E hE using fun t : ℚ => mem_range_of_is_algebraic2 e (x := expPiI t)
    (let _ := e.toAlgebra; (isAlgebraic_exp_pi_i_rat t).tower_top RationalAlgebraicClosure)
  obtain ⟨S, hS⟩ := exists_finset_fixing_rational_torsion h (n := 2 * n₀ ^ 2) (by positivity)
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ
    ((S₀ ∪ S : Finset RationalAlgebraicClosure) : Set RationalAlgebraicClosure)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  obtain ⟨M', _, le, hM⟩ : ∃ (M' : AlgebraicIntermediateField) (_ : NumberField M'), M ≤ M' ∧ ∀ z ∈ S₀ ∪ S,
    z ∈ M' :=
    ⟨M ⊔ IntermediateField.adjoin ℚ ((S₀ ∪ S : Finset RationalAlgebraicClosure) : Set RationalAlgebraicClosure), ⟨⟩,
      le_sup_left, fun z hz =>
      (le_sup_right : _ ≤ M ⊔ _) (IntermediateField.subset_adjoin _ _ hz)⟩
  choose s hs using fun γ : absoluteFixingGroup M' => show ∃ σ : pointwiseFixingSubgroup (e '' M), ∀ z,
    σ.1 (e z) = e (γ.1 z) by
    obtain ⟨σ, hσ⟩ := exists_complex_aut_extending_field_aut e γ.1
    exact ⟨⟨σ, by rintro _ ⟨z, hz, rfl⟩; rw [hσ, γ.2 z (le hz)]⟩, hσ⟩
  have ind : ∀ (σ σ' : pointwiseFixingSubgroup (e '' M)), (∀ z, σ.1 (e z) = σ'.1 (e z)) →
      ∀ a, φ σ (π a) = φ σ' (π a) := fun σ σ' q a => by
    have := triv (σ'⁻¹ * σ) (fun z => by
      change σ'.1.symm (σ.1 (e z)) = _
      rw [q, RingEquiv.symm_apply_apply]) a
    conv_rhs => rw [← this, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]
  have lw : ∀ (γ : absoluteFixingGroup M') (N : ℕ), N ≠ 0 → ∃ U, respectsThetaAndPairingOnTorsion E θ γ.1 N U ∧
      ∀ a : RationalCoordinatePair (Fin g), N • a ∈ integerLattice2 _ → φ (s γ) (π a) = π (U a) :=
        fun γ N hNNe6 => by
    obtain ⟨U, d, u₁, secondVolume, u₃⟩ := key (s γ)
      (fun z hz => by rw [hs, γ.2 z (hM z (Finset.mem_union_left _ hz))]) n₀ N n0 hNNe6
      fun b hb => hS _ (fun z hz => by rw [hs, γ.2 z (hM z (Finset.mem_union_right _ hz))]) b hb
    have d0 : d ≠ 0 := fun c => (map_ne_zero (s γ).1).2 scaled_C_zero_add_beta_le_C_zero_aux (by rw [secondVolume a₀ hn, c, zero_mul])
    refine ⟨U, ⟨u₁, fun a ha => ⟨e.injective ?_, fun b hb => e.injective ?_⟩⟩,
      fun a ha => (u₃ a ha).1⟩
    · rw [← hs, hθ, hθ, map_div₀, (u₃ a ha).2.1, secondVolume a₀ hn, mul_div_mul_left _ _ d0]
    · rw [← hs, hE, hE]
      exact (u₃ a ha).2.2 b hb
  have ex' : ∀ (γ : absoluteFixingGroup M') a, ∃ a', φ (s γ) (π a) = π a' ∧ (a ∈ integerLattice2 _ →
    a' ∈ integerLattice2 _) := fun γ a => by
    obtain ⟨N, hNNe6, hN⟩ := exists_nsmul_mem_lattice a
    obtain ⟨U, u1, hLeMul3⟩ := lw γ N hNNe6
    exact ⟨U a, hLeMul3 a hN, u1.1 a⟩
  let α : absoluteFixingGroup M' → π.range →+ π.range := fun γ =>
    ((φ (s γ)).toAddMonoidHom.comp π.range.subtype).codRestrict _ (by
      rintro ⟨_, a, rfl⟩
      obtain ⟨a', q, -⟩ := ex' γ a
      exact ⟨a', q.symm⟩)
  obtain ⟨Φ, hΦ⟩ := exists_quotient_action_of_compatible_lift (L := integerLattice2 (Fin g)) π.rangeRestrict
    (fun a ha => rat_pair_mem_lattice_iff.1 (k₁ (congrArg Subtype.val ha :))) α
    (by
      rintro ⟨_, a, rfl⟩
      exact Subtype.ext (triv _ (hs 1) a))
    (by
      rintro γ γ' ⟨_, a, rfl⟩
      refine Subtype.ext ((ind _ (s γ * s γ') (fun z => ?_) a).trans (by rw [map_mul]; rfl))
      change _ = (s γ).1 ((s γ').1 _)
      rw [hs, hs, hs]
      rfl)
    fun γ a => (ex' γ a).imp fun a' q => ⟨Subtype.ext q.1, q.2⟩
  replace hΦ : ∀ γ (a a' : RationalCoordinatePair (Fin g)), φ (s γ) (π a) = π a' → Φ γ a = a' :=
    fun γ a a' q => hΦ γ a a' (Subtype.ext q)
  refine ⟨_, E, θ, M', inferInstance, Φ, le, scaled_C_zero_add_beta_le_C_zero_aux, ⟨h.sg, hE, fun a => by
    rw [hθ, mul_div_cancel₀ _ scaled_C_zero_add_beta_le_C_zero_aux]⟩, ⟨fun γ N hNNe6 => (lw γ N hNNe6).imp fun U u =>
      ⟨u.1, fun a ha => hΦ γ a _ (u.2 a ha)⟩, fun N hNNe6 => ?_⟩, fun γ σ q a a' c =>
      hΦ γ a a' ((ind _ σ (fun z => by rw [hs, q]) a).trans c)⟩
  obtain ⟨Z, hDataZ⟩ := exists_finset_fixing_rational_torsion h hNNe6
  refine ⟨Z, fun γ q y hy => ?_⟩
  induction y using QuotientAddGroup.induction_on with | H a => ?_
  exact hΦ γ a a (hDataZ _ (fun z hz => by rw [hs, q z hz]) a
    ((QuotientAddGroup.eq_zero_iff (N • a)).1 hy))

end ArithBounds.CoordinateBoundParameters.Torsion7

end

section

section
open ArithBounds.EffectiveBounds ArithBounds.IsDecidableDiophantine
open Module Matrix
noncomputable section
namespace ArithBounds.CoordinateBoundParameters.oddChar.Cone

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem theta_relations_map_to_complex {k : Type} [Field k] (e : k →+* ℂ) {ζ : k} {D : ℕ}
    {y : BoundedCoordinatePair (Fin g) r → k} (h : SatisfiesThetaRelations2 ζ D ⊤ y) :
    SatisfiesThetaRelations2 (e ζ) D ⊤ fun b => e (y b) := by
  intro l hl x hx
  let _ := e.toAlgebra
  let B := Basis.ofVectorSpace k ℂ
  have R : ∀ (m : Fin l → BoundedCoordinatePair (Fin g) r) M,
    thetaFourierCoefficient m (e ζ) M = e (thetaFourierCoefficient m ζ M) := fun m M => by
    simp only [thetaFourierCoefficient, map_sum, map_zpow₀]
  have L : ∀ (a : (Fin l → BoundedCoordinatePair (Fin g) r) → k) i,
      B.repr (∑ m, x m * e (a m)) i = ∑ m, B.repr (x m) i * a m := fun a i => by
    rw [map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_comm, show e (a m) * x m = a m • x m from (Algebra.smul_def _ _).symm, map_smul,
      Finsupp.smul_apply, smul_eq_mul, mul_comm]
  simp only [← map_prod]
  refine B.repr.injective (Finsupp.ext fun i => ?_)
  rw [L, map_zero]
  refine h l hl _ fun M k => ?_
  have := hx M k
  simp only [R] at this
  rw [← L, this, map_zero, Finsupp.zero_apply]

open MvPolynomial in
theorem eval_eq_zero_of_cone_vanishing (z : r ≠ 0) {D : ℕ} {y : BoundedCoordinatePair (Fin g) r →
    ℂ} (h : SatisfiesThetaRelations2 (expPiI (1 / r ^ 2)) D ⊤ y)
    {Q : MvPolynomial (BoundedCoordinatePair (Fin g) r) ℂ} (d : Q.totalDegree ≤ D) (q : ∀ v ∈ thetaCone g r,
      eval v Q = 0) :
    eval y Q = 0 := by
  rw [← sum_homogeneousComponent Q, map_sum]
  refine Finset.sum_eq_zero fun l hl => ?_
  obtain ⟨x, hx⟩ :=
    (homogeneous_eval_iff_sum_products id (fun v => eval v (homogeneousComponent l Q)) l).1
    ⟨_, homogeneousComponent_isHomogeneous l Q, fun _ => rfl⟩
  refine (hx y).trans (h l ((Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)).trans d) x fun M _ =>
    (thetaPoly_vanishes_iff_coeffs_vanish z x).1 (fun Ω s =>
      (hx (thetaValueVector r Ω)).symm.trans (eval_component_zero_of_smul_zero2 (fun c =>
        ?_) l)) M)
  refine congrFun (Continuous.ext_on (dense_compl_singleton (0 : ℂ)) (f := fun c : ℂ =>
    eval (c • thetaValueVector r Ω) Q)
    (g := fun _ => 0) ((continuous_eval Q).comp (by fun_prop)) continuous_const fun c k => ?_) c
  exact q _ ⟨Ω, c, s, k, rfl⟩

open MvPolynomial in
theorem mem_cone_of_relations_and_support (d : 8 ∣ r) (z : r ≠ 0) {D : ℕ} (D₁ : 1 ≤ D)
    (rel : ∀ L : Fin (finrank ℂ (ScalarSymmetricCoords g) + 1) → BoundedCoordinatePair (Fin g) r → ℂ,
      ∃ Q : MvPolynomial _ ℂ, Q ≠ 0 ∧
      Q.totalDegree ≤ D ∧ ∀ v ∈ thetaCone g r,
        eval (fun j => L j ⬝ᵥ v) Q = 0) {y : BoundedCoordinatePair (Fin g) r → ℂ}
    (p : MeetsEveryFourTorsionCoset (y · ≠ 0)) (h : SatisfiesThetaRelations2 (expPiI (1 / r ^ 2)) D ⊤ y) :
      y ∈ thetaCone g r := by
  obtain ⟨o, c, u₀, s₀⟩ := siegelParam_open_preconnected_nonempty (g := g)
  have im := fun u (s : u ∈ {u : ScalarSymmetricCoords g | IsPeriodMatrix (symmetricPeriodMatrix u)}) =>
    fderiv_thetaMap_injective ((by norm_num : 4 ∣ 8).trans d) z s
  have mem : ∀ u ∈ {u : ScalarSymmetricCoords g | IsPeriodMatrix (symmetricPeriodMatrix u)},
    thetaConeParametrization r u ∈ thetaCone g r := fun u s => thetaMap_image_eq ▸ ⟨u, s, rfl⟩
  obtain ⟨I, hFactorPos2, hI⟩ :=
    exists_prime_ideal_of_analytic o c ⟨u₀, s₀⟩ (analyticOnNhd_thetaMap (r := r))
  obtain ⟨w, hw⟩ :=
    exists_independent_coords_of_injective_deriv (analyticOnNhd_thetaMap u₀ s₀) (im u₀ s₀)
  have a := vanishing_of_low_degree_vanishing hFactorPos2 D₁ (X ∘ w) (fun Q q =>
    hw Q (Filter.mem_of_superset (o.mem_nhds s₀) fun u s =>
    (hI _).1 (by rwa [rename_eq_aeval]) u s)) (fun L => by
      obtain ⟨Q, q₀, q₁, q⟩ := rel L
      refine ⟨Q, q₀, q₁, (hI _).2 fun u s => ?_⟩
      rw [eval_aeval_eq_eval_comp7]
      simpa [dotProduct] using q _ (mem u s)) (x := y) fun Q q k =>
        eval_eq_zero_of_cone_vanishing z h k (by
        rw [← thetaMap_image_eq]
        rintro _ ⟨u, s, rfl⟩
        exact (hI _).1 q u s)
  choose b b₁ b₂ using thetaNull_nonvanishing_nearby ((by norm_num : 2 ∣ 8).trans d) z s₀
  refine mem_cone_of_mem_closure d z ?_ p
  rw [← thetaMap_image_eq]
  refine mem_closure_of_vanishing_ideal o c analyticOnNhd_thetaMap im (fun t => ?_) (x := ∏ i,
    X (b i)) ⟨u₀, s₀, ?_⟩ (fun v k e => ?_)
    fun P k => a P ((hI P).2 k)
  · obtain ⟨Q, q₀, -, q⟩ := rel fun j => Pi.single (t j) 1
    refine ⟨Q, q₀, fun u s => ?_⟩
    rw [eval_rename]
    simpa [Function.comp_def] using q _ (mem u s)
  · simpa [Finset.prod_eq_zero_iff, thetaConeParametrization] using b₂
  · rw [thetaMap_image_eq] at k ⊢
    refine mem_cone_of_mem_closure d z k fun i => ⟨b i, b₁ i, ?_⟩
    revert i
    simpa [Finset.prod_eq_zero_iff] using e

theorem theta_support_meets_four_cosets {g r : ℕ} (d : 8 ∣ r) (z : r ≠ 0)
    {Ω : Matrix (Fin g) (Fin g) ℂ} (s : IsPeriodMatrix Ω) :
    MeetsEveryFourTorsionCoset fun b : BoundedCoordinatePair (Fin g) r =>
      theta7 Ω (rationalToRealPair (boundedToRationalPair b)) ≠ 0 :=
        thetaNull_nonvanishing_nearby ((by norm_num : 2 ∣ 8).trans d) z s

theorem exists_computable_cone_degree :
    ∃ D : ℕ → ℕ, Computable D ∧ ∀ (g r : ℕ) (k : Type) [Field k] (e : k →+* ℂ) (ζ : k),
    e ζ = expPiI (1 / r ^ 2) → 8 ∣ r → r ≠ 0 → ∀ y : BoundedCoordinatePair (Fin g) r → k,
      MeetsEveryFourTorsionCoset (y · ≠ 0) →
      SatisfiesThetaRelations2 ζ (D (g + r)) ⊤ y → HasComplexThetaRealization e y := by
  obtain ⟨A, combinedOffset, hA⟩ := linearIndependent_card_bound
  obtain ⟨B, modelInst, hB⟩ := UniformCoordinateBounds.exists_computable_growth_majorant combinedOffset
  have q := UniformCoordinateBounds.computable_monotone_id2.mul UniformCoordinateBounds.computable_monotone_id2
  refine ⟨_, ((q.add (UniformCoordinateBounds.computable_monotone_const2 2)).mul
    (((modelInst.to_computable_monotone.mul (q.add (UniformCoordinateBounds.computable_monotone_const2 3))).pow
    (q.add (UniformCoordinateBounds.computable_monotone_const2 1))).add
    (UniformCoordinateBounds.computable_monotone_const2 1))).1, fun g r k _ e ζ zCoord d z y p h => ?_⟩
  obtain ⟨Ω, c, s, c₀, t⟩ :=
    mem_cone_of_relations_and_support d z (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (fun L => by
    obtain ⟨Q, q₀, q₁, q⟩ :=
      exists_relation_of_dimension_bound (fun u : thetaCone g r => u.1) (hA g r ((by
        norm_num : 2 ∣ 8).trans d) z) L
    refine ⟨Q, q₀, q₁.trans ?_, fun v k => q ⟨v, k⟩⟩
    have : finrank ℂ (ScalarSymmetricCoords g) ≤ (g + r) * (g + r) + 1 := by
      have := Fintype.card_le_of_surjective _ (Sym2.mk_surjective (α := Fin g))
      simp only [finrank_prod, finrank_self, finrank_pi, Fintype.card_prod,
        Fintype.card_fin] at this ⊢
      nlinarith
    have b := hB _ _ (le_refl (g + r))
    refine Nat.mul_le_mul (by omega) (Nat.succ_le_succ ((Nat.pow_le_pow_left (Nat.le_succ_of_le
      (Nat.mul_le_mul b (by omega))) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) this))))
    (fun b => (p b).imp fun b' k => ⟨k.1, (map_ne_zero e).2 k.2⟩) (zCoord ▸ theta_relations_map_to_complex e h)
  refine ⟨c⁻¹, Ω, inv_ne_zero c₀, s, fun b => ?_⟩
  rw [congrFun t b, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ c₀, thetaValueVector]

end ArithBounds.CoordinateBoundParameters.oddChar.Cone

end

end

section
open Module Matrix
noncomputable section
namespace ArithBounds.CoordinateBoundParameters.oddChar

variable {k k' : Type} [Field k] [Field k'] {g r D : ℕ} {N : ℕ∞} {ζ : k}
section

theorem linear_implication_base_change_iff {κ I : Type} [Fintype κ] (φ : k →+* k') (P : I → Prop) (R : κ → I →
    k) (w : κ → k') :
    (∀ x : κ → k', (∀ i, P i → ∑ m, x m * φ (R m i) = 0) → ∑ m, x m * w m = 0) ↔
      ∀ x : κ → k, (∀ i, P i → ∑ m, x m * R m i = 0) → ∑ m, φ (x m) * w m = 0 := by
  classical
  refine ⟨fun h x a => h _ fun i p => ?_, fun h x a => ?_⟩
  · simpa only [map_sum, map_mul, map_zero] using congrArg φ (a i p)
  let _ := φ.toAlgebra
  let b := Basis.ofVectorSpace k k'
  let s := Finset.univ.biUnion fun m => (b.repr (x m)).support
  have e (m) : x m = ∑ j ∈ s, φ (b.repr (x m) j) * b j := by
    conv_lhs => rw [← b.linearCombination_repr (x m), Finsupp.linearCombination_apply,
      Finsupp.sum_of_support_subset _ (s := s)
        (Finset.subset_biUnion_of_mem (fun m => (b.repr (x m)).support) (Finset.mem_univ m))
        (fun i a => a • b i)
        (fun _ _ => zero_smul _ _)]
    rfl
  have z (j) : ∑ m, φ (b.repr (x m) j) * w m = 0 := h _ fun i p => by
    have := congrArg (fun u => b.repr u j) (a i p)
    simp only [map_sum, map_zero, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_zero,
      Pi.zero_apply] at this
    rw [← this]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_comm (x m), show φ (R m i) * x m = R m i • x m from rfl, map_smul, Finsupp.smul_apply,
      smul_eq_mul, mul_comm]
  rw [Finset.sum_congr rfl fun m _ => by rw [e m, Finset.sum_mul], Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← mul_zero (b j), ← z j, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => by ring

end

theorem exists_computable_recognition_bound :
    ∃ D : ℕ → ℕ, Computable D ∧ ∀ (g r : ℕ) (k : Type) [Field k] (e : k →+* ℂ) (ζ : k),
    e ζ = expPiI (1 / r ^ 2) → 8 ∣ r → r ≠ 0 → ∀ y : BoundedCoordinatePair (Fin g) r → k,
      MeetsEveryFourTorsionCoset (y · ≠ 0) →
      SatisfiesThetaRelations2 ζ (D (g + r)) ⊤ y → HasComplexThetaRealization e y :=
        Cone.exists_computable_cone_degree

end ArithBounds.CoordinateBoundParameters.oddChar

end

end

end
