/- Reading edition
Reduces bounding Galois-fixed torsion of an abelian variety to theta systems, using
fixing-subgroup index bounds, symplectic coordinate flattening, and splitting by proper
idempotent projections to lower the dimension.
-/

import P.ExplicitBounds.P.PeriodModelTransportAndInertia
import P.Periods.G.GaloisRepresentationOnThetaSections
import P.Periods.S.SymplecticRestrictionOfPeriodLattices

section

open ArithBounds ArithBounds.AbelianVariety2 ArithBounds.IsArithmeticSubgroup ArithBounds.Embedding6 ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix Module

variable {K M : AlgebraicIntermediateField} [NumberField K] [NumberField M] {e : RationalAlgebraicClosure →+* ℂ} {ε : ℚ →
    RationalAlgebraicClosure} {g : ℕ}

theorem exists_eightfold_theta_embedding {A : AbelianVariety4 K} {X : AlgebraicThetaModel M e ε (Fin g)}
    {π : RationalCoordinatePair (Fin g) →+ AlgebraicPoints2 A} {n : Type}
    [Fintype n] [DecidableEq n] (h : Abelian2.IsCompatibleTorsionModel A X π) (q : n ≃ Abelian2.EightfoldIndex
      (Fin g)) :
    ∃ (W : Matrix n n ℂ) (φ : Fin 8 → RationalCoordinatePair n →ₗ[ℚ] _) (l : ℕ) (ψ : RationalCoordinatePair (Fin g) →ₗ[ℚ] _),
      Abelian2.IsCompatiblePeriodFamily X π W φ l ∧
      (∀ γ, Abelian2.FixesEightTorsionAndRoot A ε γ → Abelian2.HasLevelEightActionLift ε π φ γ) ∧
        (∀ i a, φ i (ψ a) = a ∨ φ i (ψ a) = 0) ∧ ∀ a, ψ a ∈ integerLattice2 _ → π a = 0 := by
  obtain ⟨m, m0, hm⟩ := h.ker.2
  obtain ⟨T, l, z, i₀, sl⟩ := Abelian2.exists_eightfold_change_with_factor h.ker.1 m0 hm
  obtain ⟨W, w, lin⟩ : ∃ W, IsPeriodMatrix W ∧ IsPeriodCompatible W (blockDiagonal' fun _ : Fin 8 =>
    X.Ω) T := by
    obtain ⟨T', e₁, e₂⟩ := exists_real_symplectic_extension2 z.sp
    obtain ⟨-, s, w₂⟩ :=
      symplectic_period_block_factorization (siegel_block_diagonal fun _ : Fin 8 =>
      X.thetaRelation.sg) (T₀ := T'.toLinearMap) e₂
    exact ⟨_, s, _, fun a => (e₁ a ▸ w₂ (rationalToRealPair a) :)⟩
  have rr : ∀ a, reindexRatPair q.symm (reindexRatPair q a) = a := reindex_rat_pair_symm q.symm
  let φ (i : Fin 8) := (rationalBlockProjection i ∘ₗ T.toLinearMap) ∘ₗ reindexRatPair q.symm
  have pi : ∀ i a, φ i (reindexRatPair q (T.symm a)) = rationalBlockProjection i a := fun i a => by
    simp only [φ, LinearMap.comp_apply, rr, LinearEquiv.coe_coe, T.apply_symm_apply]
  have low : ∀ a, (∀ i, π (φ i a) = 0) → a ∈ integerLattice2 _ := fun a o => by
    simpa only [reindex_rat_pair_symm] using reindex_rat_pair_mem_lattice q
      (z.low (reindexRatPair q.symm a) o)
  have up : ∀ a ∈ integerLattice2 _, ∀ i, π (l • φ i a) = 0 :=
    fun a k i => z.up _ (reindex_rat_pair_mem_lattice q.symm k) i
  have l1 : IsPeriodCompatible (W.submatrix q q) W (reindexRatPair q.symm) := by
    simpa using Abelian2.period_linear_reindex q.symm (W.submatrix q q)
  have iso : PeriodCompatiblePairingFamily (W.submatrix q q) X.Ω φ l :=
    ⟨fun i => period_compatible_comp2 l1 (period_compatible_comp2 lin (period_compatible_block_projection i)),
    fun a b => ((symplectic_eq_sum_blocks _ _).symm.trans (z.sp _ _)).trans
      (symplectic_reindex_rat_pair q.symm a b), z.ne,
    fun i a k => h.ker.1 (up a k i)⟩
  refine ⟨W.submatrix q q, φ, l, reindexRatPair q ∘ₗ T.symm.toLinearMap ∘ₗ blockInclusion
    (m := fun _ : Fin 8 => Fin g) i₀,
    ⟨h, siegel_reindex2 q w, iso, fun x => ⟨_, fun i => pi i (assembleRationalBlocks x)⟩, low, up⟩,
      fun γ f => ⟨f, ?_⟩,
    fun i a => ?_, fun a o => sl a ?_⟩
  · obtain ⟨c, c0, k⟩ := z.conjugate_action_level_eight h f
    refine ⟨c, c0, fun N U d u =>
      ⟨reindexRatPair q ∘ₗ T.symm.toLinearMap ∘ₗ blockDiagonalMap (fun _ : Fin 8 => U) ∘ₗ
      T.toLinearMap ∘ₗ reindexRatPair q.symm, fun i a => ?_, fun a o => ?_⟩⟩
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, pi, block_projection_diagonal_map]
      rfl
    · have := reindex_rat_pair_mem_lattice q (k N U d u (reindexRatPair q.symm a) (by
        rw [← map_nsmul]; exact reindex_rat_pair_mem_lattice q.symm o))
      rwa [map_sub, reindex_rat_pair_symm] at this
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, pi, block_projection_inclusion, Pi.single_apply]
    exact ite_eq_or_eq _ _ _
  · simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, rr] using reindex_rat_pair_mem_lattice q.symm o

theorem exists_theta_system_fixing_invariants (Y : AlgebraicThetaModel K e ε (Fin g)) :
    ∃ X : GaloisThetaSystem g 1 (pointwiseFixingSubgroup2 (e '' K)),
    X.lattice = integerLattice2 _ ∧ ∀ a : RationalCoordinatePair (Fin g), (∀ γ, Y.Φ γ a = a) →
      (a : RationalCoordinatePair (Fin g) ⧸ X.lattice) ∈ X.fixedPoints2 := by
  choose s hs using fun σ : pointwiseFixingSubgroup2 (e '' K) =>
    exists_fixing_group_elem_of_complex_aut e (K := K) fun z hz => σ.2 _ ⟨z, hz, rfl⟩
  let res : pointwiseFixingSubgroup2 (e '' K) →* absoluteFixingGroup K :=
    .mk' s fun σ τ => Subtype.ext (RingEquiv.ext fun z =>
    e.injective ((hs _ z).symm.trans ((congrArg σ.1 (hs τ z)).trans (hs σ _))))
  have law (σ) {N : ℕ} (N₀ : N ≠ 0) : ∃ U, respectsThetaAndPairingOnTorsion ε Y.θ (s σ).1 (N * (2 * N)) U ∧ ∀ a a',
    N • a ∈ integerLattice2 _ →
      MapsDivided (Y.Φ (s σ)) (2 * N) a a' → N • U a ∈ integerLattice2 _ ∧ ∃ l ∈ integerLattice2 _,
        a' = U a + (2 * N) • l := by
    obtain ⟨U, h₁, h₂⟩ := Y.thetaData2.law (s σ) (N * (2 * N)) (by positivity)
    have div (a : RationalCoordinatePair (Fin g)) : (2 * N) • ((2 * N : ℕ) : ℚ)⁻¹ • a = a := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (by positivity)]
    exact ⟨U, h₁, fun a a' ha h => ⟨map_nsmul U N a ▸ h₁.1 _ ha, _,
      QuotientAddGroup.eq_iff_sub_mem.1
      (h.symm.trans (h₂ _ (by rwa [mul_smul, div]))), by
        rw [smul_sub, ← map_nsmul, div, div, add_sub_cancel]⟩⟩
  have c₀ : Y.c ≠ 0 := (exists_nonzero_half_theta_translate Y.thetaRelation 0).elim fun _ => left_ne_zero_of_mul
  let F (a : RealCoordinatePair (Fin g)) := Y.c⁻¹ * theta7 Y.Ω ((2 : ℝ) • a)
  have value (a) : F (rationalToRealPair a) = e (Y.θ (2 • a)) := by
    rw [← inv_mul_cancel_left₀ c₀ (e _), ← Y.thetaRelation.hFourier, real_pair_cast_nsmul]
    rfl
  have form : IsPeriodicThetaForm Y.Ω (integerLattice2 _) (2 ^ 2) F := by
    obtain ⟨f, hf, h⟩ := Y.thetaRelation.sg.theta_is_theta_form
    refine ⟨⟨fun z => Y.c⁻¹ * f ((2 : ℂ) • z), by fun_prop, fun a => ?_⟩,
      fun l hl => funext fun a => ?_⟩
    · simp only [F, h, Prod.smul_fst, complexify_vector_smul, period_map_smul, smul_dotProduct,
        dotProduct_smul, smul_eq_mul]
      rw [mul_left_comm]
      congr 2
      push_cast
      ring
    obtain ⟨m, hm⟩ := mem_lattice_iff_real_int_pair.1 hl
    have := congrFun (theta_translate_double_lattice Y.thetaRelation.sg m) ((2 : ℝ) • a)
    simp only [F, twisted_translate, hm, smul_add, symplectic_smul_left,
      symplectic_smul_right] at this ⊢
    rw [← this, mul_left_comm]
    congr 3
    push_cast
    ring
  refine ⟨⟨Y.Ω, integerLattice2 _, Y.Φ.comp res, Y.thetaRelation.sg, one_ne_zero, le_rfl, fun l hl =>
    nsmul_mem hl 1, fun σ a b => ?_,
    fun σ => ⟨2, two_ne_zero, F, fun z => ?_, F, form, form, fun a => ?_⟩⟩, rfl, fun a h σ => h _⟩
  · obtain ⟨m, m₀, hm⟩ := exists_nsmul_mem_lattice a
    obtain ⟨n, n₀, hn⟩ := exists_nsmul_mem_lattice b
    replace hm := smul_mem_lattice_of_dvd (dvd_mul_right m n) hm
    replace hn := smul_mem_lattice_of_dvd (dvd_mul_left n m) hn
    obtain ⟨U, act, h⟩ := law σ (mul_ne_zero m₀ n₀)
    refine ⟨2 * (m * n), by positivity, fun a' b' ha hb => ?_⟩
    obtain ⟨ua, l, hl, rfl⟩ := h _ _ hm ha
    obtain ⟨ub, l', hl', rfl⟩ := h _ _ hn hb
    obtain ⟨x, hx⟩ := integral_pairing_of_mem_lattice hl ub
    obtain ⟨y, hy⟩ := integral_pairing_of_mem_lattice ua hl'
    obtain ⟨z, hz⟩ := integral_pairing_of_mem_lattice hl hl'
    rw [← Y.thetaRelation.ex, hs, (act.2 a (smul_mem_lattice_of_dvd (dvd_mul_right _ _) hm)).2 b
      (smul_mem_lattice_of_dvd (dvd_mul_right _ _) hn), Y.thetaRelation.ex]
    generalize m * n = N at hx hy
    refine (exp_pi_i_eq_of_add_two_int (x + y + 2 * N ^ 2 * z) ?_).symm
    simp only [rationalSymplecticPairing, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul] at hx hy hz ⊢
    norm_cast
    simp only [nsmul_eq_mul] at hx hy ⊢
    push_cast
    linear_combination 2 * hx + 2 * hy + 4 * N ^ 2 * hz
  · obtain ⟨b, hb⟩ := exists_nonzero_half_theta_translate Y.thetaRelation 0
    obtain ⟨a, ha⟩ := exists_nsmul_eq_rational_pair two_ne_zero (boundedToRationalPair b)
    exact hb (by rw [ha]; simp [algebraicThetaTranslate2,
      (map_eq_zero e).1 ((value a).symm.trans (congrFun z _)), -nsmul_eq_mul])
  obtain ⟨N, N₀, hN⟩ := exists_nsmul_mem_lattice a
  obtain ⟨U, act, h⟩ := law σ N₀
  refine ⟨2 * N, by positivity, fun a' ha => ?_⟩
  obtain ⟨ua, l, hl, rfl⟩ := h _ _ hN ha
  obtain ⟨x, hx⟩ := integral_pairing_of_mem_lattice hl ua
  rw [value, hs,
    (act.2 _ (smul_mem_lattice_of_dvd (dvd_mul_right _ _)
    (smul_comm 2 N a ▸ nsmul_mem hN 2))).1, map_nsmul, ← value,
    ← congrFun (form.2 _ (nsmul_mem hl (2 * N))) (rationalToRealPair (U a)), twisted_translate,
      real_pair_cast_add, exp_pi_i_eq_of_add_two_int (t := 0) (4 * x), exp_pi_i_zero,
    one_mul]
  replace hx := (symplectic_real_pair_cast _ _).trans (congrArg _ hx)
  rw [real_pair_cast_nsmul, symplectic_smul_right] at hx
  rw [real_pair_cast_nsmul, symplectic_smul_left]
  norm_cast
  push_cast at hx ⊢
  linear_combination 8 * hx

theorem fixingSubgroup_index_pos_le_finrank :
    (pointwiseFixingSubgroup2 (e '' K)).index ≠ 0 ∧ (pointwiseFixingSubgroup2 (e '' K)).index ≤ Module.finrank ℚ K := by
  have inj : Function.Injective fun q : RingAut ℂ ⧸ pointwiseFixingSubgroup2 (e '' K) =>
      (q.out : ℂ →+* ℂ).comp (e.comp (algebraMap K RationalAlgebraicClosure)) := fun q q' h => by
    rw [← q.out_eq, ← q'.out_eq]
    refine QuotientGroup.eq.2 ?_
    rintro _ ⟨z, hz, rfl⟩
    exact q.out.symm_apply_eq.2 (RingHom.congr_fun h ⟨z, hz⟩).symm
  have := Finite.of_injective _ inj
  exact ⟨Subgroup.index_ne_zero_of_finite, (Nat.card_le_card_of_injective _ inj).trans_eq
    (Nat.card_eq_fintype_card.trans (NumberField.Embeddings.card K ℂ))⟩

theorem torsion_reduction_to_theta_systems : HasComputableTorsionCover := by
  refine ⟨fun t => (8 ^ (2 * t)).factorial * (t * 16), by fun_prop, fun t K _ A ht => ?_⟩
  have : Algebra.IsAlgebraic ℚ RationalAlgebraicClosure := AlgebraicClosure.isAlgebraic ℚ
  let e := (IsAlgClosed.lift : RationalAlgebraicClosure →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨ε, hε⟩ := oddChar.exists_algebraic_exp_pi_i_lift e
  obtain ⟨_, _, X, π, k⟩ :=
    Abelian2.exists_compatible_torsion_model (g := dimension6 A) (Abelian2.toVariety4 A) hε rfl
  obtain ⟨W, φ, l, ψ, z, lift, factor, inj⟩ := exists_eightfold_theta_embedding (n := Fin (8 * dimension6 A)) k
    (Fintype.equivOfCardEq (by simp))
  obtain ⟨K₁, _, le₁, hζ, hSecondRow, -⟩ :=
    TorsionTower.exists_bounded_extension_root_of_unity (K := K) (ζ := ε (1 / 8)) (N := 16) (by norm_num)
    (e.injective (by
      rw [map_pow, hε, map_one, expPiI, ← Complex.exp_nat_mul]
      exact (congrArg _ (by push_cast; ring)).trans Complex.exp_two_pi_mul_I))
  have hAuxBound : (8 : ℕ) ≠ 0 := by norm_num
  have fin := finite_geometric_torsion2 geometric_division_and_torsion
    (Abelian2.toVariety4 A) hAuxBound
  obtain ⟨L, _, le₂, logGap, fix⟩ := TorsionTower.exists_torsion_field_of_bounded_degree
    ((DistribMulAction.toAddMonoidEnd (absoluteFixingGroup K) (AlgebraicPoints2 (Abelian2.toVariety4 A))).comp
      (transfer15 le₁)) fin
    ((geometric_division_and_torsion _ (Abelian2.toVariety4 A) _ hAuxBound).2.le.trans
      (Nat.pow_le_pow_right hAuxBound.bot_lt
      (Nat.mul_le_mul_left 2 (le_self_add.trans ht))))
        ((exists_finite_fixer_of_finite_set fin).imp fun S k γ => k (transfer15 le₁ γ))
  obtain ⟨Y, -, hY, -⟩ :=
    z.exists_restricted_galois_action (le₁.trans le₂) fun γ => lift _ ⟨(fix (transfer15 le₂ γ)).1 γ.2, γ.2 _ (le₂ hζ)⟩
  obtain ⟨Z, localShiftPoint, hDataZ⟩ := exists_theta_system_fixing_invariants Y
  choose! a ha using k.hSurj28
  refine ⟨_, Z, fixingSubgroup_index_pos_le_finrank.1, fixingSubgroup_index_pos_le_finrank.2.trans (logGap.trans (Nat.mul_le_mul_left _ (hSecondRow.trans
    (Nat.mul_le_mul_right _ (le_add_self.trans ht))))), Set.encard_le_encard_of_injOn (f := fun P =>
      ψ (a P))
      (fun P hP => hDataZ _ fun γ => hY γ _ _ fun i => ?_) fun P hP Q hQ h => ?_⟩
  · rcases factor i (a P) with h | h <;> rw [h]
    exacts [by rw [ha P hP.1]; exact hP.2 _, by rw [map_zero, smul_zero]]
  rw [QuotientAddGroup.eq_iff_sub_mem, localShiftPoint, ← map_sub] at h
  replace h := inj _ h
  rwa [map_sub, sub_eq_zero, ha P hP.1, ha Q hQ.1] at h

end Reduction24

end

section

open ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix

variable {g h k : ℕ} {Γ : Subgroup (RingAut ℂ)}

theorem GaloisThetaSystem.exists_galois_section_pair (X : GaloisThetaSystem g k Γ) {W : Matrix (Fin h) (Fin h) ℂ}
    (hW : IsPeriodMatrix W) {ι : Type} [Fintype ι]
    {φ : ι → RationalCoordinatePair (Fin h) →ₗ[ℚ] RationalCoordinatePair (Fin g)} (linear : ∀ i,
      ∃ N : Matrix (Fin g) (Fin h) ℂ, ∀ a,
      periodMap X.Ω (rationalToRealPair (φ i a)) = N *ᵥ periodMap W (rationalToRealPair a))
        (isometry : ∀ a b, ∑ i, rationalSymplecticPairing (φ i a) (φ i b) = rationalSymplecticPairing a b)
    {L : AddSubgroup (RationalCoordinatePair (Fin h))} {l : ℕ} (l₀ : l ≠ 0) (up : ∀ a ∈ L, ∀ i,
      l • φ i a ∈ X.lattice) (σ : Γ)
    {u : AddMonoid.End (RationalCoordinatePair (Fin h) ⧸ L)} (hAux16 : ∀ a a' : RationalCoordinatePair (Fin h), u a = a' →
      ∀ i,
      X.action σ (l • φ i a : RationalCoordinatePair (Fin g)) = (l • φ i a' : RationalCoordinatePair (Fin g))) :
    (∀ a b, ∃ n ≠ 0, ∀ a' b', MapsDivided u n a a' → MapsDivided u n b b' →
      σ.1 (expPiI (rationalSymplecticPairing a b : ℚ)) = expPiI (rationalSymplecticPairing a' b' : ℚ)) ∧
      ∃ r ≠ 0, ∃ F ≠ 0, ∃ F', IsPeriodicThetaForm W L (r ^ 2) F ∧ IsPeriodicThetaForm W L (r ^ 2) F' ∧
        GaloisCompatible σ.1 u F F' := by
  have power (f : ι → ℂ) : expPiI (∑ i, f i) = ∏ i, expPiI (f i) := by
    rw [expPiI, Finset.mul_sum, Complex.exp_sum]
    rfl
  have move_agreeOn (n : ι → ℕ) (n₀ : ∀ i, n i ≠ 0) (s : ℕ) {a a'} (m : MapsDivided u ((∏ i, n i) * l) a a')
    (i) :
      MapsDivided (X.action σ) (n i) (s • φ i a) (s • φ i a') := by
    have z := Finset.prod_ne_zero_iff.2 fun i (_ : i ∈ Finset.univ) => n₀ i
    refine MapsDivided.of_dvd3 z (Finset.dvd_prod_of_mem n (Finset.mem_univ i)) ?_
    have e (x) : ((∏ i, n i : ℕ) : ℚ)⁻¹ • s • φ i x = s • l • φ i
      ((((∏ i, n i) * l : ℕ) : ℚ)⁻¹ • x) := by
      rw [smul_comm, map_smul, ← Nat.cast_smul_eq_nsmul ℚ l, smul_smul (l : ℚ), Nat.cast_mul,
        _root_.mul_inv_rev,
        mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 l₀)]
    rw [MapsDivided, e, e, QuotientAddGroup.mk_nsmul, map_nsmul, hAux16 _ _ m,
      QuotientAddGroup.mk_nsmul _ _ s]
  refine ⟨fun a b => ?_, ?_⟩
  · choose n n₀ hn using fun i => X.pairing σ (φ i a) (φ i b)
    refine ⟨(∏ i, n i) * l, mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => n₀ i) l₀,
      fun a' b' ha hb => ?_⟩
    rw [← isometry, ← isometry a', Rat.cast_sum, Rat.cast_sum, power, power, map_prod]
    exact Finset.prod_congr rfl fun i _ => hn i _ _ (by simpa using move_agreeOn n n₀ 1 ha i) (by
      simpa using move_agreeOn n n₀ 1 hb i)
  obtain ⟨r, r₀, F, F₀, F', hF, hF', c⟩ := X.conjugate σ
  obtain ⟨t, ht⟩ := not_forall.1 (mt (eq_zero_of_vanishing_rational X.isPeriodMatrix hF.1) F₀)
  obtain ⟨m, m₀, hm⟩ : ∃ m : ℕ, m ≠ 0 ∧ m • t ∈ X.lattice :=
    (exists_nsmul_mem_lattice t).elim fun m hm =>
    ⟨k * m, mul_ne_zero X.ne_zero hm.1, mul_smul k m t ▸ X.exponent _ hm.2⟩
  obtain ⟨t', move⟩ := X.exists_galois_label_image σ (mul_ne_zero two_ne_zero m₀) t
  have hm' : m • t' ∈ X.lattice := by
    have := MapsDivided.of_dvd3 (mul_ne_zero two_ne_zero m₀) (one_dvd _) move
    simp only [MapsDivided, Nat.cast_one, inv_one, one_smul] at this
    rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul] at hm ⊢
    rw [← this, ← map_nsmul, hm, map_zero]
  choose T hT using fun i => exists_continuous_real_extension2 ((m * l) • φ i)
  choose A hA using linear
  have s (x y) :
    ∑ i, (r ^ 2 : ℕ) * symplecticPairing3 (T i x) (T i y) = ((r * (m * l)) ^ 2 : ℕ) * symplecticPairing3 x
    y :=
    denseRange_real_pair_cast.induction_on₂ (p := fun x y => ∑ i,
      (r ^ 2 : ℕ) * symplecticPairing3 (T i x) (T i y) = ((r * (m * l)) ^ 2 : ℕ) * symplecticPairing3 x y)
      (isClosed_eq (by unfold symplecticPairing3; fun_prop) (by
        unfold symplecticPairing3; fun_prop)) (fun a b => by
        simp only [hT, symplectic_real_pair_cast]
        rw [← isometry, Rat.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [rat_symplectic_eq_linear_map, LinearMap.smul_apply, map_nsmul]
        simp only [nsmul_eq_mul]
        push_cast
        ring) x y
  have form {G x} (hG : IsPeriodicThetaForm X.Ω X.lattice (r ^ 2) G) (hx : m • x ∈ X.lattice) :
      IsPeriodicThetaForm W L ((r * (m * l)) ^ 2) fun a => ∏ i,
        twisted_translate (r ^ 2 : ℕ) (rationalToRealPair x) G (T i a) := by
    have small := IsPeriodicThetaForm.translatedTheta (L := X.lattice.map (nsmulAddMonoidHom m)) (t := x) X.isPeriodMatrix
      ⟨hG.1, fun _ ⟨y, hy, e⟩ => e ▸ hG.2 _ (nsmul_mem hy m)⟩ fun _ ⟨y, hy, e⟩ => by
        obtain ⟨z, hz⟩ := symplectic_pairing_integral2 (X.le hx) (X.le hy)
        refine ⟨(r ^ 2 : ℕ) * z, ?_⟩
        simp only [← e, Int.cast_mul, Int.cast_natCast, ← hz, rat_symplectic_eq_linear_map,
          nsmulAddMonoidHom_apply, map_nsmul,
          LinearMap.smul_apply]
    refine ⟨IsThetaForm.abelianProd hW (l := fun _ => (r ^ 2 : ℕ)) (fun _ => X.isPeriodMatrix) (fun _ =>
      small.1) (fun i => (T i).toLinearMap)
      (fun i => (m * l) • A i) (fun i x => denseRange_real_pair_cast.induction_on (p := fun x =>
        periodMap X.Ω (T i x) =
        ((m * l) • A i) *ᵥ periodMap W x) x (isClosed_eq (by
          unfold periodMap complexifyVector; fun_prop) (by
            unfold periodMap complexifyVector; fun_prop))
          fun a => ?_) s, fun w hw => funext fun x => ?_⟩
    · obtain ⟨P, hP⟩ := X.isPeriodMatrix.exists_period_map_equiv
      rw [hT, smul_mulVec, ← hA, ← hP, ← map_nsmul]
      exact congrArg P (map_nsmul (AddMonoidHom.mk' rationalToRealPair real_pair_cast_add) _ _)
    rw [twisted_translate, ← Complex.ofReal_mul, ← s, Complex.ofReal_sum, power,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_add, hT, Complex.ofReal_mul]
    exact congrFun (small.2 _ ⟨_, up w hw i, (mul_smul m l _).symm⟩) _
  refine ⟨_, mul_ne_zero r₀ (mul_ne_zero m₀ l₀), _, Function.ne_iff.2 ⟨0,
    Finset.prod_ne_zero_iff.2 fun i _ =>
    mul_ne_zero (exp_pi_i_ne_zero _) (by rwa [map_zero, zero_add])⟩, _, form hF hm, form hF' hm',
      fun a => ?_⟩
  choose n n₀ hn using fun i => translate_conj hF' c m₀ hm move ((m * l) • φ i a)
  refine ⟨(∏ i, n i) * l, mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => n₀ i) l₀, fun a' ha =>
    ?_⟩
  simp only [map_prod, hT]
  exact Finset.prod_congr rfl fun i _ => hn i _ (move_agreeOn n n₀ _ ha i)

end Reduction24

end

section

open ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix

variable {g : ℕ}

private def sumArrowEquivRationalPair (g : ℕ) : (Fin g ⊕ Fin g → ℚ) ≃ₗ[ℚ] RationalCoordinatePair (Fin g) :=
  LinearEquiv.sumArrowLequivProdArrow _ _ ℚ ℚ

private theorem periodVector_flattenFinEquiv (Ω : Matrix (Fin g) (Fin g) ℂ) (x) :
    periodMap Ω (rationalToRealPair (sumArrowEquivRationalPair g x)) = periodMatrix Ω *ᵥ ((↑) ∘ x) := by
  rw [fromCols_mulVec, one_mulVec]
  rfl

private theorem symplecticForm_flattenFinEquiv (x y) :
    rationalSymplecticPairing (sumArrowEquivRationalPair g x) (sumArrowEquivRationalPair g y) = x ⬝ᵥ -J (Fin g) ℚ *ᵥ y := by
  rw [neg_mulVec, J, fromBlocks_mulVec]
  simp [sumArrowEquivRationalPair, rationalSymplecticPairing, dotProduct, neg_mulVec, sub_eq_add_neg, add_comm]

private theorem flattenFinEquiv_mem_lattice_iff {x} : sumArrowEquivRationalPair g x ∈ integerLattice2 _ ↔ ∃ m : _ → ℤ, x = (↑) ∘ m := by
  simp only [funext_iff, Function.comp_apply, ← Classical.skolem (p := fun i (z : ℤ) => x i = z)]
  simp [integerLattice2, sumArrowEquivRationalPair, AddSubgroup.mem_prod, AddSubgroup.mem_pi,
    AddSubgroup.mem_zmultiples_iff, eq_comm]

theorem exists_dimension_reduction_of_idempotent {Ω N : Matrix (Fin g) (Fin g) ℂ} (hPeriod12 : IsPeriodMatrix Ω)
    {p : RationalCoordinatePair (Fin g) →ₗ[ℚ] RationalCoordinatePair (Fin g)}
    (linear : ∀ a, periodMap Ω (rationalToRealPair (p a)) = N *ᵥ periodMap Ω (rationalToRealPair a))
      (idempotent : ∀ a, p (p a) = p a) (proper : p ≠ .id)
    {d : ℕ} (d₀ : d ≠ 0) (integral : ∀ l ∈ integerLattice2 _, d • p l ∈ integerLattice2 _) :
    ∃ h < g, ∃ (W : Matrix (Fin h) (Fin h) ℂ) (M : Matrix (Fin g) (Fin h) ℂ)
      (φ : RationalCoordinatePair (Fin h) →ₗ[ℚ] RationalCoordinatePair (Fin g))
      (ψ : RationalCoordinatePair (Fin g) →ₗ[ℚ] RationalCoordinatePair (Fin h)), IsPeriodMatrix W ∧
        (∀ a, periodMap Ω (rationalToRealPair (φ a)) = M *ᵥ periodMap W (rationalToRealPair a)) ∧
      (∀ a b, rationalSymplecticPairing (φ a) (φ b) = rationalSymplecticPairing a b) ∧ (∀ a, φ (ψ a) = p a) ∧
        (∀ a, ψ (φ a) = a) ∧ ∀ a, φ a ∈ integerLattice2 _ → a ∈ integerLattice2 _ := by
  have cast {α β : Type} [Fintype β] (X : Matrix α β ℚ) (x : β → ℚ) :
      ((↑) : ℚ → ℂ) ∘ (X *ᵥ x) = X.map (↑) *ᵥ ((↑) ∘ x) := by
    ext; simp [mulVec, dotProduct]
  obtain ⟨E, hE⟩ : ∃ E : Matrix _ _ ℚ, ∀ x, sumArrowEquivRationalPair g (E *ᵥ x) = p (sumArrowEquivRationalPair g x) :=
    ⟨LinearMap.toMatrix' ((sumArrowEquivRationalPair g).symm.conj p), fun x => by simp [LinearEquiv.conj_apply]⟩
  choose m hm using fun i => (flattenFinEquiv_mem_lattice_iff (x := d • E *ᵥ ((↑) ∘ (Pi.single i 1 : _ → ℤ)))).1 (by
    rw [map_nsmul, hE]; exact integral _ (flattenFinEquiv_mem_lattice_iff.2 ⟨_, rfl⟩))
  have he : (of fun a b => m b a).map (↑) = (d : ℚ) • E := by
    ext a b
    simpa [mulVec, dotProduct, Pi.single_apply] using (congrFun (hm b) a).symm
  generalize (of fun a b => m b a) = e at he
  have symUnitMatrix : E * E = E := ext_iff_mulVec.2 fun x => (sumArrowEquivRationalPair g).injective (by
    rw [← mulVec_mulVec, hE, hE, idempotent])
  obtain ⟨h, le, W, M, Φ, Ψ, hW, period, form, range, inv, int⟩ :=
    exists_symplectic_basis_of_idempotent (Rat.castHom ℂ)
    (N := N) (e := e) hPeriod12 (Int.natCast_ne_zero.2 d₀) (Matrix.map_injective (Int.cast_injective
      (α := ℚ)) (by
      change (Int.castRingHom ℚ).mapMatrix _ = (Int.castRingHom ℚ).mapMatrix _
      rw [map_mul, natCast_zsmul, map_nsmul, show (Int.castRingHom ℚ).mapMatrix e = _ from he,
        Matrix.smul_mul,
        Matrix.mul_smul, symUnitMatrix, Nat.cast_smul_eq_nsmul])) (by
      have : periodMatrix Ω * E.map ((↑) : ℚ → ℂ) = N * periodMatrix Ω := by
        ext a b
        have := linear (sumArrowEquivRationalPair g (Pi.single b 1))
        rw [← hE, periodVector_flattenFinEquiv, periodVector_flattenFinEquiv, cast, mulVec_mulVec, mulVec_mulVec,
          show ((↑) : ℚ → ℂ) ∘ Pi.single b 1 =
          Pi.single b 1 by
            ext; simp [Pi.single_apply, apply_ite], mulVec_single_one, mulVec_single_one] at this
        exact congrFun this a
      rw [← this, ← Matrix.mul_smul]
      congr 1
      ext a b
      simpa using congrArg ((↑) : ℚ → ℂ) (congrFun₂ he a b))
  replace range : Φ * Ψ = E :=
    smul_right_injective _ (Nat.cast_ne_zero (R := ℚ).2 d₀) (range.trans he)
  refine ⟨h, le.lt_of_ne ?_, W, M, sumArrowEquivRationalPair g ∘ₗ Φ.mulVecLin ∘ₗ (sumArrowEquivRationalPair h).symm,
    sumArrowEquivRationalPair h ∘ₗ Ψ.mulVecLin ∘ₗ (sumArrowEquivRationalPair g).symm, hW, (sumArrowEquivRationalPair h).surjective.forall.2 fun x => ?_,
    (sumArrowEquivRationalPair h).surjective.forall₂.2 fun x y => ?_, (sumArrowEquivRationalPair g).surjective.forall.2 fun x => by
      simp [range, hE],
    fun a => by simp [inv], (sumArrowEquivRationalPair h).surjective.forall.2 fun x hx => ?_⟩
  · rintro rfl
    refine proper (LinearMap.ext ((sumArrowEquivRationalPair h).surjective.forall.2 fun x => ?_))
    rw [← hE, ← range, mul_eq_one_comm.1 inv, one_mulVec, LinearMap.id_apply]
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      mulVecLin_apply, periodVector_flattenFinEquiv,
      cast, mulVec_mulVec]
    exact congrArg (· *ᵥ _) period
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      mulVecLin_apply, symplecticForm_flattenFinEquiv]
    rw [← form, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]
  · obtain ⟨n, hn⟩ := (flattenFinEquiv_mem_lattice_iff (x := Φ *ᵥ x)).1 (by simpa using hx)
    exact flattenFinEquiv_mem_lattice_iff.2 (int x n hn)

theorem exists_restricted_action2 {G A B : Type} [Monoid G] [AddCommGroup A] [AddCommGroup B]
    (ρ : G →* AddMonoid.End B)
    {ι : A →+ B} (inj : Function.Injective ι) (hFixed67 : ∀ σ a, ∃ a', ι a' = ρ σ (ι a)) :
    ∃ ρ' : G →* AddMonoid.End A, ∀ σ a, ι (ρ' σ a) = ρ σ (ι a) := by
  choose u hu using hFixed67
  exact ⟨⟨⟨fun σ => AddMonoidHom.mk' (u σ) fun a b => inj (by simp only [map_add, hu]),
    AddMonoidHom.ext fun a => inj ((hu 1 a).trans (by rw [map_one]; rfl))⟩,
    fun σ τ => AddMonoidHom.ext fun a => inj ((hu _ a).trans (by
      rw [map_mul]; exact ((hu σ _).trans (congrArg _ (hu τ a))).symm))⟩, hu⟩

theorem projection_dimension_reduction : ReducesDimension := by
  intro g k c Γ X p c₀ hp
  obtain ⟨N, hN⟩ := hp.linear
  have integral (l) (hl : l ∈ integerLattice2 (Fin g)) : (c * k) • p l ∈ integerLattice2 _ := by
    rw [mul_smul, ← map_nsmul]
    exact X.le (hp.denominator _ (X.exponent l hl))
  obtain ⟨h, lt, W, M, φ, ψ, hW, linear, isometry, range, inv, int⟩ :=
    exists_dimension_reduction_of_idempotent X.isPeriodMatrix hN hp.idempotent hp.proper
      (mul_ne_zero c₀ X.ne_zero) integral
  have keep (a) : p (φ a) = φ a := by rw [← range, inv]
  let L := X.lattice.comap φ.toAddMonoidHom
  let ι := QuotientAddGroup.map L X.lattice φ.toAddMonoidHom le_rfl
  have hι (a : RationalCoordinatePair (Fin h)) : ι a = φ a := rfl
  have inj : Function.Injective ι :=
    (injective_iff_map_eq_zero ι).2 fun y => QuotientAddGroup.induction_on y fun a z =>
    (QuotientAddGroup.eq_zero_iff a).2 ((QuotientAddGroup.eq_zero_iff (φ a)).1 z)
  obtain ⟨u, hu⟩ := exists_restricted_action2 X.action inj fun σ y => QuotientAddGroup.induction_on y fun a =>
    (hp.hFixed67 σ (φ a)).elim fun a' e => ⟨ψ a', by rw [hι, hι, range, ← e, keep]⟩
  have law (σ) := X.exists_galois_section_pair hW (φ := fun _ : Unit => φ) (fun _ => ⟨M, linear⟩) (by
    simpa using isometry) (L := L)
    one_ne_zero (fun a ha _ => (one_smul ℕ (φ a)).symm ▸ ha) σ (u := u σ) fun a a' e _ => by
      rw [one_smul, one_smul, ← hι, ← hι, ← hu, e]
  refine ⟨h, lt, ⟨W, L, u, hW, mul_ne_zero (mul_ne_zero X.ne_zero X.ne_zero) c₀, fun a ha =>
    int a (X.le ha),
    fun l hl => ?_, fun σ => (law σ).1, fun σ => (law σ).2⟩,
      (Set.encard_le_encard ?_).trans (Set.encard_image_le ι _)⟩
  · change φ _ ∈ X.lattice
    rw [map_nsmul, mul_assoc, mul_comm k c, mul_smul]
    refine X.exponent _ (mem_lattice_of_integral_rat_symp fun m hm =>
      (rat_symp_integral_of_mem_lattice (int ((c * k) • ψ m) ?_) hl).imp fun z hz => ?_)
    · rw [map_nsmul, range]
      exact integral m hm
    · rw [← hz, ← isometry, map_nsmul, range, rat_symp_nsmul_left, hp.adjoint, keep, rat_symp_nsmul_right]
  · rintro y ⟨hy, a, rfl⟩
    exact ⟨ψ a, fun σ => inj (by rw [hu, hι, range, hy σ]), by rw [hι, range]⟩

end Reduction24

end
