/- Reading edition
Combines an eightfold period construction with computable degree and discriminant bounds
to transfer height estimates in the enlarged and fixed period settings.
-/

import P.ExplicitBounds.P.PeriodModelTransportAndInertia
import P.Periods.E.ExplicitArithmeticAndThetaBoundFunctions
import P.Periods.E.EffectivePeriodHeightTransferCriteria

section

open ArithBounds.ThetaUniformization ArithBounds.Embedding6 ArithBounds.CoordinateBoundParameters
open Matrix Module
noncomputable section
namespace ArithBounds.AbelianVariety2.Abelian2

variable {K M : AlgebraicIntermediateField} {A : AbelianVariety4 K} {e : RationalAlgebraicClosure →+* ℂ} {ε : ℚ →
    RationalAlgebraicClosure} {g : ℕ} {X : AlgebraicThetaModel M e ε (Fin g)}
  {π : RationalCoordinatePair (Fin g) →+ AlgebraicPoints2 A} {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n']
    [DecidableEq n']

theorem exists_eightfold_change_with_relation {L : AddSubgroup (RationalCoordinatePair n)}
    (h : L ≤ integerLattice2 n) {m : ℕ} (m0 : m ≠ 0)
    (k : ∀ a ∈ integerLattice2 n, m • a ∈ L) : ∃ T l, IsEightfoldSymplecticChange L T l ∧
      ∃ (i : _) (c : Fin 8 → ℤ), c i = 1 ∧ ∀ a ∈ integerLattice2 _, ∑ j,
        c j • rationalBlockProjection j (T a) ∈ L := by
  obtain ⟨A, s, a₁, a₂, e⟩ := exists_fourfold_scaled_orthogonal m0
  let σ : Fin 4 ⊕ Fin 4 ≃ Fin 8 := finSumFinEquiv
  let p : RationalCoordinatePair (EightfoldIndex n) →ₗ[ℚ] Fin 4 → RationalCoordinatePair n :=
    LinearMap.pi fun i => rationalBlockProjection (σ (.inl i))
  let q : RationalCoordinatePair (EightfoldIndex n) →ₗ[ℚ] Fin 4 → RationalCoordinatePair n :=
    LinearMap.pi fun i => rationalBlockProjection (σ (.inr i))
  have all : ∀ {P : RationalCoordinatePair n → Prop} {a : RationalCoordinatePair (EightfoldIndex n)}, (∀ i, P (p a i)) →
    (∀ i, P (q a i)) →
      ∀ i, P (rationalBlockProjection i a) := fun h₁ h₂ i => by
    obtain ⟨i | i, rfl⟩ := σ.surjective i
    exacts [h₁ i, h₂ i]
  have pathValue : ∀ u v, ∃ a, p a = u ∧ q a = v := fun u v =>
    ⟨assembleRationalBlocks fun i => Sum.elim u v (σ.symm i), funext fun i => congrArg (Sum.elim u v)
      (σ.symm_apply_apply (.inl i)), funext fun i => congrArg (Sum.elim u v)
      (σ.symm_apply_apply (.inr i))⟩
  have sp : ∀ a b, rationalSymplecticPairing a b = fourfoldPairing (p a) (p b) + fourfoldPairing (q a) (q b) :=
    fun a b => by
    rw [symplectic_eq_sum_blocks, ← σ.sum_comp, Fintype.sum_sum_type, fourfold_pairing_apply,
      fourfold_pairing_apply]
    rfl
  let r := q - fourfoldMatrixAction A ∘ₗ p
  let L' : AddSubgroup (RationalCoordinatePair (EightfoldIndex n)) :=
    { carrier := {a | (∀ i, p a i ∈ symplecticDual L) ∧ ∀ i, r a i ∈ L}
      zero_mem' := by
        rw [Set.mem_ofPred_eq, map_zero, map_zero]
        exact ⟨fun _ => zero_mem _, fun _ => zero_mem _⟩
      add_mem' := fun x y => by
        rw [Set.mem_ofPred_eq, map_add, map_add]
        exact ⟨fun i => add_mem (x.1 i) (y.1 i), fun i => add_mem (x.2 i) (y.2 i)⟩
      neg_mem' := fun x => by
        rw [Set.mem_ofPred_eq, map_neg, map_neg]
        exact ⟨fun i => neg_mem (x.1 i), fun i => neg_mem (x.2 i)⟩ }
  have le : L ≤ symplecticDual L :=
    fun a p b q => integral_pairing_of_mem_lattice (h p) (h q)
  have low : ∀ a, (∀ i, rationalBlockProjection i a ∈ L) → a ∈ L' := fun a x =>
    ⟨fun i => le (x _), fun i => sub_mem (x _) (fourfold_action_mem_subgroup A (u := p a) (fun i => x _) i)⟩
  have up : ∀ a ∈ L', ∀ i, m • rationalBlockProjection i a ∈ integerLattice2 n := fun a x =>
    all (P := fun y => m • y ∈ integerLattice2 n) (fun i =>
      smul_dual_mem_integral_lattice k (x.1 i)) fun i =>
        smul_dual_mem_integral_lattice k (by
      have := add_mem (le (x.2 i)) (fourfold_action_mem_subgroup A x.1 i)
      exact sub_add_cancel (q a i) _ ▸ this)
  have st : StableSelfDualLattice2 (M := ⊥) 1 m L' :=
    ⟨m0, fun a => (eightfold_graph_self_dual2 h m0 k a₁ a₂ e (p a) (q a)).trans
      ⟨fun x b y => sp a b ▸ x _ _ y.1 y.2, fun x u v y₁ y₂ => by
        obtain ⟨b, rfl, rfl⟩ := pathValue u v
        exact sp a b ▸ x b ⟨y₁, y₂⟩⟩,
    fun a x => mem_lattice_iff_blocks.2 fun i => map_nsmul (rationalBlockProjection i) m a ▸ up a x i,
      fun g a a' x y => by
      have := mem_lattice_iff_blocks.1 (QuotientAddGroup.eq_iff_sub_mem.1 x)
      have := sub_mem y (low (m • (a - a')) fun i =>
        map_nsmul (rationalBlockProjection i) m (a - a') ▸ k _ (this i))
      rwa [smul_sub, sub_sub_cancel] at this⟩
  have : NumberField (⊥ : AlgebraicIntermediateField) :=
    { to_finiteDimensional :=
      (inferInstance : FiniteDimensional ℚ (⊥ : IntermediateField ℚ RationalAlgebraicClosure)) }
  obtain ⟨T, t₁, t₂⟩ := st.exists_symplectic_equiv_lattice
  refine ⟨T, m * m, ⟨t₁, mul_ne_zero m0 m0, fun a x => (t₂ a).1 (low _ x), fun a x i =>
    mul_smul m m (rationalBlockProjection i (T a)) ▸ k _ (up _ ((t₂ a).2 x) i), fun y y₁ y₂ a x => (t₂ _).1 ?_⟩,
    σ (.inr 0), fun j => Sum.elim (fun i => -A 0 i) (Pi.single 0 1) (σ.symm j), by
      simp, fun a x => ?_⟩
  swap
  · convert ((t₂ _).2 x).2 0 using 1
    change _ = q _ 0 - fourfoldMatrixAction A (p _) 0
    rw [← σ.sum_comp, Fintype.sum_sum_type, fourfold_matrix_action_apply]
    simp [p, q, Pi.single_apply, sub_eq_neg_add]
  rw [T.apply_symm_apply]
  have x' := (t₂ a).2 x
  refine ⟨fun i => y₂ _ (x'.1 i), fun i => ?_⟩
  convert y₁ _ (x'.2 i) using 1
  change _ - fourfoldMatrixAction A _ i = y (_ - fourfoldMatrixAction A _ i)
  rw [map_sub, fourfold_matrix_action_apply, fourfold_matrix_action_apply, map_sum]
  simp only [map_zsmul]
  rfl

theorem exists_split_eightfold_period_family (h : IsCompatibleTorsionModel A X π) (q : n ≃ EightfoldIndex (Fin g)) :
    ∃ (W : Matrix n n ℂ) (φ : Fin 8 → RationalCoordinatePair n →ₗ[ℚ] _) (l : ℕ)
    (ψ : RationalCoordinatePair (Fin g) →ₗ[ℚ] _) (χ : _ →ₗ[ℚ] RationalCoordinatePair (Fin g)), IsCompatiblePeriodFamily X π W φ l ∧
      (∀ γ, FixesEightTorsionAndRoot A ε γ → HasLevelEightActionLift ε π φ γ) ∧ IsPeriodCompatible X.Ω W ψ ∧
      IsPeriodCompatible W X.Ω χ ∧ (∀ a ∈ integerLattice2 _, π (χ a) = 0) ∧ (∀ a, χ (ψ a) = a) ∧ ∀ a,
        π a = 0 ↔ ψ a ∈ integerLattice2 _ := by
  obtain ⟨m, m0, hm⟩ := h.ker.2
  obtain ⟨T, l, z, i₀, d, d₁, sl⟩ := exists_eightfold_change_with_relation h.ker.1 m0 hm
  obtain ⟨W, w, lin⟩ : ∃ W, IsPeriodMatrix W ∧ IsPeriodCompatible W (blockDiagonal' fun _ : Fin 8 =>
    X.Ω) T := by
    obtain ⟨T', e₁, e₂⟩ := exists_real_symplectic_extension2 z.sp
    obtain ⟨-, s, w₂⟩ :=
      symplectic_period_block_factorization (siegel_block_diagonal fun _ : Fin 8 =>
      X.thetaRelation.sg) (T₀ := T'.toLinearMap) e₂
    exact ⟨_, s, _, fun a => (e₁ a ▸ w₂ (rationalToRealPair a) :)⟩
  obtain ⟨P, J, i, s⟩ := exists_period_complex_structure2 w
  obtain ⟨P', J', i', s'⟩ :=
    exists_period_complex_structure2 (siegel_block_diagonal fun _ : Fin 8 => X.thetaRelation.sg)
  have li : IsPeriodCompatible _ W T.symm.toLinearMap := (s'.period_compatible_iff_commutes s).2 fun z a => by
    obtain ⟨a, rfl⟩ := T.surjective a
    rw [show i' z (T a) = T (i z a) from ((s.period_compatible_iff_commutes s').1 lin z a).symm]
    simp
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
    simpa using period_linear_reindex q.symm (W.submatrix q q)
  have iso : PeriodCompatiblePairingFamily (W.submatrix q q) X.Ω φ l :=
    ⟨fun i => period_compatible_comp2 l1 (period_compatible_comp2 lin (period_compatible_block_projection i)),
    fun a b => ((symplectic_eq_sum_blocks _ _).symm.trans (z.sp _ _)).trans
      (symplectic_reindex_rat_pair q.symm a b), z.ne,
    fun i a k => h.ker.1 (up a k i)⟩
  have id : ∀ a,
    (∑ j, d j • φ j) (reindexRatPair q (T.symm (blockInclusion (m := fun _ : Fin 8 => Fin g) i₀ a))) =
    a := fun a => by
    simp [pi, block_projection_inclusion, Pi.single_apply, d₁]
  have mem_roots_map_of_eval_eq_zero : ∀ a ∈ integerLattice2 _, π ((∑ j, d j • φ j) a) = 0 := fun a o => by
    rw [LinearMap.sum_apply]
    exact sl _ (reindex_rat_pair_mem_lattice q.symm o)
  refine ⟨W.submatrix q q, φ, l, reindexRatPair q ∘ₗ T.symm.toLinearMap ∘ₗ blockInclusion
    (m := fun _ : Fin 8 => Fin g) i₀,
    ∑ j, d j • φ j, ⟨h, siegel_reindex2 q w, iso, fun x =>
      ⟨_, fun i => pi i (assembleRationalBlocks x)⟩, low, up⟩, fun γ f => ⟨f, ?_⟩,
    period_compatible_comp2 (period_compatible_comp2 (period_compatible_block_inclusion (W := fun _ : Fin 8 =>
      X.Ω) i₀) li) (period_linear_reindex q W), ?_, mem_roots_map_of_eval_eq_zero, id,
    fun a => ⟨fun o => low _ fun i => ?_, fun o => id a ▸ mem_roots_map_of_eval_eq_zero _ o⟩⟩
  · obtain ⟨c, c0, k⟩ := z.conjugate_action_level_eight h f
    refine ⟨c, c0, fun N U d u =>
      ⟨reindexRatPair q ∘ₗ T.symm.toLinearMap ∘ₗ blockDiagonalMap (fun _ : Fin 8 => U) ∘ₗ
      T.toLinearMap ∘ₗ reindexRatPair q.symm, fun i a => ?_, fun a o => ?_⟩⟩
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, pi, block_projection_diagonal_map]
      rfl
    · have := reindex_rat_pair_mem_lattice q (k N U d u (reindexRatPair q.symm a) (by
        rw [← map_nsmul]; exact reindex_rat_pair_mem_lattice q.symm o))
      rwa [map_sub, reindex_rat_pair_symm] at this
  · obtain ⟨_, _, _, s₁⟩ := exists_period_complex_structure2 (siegel_reindex2 q w)
    obtain ⟨_, _, _, s₂⟩ := exists_period_complex_structure2 X.thetaRelation.sg
    exact (s₁.period_compatible_iff_commutes s₂).2 fun z a => by
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul,
        (s₁.period_compatible_iff_commutes s₂).1 (iso.lin _) z a]
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, pi, block_projection_inclusion]
    by_cases c : i = i₀
    · rwa [c, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne c, map_zero]

open AlgebraicGeometry in
theorem period_realization_of_split_maps (h : IsCompatibleTorsionModel A X π) {W : Matrix n n ℂ}
    (w : IsPeriodMatrix W) {ψ : RationalCoordinatePair (Fin g) →ₗ[ℚ] RationalCoordinatePair n}
    {χ : RationalCoordinatePair n →ₗ[ℚ] RationalCoordinatePair (Fin g)} (l₁ : IsPeriodCompatible X.Ω W ψ)
      (l₂ : IsPeriodCompatible W X.Ω χ) (i : ∀ a, χ (ψ a) = a)
    (k' : ∀ a ∈ integerLattice2 _, π (χ a) = 0)
    (k : ∀ a, π a = 0 ↔ ψ a ∈ integerLattice2 _) {U} {t : Fin g → _} {u : _ →+ ComplexPoints2 A e}
      (hu : IsNormalizedComplexUniformization (U := U) t u) :
    ∃ (N : Matrix n (Fin g) ℂ) (R : Matrix (Fin g) n ℂ), (∀ v, u (R *ᵥ N *ᵥ v) = u v) ∧
      (∀ m : n ⊕ n → ℤ, u (R *ᵥ fromCols W 1 *ᵥ fun j => (m j : ℂ)) = 0) ∧ ∀ z, u z = 0 ↔
      ∃ m : n ⊕ n → ℤ, N *ᵥ z = fromCols W 1 *ᵥ fun j => (m j : ℂ) := by
  obtain ⟨j, ⟨rfl, s, ⟨k₁, -⟩, U', t', u', N₀, x, hPos13, q⟩, p⟩ := h.hAnalytic2
  have o : ⊤ ≤ (u 0).toSchemeHom ⁻¹ᵁ U' := (u'.map_zero.trans u.map_zero.symm) ▸ x.mem
  obtain ⟨L, hL⟩ : ∃ L : Module.End ℂ (Fin (dimension2 A) → ℂ), ∀ z, u z = u' (L z) :=
    ⟨_, (normalized_uniformization_properties x).2.2 _ u _ (normalized_holomorphic_at_origin hu)
      (differentiableAt_pi.2 fun i =>
      (hu.hTranslate6 U' (t' i)).2.differentiableAt ((hu.hTranslate6 U' (t' i)).1.mem_nhds o)).hasFDerivAt⟩
  obtain ⟨N, hN⟩ := l₁
  obtain ⟨N', hN'⟩ := l₂
  obtain ⟨P, hP⟩ := s.exists_period_map_equiv
  obtain ⟨P', hP'⟩ := w.exists_period_map_equiv
  rw [← hP] at q
  rw [← hP, ← hP'] at hN hN'
  have lift2 : ∀ a, N' *ᵥ N *ᵥ P a = P a := fun a => denseRange_real_pair_cast.induction_on a
    (isClosed_eq (by fun_prop) (by fun_prop)) fun a => by rw [← hN, ← hN', i]
  have pl : ∀ m : n ⊕ n → ℤ, (fromCols W 1 *ᵥ fun j => (m j : ℂ)) =
      P' (integerToRealPair (m ∘ Sum.inl, m ∘ Sum.inr)) := fun m => by
    rw [fromCols_mulVec, one_mulVec, hP', periodMap]
    congr 1
  have z0 : ∀ b, j (rationalToRealPair b) = 0 ↔ ψ b ∈ integerLattice2 _ := fun b => by
    rw [← p, map_eq_zero_iff _ (map_points_injective_of_fields A e rfl), k]
  have o' : ⊤ ≤ (u' 0).toSchemeHom ⁻¹ᵁ U := (u.map_zero.trans u'.map_zero.symm) ▸ hu.mem
  obtain ⟨L', hL'⟩ : ∃ L : Module.End ℂ (Fin (dimension2 A) → ℂ), ∀ z, u' z = u (L z) :=
    ⟨_, (normalized_uniformization_properties hu).2.2 _ u' _ (normalized_holomorphic_at_origin x)
      (differentiableAt_pi.2 fun i =>
      (x.hTranslate6 U (t i)).2.differentiableAt ((x.hTranslate6 U (t i)).1.mem_nhds o')).hasFDerivAt⟩
  refine ⟨N * (N₀⁻¹ * LinearMap.toMatrix' L), LinearMap.toMatrix' L' * (N₀ * N'), fun z => ?_,
    fun m => ?_,
    fun z => ?_⟩
  · obtain ⟨a, ha⟩ := P.surjective (N₀⁻¹ *ᵥ L z)
    simp only [← mulVec_mulVec, LinearMap.toMatrix'_mulVec]
    rw [← hL', ← ha, lift2, ha, mulVec_mulVec, mul_nonsing_inv _ hPos13.isUnit, one_mulVec, ← hL]
  · obtain ⟨b, r⟩ :=
      exists_rational_pair_of_torsion (lattice_cast_is_torsion (m ∘ Sum.inl, m ∘ Sum.inr))
    rw [pl, ← r, ← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, ← hL', ← hN', ← q,
      ← p,
      k' b (mem_lattice_iff_real_int_pair.2 ⟨_, r⟩), map_zero]
  obtain ⟨a, ha⟩ := P.surjective (N₀⁻¹ *ᵥ L z)
  have := q a
  rw [ha, mulVec_mulVec, mul_nonsing_inv _ hPos13.isUnit, one_mulVec] at this
  rw [hL, ← this, ← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, ← ha]
  refine ⟨fun o => ?_, fun ⟨m, o⟩ => ?_⟩
  · obtain ⟨b, rfl⟩ := exists_rat_pair_of_nsmul_mem one_ne_zero (x := a) (by
      simpa using k₁ o)
    obtain ⟨m, o⟩ := mem_lattice_iff_real_int_pair.1 ((z0 b).1 o)
    exact ⟨Sum.elim m.1 m.2, by rw [pl, ← hN, o]; rfl⟩
  · obtain ⟨b, r⟩ :=
      exists_rational_pair_of_torsion (lattice_cast_is_torsion (m ∘ Sum.inl, m ∘ Sum.inr))
    rw [pl, ← r] at o
    obtain rfl : a = rationalToRealPair (χ b) := P.injective (by rw [hN', ← o, lift2])
    rw [← hN] at o
    exact (z0 _).2 (mem_lattice_iff_real_int_pair.2 ⟨_, (P'.injective o).trans r⟩)

end ArithBounds.AbelianVariety2.Abelian2

end

end

section

open ArithBounds ArithBounds.AbelianVariety2 ArithBounds.IsArithmeticSubgroup ArithBounds.Embedding6 ArithBounds.CoordinateBoundParameters ArithBounds.TorsionTower
namespace Reduction24

open NumberField Module Real

theorem degree_discriminant_bound_computable : Computable fieldDegreeTowerBound := by
  have hc : Computable TorsionTower.extensionDegreeBound := by
    unfold TorsionTower.extensionDegreeBound
    fun_prop
  exact Primrec.nat_add.to_comp.comp hc (TorsionTower.computable_discr_exponent_bound.comp hc)

theorem ThetaHeightBound2.le {g M n B : ℕ} {C : ℕ → ℕ} (h : ThetaHeightBound2 g M C) (hB : ∀ k ≤ fieldDegreeTowerBound n,
    C k ≤ B) {L : AlgebraicIntermediateField}
    [NumberField L] (y : AlgebraicThetaPoint g M L) (deg : finrank ℚ L ≤ TorsionTower.extensionDegreeBound n) {s : ℝ}
      {a : ℤ} (hs : 0 ≤ s)
    (additional_joint_input_proof : log |(discr L : ℝ)| ≤ TorsionTower.discrExponentBound (TorsionTower.extensionDegreeBound n) *
      (s + log |(a : ℝ)| + 1)) :
    Height.logHeight y.y ≤ (fieldDegreeTowerBound n * B : ℕ) * (s + log |(a : ℝ)| + 1) := by
  have hD (a : ℤ) : 0 ≤ log |(a : ℝ)| := log_abs (a : ℝ) ▸ log_intCast_nonneg a
  have h1 : (1 : ℝ) ≤ TorsionTower.extensionDegreeBound n := Nat.one_le_cast.2 (finrank_pos.trans_le deg)
  rw [Nat.cast_mul, mul_comm _ (B : ℝ), mul_assoc, fieldDegreeTowerBound, Nat.cast_add]
  exact (h L y).trans (mul_le_mul (Nat.cast_le.2 (hB _ (deg.trans le_self_add)))
    (by nlinarith [mul_nonneg (TorsionTower.extensionDegreeBound n).cast_nonneg (add_nonneg hs (hD a))])
      (add_nonneg zero_le_one (hD _))
    B.cast_nonneg)

theorem effective_enlarged_height_transfer : EffectiveEnlargedHeightTransfer := by
  refine ⟨_, degree_discriminant_bound_computable, ?_⟩
  rintro _ M d B C hM hBound104 h hB K _ A S σ U t u hK rfl good x
  obtain ⟨e, rfl⟩ : ∃ e : RationalAlgebraicClosure →+* ℂ, e.comp (algebraMap K RationalAlgebraicClosure) = σ := by
    let _ := σ.toAlgebra
    have : Algebra.IsAlgebraic ℚ RationalAlgebraicClosure := AlgebraicClosure.isAlgebraic ℚ
    have : Algebra.IsAlgebraic K RationalAlgebraicClosure := .tower_top (K := ℚ) K
    exact ⟨_, (IsAlgClosed.lift : RationalAlgebraicClosure →ₐ[K] ℂ).comp_algebraMap⟩
  obtain ⟨ε, hε⟩ := oddChar.exists_algebraic_exp_pi_i_lift e
  obtain ⟨_, _, X, ρ, k⟩ :=
    Abelian2.exists_compatible_torsion_model (g := dimension6 A) (Abelian2.toVariety4 A) hε rfl
  obtain ⟨W, φ, l, ψ, χ, z, z₁, z₂, z₃, hmLeZ, hSqLeZ, hTwoPowLe5⟩ :=
    Abelian2.exists_split_eightfold_period_family (n := Fin (8 * dimension6 A)) k
    (Fintype.equivOfCardEq (by simp))
  obtain ⟨N, P, p₁, p₂, p₃⟩ :=
    Abelian2.period_realization_of_split_maps k z.sg z₂ z₃ hSqLeZ hmLeZ hTwoPowLe5 (U := U) (t := t) (u := u)
    ⟨x.1, x.2, x.3, x.4⟩
  obtain ⟨L, _, y, rfl, deg, additional_joint_input_proof⟩ :=
    level_bounds_of_period_model_transport (n := dimension6 A + M + d) (hK.trans (by omega))
    (by omega) hM (by omega) hBound104 good z (by omega) one_ne_zero (by omega) fun γ a b => z₁ γ ⟨b, a⟩
  exact ⟨L, inferInstance, y, N, P, deg.trans le_self_add, p₁, p₂, p₃, h.le hB y deg (by
    positivity) additional_joint_input_proof⟩

theorem effective_fixed_period_transfer : EffectiveFixedPeriodTransfer := by
  refine ⟨_, degree_discriminant_bound_computable, ?_⟩
  rintro _ M d m B C hM hBound104 hm h hB K _ A S σ U t u Ω N hK rfl good x hOmegaPos hN ker exp
  obtain ⟨e, ε, _, _, X, ρ, b, rfl, -, q⟩ :=
    Abelian2.period_uniformization_of_kernel_data (A := Abelian2.toVariety4 A) (g := dimension6 A)
    (u := u) rfl
    ⟨x.1, x.2, x.3, x.4⟩ hOmegaPos hN hm ker exp
  obtain ⟨L, _, y, e, deg, additional_joint_input_proof⟩ :=
    level_bounds_of_period_model_transport (n := dimension6 A + M + d + m) (hK.trans (by omega))
    (by omega) hM (by omega) hBound104 good (b.identity_period_family hm q) (by omega) hm (by
      omega) fun _ => b.identity_level_eight_action_lift hm q
  exact ⟨L, inferInstance, y, e, deg.trans le_self_add, h.le hB y deg (by positivity) additional_joint_input_proof⟩

end Reduction24

end
