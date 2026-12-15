/- Reading edition
Combines inertia invariance of theta ratios, lattice constructions and integral spanning
sections to establish a divisibility criterion and an equivalence characterizing good
reduction.
-/

import P.Periods.T.ThetaCertificatesForPeriodRepresentations
import P.Periods.A.AdjointPairIntegralityRestated
import P.Periods.F.FlatProjectiveModelsAndGoodReduction
import P.Periods.I.IntegralGaloisDescentAndLocalModels
import P.Periods.A.ArithmeticThetaRealizationFromAffineCovers
import P.Periods.G.GoodReductionTransportAndLawDescent
import P.Periods.T.TorsionReductionThroughThetaSystems
import P.ExplicitBounds.E.EightfoldPeriodAndHeightTransfer

section

open ArithBounds.IsArithmeticSubgroup ArithBounds.Embedding6 ArithBounds.CoordinateBoundParameters
namespace Reduction24

variable {g k r : ℕ} {Γ : Subgroup (RingAut ℂ)}

theorem exists_base_norm_of_inertia_fixed {p : ℕ} [Fact p.Prime] (ι : AlgebraicClosureRat →+* PadicAlgCl p)
    {e : AlgebraicClosureRat →+* ℂ} (L : AlgebraicIntermediateField2)
    [NumberField L] {x : ℂ} (h : ∀ (σ : RingAut ℂ) (s : absoluteFixingGroup2 L),
      (∀ z, σ (e z) = e (s.1 z)) → IsResiduePowerAction2 ι 1 s.1 → σ x = x) :
    ∃ y, e y = x ∧ ∃ w : L, ‖ι y‖ = ‖ι w‖ := by
  obtain ⟨n, y, hy⟩ :=
    pow_mem_subfield_of_fixed_by_auts 1 e.fieldRange fun σ o => h σ 1 (fun z => o _ ⟨z, rfl⟩) fun z _ => by
      simp
  rw [one_pow, pow_one] at hy
  have := countable_rational_algebraic_closure
  refine ⟨y, hy, IndexSet.inertia_fixed_norm_descent L p ι y fun s hs => e.injective ?_⟩
  obtain ⟨σ, hσ⟩ := exists_complex_aut_of_countable_field e (e.comp s.1.toRingHom)
  exact (hσ y).symm.trans (hy ▸ h σ s hσ hs)

theorem GaloisThetaSystem.theta_ratio_fixed_of_torsion_fixed (X : GaloisThetaSystem g k Γ) {σ : Γ} {m : ℕ} (m₀ : m ≠ 0)
    (fix : ∀ y, (2 * (2 ^ 2 * k ^ 2 * m) ^ 2) • y = 0 → X.action σ y = y) {a b : RationalCoordinatePair (Fin g)}
      (ha : m • a ∈ integerLattice2 _)
    (hb : m • b ∈ integerLattice2 _) :
      σ.1 (theta7 X.Ω (rationalToRealPair a) / theta7 X.Ω (rationalToRealPair b)) = theta7 X.Ω
      (rationalToRealPair a) / theta7 X.Ω (rationalToRealPair b) := by
  have k₀ := X.ne_zero
  have n₀ : 2 ^ 2 * k ^ 2 * m ≠ 0 := by positivity
  have dual : IsIntegralDualVector X.lattice 2 0 := fun _ _ => ⟨0, by simp [rationalSymplecticPairing]⟩
  obtain ⟨d, d₀, hd⟩ :=
    exists_eigenvalue_of_fixing_torsion (X := X) (σ := σ) two_ne_zero even_two fun y hy => fix y (by
    rw [mul_pow _ m, ← mul_assoc, mul_comm, mul_smul, hy, smul_zero])
  have value {a : RationalCoordinatePair (Fin g)} (ha : m • a ∈ integerLattice2 _) :
    σ.1 (theta7 X.Ω (rationalToRealPair a)) = d * theta7 X.Ω (rationalToRealPair a) := by
    obtain ⟨c, rfl⟩ := exists_nsmul_eq_rational_pair two_ne_zero a
    have mem : (2 ^ 2 * k ^ 2 * m) • c ∈ X.lattice := nsmul_mem_of_dvd2 (m := k * (m * 2))
      (by simpa only [mul_smul] using X.exponent _ ha) ⟨2 * k, by ring⟩
    simpa [coordinate10, twisted_translate, symplecticPairing3, rat_to_real_zero, exp_pi_i_zero, rat_to_real_nsmul,
      -nsmul_eq_mul] using galois_apply_eval (a' := c)
      ((latticeSectionSpace _ _ _).smul_mem d (scaled_theta_is_lattice_section even_two dual)) (hd 0 dual) n₀ mem
        (fix _ (by
        rwa [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, sq, mul_left_comm, mul_smul,
          nsmul_inv_nat_cast_smul (mul_ne_zero two_ne_zero n₀)]))
  rw [map_div₀, value ha, value hb, mul_div_mul_left _ _ d₀]

private theorem fixed_of_fixed_and_prime_powers {C : Type} [AddCommGroup C] {u : AddMonoid.End C} {A : ℕ} (A₀ : A ≠ 0)
    (h₁ : ∀ y, A • y = 0 → u y = y) (h₂ : ∀ (j : ℕ) y, r ^ j • y = 0 → u y = y) (j : ℕ) (y : C)
    (h : (A * r ^ j) • y = 0) : u y = y := by
  obtain ⟨i, c, hc, d, hd⟩ := exists_coprime_mul_pow_dvd (r := r) A A₀
  obtain ⟨s, t, one⟩ := Nat.isCoprime_iff_coprime.2 (hc.pow_right (i + j))
  have split : y = s • c • y + t • r ^ (i + j) • y := by
    rw [← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul, ← add_smul, one, one_smul]
  rw [split, map_add, map_zsmul, map_zsmul, h₂ (i + j) (c • y) (by
    rw [smul_smul, show r ^ (i + j) * c = d * (A * r ^ j) by
      rw [pow_add]; linear_combination r ^ j * hd, mul_smul, h, smul_zero]), h₁ _ (by
    rw [smul_smul, show A * r ^ (i + j) = r ^ i * (A * r ^ j) by ring, mul_smul, h, smul_zero])]

theorem theta_ratio_norm_control (hr : 2 ≤ r) : IntegralThetaNormalizationExists r := fun K _ e g k X p _ ι nd hPointwise27 cont => by
  have k₀ := X.ne_zero
  have r₀ : r ≠ 0 := by omega
  obtain ⟨a₀, c₀⟩ :=
    not_forall.1 (mt (eq_zero_of_vanishing_rational X.isPeriodMatrix X.isPeriodMatrix.theta_is_theta_form) fun z =>
    uniformCoordIndex_ne_zero X.isPeriodMatrix one_ne_zero 0 (funext fun a => by
      simp [coordinate10, twisted_translate, z]))
  obtain ⟨m, m₀, hm⟩ := exists_nsmul_mem_integral_lattice a₀
  have key (N : ℕ) (N₀ : N ≠ 0) :
    ∃ (L : AlgebraicIntermediateField2) (_ : NumberField L), ∀ a j, (N * r ^ j) • a ∈ integerLattice2 _ →
      ∃ y, e y = theta7 X.Ω (rationalToRealPair a) / theta7 X.Ω (rationalToRealPair a₀) ∧ ∃ w : L,
        ‖ι y‖ = ‖ι w‖ := by
    have A₀ : 2 * (2 ^ 2 * k ^ 2 * (m * N)) ^ 2 ≠ 0 := by positivity
    obtain ⟨S, fix⟩ := cont _ A₀
    have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (S : Set AlgebraicClosureRat)) :=
      IntermediateField.finiteDimensional_adjoin
      fun x _ => ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x).isIntegral
    have : NumberField (K ⊔ .adjoin ℚ S : AlgebraicIntermediateField2) := ⟨⟩
    refine ⟨_, this, fun a j ha => exists_base_norm_of_inertia_fixed ι _ fun σ s h f =>
      X.theta_ratio_fixed_of_torsion_fixed (m := m * (N * r ^ j))
      (σ := ⟨σ, Set.forall_mem_image.2 fun z hz => by rw [h, s.2 z (le_sup_left (a := K) hz)]⟩) (by
        positivity)
      (fun y hy => fixed_of_fixed_and_prime_powers A₀ (fix _ fun z hz => ?_) (hPointwise27 _ _ h f) (2 * j) y
        ((congrArg (· • y) (by ring)).trans hy))
      (nsmul_mem_of_dvd2 ha (dvd_mul_left _ _)) (nsmul_mem_of_dvd2 hm (dvd_mul_right _ _))⟩
    rw [h, s.2 z (le_sup_right (a := K) (IntermediateField.subset_adjoin _ _ hz))]
  choose θ hθ using fun a => show ∃ y, e y = theta7 X.Ω (rationalToRealPair a) / theta7 X.Ω
    (rationalToRealPair a₀) by
    obtain ⟨N, N₀, hN⟩ := exists_nsmul_mem_integral_lattice a
    obtain ⟨L, -, h⟩ := key N N₀
    exact (h a 0 (by rwa [pow_zero, mul_one])).imp fun _ => And.left
  have value (a) : theta7 X.Ω (rationalToRealPair a) = theta7 X.Ω (rationalToRealPair a₀) * e (θ a) := by
    rw [hθ, mul_div_cancel₀ _ c₀]
  obtain ⟨E, hE⟩ := oddChar.exists_algebraic_exp_pi_i_lift e
  have twistMatrix : RationalThetaLaws r (fun t => ι (E t)) fun a => ι (θ a) :=
    RationalThetaLaws.map_of_injective_and_smul e.injective ι c₀ (by
      simpa only [hE, ← value] using theta_satisfies_addition_law X.isPeriodMatrix r₀)
  obtain ⟨a₁, z₁, top⟩ :=
    twistMatrix.exists_global_theta_norm_maximum hr (padic_norm_nat_eq_one_of_not_dvd2 nd)
    (theta_translate_norm_bound_of_model X.isPeriodMatrix hr e value ι) fun N N₀ => by
    obtain ⟨L, _, h⟩ := key N N₀
    refine (exists_padic_norm_base ι L).imp fun ρ hρ => ⟨hρ.1, fun a j ha =>
      or_iff_not_imp_left.2 fun z => ?_⟩
    obtain ⟨y, hy, w, hw⟩ := h a j ha
    obtain rfl : y = θ a := e.injective (hy.trans (hθ a).symm)
    exact hw ▸ hρ.2 w fun o => z (by simpa [o] using hw)
  have pos := norm_pos_iff.2 z₁
  have ratio (a) :
    (theta7 X.Ω (rationalToRealPair a₁))⁻¹ * theta7 X.Ω (rationalToRealPair a) = e (θ a / θ a₁) := by
    rw [value a, value a₁, inv_mul_eq_div, mul_div_mul_left _ _ c₀, map_div₀]
  refine ⟨(theta7 X.Ω (rationalToRealPair a₁))⁻¹, ⟨(r : AlgebraicClosureRat)⁻¹, mem_padicValuationSubring_iff2.2 (by
    simp [padic_norm_nat_eq_one_of_not_dvd2 nd]), by simp⟩,
    fun t => ⟨E t, mem_padicValuationSubring_iff2.2 (norm_theta_phase_eq_one2 twistMatrix t).le, hE t⟩, fun a =>
      ⟨one_ne_zero, fun b => ⟨_, mem_padicValuationSubring_iff2.2 ?_,
      ((div_one _).trans (ratio _)).symm⟩, ?_⟩⟩
  · rw [map_div₀, norm_div]
    exact div_le_one_of_le₀ (top _).1 pos.le
  obtain ⟨b, hb, eq⟩ := (top a).2
  obtain ⟨c, hc⟩ := exists_bounded_lattice_representative r₀ hb
  have := congrArg norm (twistMatrix.hPeriodic18 (a + boundedToRationalPair c) _ hc)
  rw [add_add_sub_cancel, norm_mul, norm_theta_phase_eq_one2 twistMatrix, one_mul, eq] at this
  have one : ‖ι (θ (a + boundedToRationalPair c) / θ a₁)‖ = 1 := by
    rw [map_div₀, norm_div, ← this, div_self pos.ne']
  refine ⟨c, fun z => ?_, (θ (a + boundedToRationalPair c) / θ a₁)⁻¹, mem_padicValuationSubring_iff2.2 ?_, by
    simp only [ratio, map_inv₀, one_div]⟩
  · simp [(map_eq_zero e).1 ((ratio _).symm.trans z)] at one
  · rw [map_inv₀, norm_inv, one, inv_one]

end Reduction24

end

section

open ArithBounds.AbelianVariety2 ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix

variable {g h k r : ℕ} {Γ : Subgroup (RingAut ℂ)} {Ω : Matrix (Fin g) (Fin g) ℂ}
    {W : Matrix (Fin h) (Fin h) ℂ}
  {ι : Type} [Fintype ι]

theorem exists_real_map_of_integral_sum (hPeriod12 : IsPeriodMatrix Ω) (hW : IsPeriodMatrix W) {φ : ι →
    RationalCoordinatePair (Fin g) →ₗ[ℚ] RationalCoordinatePair (Fin h)}
    (linear : ∀ i, IsPeriodCompatible Ω W (φ i)) (d : ι → ℤ) :
      ∃ T : RealCoordinatePair (Fin g) →L[ℝ] RealCoordinatePair (Fin h),
      IsRationalComplexMap Ω W T.toLinearMap ∧ ∀ a, T (rationalToRealPair a) = rationalToRealPair (∑ i,
        d i • φ i a) := by
  obtain ⟨T, hT⟩ := exists_continuous_real_extension2 (∑ i, d i • φ i)
  obtain ⟨⟨_, _, _, s⟩, _, _, _, t⟩ :=
    And.intro (exists_period_complex_structure2 hPeriod12) (exists_period_complex_structure2 hW)
  obtain ⟨M, hM⟩ := (s.period_compatible_iff_commutes t (φ := ∑ i, d i • φ i)).2 fun z a => by
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul,
      (s.period_compatible_iff_commutes t).1 (linear _) z a]
  exact ⟨T, ⟨⟨M, fun x => denseRange_real_pair_cast.induction_on (p := fun x =>
    periodMap W (T x) = M *ᵥ periodMap Ω x) x
    (isClosed_eq (by unfold periodMap complexifyVector; fun_prop) (by
      unfold periodMap complexifyVector; fun_prop)) fun a => by rw [hT, hM]⟩,
      fun a => ⟨_, hT a⟩⟩, fun a => by simp only [hT, LinearMap.sum_apply, LinearMap.smul_apply]⟩

theorem GaloisThetaSystem.exists_restricted_system_of_isometry (X : GaloisThetaSystem g k Γ) (hW : IsPeriodMatrix W) {φ : ι →
    RationalCoordinatePair (Fin h) →ₗ[ℚ] RationalCoordinatePair (Fin g)}
    (linear : ∀ i, IsPeriodCompatible W X.Ω (φ i)) (isometry : ∀ a b, ∑ i,
      rationalSymplecticPairing (φ i a) (φ i b) = rationalSymplecticPairing a b)
    (hSurj28 : ∀ x : ι → RationalCoordinatePair (Fin g), ∃ a, ∀ i, φ i a = x i) (low : ∀ a,
      (∀ i, φ i a ∈ X.lattice) → a ∈ integerLattice2 _) {l : ℕ}
    (l₀ : l ≠ 0) (up : ∀ a ∈ integerLattice2 _, ∀ i, l • φ i a ∈ X.lattice) :
      ∃ Y : GaloisThetaSystem h l Γ, Y.Ω = W ∧ ∀ σ (n : ℕ),
      (∀ y, n • y = 0 → X.action σ y = y) → ∀ y, n • y = 0 → Y.action σ y = y := by
  let L := ⨅ i, X.lattice.comap (φ i).toAddMonoidHom
  have mem {a} : a ∈ L ↔ ∀ i, φ i a ∈ X.lattice := AddSubgroup.mem_iInf
  have move (σ a) : ∃ a', ∀ i, X.action σ (φ i a) = φ i a' := by
    choose x hx using fun i => QuotientAddGroup.mk_surjective (X.action σ (φ i a))
    exact (hSurj28 x).imp fun _ o i => (hx i).symm.trans (congrArg _ (o i).symm)
  obtain ⟨Φ, hΦ⟩ :=
    Abelian2.exists_quotient_action X.action (fun i =>
    (QuotientAddGroup.mk' _).comp (φ i).toAddMonoidHom) L
    (fun a o => mem.2 fun i => (QuotientAddGroup.eq_zero_iff _).1 (o i)) move fun σ a o =>
      ⟨0, zero_mem _, fun i =>
      (congrArg _ ((QuotientAddGroup.eq_zero_iff _).2 (mem.1 o i))).trans
        ((map_zero _).trans (map_zero _).symm)⟩
  have pull (σ) :=
    X.exists_galois_section_pair hW linear isometry one_ne_zero (fun a o i => nsmul_mem (mem.1 o i) 1) σ (u := Φ σ)
    fun a a' e i => by
      obtain ⟨c, hc⟩ := move σ a
      rw [one_smul, one_smul, hc, QuotientAddGroup.eq_iff_sub_mem, ← map_sub]
      exact mem.1 (QuotientAddGroup.eq_iff_sub_mem.1 ((hΦ σ a c hc).symm.trans e)) i
  refine ⟨⟨W, L, Φ, hW, l₀, fun a o => low a (mem.1 o), fun a o => mem.2 fun i =>
    map_nsmul (φ i) l a ▸ up a o i,
    fun σ => (pull σ).1, fun σ => (pull σ).2⟩, rfl, fun σ n fix y hy => ?_⟩
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  exact hΦ σ a a fun i => fix _ ((QuotientAddGroup.eq_zero_iff (n • φ i a)).2
    (map_nsmul (φ i) n a ▸ mem.1 ((QuotientAddGroup.eq_zero_iff (n • a)).1 hy) i))

theorem theta_norm_control_via_retract (hr : 2 ≤ r) : IntegralThetaModelExists r := fun K _ e g k X p _ ι nd hPointwise27 cont => by
  obtain ⟨T, l, z, i₀, d, d₁, retract⟩ :=
    Abelian2.exists_eightfold_change_with_relation X.le X.ne_zero X.exponent
  let q : Fin (8 * g) ≃ Abelian2.EightfoldIndex (Fin g) := Fintype.equivOfCardEq (by simp)
  have block := siegel_block_diagonal fun _ : Fin 8 => X.isPeriodMatrix
  obtain ⟨W, w, lin⟩ : ∃ W, IsPeriodMatrix W ∧ IsPeriodCompatible W (blockDiagonal' fun _ : Fin 8 =>
    X.Ω) T := by
    obtain ⟨T', e₁, e₂⟩ := exists_real_symplectic_extension2 z.sp
    obtain ⟨-, s, w₂⟩ := symplectic_period_block_factorization block (T₀ := T'.toLinearMap) e₂
    exact ⟨_, s, _, fun a => (e₁ a ▸ w₂ (rationalToRealPair a) :)⟩
  obtain ⟨⟨_, _, j, s⟩, _, _, j', s'⟩ :=
    And.intro (exists_period_complex_structure2 w) (exists_period_complex_structure2 block)
  have back : IsPeriodCompatible _ W T.symm.toLinearMap := (s'.period_compatible_iff_commutes s).2 fun z a => by
    obtain ⟨a, rfl⟩ := T.surjective a
    rw [show j' z (T a) = T (j z a) from ((s.period_compatible_iff_commutes s').1 lin z a).symm]
    simp
  let φ (i : Fin 8) := (rationalBlockProjection i ∘ₗ T.toLinearMap) ∘ₗ reindexRatPair q.symm
  let ψ (i : Fin 8) :=
    reindexRatPair q ∘ₗ T.symm.toLinearMap ∘ₗ blockInclusion (m := fun _ : Fin 8 => Fin g) i
  have pi (i a) : φ i (reindexRatPair q (T.symm a)) = rationalBlockProjection i a :=
    congrArg (rationalBlockProjection i) ((congrArg T (reindex_rat_pair_symm q.symm _)).trans
      (T.apply_symm_apply a))
  have boxCoord (i j a) : φ i (ψ j a) = if i = j then a else 0 := (pi i _).trans (Pi.single_apply _ _ _)
  have low (a) (o : ∀ i, φ i a ∈ X.lattice) : a ∈ integerLattice2 _ := by
    simpa only [reindex_rat_pair_symm] using reindex_rat_pair_mem_lattice q
      (z.low (reindexRatPair q.symm a) o)
  have isometry (a b) : ∑ i, rationalSymplecticPairing (φ i a) (φ i b) = rationalSymplecticPairing a b :=
    ((symplectic_eq_sum_blocks _ _).symm.trans (z.sp _ _)).trans
      (symplectic_reindex_rat_pair q.symm a b)
  have reindex : IsPeriodCompatible (W.submatrix q q) W (reindexRatPair q.symm) := by
    simpa using Abelian2.period_linear_reindex q.symm (W.submatrix q q)
  have down (i) : IsPeriodCompatible _ _ (φ i) :=
    period_compatible_comp2 reindex (period_compatible_comp2 lin (period_compatible_block_projection i))
  have up (i) : IsPeriodCompatible _ _ (ψ i) :=
    period_compatible_comp2 (period_compatible_comp2 (period_compatible_block_inclusion (W := fun _ : Fin 8 =>
    X.Ω) i) back) (Abelian2.period_linear_reindex q W)
  obtain ⟨Y, hY, fix⟩ :=
    X.exists_restricted_system_of_isometry (siegel_reindex2 q w) down isometry (fun x =>
    ⟨_, fun i => pi i (assembleRationalBlocks x)⟩) low z.ne
    fun a o i => z.up _ (reindex_rat_pair_mem_lattice q.symm o) i
  obtain ⟨κ, bal⟩ :=
    theta_ratio_norm_control hr K e _ l Y p ι nd (fun σ s h f j => fix σ _ (hPointwise27 σ s h f j)) fun n n₀ =>
    (cont n n₀).imp fun S h σ o => fix σ n (h σ o)
  obtain ⟨N, exponentR, hN⟩ :=
    exists_real_map_of_integral_sum X.isPeriodMatrix (siegel_reindex2 q w) up (Pi.single i₀ 1)
  obtain ⟨Q', hQPrimeNeZero, hQ'⟩ := exists_real_map_of_integral_sum X.isPeriodMatrix (siegel_reindex2 q w) up d
  obtain ⟨Q, reduction_Q_sq_eq, hQ⟩ := exists_real_map_of_integral_sum (siegel_reindex2 q w) X.isPeriodMatrix down d
  have part (c : Fin 8 → ℤ) (i a) : φ i (∑ j, c j • ψ j a) = c i • a := by
    simp [boxCoord, -zsmul_eq_mul]
  refine ⟨_, N, Q', Q, 1, ∑ i, (d i).natAbs * (d i).natAbs, κ, ⟨siegel_reindex2 q w,
    ⟨exponentR, hQPrimeNeZero, reduction_Q_sq_eq⟩,
    fun x => denseRange_real_pair_cast.induction_on (p := fun x => Q (N x) = x) x (isClosed_eq (by
      fun_prop) (by fun_prop)) fun a => ?_,
    fun a o => hN a ▸ mem_lattice_iff_real_int_pair.1 (low _ fun i =>
      part _ i a ▸ zsmul_mem o _), fun m => ⟨_, retract _ (reindex_rat_pair_mem_lattice q.symm
      (int_pair_mem_integral_lattice m)), rat_to_real_int_pair m ▸ hQ _⟩, one_ne_zero,
    denseRange_real_pair_cast.induction_on₂ (p := fun x y =>
      symplecticPairing3 (N x) (N y) = (1 : ℕ) * symplecticPairing3 x y)
      (isClosed_eq (by unfold symplecticPairing3; fun_prop) (by
        unfold symplecticPairing3; fun_prop)) fun a b => ?_,
    fun x y => (denseRange_real_pair_cast.prodMap denseRange_real_pair_cast).induction_on
      (p := fun x : _ × _ => symplecticPairing3 (Q' x.1) x.2 =
      (1 : ℕ) * symplecticPairing3 x.1 (Q x.2)) (x, y) (isClosed_eq (by
        unfold symplecticPairing3; fun_prop) (by unfold symplecticPairing3; fun_prop)) fun a => ?_,
    fun x => denseRange_real_pair_cast.induction_on (p := fun x => Q (Q' x) = _ • x) x (isClosed_eq (by
      fun_prop) (by fun_prop))
      fun a => ?_⟩, hY ▸ bal⟩
  · simp [hN, hQ, boxCoord, Pi.single_apply, d₁]
  · simp only [hN, symplectic_real_pair_cast, ← isometry, part]
    simp [Pi.single_apply, rat_symplectic_eq_linear_map, apply_ite, ite_apply]
  · simp only [Prod.map, hQ, hQ', symplectic_real_pair_cast, ← isometry, part]
    simp [rat_symplectic_eq_linear_map, -zsmul_eq_mul]
  · simp only [hQ, hQ', part, smul_smul, ← Finset.sum_smul, ← Nat.cast_smul_eq_nsmul ℝ, ← rat_to_real_nsmul]
    rw [← natCast_zsmul]
    simp

end Reduction24

end

section

open ArithBounds ArithBounds.AbelianVariety2 ArithBounds.IsArithmeticSubgroup ArithBounds.Embedding6 ArithBounds.CoordinateBoundParameters
namespace Reduction24

open NumberField Matrix

variable {g k q n r s : ℕ} {F F' : RealCoordinatePair (Fin g) → ℂ}

section
variable {Γ : Subgroup (RingAut ℂ)} {X : GaloisThetaSystem g k Γ} {σ : Γ} {a a' : RationalCoordinatePair (Fin g)}

private theorem conjugate_section_eval_of_label (hq : Even q) (h' : IsPeriodicThetaForm X.Ω X.lattice q F')
    (c : GaloisCompatible σ.1 (X.action σ) F F') (n₀ : n ≠ 0) (ha : n • a ∈ X.lattice)
      (h : MapsDivided (X.action σ) n a a') :
    σ.1 (F (rationalToRealPair a)) = F' (rationalToRealPair a') := by
  have n₁ : 2 * n ≠ 0 := by positivity
  obtain ⟨x, hx⟩ := X.exists_galois_label_image σ n₁ a
  obtain ⟨l, hl, rfl⟩ := h.exists_eq_add_nsmul (hx.mono n₁ (dvd_mul_left _ _)) n₀
  obtain ⟨z, hz⟩ := X.rat_symp_integral_of_mem_lattice hl (h.smul_mem_of_mem_integral_lattice n₀ ha)
  obtain ⟨q, rfl⟩ := hq
  rw [X.galois_apply_eval h' c n₀ ha hx, ← congrFun (h'.2 _ (nsmul_mem hl n)) (rationalToRealPair a'),
    twisted_translate, rat_to_real_add, symp_rat_to_real, rat_symp_nsmul_left,
    ← rat_symp_nsmul_right, hz, exp_pi_i_eq_of_add_two_int (t := 0) (q * z) (by push_cast; ring), exp_pi_i_zero, one_mul]

private theorem eq_zero_of_vanish_on_power_torsion (hr : 2 ≤ r) (h : Continuous F)
    (z : ∀ (j : ℕ) a, r ^ j • a ∈ X.lattice → F (rationalToRealPair a) = 0) : F = 0 := by
  refine h.ext_on (s := {x | F x = 0}) (Metric.dense_iff.2 fun x ε ε₀ =>
    ?_) continuous_zero fun _ => id
  have k₀ : (0 : ℝ) < k := Nat.cast_pos.2 X.ne_zero.bot_lt
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (k / ε) (Nat.one_lt_cast.2 hr : (1 : ℝ) < r)
  have m₀ : (0 : ℝ) < r ^ j := by positivity
  have key (y : ℝ) : dist ((r ^ j : ℝ)⁻¹ * (k * ⌊r ^ j / k * y⌋)) y < ε := by
    rw [dist_comm, Real.dist_eq, show y - _ = k / r ^ j * Int.fract (r ^ j / k * y) by
      rw [Int.fract]; field_simp,
      abs_of_nonneg (mul_nonneg (by positivity) (Int.fract_nonneg _))]
    exact (mul_lt_of_lt_one_right (by
      positivity) (Int.fract_lt_one _)).trans ((div_lt_comm₀ ε₀ m₀).1 hj)
  refine ⟨_, ?_, z j (((r ^ j : ℕ) : ℚ)⁻¹ • k • intPairToRat2 (fun i => ⌊r ^ j / k * x.1 i⌋,
    fun i => ⌊r ^ j / k * x.2 i⌋))
    (by rw [nsmul_inv_nat_cast_smul (by positivity)]; exact X.exponent _ (int_pair_mem_integral_lattice _))⟩
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
  constructor <;> exact (dist_pi_lt_iff ε₀).2 fun i => by
    simpa [rationalToRealPair, intPairToRat2] using key _

end

variable {K : AlgebraicIntermediateField2} [NumberField K] {e : AlgebraicClosureRat →+* ℂ}
    {X : GaloisThetaSystem g k (pointwiseFixingSubgroup2 (e '' K))} {p : ℕ} [Fact p.Prime]
  {ι : AlgebraicClosureRat →+* PadicAlgCl p}

private theorem exists_integral_invariant_spanning (s₀ : s ≠ 0) (hs : Even s) (cont : X.TorsionFieldsFinite e) {κ : ℂ}
    (hNonzero55 : κ ≠ 0)
    (hκ : ∀ a, κ * theta7 X.Ω (rationalToRealPair a) ∈ (padicValuationSubring2 ι).toSubring.map e) :
      ∃ (n : ℕ) (Φ : Fin n → RealCoordinatePair (Fin g) → ℂ),
      (∀ i, IsPeriodicThetaForm X.Ω X.lattice (s ^ 2) (Φ i) ∧
        (∀ σ, GaloisCompatible σ.1 (X.action σ) (Φ i) (Φ i)) ∧
        ∀ a, Φ i (rationalToRealPair a) ∈ (padicValuationSubring2 ι).toSubring.map e) ∧
      latticeSectionSpace X.Ω X.lattice (s ^ 2) ≤ Submodule.span ℂ (Set.range Φ) := by
  classical
  obtain ⟨ρ, conj, hNormZero⟩ := X.exists_galois_rep_on_sections s₀ hs
  obtain ⟨ε, hε⟩ := oddChar.exists_algebraic_exp_pi_i_lift e
  let G (b : {b : BoundedCoordinatePair (Fin g) (s * k) // IsIntegralDualVector X.lattice s (boundedToRationalPair b)}) :
    latticeSectionSpace X.Ω X.lattice (s ^ 2) :=
    κ • ⟨_, X.scaled_theta_is_lattice_section hs b.2⟩
  have span : latticeSectionSpace X.Ω X.lattice (s ^ 2) ≤ Submodule.span ℂ (Set.range fun b => (G b).1) :=
    fun F h => by
    obtain ⟨c, c₀, rfl, -⟩ := X.exists_translate_decomposition s₀ hs h
    refine sum_mem fun b _ => ?_
    by_cases d : IsIntegralDualVector X.lattice s (boundedToRationalPair b)
    · exact Submodule.smul_mem _ _ ((Submodule.smul_mem_iff _ hNonzero55).1 (Submodule.subset_span ⟨⟨b, d⟩,
        rfl⟩))
    · rw [c₀ b d, zero_smul]
      exact zero_mem _
  have root (t : ℚ) : ε t ∈ padicValuationSubring2 ι :=
    ((pow_eq_one_iff_of_nonneg (norm_nonneg _) (n := 2 * t.den) (by
    positivity)).1 (by
      rw [← norm_pow, ← map_pow, show ε t ^ _ = 1 from e.injective (by
        rw [map_pow, hε, map_one, ← zpow_natCast, ← expPiI_intCast_mul, exp_pi_i_eq_of_add_two_int (t := 0) t.num (by
          push_cast
          rw [Rat.cast_def]
          field_simp
          ring), exp_pi_i_zero]), map_one, norm_one])).le
  choose y y₁ y₂ using fun b a => show (G b).1 (rationalToRealPair a) ∈ (padicValuationSubring2 ι).toSubring.map e by
    convert mul_mem (show _ ∈ Subring.map e _ from ⟨_,
      root (rationalSymplecticPairing (boundedToRationalPair b.1) (s • a)),
      rfl⟩) (hκ (s • a + boundedToRationalPair b.1)) using 1
    rw [hε, mul_left_comm, rat_to_real_add, ← Complex.ofReal_ratCast, ← symp_rat_to_real,
      rat_to_real_nsmul]
    simp [G, coordinate10, twisted_translate]
  have N₀ : s ^ 2 * k ^ 2 ≠ 0 := by have := X.ne_zero; positivity
  choose a a₁ a₂ using fun b => show ∃ a, (s ^ 2 * k ^ 2) • a ∈ X.lattice ∧
    (G b).1 (rationalToRealPair a) ≠ 0 by
    by_contra! h
    exact smul_ne_zero hNonzero55 (uniformCoordIndex_ne_zero X.isPeriodMatrix s₀ _) (X.eq_zero_of_vanishes_on_torsion s₀ hs (G b).2 h)
  obtain ⟨S, hS⟩ := cont (2 * (s ^ 2 * k ^ 2) ^ 2) (by positivity)
  let L := IntermediateField.adjoin ℚ (S ∪ Set.range fun b => y b (a b) : Set AlgebraicClosureRat)
  have : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_adjoin fun x _ =>
    ((AlgebraicClosure.isAlgebraic ℚ).1 x).isIntegral
  have : NumberField L := {}
  obtain ⟨ω, low, orbit, fix⟩ :=
    exists_bounded_field_separator (e.comp (algebraMap L AlgebraicClosureRat)) (le_max_left _ _) (le_max_right _ _)
  obtain ⟨m, -, t, ht⟩ := exists_invariant_orbit_sums_spanning (Γ := pointwiseFixingSubgroup2 (e '' K))
    ((Set.encard_le_encard (by rintro _ ⟨σ, rfl⟩; exact ⟨_, rfl⟩)).trans orbit)
  replace ht := fun b => ht _ (fun σ => ρ σ) (fun σ τ w => by
    rw [map_mul]; rfl) hNormZero (G b) fun σ h => by
    have activeTorusProduct := hS σ fun z m => fix _ h ⟨z, IntermediateField.subset_adjoin _ _ (.inl m)⟩
    obtain ⟨d, -, hd⟩ := X.exists_eigenvalue_of_fixing_torsion s₀ hs activeTorusProduct
    have q : ρ σ (G b) = (σ.1 κ * d / κ) • G b := Subtype.ext (X.conjugate_unique_of_section (ρ σ (G b)).2
      ((σ.1 κ * d / κ) • G b).2 (conj σ _) (by simpa [G, smul_smul, hNonzero55] using (hd _ b.2).smul κ))
    have v := X.galois_apply_eval (ρ σ (G b)).2 (conj σ _) N₀ (a₁ b) (activeTorusProduct _ (by
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, sq (_ * _), ← mul_assoc,
        mul_nsmul,
        nsmul_inv_nat_cast_smul (by positivity)]
      exact a₁ b))
    have u : σ.1 (e (y b (a b))) = e (y b (a b)) :=
      fix _ h ⟨_, IntermediateField.subset_adjoin _ _ (.inr ⟨b, rfl⟩)⟩
    rw [y₂] at u
    rw [q, u] at v
    exact q.trans (by rw [(mul_eq_right₀ (a₂ b)).1 v.symm, one_smul])
  have scale (Ψ : latticeSectionSpace X.Ω X.lattice (s ^ 2)) (h : ∀ a,
    IsAlgebraic ℚ (Ψ.1 (rationalToRealPair a))) :
      ∃ N : ℕ, N ≠ 0 ∧ ∀ a, N * Ψ.1 (rationalToRealPair a) ∈ (padicValuationSubring2 ι).toSubring.map e := by
    choose z hz using fun a => Embedding6.exists_preimage_of_is_algebraic e (h a)
    have : z ∈ Submodule.span AlgebraicClosureRat (Set.range y) := by
      refine mem_span_of_embedding_mem_span e ?_
      rw [show e ∘ z = LinearMap.funLeft ℂ ℂ rationalToRealPair Ψ.1 from funext hz]
      refine Submodule.mem_comap.1 (Submodule.span_le.2 ?_ (span Ψ.2))
      rintro _ ⟨b, rfl⟩
      exact Submodule.mem_comap.2 (Submodule.subset_span ⟨_, ⟨b, rfl⟩, funext (y₂ b)⟩)
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 this
    obtain ⟨j, hj⟩ :=
      pow_unbounded_of_one_lt (∑ b, ‖ι (c b)‖) (torsionInput.one_lt_prime_real (p := p))
    refine ⟨p ^ j, pow_ne_zero _ (Fact.out : p.Prime).ne_zero, fun a =>
      ⟨(p ^ j : ℕ) * (∑ b, c b • y b) a, ?_, by
      rw [map_mul, map_natCast, hz]⟩⟩
    change _ ∈ padicValuationSubring2 ι
    rw [Finset.sum_apply, Finset.mul_sum]
    refine sum_mem fun b _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc]
    refine mul_mem (mem_padicValuationSubring_iff2.2 ?_) (y₁ b a)
    rw [map_mul, map_natCast, norm_mul, Nat.cast_pow, norm_pow, torsionInput.norm_prime_eq_inv3,
      inv_pow,
      inv_mul_le_one₀ (pow_pos (one_pos.trans torsionInput.one_lt_prime_real) _)]
    exact (Finset.single_le_sum (fun b _ => norm_nonneg (ι (c b))) (Finset.mem_univ b)).trans hj.le
  choose N N₁ N₂ using fun x : _ × Fin m =>
    scale (∑ j, (t j).1 ω ^ (x.2 : ℕ) • ρ (t j) (G x.1)) fun a' => by
    rw [Submodule.coe_sum, Finset.sum_apply]
    refine Finset.sum_induction _ _ (fun _ _ => IsAlgebraic.add) isAlgebraic_zero fun j _ =>
      ((low.map _).isAlgebraic2.pow _).mul ?_
    obtain ⟨n, n₀, h⟩ := X.exists_nsmul_mem_lattice3 a'
    obtain ⟨u, u₁, secondVolume⟩ := X.exists_label_preimage_preserving_order (t j) (n := 2 * n) (by positivity) a'
    rw [← X.galois_apply_eval (ρ _ (G x.1)).2 (conj _ _) n₀ (secondVolume n h) u₁, ← y₂]
    exact ((AlgebraicClosure.isAlgebraic ℚ).1 _).algHom ((t j).1.toRingHom.comp e).toRatAlgHom
  refine ⟨_, (fun x => ((N x : ℂ) • ∑ j, (t j).1 ω ^ (x.2 : ℕ) • ρ (t j) (G x.1)).1) ∘
    (Fintype.equivFin _).symm,
    (Fintype.equivFin _).surjective.forall.2 fun x => ?_, span.trans (Submodule.span_le.2 ?_)⟩
  · rw [Function.comp_apply, Equiv.symm_apply_apply]
    refine ⟨Subtype.prop (p := (· ∈ latticeSectionSpace X.Ω X.lattice (s ^ 2))) _, fun σ => ?_, N₂ x⟩
    convert conj σ _ using 2
    rw [hNormZero, map_natCast]
    exact congrArg _ ((ht x.1).1 x.2 σ).symm
  rintro _ ⟨b, rfl⟩
  rw [(Fintype.equivFin _).symm.surjective.range_comp]
  refine Submodule.mem_comap (f := Submodule.subtype _).1 (Submodule.span_le.2 ?_ (ht b).2)
  rintro _ ⟨i, rfl⟩
  exact (Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℂ).2 (N₁ (b, i)))).1
    (Submodule.mem_comap.2 (Submodule.subset_span ⟨(b, i), rfl⟩))

theorem integral_section_divisibility : TorsionThetaDivisibility := by
  rintro K _ e g k X w E r s π hr s₀ hs exists_torsion_mul_eval_ne_zero hPointwise27 cont ⟨κ, hNonzero55, hκ⟩
  have r₀ (j) : r ^ j ≠ 0 := by positivity
  have lift (γ : absoluteFixingGroup2 K) : ∃ σ : pointwiseFixingSubgroup2 (e '' K), ∀ z, σ.1 (e z) = e (γ.1 z) :=
    (exists_complex_aut_lifting_aut e γ.1).elim fun σ h => ⟨⟨σ, by
      rintro _ ⟨x, m, rfl⟩; rw [h, γ.2 x m]⟩, h⟩
  have fix {d F} (hd : Even d) (h : IsPeriodicThetaForm X.Ω X.lattice d F) (c : ∀ σ,
    GaloisCompatible σ.1 (X.action σ) F F) {j a}
      (ha : r ^ j • a ∈ X.lattice) {z} (hz : F (rationalToRealPair a) = e z) (γ : absoluteFixingGroup2 K)
        (f : IsResiduePowerAction2 E.e 1 γ.1) : γ.1 z = z := by
    obtain ⟨σ, hσ⟩ := lift γ
    refine e.injective ((hσ z).symm.trans (hz ▸ conjugate_section_eval_of_label hd h (c σ) (r₀ j) ha
      (hPointwise27 σ _ hσ f (j + j) _ ?_)))
    rwa [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, pow_add, mul_nsmul,
      nsmul_inv_nat_cast_smul (r₀ j)]
  refine ⟨?_, fun d F hd h c j a ha z hz lt => ?_⟩
  · obtain ⟨n, Φ, hΦ, span⟩ := exists_integral_invariant_spanning s₀ hs cont hNonzero55 hκ
    have ev := hs.pow_of_ne_zero two_ne_zero
    choose v v₁ v₂ using fun (t : {a // ∃ j, r ^ j • a ∈ X.lattice}) i => (hΦ i).2.2 t
    obtain ⟨m, A, B, rat, back, dual⟩ := exists_integrality_detecting_matrices E e v₁ (fun γ ⟨a, j, ha⟩ => by
      obtain ⟨σ, hσ⟩ := lift γ
      obtain ⟨a', h⟩ := X.exists_galois_label_image σ (r₀ j) a
      exact ⟨⟨a', j, h.smul_mem_of_mem_integral_lattice (r₀ j) ha⟩, funext fun i => e.injective (by
        rw [Function.comp_apply, ← hσ, v₂, v₂,
          conjugate_section_eval_of_label ev (hΦ i).1 ((hΦ i).2.1 σ) (r₀ j) ha h])⟩)
      fun γ f t i => t.2.elim fun _ ha => fix ev (hΦ i).1 (hΦ i).2.1 ha (v₂ t i).symm γ f
    have form (l) : ∑ i, e (A l i) • Φ i ∈ latticeSectionSpace X.Ω X.lattice (s ^ 2) :=
      sum_mem fun i _ => Submodule.smul_mem _ _ (hΦ i).1
    have val (l t) : e ((A *ᵥ v t) l) = (∑ i, e (A l i) • Φ i) (rationalToRealPair t) := by
      simp [mulVec, dotProduct, v₂]
    refine ⟨m, _, ⟨form, fun l j a ha => ⟨_, (back ⟨a, j, ha⟩).2 l, val _ _⟩, fun F h => ?_⟩,
      fun σ l =>
      Finset.sum_induction _ (fun F => GaloisCompatible σ.1 (X.action σ) F F) (fun _ _ => .add)
        (fun _ => ⟨1, one_ne_zero, fun _ _ => map_zero _⟩) fun i _ => ?_⟩
    · generalize hψ : (fun l => ∑ i, e (A l i) • Φ i) = ψ
      simp only [congrFun hψ] at form val ⊢
      obtain ⟨c, rfl⟩ :=
        (Submodule.mem_span_range_iff_exists_fun ℂ (v := ψ)).1 (Submodule.span_le.2 (by
        rintro _ ⟨i, rfl⟩
        refine (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨fun l => e (B i l), sub_eq_zero.1
          (eq_zero_of_vanish_on_power_torsion (X := X) hr (sub_mem (sum_mem fun l _ =>
            Submodule.smul_mem _ _ (form l))
            (show _ ∈ latticeSectionSpace _ _ _ from (hΦ i).1)).1.continuous2 fun j a ha => ?_)⟩
        rw [Pi.sub_apply, ← v₂ ⟨a, j, ha⟩, ← (back _).1, mulVec, dotProduct, map_sum]
        simp [val]) (span h))
      exact ⟨c, rfl, fun q => dual c fun t => t.2.elim fun j ha => by
        simpa only [dotProduct, Function.comp, val, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul] using q j _ ha⟩
    · simpa only [σ.2 _ ⟨_, rat l i, rfl⟩] using ((hΦ i).2.1 σ).smul (e (A l i))
  obtain ⟨u, hu⟩ := IndexSet.inertia_fixed_norm_descent K E.p E.e z (fix hd h c ha hz)
  have val {a : K} : a ∈ valuationSubringAt w ↔ ‖E.e a‖ ≤ 1 :=
    valuation_le_one_iff_norm_le_one2 ⟨E.p, E.e, E.above⟩
  obtain ⟨b, hb⟩ : (show valuationSubringAt w from π) ∣ ⟨u, val.2 (hu ▸ lt.le)⟩ := by
    rw [← Ideal.mem_span_singleton, ← Irreducible.maximalIdeal_eq (R := valuationSubringAt w) exists_torsion_mul_eval_ne_zero]
    refine fun q => q.exists_right_inv.elim fun b hb =>
      (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) lt
      (val.1 b.2)).ne ?_
    rw [hu, ← norm_mul, ← map_mul, show (u : AlgebraicClosureRat) * _ = 1 from congrArg (fun x : valuationSubringAt w =>
      ((x : K) : AlgebraicClosureRat)) hb,
      map_one, norm_one]
  refine ⟨z / (π : K), mem_padicValuationSubring_iff2.2 ?_, by rw [map_div₀, hz]⟩
  rw [map_div₀, norm_div, hu, show (u : AlgebraicClosureRat) = (π : K) * (b : K) from congrArg
    (fun x : valuationSubringAt w => ((x : K) : AlgebraicClosureRat)) hb,
    map_mul, norm_mul]
  exact div_le_one_of_le₀ (mul_le_of_le_one_right (norm_nonneg _) (val.1 b.2)) (norm_nonneg _)

end Reduction24

end

section

open ArithBounds.AbelianVariety2 ArithBounds.IsArithmeticSubgroup
namespace Reduction24

theorem good_reduction_iff_model_condition : GoodReductionCriterion3 := by
  refine fun K _ A w => ⟨fun good => ?_, fun ⟨G, p, _, _, φ⟩ => good_reduction_of_proper_model K A w ⟨G, p, φ⟩⟩
  have model {r : ℕ} (hr : r.Prime) :=
    assemble_reduction_away_from_prime hr good_reduction_of_local_group_law local_group_law_of_complex_estimates good_reduction_of_isomorphic2
    (integrality_criterion_of_lattice_sections hr.two_le) (theta_norm_control_via_retract hr.two_le) integral_section_divisibility
    (theta_ratio_norm_control hr.two_le) exists_lattice_action_and_charts K A w
  obtain ⟨E⟩ : Nonempty (PadicEmbeddingAtPlace w) := (nonempty_padic_embedding_above w).map fun E => ⟨E.p, E.e, E.above⟩
  obtain ⟨G, _, _, ⟨φ⟩⟩ := (Ne.ne_or_ne E.p (show 2 ≠ 3 by decide)).elim
    (fun h => model Nat.prime_two E h.symm good) fun h => model Nat.prime_three E h.symm good
  exact ⟨G, ‹_›, ‹_›, geometricallyConnected_of_proper_flat φ, ⟨φ⟩⟩

end Reduction24

end
