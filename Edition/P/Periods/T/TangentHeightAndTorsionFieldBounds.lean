/- Reading edition
Derives a number field tangent height estimate, bounds Galois extensions controlling theta
conjugation, and obtains bounded torsion values from affine pair covers.
-/

import P.Periods.P.PolarizedPeriodMapsAndThetaProducts
import P.Periods.T.ThetaCertificatesForPeriodRepresentations
import P.Periods.C.ConjugateThetaSectionsAndTraces
import P.AdditionalResults.T.TorsionDensityAndMatrixDescent
import P.Periods.T.ThetaJetChangesAndReducedPointBounds

namespace Reduction24

open MvPolynomial Height BoxCounting IteratedDegreeBounds Module NumberField

section
variable {K : Type} [Field K] [NumberField K] {i : K →+* ℂ} {A M ι σ : Type} [Fintype ι] [Fintype σ]
    [DecidableEq σ] {p : A → ι → ℂ} {t : M → A}
  {x : M → ι → K} {f : σ → ι} {D k : ℕ}

omit [Fintype ι] in
private theorem commonNonvanishing_comp (common : HasSimultaneousNonvanishing p) {κ : Type} (φ : κ → ι) :
    HasSimultaneousNonvanishing fun a => p a ∘ φ := fun τ _ H hH => by
  simpa only [eval_rename] using common τ (fun s => rename φ (H s)) fun s =>
    ⟨(hH s).1.imp fun _ h => h.rename_isHomogeneous, by simpa only [eval_rename] using (hH s).2⟩

omit [Fintype ι] in
private theorem exists_small_number_field_equation [Finite ι] [Nonempty σ] (common : HasSimultaneousNonvanishing p)
    (free : ∀ (Q : MvPolynomial σ ℂ) n, Q.IsHomogeneous n → (∀ a, eval (p a ∘ f) Q = 0) → Q = 0)
    (dependent : ∀ φ : Option σ → ι, ∃ Q : MvPolynomial _ ℂ, Q ≠ 0 ∧ Q.IsHomogeneous D ∧ ∀ a,
      eval (p a ∘ φ) Q = 0)
    (hMatches : ∀ m, RepresentsPoint3 i (x m) (p (t m)))
    (dense : ∀ Q : MvPolynomial ι ℂ, Q.IsHomogeneous D → (∀ m, eval (p (t m)) Q = 0) → ∀ a,
      eval (p a) Q = 0)
    {μ : ℝ} (μ₀ : 0 ≤ μ) (low : ∀ m, logHeight (x m) ≤ μ) (b : ι) :
    ∃ v : (Fin D → Option σ) → K, (∀ a, eval (p a) (map i (equation2 f b v)) = 0) ∧
      (b ∉ Set.range f → ∃ a, eval (p a) (map i (pderiv b (equation2 f b v))) ≠ 0) ∧ (∃ m, v m = 1) ∧
      logHeight v ≤ (Fintype.card σ + 1) ^ D *
        ((Fintype.card σ + 1) ^ D * finrank ℚ K + D * μ) := by
  have := Fintype.ofFinite ι
  let φ : Option σ → ι := fun o => o.elim b f
  obtain ⟨Q, hQNe15, hQ, hWitness⟩ := dependent φ
  obtain ⟨R, hR, hw, hs⟩ :=
    exists_relation_pderiv_none_ne_zero (commonNonvanishing_comp common φ) (Classical.arbitrary σ) free _ Q hQNe15
    hQ hWitness
  obtain ⟨v, v1, v2, v3, hInitialBound4⟩ := exists_small_height_relation i (q := fun a => p a ∘ φ) (t := t)
    (x := fun m => x m ∘ φ) μ₀ (fun m => (hMatches m).imp fun c hc =>
      ⟨hc.1, congrArg (· ∘ φ) hc.2⟩)
    (fun m => (logHeight_comp_le _ _).trans (low m))
    (fun ρ hρ a => by
      simpa [equation2, φ] using dense (equation2 f b ρ) (genericPoly_isHomogeneous b ρ)
        (fun m => by simpa [equation2, φ] using hρ m) a) hR hw hs
  have e : map i (equation2 f b v) = rename φ (∑ m, C (i (v m)) * ∏ j, X (m j)) := by
    simp only [equation2, φ, map_sum, map_mul, map_prod, map_C, map_X, rename_C, rename_X]
  refine ⟨v, fun a => ?_, fun hb => ?_, v3, by simpa using hInitialBound4⟩
  · rw [e, eval_rename]
    exact v1 a
  · simp only [← pderiv_map, e, φ, eval_pderiv_rename_elim hb]
    exact v2

private theorem dense_range_of_nonvanishing_samples (common : HasSimultaneousNonvanishing p)
    (free : ∀ (Q : MvPolynomial σ ℂ) n, Q.IsHomogeneous n → (∀ a, eval (p a ∘ f) Q = 0) → Q = 0)
    (hMatches : ∀ m, RepresentsPoint3 i (x m) (p (t m)))
    (dense : ∀ j ≤ k + Fintype.card ι * D, ∀ Q : MvPolynomial ι ℂ, Q.IsHomogeneous j →
      (∀ m, eval (p (t m)) Q = 0) → ∀ a, eval (p a) Q = 0)
    {E : ι → MvPolynomial ι K} (hE : ∀ b, (E b).IsHomogeneous D)
    (h0 : ∀ b ∉ Set.range f, ∃ a, eval (p a) (map i (E b)) ≠ 0) (r : ℕ) :
    IteratedDegreeBounds.HasDenseRange r k f {y | ∃ m, y = x m ∧ ∀ b ∉ Set.range f, eval y (E b) ≠ 0} := by
  classical
  intro S hS h
  have key : ∀ (Q : MvPolynomial σ K) (j : ℕ), j ≤ k → Q.IsHomogeneous j →
      (∀ u ∈ (· ∘ f) '' {y | ∃ m, y = x m ∧ ∀ b ∉ Set.range f, eval y (E b) ≠ 0}, eval u Q = 0) →
        Q = 0 := by
    intro Q j hj hQ hz
    by_contra hQNe15
    let s : Finset ι := Finset.univ.filter (· ∉ Set.range f)
    have hG : (rename f Q * ∏ b ∈ s, E b).IsHomogeneous (j + ∑ _b ∈ s, D) :=
      hQ.rename_isHomogeneous.mul (IsHomogeneous.prod _ _ _ fun b _ => hE b)
    have hle : j + ∑ _b ∈ s, D ≤ k + Fintype.card ι * D := by
      rw [Finset.sum_const, smul_eq_mul]
      exact add_le_add hj (Nat.mul_le_mul_right D (Finset.card_le_univ s))
    have h1 := dense _ hle _ (hG.map i) fun m => ((hMatches m).eval_eq_zero hG).2 (by
      rw [map_mul, map_prod, mul_eq_zero, eval_rename]
      refine or_iff_not_imp_right.2 fun hp => hz _ ⟨x m, ⟨m, rfl, fun b hb => ?_⟩, rfl⟩
      exact Finset.prod_ne_zero_iff.1 hp b (Finset.mem_filter.2 ⟨Finset.mem_univ b, hb⟩))
    obtain ⟨a, ha⟩ := common (Option s)
      (fun o => map i (o.elim (rename f Q) fun b => E b)) fun o => by
        rcases o with _ | b
        · refine ⟨⟨j, hQ.rename_isHomogeneous.map _⟩, not_forall.1 fun hq => hQNe15 ?_⟩
          refine map_injective _ i.injective ((free _ j (hQ.map _) fun a =>
            ?_).trans (map_zero _).symm)
          rw [← eval_rename, ← map_rename]
          exact hq a
        · exact ⟨⟨D, (hE b).map _⟩, h0 b (Finset.mem_filter.1 b.2).2⟩
    have h2 := h1 a
    rw [map_mul, map_mul, map_prod, map_prod] at h2
    exact mul_ne_zero (ha none) (Finset.prod_ne_zero_iff.2 fun b hb => ha (some ⟨b, hb⟩)) h2
  by_contra! hNonzero
  choose! w hw using fun H hH => (h H hH).2
  refine Finset.prod_ne_zero_iff.2 (fun H hH => (h H hH).1) (MvPolynomial.funext fun y => ?_)
  rw [map_zero]
  refine IsBlockHomogeneous.eval_eq_zero_of_homogeneous_transfer (T := Set.univ) (fun Q j hj hQ hz u _ => by
    rw [key Q j hj hQ hz, map_zero])
    ⟨_, IsWeightedHomogeneous.prod S _ w hw⟩ ((totalDegree_finsetProd _ _).trans hS) (fun u hu =>
      ?_)
    (fun j l => y (j, l)) fun _ => trivial
  choose y' hy' hu using hu
  obtain ⟨H, hH, hz⟩ := hNonzero y' hy'
  rw [map_prod]
  refine Finset.prod_eq_zero hH ?_
  simpa only [← hu, Function.comp_apply] using hz

end

theorem height_gap_mul_le_number_field {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (h : HeightFunctions.EliminationBound e C) {K : Type}
    [Field K] [NumberField K]
    (i : K →+* ℂ) {A M ι : Type} [Fintype ι] {g n r D : ℕ}
    {p : A → ι → ℂ} (T : A → Matrix ι (Option (Fin g)) ℂ) (common : HasSimultaneousNonvanishing p)
    (kernel : ∀ j (Q : MvPolynomial ι ℂ), Q.IsHomogeneous j → (∀ a, eval (p a) Q = 0) →
      ∀ a j, ∑ b, eval (p a) (pderiv b Q) * T a b j = 0) (rank : ∀ a, rowMinor (T a) ≠ 0)
    (dependent : ∀ f : Option (Option (Fin g)) → ι, ∃ Q : MvPolynomial _ ℂ, Q ≠ 0 ∧
      Q.IsHomogeneous D ∧
      ∀ a, eval (p a ∘ f) Q = 0) (hι : Fintype.card ι ≤ n) (hD : D ≤ n) (hg : g ≤ n) {t : M →
        A} {x : M → ι → K}
    (hMatches : ∀ m, RepresentsPoint3 i (x m) (p (t m)))
    (dense : ∀ j ≤ iteratedDegreeCutoff e n r + n * n, ∀ Q : MvPolynomial ι ℂ, Q.IsHomogeneous j →
      (∀ m, eval (p (t m)) Q = 0) → ∀ a, eval (p a) Q = 0) {η μ : ℝ} (μ₀ : 0 ≤ μ) (low : ∀ m,
        logHeight (x m) ≤ μ)
    (importedHeightGapProof : ∀ m π, RepresentsPoint3 i π (rowMinor (T (t m))) → η + (g + 1) * logHeight (x m) ≤ logHeight π) :
    r * η ≤ dimensionGrowthFactor n * (μ + finrank ℚ K) +
      (∑ m ∈ Finset.range (iteratedDegreeCutoff e n r),
        C m (finrank ℚ K) : ℕ) * (1 + Real.log |(discr K : ℝ)|) := by
  classical
  obtain ⟨f, free⟩ := exists_algebraically_independent_selection T common kernel fun a => Function.ne_iff.1 (rank a)
  choose ρ rho4 derivBound4 hSwapFixThree hFourBound2 using exists_small_number_field_equation common free dependent hMatches
    (dense D (hD.trans ((Nat.le_mul_self n).trans (Nat.le_add_left _ _)))) μ₀ low
  have inj : Function.Injective f := fun l j o => X_injective (R := ℂ) (sub_eq_zero.1 (free _ 1
    ((isHomogeneous_X ℂ l).sub (isHomogeneous_X ℂ j)) fun a => by simp [o]))
  have hPowBound8 : (g + 2) ^ D ≤ (n + 2) ^ n :=
    (Nat.pow_le_pow_left (by omega) D).trans (Nat.pow_le_pow_right (by omega) hD)
  have hDataZ : Fintype.card (ι × (Fin D → Option (Option (Fin g)))) ≤ n * (n + 2) ^ n := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_option, Fintype.card_option,
      Fintype.card_fin,
      Fintype.card_fin]
    exact Nat.mul_le_mul hι hPowBound8
  have hMapRelation := Nat.mul_le_mul_left r hι
  have key := height_bound_of_dense_points (n := n * (n + 2) ^ n + r * n + r + n + 1) (r := r) (R := Lemmas2 D f)
    (z := fun s : _ × _ => ρ s.1 s.2) (η := η) h inj (by omega) (by
      omega) (fun b _ => universalPoly_small (by omega) b) μ₀
    (fun y hy => ?_) (dense_range_of_nonvanishing_samples (D := D - 1) common free hMatches
      (fun j hj => dense j (hj.trans (Nat.add_le_add_left (Nat.mul_le_mul hι (by omega)) _)))
      (fun b => (genericPoly_isHomogeneous b (ρ b)).pderiv) derivBound4 r)
  · have hz : logHeight (fun s : _ × _ => ρ s.1 s.2) ≤
        (n * ((n + 2) ^ n * ((n + 2) ^ n + n)) : ℕ) * (μ + finrank ℚ K) := by
      refine ((BoxCounting.log_height_uncurry_le_sum2 ρ hSwapFixThree).trans (Finset.sum_le_sum fun b _ =>
        hFourBound2 b)).trans ?_
      have h1 : ((Fintype.card (Option (Fin g)) : ℝ) + 1) ^ D ≤ (n + 2) ^ n := by
        rw [Fintype.card_option, Fintype.card_fin]
        exact_mod_cast hPowBound8
      have h2 : (D : ℝ) ≤ n := Nat.cast_le.2 hD
      have h3 : (Fintype.card ι : ℝ) ≤ n := Nat.cast_le.2 hι
      have h4 : (0 : ℝ) ≤ (n + 2) ^ n := by positivity
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      push_cast
      rw [mul_assoc, mul_assoc]
      gcongr
      nlinarith [mul_nonneg h4 μ₀, mul_le_mul_of_nonneg_right h2 μ₀, n.cast_nonneg (α := ℝ)]
    have h5 := mul_le_mul (add_le_add_left (Nat.cast_le (α := ℝ).2 hDataZ) 1) hz (logHeight_nonneg _)
      (by positivity)
    rw [iteratedDegreeCutoff, dimensionGrowthFactor]
    push_cast at key h5 ⊢
    linarith
  · obtain ⟨m, rfl, hs⟩ := hy
    simp only [specialize_universalPoly]
    have h1 (b) (hb : b ∉ Set.range f) :
        eval (x m) (equation2 f b (ρ b)) = 0 ∧ eval (x m) (pderiv b (equation2 f b (ρ b))) ≠ 0 :=
      ⟨((hMatches m).eval_eq_zero (genericPoly_isHomogeneous b (ρ b))).1 (rho4 b _), hs b hb⟩
    refine ⟨nondegenerate_of_simple_roots h1, low m, fun v hWitness => ?_⟩
    rw [Fintype.card_option, Fintype.card_fin, Nat.cast_add_one]
    refine importedHeightGapProof m _ ?_
    obtain ⟨κ, hκ, hp⟩ := hMatches m
    have h2 := minors_eq_det_smul_tangentMinors i hκ h1 hWitness (T (t m)) fun b _ j => by
      rw [← hp, ← map_genericPoly]
      exact kernel D _ ((genericPoly_isHomogeneous b (ρ b)).map _) (rho4 b) _ j
    exact ⟨_, fun o => rank (t m) (h2.trans (by rw [o, zero_smul])), h2⟩

end Reduction24

section

open ArithBounds ArithBounds.AbelianVariety2 ArithBounds.ThetaUniformization ArithBounds.Embedding6 ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix Module

open Polynomial IntermediateField in
private theorem exists_galois_extension_finrank_le (F : AlgebraicIntermediateField) [NumberField F] :
    ∃ (L : AlgebraicIntermediateField) (_ : NumberField L) (_ : IsGalois ℚ L), F ≤ L ∧
      finrank ℚ L ≤ (finrank ℚ F).factorial := by
  classical
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ F
  have int : IsIntegral ℚ α := .of_finite ℚ α
  have sep := (minpoly.irreducible int).separable
  have := adjoin_rootSet_isSplittingField
    (IsAlgClosed.splits ((minpoly ℚ α).map (algebraMap ℚ RationalAlgebraicClosure)))
  have := IsSplittingField.finiteDimensional (adjoin ℚ ((minpoly ℚ α).rootSet RationalAlgebraicClosure))
    (minpoly ℚ α)
  have : Fact ((minpoly ℚ α).map (algebraMap ℚ RationalAlgebraicClosure)).Splits := ⟨IsAlgClosed.splits _⟩
  refine ⟨adjoin ℚ ((minpoly ℚ α).rootSet RationalAlgebraicClosure), {}, .of_separable_splitting_field sep, ?_,
    ?_⟩
  · refine (lift_top ℚ F).ge.trans ?_
    rw [← hα, lift_adjoin_simple, adjoin_simple_le_iff]
    exact subset_adjoin _ _ ((mem_rootSet_of_ne (minpoly.ne_zero int)).2
      (minpoly.aeval_algHom _ F.val α))
  · rw [(IsSplittingField.algEquiv _ (minpoly ℚ α)).toLinearEquiv.finrank_eq,
      ← Polynomial.Gal.card_of_separable sep]
    refine (Nat.card_le_card_of_injective _
      (Polynomial.Gal.galActionHom_injective _ RationalAlgebraicClosure)).trans ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, card_rootSet_eq_natDegree sep this.1]
    exact Nat.factorial_le (minpoly.natDegree_le α)

variable {K : AlgebraicIntermediateField} [NumberField K] {A : AbelianVariety4 K} {e : RationalAlgebraicClosure →+* ℂ} {g k N : ℕ}
    {Ω : Matrix (Fin g) (Fin g) ℂ}
  {j : RealCoordinatePair (Fin g) →+ Abelian2.ComplexPoints2 A e}

theorem exists_bounded_theta_galois_extension (t : Abelian2.IsPeriodUniformization A Ω j) (k₀ : k ≠ 0) (exponent : ∀ l,
    j (k • integerToRealPair l) = 0) (N₀ : N ≠ 0) (hBound104 : 8 ∣ N) :
    ∃ (L : AlgebraicIntermediateField) (_ : NumberField L) (_ : IsGalois ℚ L), K ≤ L ∧
      finrank ℚ L ≤ (((4 * N ^ 2 * k) ^ (2 * g)).factorial * finrank ℚ K * 16).factorial ∧
      ∀ (σ : RingAut ℂ) (hσ : ∀ z ∈ K, σ (e z) = e z), (∀ z ∈ L, σ (e z) = e z) → ∀ a a',
        isTorsionPair a →
        Abelian2.complexPointAutAction A hσ (j a) = j a' → ∃ t : ℂ,
          σ ∘ thetaCoordinate2 N Ω ((N : ℝ) • a) = t • thetaCoordinate2 N Ω ((N : ℝ) • a') := by
  have s := t.sg
  obtain ⟨ε, hε⟩ := oddChar.exists_algebraic_exp_pi_i_lift e
  obtain ⟨_, _, X, π, exists_model_with_given_periods, rfl, hπ⟩ := Abelian2.exists_model_of_period_uniformization t hε
  have T₀ : 4 * N ^ 2 * k ≠ 0 := by positivity
  have fin := finite_geometric_torsion2 geometric_division_and_torsion A T₀
  obtain ⟨L₁, _, le₁, hSecondRow, hFixOne⟩ := TorsionTower.exists_torsion_field_of_bounded_degree
    (DistribMulAction.toAddMonoidEnd (absoluteFixingGroup K) (AlgebraicPoints2 A))
      fin (geometric_division_and_torsion _ A _ T₀).2.le (exists_finite_fixer_of_finite_set fin)
  obtain ⟨L₂, _, le₂, root, logGap, -⟩ :=
    TorsionTower.exists_bounded_extension_root_of_unity (K := L₁) (ζ := ε (1 / 8)) (N := 16) (by decide)
    (e.injective (by rw [map_pow, hε, map_one, ← zpow_natCast, ← expPiI_intCast_mul,
      exp_pi_i_eq_of_add_two_int (t      := 0) 1 (by push_cast; ring), exp_pi_i_zero]))
  obtain ⟨L, _, _, hScaleBound2, hLSpec2⟩ := exists_galois_extension_finrank_le L₂
  rw [t.dim] at hSecondRow
  refine ⟨L, ‹_›, ‹_›, le₁.trans (le₂.trans hScaleBound2), hLSpec2.trans (Nat.factorial_le
    (logGap.trans (Nat.mul_le_mul_right _ hSecondRow))), fun σ hσ hL a a' r p => ?_⟩
  obtain ⟨γ, hγ⟩ := exists_fixing_group_elem_of_complex_aut e hσ
  replace hL (z) (m : z ∈ L₂) : γ.1 z = z := e.injective ((hγ z).symm.trans (hL z (hScaleBound2 m)))
  have inj := map_points_injective_of_fields A (i := algebraMap K RationalAlgebraicClosure) e rfl
  have act (Q : AlgebraicPoints2 A) :
    Abelian2.complexPointAutAction A hσ (Points2.mapPoints A e rfl Q) = Points2.mapPoints A e rfl (γ • Q) :=
    (Abelian2.map_point_comp rfl _ _ (complex_aut_comp_fixes_subfield_embedding hσ) Q).trans
      (Abelian2.map_point_comp (RingHom.ext fun z => (hγ z).symm) _ _ _ Q).symm
  have fix {n : ℕ} (d : n ∣ 4 * N ^ 2 * k) (Q : AlgebraicPoints2 A) (h : n • Q = 0) : γ • Q = Q :=
    (hFixOne γ).1 (fun z m => hL z (le₂ m)) Q (d.elim fun c q => by rw [q, mul_nsmul, h, nsmul_zero])
  have zero (a) (h : a ∈ integerLattice2 _) : π (k • a) = 0 :=
    inj ((mem_lattice_iff_eq_int_pair.1 (rat_pair_mem_lattice_iff.2 h)).elim fun l q => by
    rw [map_nsmul, map_nsmul, hπ, q, ← map_nsmul, exponent, map_zero])
  obtain ⟨c, θ, thetaRelation, law⟩ := (exists_model_with_given_periods.identity_period_family k₀ zero).exists_theta_data_with_action_lifts
  obtain ⟨a, rfl⟩ := exists_rational_pair_of_torsion r
  obtain ⟨n, n₀, q⟩ := exists_nsmul_mem_lattice a
  obtain ⟨U, ⟨-, u₁⟩, secondVolume⟩ :=
    law γ (exists_model_with_given_periods.identity_level_eight_action_lift k₀ zero (hL _ root) (fix (Nat.mul_dvd_mul_right
    ((hBound104.trans (dvd_pow_self N two_ne_zero)).mul_left 4) k))) (4 * N ^ 2 * n) (by positivity)
  replace secondVolume : ∀ a, (4 * N ^ 2 * n) • a ∈ integerLattice2 _ → γ • π a = π (U a) :=
    fun a h => secondVolume a h ()
  have hThetaRel2 := X.thetaData2.hThetaRel2 2 le_rfl
  have up {m n : ℕ} {a : RationalCoordinatePair (Fin g)} (d : m ∣ n) (h : m • a ∈ integerLattice2 _) :
    n • a ∈ integerLattice2 _ :=
    d.elim fun c q => by rw [q, mul_nsmul]; exact nsmul_mem h c
  have one (a) (h : (4 * N ^ 2) • a ∈ integerLattice2 _) : U a - a ∈ integerLattice2 _ :=
    exists_model_with_given_periods.ker.1 (by
    rw [AddMonoidHom.mem_ker, map_sub, ← secondVolume a (up (dvd_mul_right _ _) h),
      fix dvd_rfl _ (by rw [← map_nsmul, mul_nsmul, zero _ h]), sub_self])
  have c₀ : c ≠ 0 := (exists_nonzero_half_theta_translate thetaRelation 0).elim fun _ => left_ne_zero_of_mul
  have val (m a b) :
    thetaCoordinates m X.Ω (rationalToRealPair a) b = c * e (rationalThetaCoordinates m ε θ a b) := by
    rw [← rational_theta_coordinates_eq, rationalThetaCoordinates, rationalThetaCoordinates, map_mul, thetaRelation.ex, thetaRelation.hFourier,
      mul_left_comm]
  replace q := up (dvd_mul_left n (4 * N ^ 2)) q
  have key (b) :
    σ (thetaCoordinates N X.Ω (rationalToRealPair a) b) = σ c / c * thetaCoordinates N X.Ω
    (rationalToRealPair (U a)) b := by
    obtain ⟨y, y₁, y₂, y₃⟩ :=
      exists_lattice_shift_trivial_phase2 hThetaRel2 N₀ (fun x h => one x (up ⟨2, by
        ring⟩ h)) (nsmul_bounded_pair_mem_lattice N₀ b)
    have hDegBound7 := up (n := 4 * N ^ 2 * n) ⟨4 * N * n, by ring⟩ (nsmul_bounded_pair_mem_lattice N₀ b)
    have auxWidth : (4 * N ^ 2 * n) • N • a ∈ integerLattice2 _ := by rw [smul_comm]; exact nsmul_mem q N
    have normalize_permutation_endpoints := (theta_satisfies_addition_law s one_ne_zero).hPeriodic18 (N • U a + boundedToRationalPair b) y y₁
    beta_reduce at normalize_permutation_endpoints
    rw [thetaRelation.hFourier, thetaRelation.hFourier, mul_left_comm, mul_right_inj' c₀, ← hε, ← map_mul, e.injective.eq_iff] at normalize_permutation_endpoints
    rw [val, val, map_mul, hγ, div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_left₀ _ c₀,
      rationalThetaCoordinates, rationalThetaCoordinates, map_mul γ.1,
      (u₁ _ hDegBound7).2 _ auxWidth, (u₁ _ (by rw [smul_add]; exact add_mem auxWidth hDegBound7)).1, map_add, map_nsmul, y₂,
        ← add_assoc, normalize_permutation_endpoints,
      ← mul_assoc, ← hThetaRel2.add, ← mul_one (ε (rationalSymplecticPairing (boundedToRationalPair b) _)), ← y₃,
        ← hThetaRel2.add]
    congr 4
    simp only [rationalSymplecticPairing, Prod.fst_add, Prod.snd_add, add_dotProduct,
      dotProduct_comm (N • U a).1,
      dotProduct_comm (N • U a).2]
    ring
  obtain ⟨l, hl⟩ := mem_lattice_iff_eq_int_pair.1 (t.ker.1 (show j (rationalToRealPair (U a) - a') = 0 by
    rw [map_sub, ← p, ← hπ, ← hπ, act, secondVolume a q, sub_self]))
  rw [sub_eq_iff_eq_add'.1 hl, s.theta_coords_add_lattice_of_even (even_iff_two_dvd.2 (.trans (by
    decide) hBound104))] at key
  refine ⟨σ c / c * expPiI (N ^ 2 * symplecticPairing3 a' (integerToRealPair l)), funext fun b => ?_⟩
  rw [Function.comp_apply, Pi.smul_apply, theta_coord_eq_translate s, theta_coord_eq_translate s,
    smul_eq_mul, mul_assoc]
  exact key b

end Reduction24

end

section

open ArithBounds.AbelianVariety2 ArithBounds.IsArithmeticSubgroup ArithBounds.Embedding6 ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix Module NumberField Height

variable {g k M : ℕ}

section
variable {C : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)} (X : GaloisThetaSystem2 g k C Γ)

theorem GaloisThetaSystem2.exists_scaled_cover {n : ℕ} (n₀ : n ≠ 0) :
    ∃ Y : GaloisThetaSystem2 g (k * n) C Γ, Y.Ω = X.Ω ∧ Y.action = X.action ∧
    ∀ a, Y.map a = X.map ((n : ℝ)⁻¹ • a) := by
  have r₀ : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n₀
  have back (a : RealCoordinatePair (Fin g)) : n • (n : ℝ)⁻¹ • a = a := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ r₀]
  have down (a : RealCoordinatePair (Fin g)) (h : X.map ((n : ℝ)⁻¹ • a) = 0) : X.map a = 0 := by
    rw [← back a, map_nsmul, h, smul_zero]
  refine ⟨⟨X.Ω, X.map.comp (LinearMap.lsmul ℝ _ (n : ℝ)⁻¹).toAddMonoidHom, X.action, X.isPeriodMatrix,
    mul_ne_zero X.ne_zero n₀, fun y => ?_, fun a h => ?_, fun l => ?_, fun σ => ?_⟩, rfl, rfl,
      fun _ => rfl⟩
  · obtain ⟨a, rfl⟩ := X.surjective y
    exact ⟨(n : ℝ) • a, congrArg X.map (inv_smul_smul₀ r₀ a)⟩
  · obtain ⟨l, hl⟩ := X.integral _ h
    exact ⟨(n : ℤ) • l, by
      rw [lattice_cast_zsmul, ← hl, Int.cast_natCast]; exact (smul_inv_smul₀ r₀ a).symm⟩
  · refine (congrArg X.map ?_).trans (X.exponent l)
    change (n : ℝ)⁻¹ • (k * n) • integerToRealPair l = _
    rw [mul_smul, smul_comm, smul_comm _ n, back]
  · obtain ⟨F, holomorphic, period, law⟩ := X.conjugate σ
    refine ⟨F, holomorphic, fun l h => period l (down l h), fun m m₀ => ?_⟩
    obtain ⟨U, d, h⟩ := law m m₀
    refine ⟨U, d, fun a o => ⟨?_, (h a (down _ o)).2.1, fun b q =>
      (h a (down _ o)).2.2 b (down _ q)⟩⟩
    exact (h ((n : ℝ)⁻¹ • a) ((congrArg X.map (smul_comm _ _ _)).trans o)).1.trans
      (congrArg X.map (U.map_smul _ _))

theorem GaloisThetaSystem2.kernel_and_lattice_torsion {u : (Fin g → ℂ) → C} (map : ∀ a, X.map a = u (periodMap X.Ω a)) :
    (∀ z, u z = 0 → z ∈ periodLattice3 X.Ω) ∧ ∀ z ∈ periodLattice3 X.Ω, k • u z = 0 := by
  have exists_pow_fixed (m : symplecticIndex g → ℤ) :
      periodMap X.Ω (integerToRealPair (m ∘ .inl, m ∘ .inr)) = fromCols X.Ω 1 *ᵥ fun j =>
        (m j : ℂ) := by
    simp [fromCols_mulVec, periodMap]
    rfl
  refine ⟨fun z o => ?_, ?_⟩
  · obtain ⟨P, hP⟩ := X.isPeriodMatrix.exists_period_map_equiv
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP, ← map] at o
    obtain ⟨l, rfl⟩ := X.integral a o
    exact ⟨Sum.elim l.1 l.2, ((congrFun hP _).trans (exists_pow_fixed (Sum.elim l.1 l.2))).symm⟩
  · rintro _ ⟨m, rfl⟩
    refine (congrArg (fun v => k • u v) (exists_pow_fixed m)).symm.trans ?_
    rw [← map, ← map_nsmul, X.exponent]

private theorem GaloisThetaSystem2.finite_scaled_translate_values (M₀ : M ≠ 0) (d : 16 * k ∣ M) (κ : ℂ) :
    {z | ∃ b x, X.map (M • x) = 0 ∧ z = κ * X.translatedTheta b x}.Finite := by
  have pos : 0 < 2 * M ^ 2 := by positivity
  have one : expPiI (1 / M ^ 2) ^ (2 * M ^ 2) = 1 := by
    have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M₀
    rw [← zpow_natCast, ← expPiI_intCast_mul, exp_pi_i_eq_of_add_two_int (t := 0) 1 (by push_cast; field_simp; ring),
      exp_pi_i_zero]
  refine (((Polynomial.nthRoots (2 * M ^ 2) (1 : ℂ)).toFinset.finite_toSet.image2
    (fun u r => κ * (u * thetaNullValue M X.Ω r)) Set.finite_univ).insert 0).subset ?_
  rintro _ ⟨b, x, hx, rfl⟩
  rcases X.translate_eq_zero_or_phase_mul_theta M₀ d b hx with v | ⟨n, r, v⟩
  · exact .inl (by rw [v, mul_zero])
  refine .inr ⟨expPiI (1 / M ^ 2) ^ n, ?_, r, trivial, by rw [v]⟩
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_nthRoots pos, ← zpow_natCast,
    ← _root_.zpow_mul,
    mul_comm n, _root_.zpow_mul, zpow_natCast, one, _root_.one_zpow]

end

variable {K : AlgebraicIntermediateField} [NumberField K] {A : AbelianVariety5 K} {e : RationalAlgebraicClosure →+* ℂ}
    {F : AnalyticUniformization2 A e g}
  {X : GaloisThetaSystem2 g k (Points4 A (e.comp (algebraMap K RationalAlgebraicClosure))) (pointwiseFixingSubgroup2 (e '' K))}

omit [NumberField K] in
private theorem AnalyticUniformization2.CoversSystem.exists_finite_set_fixing_torsion (c : F.CoversSystem X) {N : ℕ} (N₀ : N ≠ 0) :
    ∃ S : Finset RationalAlgebraicClosure,
    ∀ σ : pointwiseFixingSubgroup2 (e '' K), (∀ z ∈ S, σ.1 (e z) = e z) → ∀ y, N • y = 0 →
      X.action σ y = y := by
  obtain ⟨S, hS⟩ :=
    exists_finite_fixer_of_finite_set (s := {P | N • P = 0})
    (finite_geometric_torsion2 geometric_division_and_torsion (Abelian2.toVariety4 A) N₀)
  refine ⟨S, fun σ h y hy => ?_⟩
  obtain ⟨P, hP, rfl⟩ := F.exists_torsion_point_preimage N₀ hy
  obtain ⟨γ, hγ⟩ := exists_restriction_to_alg_closure e σ.1
  let s : absoluteFixingGroup2 K := ⟨γ, fun z m => e.injective ((hγ z).trans (σ.2 _ ⟨z, m, rfl⟩))⟩
  exact (c.action_exp_eq_galois_smul (γ := s) (fun z => (hγ z).symm) P).trans
    (congrArg _ (hS s (fun z m => e.injective ((hγ z).trans (h z m))) P hP))

theorem AnalyticUniformization2.CoversSystem.exists_split_bounded_translates (c : F.CoversSystem X) (M₀ : M ≠ 0) (d : 16 * k ∣ M) :
    ∃ (B : ℕ) (κ ω : ℂ), κ ≠ 0 ∧ X.IsAdmissible16 M B ω ∧ ∀ b, X.HasBoundedTorsionValues M B (κ • X.translatedTheta b) ∧
      ∀ σ : RingAut ℂ, σ ω = ω → ∀ x, X.map (M • x) = 0 →
        σ (κ * X.translatedTheta b x) = κ * X.translatedTheta b x := by
  obtain ⟨S, hS⟩ := c.exists_finite_set_fixing_torsion (N := (16 * M) ^ 2) (by positivity)
  obtain ⟨N, hN, map⟩ := c.1
  obtain ⟨ker, exp⟩ := X.kernel_and_lattice_torsion (u := fun z => F.exp (N *ᵥ z)) map
  obtain ⟨e', ε, _, _, Y, ρ, -, eq, -⟩ :=
    Abelian2.period_uniformization_of_kernel_data (A := Abelian2.toVariety4 A) (u := F.exp) F.dim_eq
    ⟨F.exponential.1, F.exponential.2, F.exponential.3, F.exponential.4⟩ X.isPeriodMatrix hN X.ne_zero
    (fun z o => (ker z o).imp fun _ => Eq.symm) fun a => exp _ ⟨a, rfl⟩
  have thetaRelation := eq ▸ Y.thetaRelation
  have even : Even M := even_iff_two_dvd.2 (.trans (.mul_right (by decide) _) d)
  obtain ⟨b₀, n₀⟩ := Function.ne_iff.1 (thetaNullValues_ne_zero X.isPeriodMatrix even M₀)
  have alg := fun b m x (m₀ : m ≠ 0) => X.normalized_translate_isAlgebraic M₀ d thetaRelation n₀ b (x := x) m₀
  have fin := X.finite_scaled_translate_values M₀ d (thetaNullValue M X.Ω b₀)⁻¹
  generalize hW :
    {z | ∃ b x, X.map (M • x) = 0 ∧ z = (thetaNullValue M X.Ω b₀)⁻¹ * X.translatedTheta b x} = W at fin
  have : Finite (W ∪ e '' S : Set ℂ) := fin.union (S.finite_toSet.image e)
  let L := IntermediateField.adjoin ℚ (W ∪ e '' S)
  have : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_adjoin (by
    rintro _ (h | ⟨z, -, rfl⟩)
    · obtain ⟨b, x, hx, rfl⟩ := hW.ge h
      exact (alg b M x M₀ hx).isIntegral
    · exact (((AlgebraicClosure.isAlgebraic ℚ).1 z).algHom e.toRatAlgHom).isIntegral)
  have : NumberField L := {}
  have mem {z} (h : z ∈ W ∪ e '' S) : z ∈ L := IntermediateField.subset_adjoin ℚ _ h
  have val {b x} (hx : X.map (M • x) = 0) : (thetaNullValue M X.Ω b₀)⁻¹ * X.translatedTheta b x ∈ W :=
    hW.le ⟨b, x, hx, rfl⟩
  obtain ⟨ω, low, orbit, fix⟩ :=
    exists_bounded_field_separator (algebraMap L ℂ) (B := finrank ℚ L + (discr L).natAbs)
    le_self_add le_add_self
  generalize finrank ℚ L + (discr L).natAbs = B at low orbit
  obtain ⟨r, hr⟩ :=
    ((fin.preimage (f := algebraMap L ℂ) (algebraMap L ℂ).injective.injOn).image
    logHeight₁).bddAbove
  obtain ⟨H, hH⟩ := exists_nat_ge r
  refine ⟨B * 2 ^ B + 2 + B + H, (thetaNullValue M X.Ω b₀)⁻¹, ω, inv_ne_zero n₀, ⟨low.mono (Nat.cast_le.2 (by
    omega)),
    (Set.encard_le_encard (by
      rintro _ ⟨σ, rfl⟩; exact ⟨_, rfl⟩)).trans (orbit.trans (Nat.cast_le.2 (by omega))),
    fun σ u => hS σ fun z m => fix _ u ⟨_, mem (.inr ⟨z, m, rfl⟩)⟩⟩, fun b =>
      ⟨⟨alg b, fun x hx => ?_⟩,
    fun σ u x hx => fix σ u ⟨_, mem (.inl (val hx))⟩⟩⟩
  exact ⟨L, _, _, algebraMap L ℂ, ⟨_, mem (.inl (val hx))⟩, rfl,
    ((hr ⟨_, val hx, rfl⟩).trans hH).trans
    ((Nat.cast_le.2 le_add_self).trans (le_mul_of_one_le_right (Nat.cast_nonneg _)
      (Nat.one_le_cast.2 finrank_pos)))⟩

end Reduction24

end
