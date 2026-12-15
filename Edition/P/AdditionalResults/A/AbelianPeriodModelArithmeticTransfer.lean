/- Reading edition
Relates scheme and period models of abelian varieties, then combines theta estimates,
torsion bounds and enumeration results to obtain arithmetic corollaries.
-/

import P.Periods.C.CanonicalPeriodEncodingSelection
import P.Periods.G.GoodReductionSearchSoundness
import P.Periods.N.NontrivialInertiaInEveryDimension
import P.Periods.H.HeightBoundsToUniformBounds
import P.Periods.T.ThetaIntegralityAndGoodReduction
import P.Periods.T.TorsionBoundsFromWeightedTangentHeights
import P.Periods.R.RationalTorsionCountsAndBaseChange
import P.AdditionalResults.A.AbelianEnumerationAndComputableBounds

open ArithBounds ArithBounds.AbelianVariety2 ArithBounds.IsArithmeticSubgroup ArithBounds.EffectiveBounds ArithBounds.ThetaAlgebraization ArithBounds.CoordinateBoundParameters
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
    Height Module
  Matrix IsDedekindDomain Reduction24 Presentation3 PeriodEncodingEnumeration

namespace AbelianSetting2

open AbelianVarietyEnumeration (enumerationCountBound)

variable {K : Ground2} {A B : AbelianVariety2 K} {b n m g : ℕ}

abbrev AbelianVariety2.toPeriodVariety {F : Type} [Field F] (A : AbelianVariety2 F) : AbelianVariety5 F :=
  ⟨A.X, A.grp, A.proper, A.integral⟩

abbrev ofPeriodVariety (A : AbelianVariety5 K) : AbelianVariety2 K := ⟨.mk A.X, A.proper, A.integral⟩

private theorem inertia_fixes_torsion_iff {w} : A.InertiaFixesPrimeToResidueTorsion w ↔ InertiaFixesTorsion2 A.toPeriodVariety w :=
  ⟨fun h s ⟨E, hs⟩ n P hn hP => Points4.ext (h E.p E.e (.ofRingEquiv (f := s.1) fun z =>
    s.2 z z.2) n P.toOverHom E.above
      (fun z hz => (pow_one z ▸ hs z hz :)) (by simpa [dividesInteger] using hn) hP),
    fun h p _ e s n P he hs hn hP => congrArg Points4.toSchemeHom (h ⟨s.toRingEquiv,
      fun z hz => s.commutes ⟨z, hz⟩⟩
      ⟨⟨p, e, he⟩, by simpa [IsResiduePowerAction2] using hs⟩ n (.ofMul P) (by
        simpa [dividesInteger] using hn) hP)⟩

private theorem goodReduction_iff [NumberField K] {w} : A.HasGoodReductionAt7 w ↔ InertiaFixesTorsion2 A.toPeriodVariety w :=
  (good_reduction_iff_model_condition K A.toPeriodVariety w).symm

private theorem goodReductionAwayFrom_iff [NumberField K] {δ : 𝓞 K} :
    A.HasGoodReductionAwayFrom b δ ↔ Reduction24.HasGoodReductionAwayFrom b (δ : K) A.toPeriodVariety :=
  and_congr_right' (forall_congr' fun _ =>
    ⟨fun h E u => goodReduction_iff.1 (h ((norm_eq_one_iff_not_mem_prime E δ).1 u)),
    fun h u => goodReduction_iff.2 fun s ⟨E, hs⟩ => h E ((norm_eq_one_iff_not_mem_prime E δ).2 u) s ⟨E, hs⟩⟩)

private theorem tangentRealization_iff {o Z} : A.IsChartedLocus o Z ↔ ∃ c : Reduction24.importedCharts A.X (Fin m),
    c.HasChartCoordinates (0 : GeometricPoints2 A.toPeriodVariety).toSchemeHom o ∧
      ∀ y, (∃ P : GeometricPoints2 A.toPeriodVariety, c.HasChartCoordinates P.toSchemeHom y) ↔ y ≠ 0 ∧ y ∈ Z :=
  ⟨fun ⟨c, h⟩ => ⟨⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩, h⟩,
    fun ⟨c, h⟩ => ⟨⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩, h⟩⟩

private theorem period_lattice_realization_iff {σ Λ} : A.PeriodLatticeRealization2 σ Λ ↔
    ∃ (U : _) (t : Fin (dimension6 A.toPeriodVariety) → _) (u : _ →+ Points4 A.toPeriodVariety σ),
      IsNormalizedUniformization2 (U := U) t u ∧ u.ker = Λ :=
  ⟨fun ⟨u, U, t, k, h⟩ => ⟨U, t, u, ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩, k⟩,
    fun ⟨U, t, u, h, k⟩ => ⟨u, U, t, k, h.1, h.2, h.3, h.4⟩⟩

theorem group_iso_of_period_isomorphic (h : AreIsomorphic A.toPeriodVariety B.toPeriodVariety) : Nonempty (A.toGrp ≅ B.toGrp) := by
  obtain ⟨f, φ, h⟩ := h
  have := A.proper
  have := A.integral
  have := B.proper
  have : IsIntegral A.X.left := GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
  have : IsLocallyNoetherian A.X.left := LocallyOfFiniteType.isLocallyNoetherian A.X.hom
  have : IsIntegral (A.X ⊗ A.X).left :=
    inferInstanceAs (IsIntegral (Limits.pullback A.X.hom A.X.hom))
  have : LocallyOfFiniteType (A.X ⊗ A.X).hom :=
    inferInstanceAs (LocallyOfFiniteType (Limits.pullback.fst A.X.hom A.X.hom ≫ A.X.hom))
  have mul : μ[A.X] ≫ f.hom = (f.hom ⊗ₘ f.hom) ≫ μ[B.X] :=
    over_hom_ext_of_points (S := Set.univ) (Set.image_univ ▸ geometric_points_meet_locally_closed
      (algebraMap K AlgebraicClosureRat) (A.X ⊗ A.X)) fun P _ => by
      have e := (h _).symm.trans
        ((congrArg Points4.toOverHom (φ.map_add (.ofMul (P ≫ fst _ _))
        (.ofMul (P ≫ snd _ _)))).trans
        (congrArg₂ (· * ·) (h _) (h _)))
      rw [← lift_comp_fst_snd P, lift_map_assoc, ← Category.assoc]
      exact e
  refine ⟨Grp.mkIso f (mul_eq_left.1 (?_ : (η[A.X] ≫ f.hom) * _ = _) |>.trans (one_eq_one _).symm)
    mul⟩
  rw [Hom.mul_def, ← lift_map_assoc, ← mul, ← Category.assoc, ← Hom.mul_def, one_eq_one,
    _root_.mul_one]

theorem matrix_mul_eq_one_of_uniformization {A : AbelianVariety5 K} {σ U} {t : Fin g → _} {u : _ →+ Points4 A σ}
    (h : IsNormalizedUniformization2 (U := U) t u)
    {N : Matrix (Fin m) (Fin g) ℂ} {Q : Matrix (Fin g) (Fin m) ℂ} (k : ∀ v, u (Q *ᵥ N *ᵥ v) = u v) :
      Q * N = 1 := by
  refine ext_iff_mulVec.2 fun v => sub_eq_zero.1 ?_
  have z : ∀ c : ℂ, u (c • ((Q * N) *ᵥ v - 1 *ᵥ v)) = 0 := fun c => by
    rw [smul_sub, map_sub, ← mulVec_smul, ← mulVec_mulVec, k, one_mulVec, sub_self]
  have d := h.deriv.comp_hasDerivAt_of_eq 0 ((hasDerivAt_id (0 : ℂ)).smul_const
    ((Q * N) *ᵥ v - 1 *ᵥ v)) (by simp)
  simp only [Function.comp_def, id, z] at d
  simpa using d.unique (hasDerivAt_const _ _)

private theorem theta_bound_of_level_coordinates {M D D' E : ℕ} {L : AlgebraicIntermediateField2} [NumberField L]
    (z : AlgebraicThetaPoint g M L)
    (M₀ : M ≠ 0) (hBound104 : 8 ∣ M) {x : ℝ}
    (x₀ : 0 ≤ x) (hL : finrank ℚ L ≤ D) (h : logHeight z.y ≤ E * x) (le : D + E ≤ D') :
    HasAlgebraicThetaConstants ⟨z.Ω, z.isPeriodMatrix⟩ D' (D' * x) :=
  have ⟨y, κ, e, hy⟩ := z.exists_level_eight_log_height_le M₀ hBound104
  ⟨L, ‹_›, z.i, y, κ, e, hL.trans (le_self_add.trans le), hy.trans (h.trans (by gcongr; omega))⟩

theorem theta_bounds_of_retract_and_refinement {D E D' E' : ℕ × ℕ × ℕ → ℕ}
    (h : ∀ g, ∃ M ≠ 0, 8 ∣ M ∧ ∀ d k, PeriodHeightBound g M d (D (g, d, k)) (E (g, d, k)))
    (h' : ∀ g, ∃ M ≠ 0, 8 ∣ M ∧ ∀ d k, k ≠ 0 → GivenPeriodHeightBound g M d k (D' (g, d, k)) (E' (g, d, k))) :
    ThetaHeightBound3 fun x => D x + E x + (D' x + E' x) := by
  intro K _ A S σ Λ k good hΛ k₀
  obtain ⟨U, t, u, hu, rfl⟩ := period_lattice_realization_iff.1 hΛ
  have : 0 ≤ Real.log |(discr K : ℝ)| := (Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm
  refine ⟨?_, fun Ω ⟨N, N₀, h₁, h₂⟩ => ?_⟩
  · obtain ⟨M, M₀, hBound104, h⟩ := h A.dimension7
    obtain ⟨L, _, z, N, Q, hL, h₁, h₂, h₃, h₄⟩ :=
      h _ k K A.toPeriodVariety S σ U t u le_rfl rfl (fun w hw => goodReduction_iff.1 (good w hw)) hu
    exact ⟨⟨z.Ω, z.isPeriodMatrix⟩, ⟨N, Q, matrix_mul_eq_one_of_uniformization hu h₁,
      fun z hz => ((h₃ z).1 hz).imp fun _ => Eq.symm, by rintro _ ⟨n, rfl⟩; exact h₂ n⟩,
      theta_bound_of_level_coordinates z M₀ hBound104 (by positivity) hL h₄ le_self_add⟩
  · obtain ⟨M, M₀, hBound104, h⟩ := h' A.dimension7
    obtain ⟨L, _, z, e, hL, h₄⟩ := h _ k k₀ K A.toPeriodVariety S σ U t u Ω.1 N le_rfl rfl
      (fun w hw => goodReduction_iff.1 (good w hw)) hu Ω.2 N₀ (fun v hWitness => (h₁ v hWitness).imp fun _ => Eq.symm)
      fun n => (map_nsmul u _ _).symm.trans (h₂ _ ⟨n, rfl⟩)
    obtain rfl : ⟨z.Ω, z.isPeriodMatrix⟩ = Ω := Subtype.ext e
    exact theta_bound_of_level_coordinates z M₀ hBound104 (by positivity) hL h₄ le_add_self

theorem exists_cover_list_of_pair_bound {X : Type*} {r : X → X → Prop} (symm : ∀ x y, r x y → r y x) (N : ℕ)
    {p : X → Prop} (h : ∀ f : Fin (N + 1) → X, (∀ i, p (f i)) → ∃ a b, a ≠ b ∧ r (f a) (f b)) :
    ∃ l : List X, l.length ≤ N ∧ ∀ x, p x → ∃ y ∈ l, r x y := by
  induction N generalizing p with
  | zero =>
    exact ⟨[], le_rfl, fun x hx => (h (fun _ => x) fun _ => hx).elim fun a ⟨b, k, _⟩ => by omega⟩
  | succ N ih =>
    by_cases! k : ∀ x, ¬ p x
    · exact ⟨[], by simp, fun x hx => (k x hx).elim⟩
    obtain ⟨y, hy⟩ := k
    obtain ⟨l, hl, hl'⟩ := ih (p := fun x => p x ∧ ¬ r x y) fun f hf => by
      obtain ⟨a, b, ne, e⟩ := h (Fin.cons y f) (Fin.cases hy fun i => (hf i).1)
      cases a using Fin.cases <;> cases b using Fin.cases
      exacts [(ne rfl).elim, ((hf _).2 (symm _ _ e)).elim, ((hf _).2 e).elim,
        ⟨_, _, mt (congrArg _) ne, e⟩]
    refine ⟨y :: l, by simpa, fun x hx => ?_⟩
    by_cases c : r x y
    · exact ⟨y, by simp, c⟩
    · exact (hl' x ⟨hx, c⟩).imp fun _ k => ⟨by simp [k.1], k.2⟩

theorem exists_nonzero_with_prime_support {R : Type} [CommRing R] [IsDedekindDomain R] [Fintype (ClassGroup R)]
    (S : Finset (HeightOneSpectrum R)) : ∃ δ ≠ 0, ∀ w, w ∈ S ↔ δ ∈ w.asIdeal := by
  have : ∀ w : HeightOneSpectrum R, ∃ x ≠ 0, ∀ v : HeightOneSpectrum R, x ∈ v.asIdeal ↔ w = v :=
    fun w => by
    have m : w.asIdeal ∈ nonZeroDivisors (Ideal R) := mem_nonZeroDivisors_of_ne_zero w.ne_bot
    have e := pow_card_eq_one (x := ClassGroup.mk0 ⟨_, m⟩)
    rw [← map_pow, SubmonoidClass.mk_pow, ClassGroup.mk0_eq_one_iff] at e
    obtain ⟨x, hx⟩ := e
    have := fun v : HeightOneSpectrum R => v.isPrime
    refine ⟨x, fun e => pow_ne_zero _ (nonZeroDivisors.ne_zero m) (hx.trans (by simp [e])), fun v =>
      ?_⟩
    rw [← Ideal.span_singleton_le_iff_mem, ← Ideal.submodule_span_eq, ← hx,
      Ideal.IsPrime.pow_le_iff Fintype.card_ne_zero]
    exact ⟨fun le => HeightOneSpectrum.ext (w.isMaximal.eq_of_le v.isPrime.ne_top le), fun e =>
      e ▸ le_rfl⟩
  choose x x₀ hx using this
  refine ⟨∏ w ∈ S, x w, Finset.prod_ne_zero_iff.2 fun w _ => x₀ w, fun v => ?_⟩
  have := v.isPrime
  simp [Ideal.IsPrime.prod_mem_iff, hx]

open ArithBounds.AbelianVariety2.Complex in
theorem exists_dim_eq {F : Type} [Field F] (A : AbelianVariety2 F) :
    ∃ n : ℕ, topologicalKrullDim A.X.left = n := by
  obtain ⟨n, ⟨C⟩⟩ := exists_standard_etale_chart ⟨A.X, A.grp, A.proper, A.integral⟩
  refine ⟨n, le_antisymm ?_ ((num_coordinates_le_ringKrullDim C.o).trans
    ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim C.S).symm.trans_le
      (AbelianVariety2.Complex.underlyingSchemeHom C.θ).isOpenEmbedding.isInducing.topologicalKrullDim_le))⟩
  rw [topologicalKrullDim, Order.krullDim_eq_iSup_coheight]
  refine iSup_le fun Z => ?_
  obtain ⟨x, hx⟩ := Z.2.nonempty
  obtain ⟨R, θ, _, ⟨y, rfl⟩, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (U := ⊤) (x := x) trivial
  obtain ⟨Z', hZEq⟩ := (TopologicalSpace.IrreducibleCloseds.orderIsoOfIsOpenEmbedding θ
    θ.isOpenEmbedding).surjective ⟨Z, y, hx⟩
  rw [← show TopologicalSpace.IrreducibleCloseds.map θ θ.continuous Z' = Z from
    congrArg Subtype.val hZEq, θ.isOpenEmbedding.coheight_map]
  exact (Order.coheight_le_krullDim Z').trans
    ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim R).trans_le (C.affine_open_ringKrullDim_le θ y))

theorem realization_of_iso (i : A.toGrp ≅ B.toGrp) {o : Fin m → _} {Z} (h : B.IsChartedLocus o Z) :
    A.IsChartedLocus o Z := by
  let f : A.X ≅ B.X := (Grp.forget _).mapIso i
  obtain ⟨c, origin, points⟩ := tangentRealization_iff.1 h
  refine tangentRealization_iff.2 ⟨importedCharts.comap2 c f, ?_, fun y => Iff.trans ⟨?_, ?_⟩ (points y)⟩
  · rw [importedCharts.hasChartCoordinates_map_iff c]
    have : (0 : GeometricPoints2 A.toPeriodVariety).toSchemeHom ≫ f.hom.left =
      (0 : GeometricPoints2 B.toPeriodVariety).toSchemeHom :=
      congrArg CommaMorphism.left (MonObj.one_comp (f := i.hom.hom.hom) :)
    rw [this]
    exact origin
  · rintro ⟨P, hP⟩
    exact ⟨Additive.ofMul (P.toOverHom ≫ f.hom), (importedCharts.hasChartCoordinates_map_iff c f _ y).1 hP⟩
  · rintro ⟨P, hP⟩
    refine ⟨Additive.ofMul (P.toOverHom ≫ f.inv), (importedCharts.hasChartCoordinates_map_iff c f _ y).2 ?_⟩
    have : P.toSchemeHom = ((P.toOverHom ≫ f.inv) ≫ f.hom).left := by
      rw [Category.assoc, f.inv_hom_id, Category.comp_id]
      rfl
    rwa [this] at hP

private theorem abelian_variety_properties [NumberField K] : AbelianVarietyProperties A := by
  refine ⟨?_, fun _ => goodReduction_iff.trans inertia_fixes_torsion_iff.symm, ?_, fun σ => ?_, fun B =>
    ⟨fun m o Z h =>
    ⟨fun h' => ?_, fun ⟨f⟩ => realization_of_iso f.symm h⟩, fun b δ f k => ⟨.trans (Eq.le ?_) k.1,
      fun w hw =>
      (k.2 w hw).imp fun _ ⟨p, q, r, ⟨i⟩⟩ => ⟨p, q, r, ⟨f.symm ≪≫ i⟩⟩⟩⟩⟩
  · obtain ⟨n, h⟩ := exists_dim_eq A
    rw [AbelianVariety2.dimension7, h]
    rfl
  · obtain ⟨S, hS⟩ := (goodReduction_almost_everywhere K A.toPeriodVariety).2
    exact S.finite_toSet.subset fun w hw => by_contra fun k => hw (goodReduction_iff.2 (hS w k))
  · obtain ⟨U, t, u, h⟩ := exists_uniformization A.toPeriodVariety σ
    exact ⟨_, period_lattice_realization_iff.2 ⟨U, t, u, h, rfl⟩⟩
  · obtain ⟨c, o₁, h⟩ := tangentRealization_iff.1 h
    obtain ⟨c', o₂, h'⟩ := tangentRealization_iff.1 h'
    exact group_iso_of_period_isomorphic (isomorphic_of_same_coordinates c c' (fun y => (h y).trans (h' y).symm) o₁ o₂)
  · unfold AbelianVariety2.dimension7
    exact IsHomeomorph.topologicalKrullDim_eq _
      ((Over.forget _).mapIso ((Grp.forget _).mapIso f)).hom.homeomorph.isHomeomorph ▸ rfl

private theorem theta_constants_ne_zero (Ω : sourceSiegel g) : thetaConstantsLevelEight Ω ≠ 0 := fun e => by
  have h : IsPeriodMatrix Ω.1 := Ω.2
  refine thetaCoordinates_ne_zero h (by decide : Even 8) (by decide) 0 (funext fun c => ?_)
  have a : ArithmeticCore.AbelianHeights2.thetaConstant 8 Ω.1 c = thetaConstantsLevelEight Ω c := by
    unfold thetaConstantsLevelEight ArithmeticCore.AbelianHeights2.thetaConstant ArithmeticCore.AbelianHeights2.thetaSeries
    refine tsum_congr fun n => congrArg Complex.exp ?_
    rw [dotProduct_add, mul_add]
    congr 1
    simp only [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.zero_apply]
    push_cast
    ring
  rw [thetaConstant_eq_phase_mul h.1, e, Pi.zero_apply] at a
  replace a := (mul_eq_zero.1 a).resolve_left (pow_ne_zero _ (Complex.exp_ne_zero _))
  rw [Reduction24.theta_coord_eq_translate h, twisted_translate, zero_add, ← thetaNullValue, a, mul_zero,
    Pi.zero_apply]

theorem cmFieldPropertiesProof : StructuralFacts := by
  refine ⟨fun K _ => ⟨⟨?_, exists_nonzero_with_prime_support⟩, fun _ => abelian_variety_properties⟩, fun _ _ => exists_dim_eq,
    fun g =>
    ⟨theta_constants_ne_zero, ?_, ?_, fun n h =>
      have ⟨K, i, A, k⟩ := exists_full_rational_torsion g n h; ⟨K, i, ofPeriodVariety A, k⟩⟩⟩
  · let β := (RingOfIntegers.basis K).reindex (Fintype.equivFin _)
    refine ⟨_, (integralBasis K).reindex (Fintype.equivFin _), fun i k j => β.repr (β i * β j) k,
      fun i j => ?_⟩
    simpa only [β, map_sum, map_zsmul, map_mul, Basis.reindex_apply, integralBasis_apply] using
      (congrArg (algebraMap _ K) (β.sum_repr (β i * β j))).symm
  · obtain ⟨K, _, A, σ, U, t, u, Ω, N, d, hu, hOmegaPos, N₀, h⟩ := exists_period_lattice_realization g
    exact ⟨K, ‹_›, ofPeriodVariety A, d, σ, _, ⟨Ω, hOmegaPos⟩, period_lattice_realization_iff.2 ⟨U, t, u, hu, rfl⟩, N, N₀,
      fun z hz => ((h z).1 hz).imp fun _ => Eq.symm, fun z ⟨n, e⟩ =>
        nsmul_mem ((h z).2 ⟨n, e.symm⟩) 1⟩
  · obtain ⟨K, _, A, w, d, h⟩ := exists_nontrivial_inertia_every_dim _ g.succ_ne_zero
    exact ⟨K, ‹_›, ofPeriodVariety A, d, w, mt goodReduction_iff.1 h⟩

private theorem count_of_bound {H : ℕ → ℕ → ℕ} (h : ∀ b n, ∀ g ≤ b, HasEquivalentPair g (min b n) n (H b n)) :
    Count2 fun b n => (b + 1) * H b n := fun b n K _ d D => by
  choose l hl hl' using fun g : Fin (b + 1) => exists_cover_list_of_pair_bound
    (r := fun A B : AbelianVariety2 K => Nonempty (A.toGrp ≅ B.toGrp)) (fun _ _ ⟨f⟩ => ⟨f.symm⟩)
    (H b n) (p := fun A => A.dimension7 = g ∧ A.HasGoodReductionAwayFrom b n.factorial) fun f hf =>
      (h b n g g.is_le K (fun i => (f i).toPeriodVariety) d D (fun i => (hf i).1) fun i w E lt =>
        goodReduction_iff.1
        ((hf i).2.2 w (by
          rwa [← not_le, ← E.prime.1.dvd_factorial, ← dividesInteger_iff_dvd E, dividesInteger,
            Int.cast_natCast] at lt))).imp
          fun _ => Exists.imp fun _ k => ⟨k.1, group_iso_of_period_isomorphic k.2⟩
  refine ⟨(List.ofFn l).flatten, ?_, fun A good => (hl' ⟨_, Nat.lt_succ_of_le good.1⟩ A ⟨rfl,
    good⟩).imp fun B k =>
    ⟨List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨_, rfl⟩, k.1⟩, k.2⟩⟩
  rw [List.length_flatten, List.map_ofFn, List.sum_ofFn]
  exact (Finset.sum_le_card_nsmul _ _ _ fun g _ => hl g).trans_eq (by simp)

private theorem period_encoding_iff_join_at {β : Basis (Fin n) ℚ K} {x : RawEncoding n} :
    EncodesVariety (encodingCode β) x A ↔ Reduction24.EncodesVariety (x.toVarietyEncoding2 β) A.toPeriodVariety := by
  refine tangentRealization_iff.trans (Iff.trans ?_ ((and_iff_right fun a ha =>
    ?_).trans (and_iff_right fun Q hQ t ht => ?_)).symm)
  · exact exists_congr fun _ => and_congr_right' (forall_congr' fun _ => iff_congr .rfl
      (and_congr_right' (List.forall_mem_map.trans (by simp only [List.map_map]; rfl)).symm))
  · obtain ⟨v, -, rfl⟩ := List.mem_map.1 ha
    exact Subtype.prop _
  · obtain ⟨Q, -, rfl⟩ := List.mem_map.1 hQ
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 ht
    exact Subtype.prop _

private theorem enumeration_spec_of_period_models {Φ : EnumerationProcedure} {Q : ∀ {X : Type}, (X → Prop) →
    Prop} (h : ∀ (K : AlgebraicIntermediateField2) [NumberField K] n
    (β : Basis (Fin n) ℚ K) T, IsMultiplicationTable β T → ∀ δ b, δ ≠ 0 → IsIntegral ℤ (encodingCode β δ) →
      (∀ x ∈ Φ T δ b, ∃ A : AbelianVariety5 K, Reduction24.HasGoodReductionAwayFrom b (encodingCode β δ) A ∧
        Reduction24.EncodesVariety (RawEncoding.toVarietyEncoding2 β x) A) ∧
        ∀ A : AbelianVariety5 K, Reduction24.HasGoodReductionAwayFrom b (encodingCode β δ) A →
          Q fun x => x ∈ Φ T δ b ∧ Reduction24.EncodesVariety (RawEncoding.toVarietyEncoding2 β x) A) :
    EnumerationSpecification Φ Q := fun K _ n β T δ b table δ₀ => by
  have e₁ : (fun v => (β.equivFun.symm v : Algebraic2)) = encodingCode β := funext fun v => by
    rw [encodingCode, Basis.equivFun_symm_apply]
  have e₂ : encodingCode β (β.equivFun δ) = (δ : K) := by
    rw [← e₁]; simp only [LinearEquiv.symm_apply_apply]
  obtain ⟨p, q⟩ :=
    h K n β T table _ b (β.equivFun.map_ne_zero_iff.2 (RingOfIntegers.coe_ne_zero_iff.2 δ₀))
    (e₂ ▸ δ.isIntegral_coe.map K.val.toRingHom.toIntAlgHom)
  simp only [e₁, period_encoding_iff_join_at, goodReductionAwayFrom_iff, ← e₂]
  exact ⟨fun x hx => (p x hx).elim fun A k => ⟨ofPeriodVariety A, k⟩, fun A => q A.toPeriodVariety⟩

attribute [local irreducible] Computable Presentation3.combinedEncodingCountBound heightSupportEncodingBound in
theorem mainStatement_holds2 : MainStatement6 := by
  refine ⟨cmFieldPropertiesProof, fun e C => ⟨fun h => ⟨?_,
    fun g d F _ _ A hg hd => (torsion_bound_of_tangent_height e C h g d).encard_le_bound F A.toPeriodVariety hd hg,
    count_of_bound fun b n => (uniform_bounds_of_weighted_tangent e C h b n _ le_rfl).classes,
      enumeration_spec_of_period_models (period_enumeration_correct e C h),
    enumeration_spec_of_period_models fun K _ n β T t δ b o i => (unique_enumeration_of_height_bounds e C h K n β T t δ b o i).imp_right fun ⟨p,
      q⟩ A good =>
      (p A good).imp fun x k => ⟨k, fun y l => q y l.1 x k.1 A A l.2 k.2 ⟨.refl _, .id _,
        fun _ => by simp⟩⟩⟩,
    enumeration_spec_of_period_models fun K _ n β T t δ b o i => ⟨period_search_soundness e C K n β T t δ b o i, fun _ _ => trivial⟩,
    fun he hC => ⟨computable_bound_function he hC, computable_two he hC, ?_⟩⟩⟩
  · have h := level_bounds_of_weighted_tangent2 h
    exact theta_bounds_of_retract_and_refinement
      (fun g => ⟨_, (h _).1, (h _).2.1, fun _ _ =>
        (h (8 * g)).2.2.to_uniform_height_bound (h _).1 (h _).2.1 fun _ => le_sum_map_range _⟩)
      fun g => ⟨_, (h g).1, (h g).2.1, fun _ _ hk =>
        (h g).2.2.to_scaled_height_bound (h g).1 (h g).2.1 hk fun _ => le_sum_map_range _⟩
  · have E := (computable_aggregate_level_height (computable_scaled_theta_level he)
      (computable_parameterized_height_sum he hC (computable_scaled_theta_level he))).comp (.fst (α := ℕ) (β := ℕ))
    exact BasicComputability.computable_nat_mul4 (BasicComputability.computable_nat_add4 .fst (.const 1))
      (computable_combined_encoding_count .fst (computable_height_support_encoding .fst E .snd) .snd)

end AbelianSetting2
