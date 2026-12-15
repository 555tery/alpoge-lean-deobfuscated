/- Reading edition
Uses specialization under multiplication and simultaneous polynomial nonvanishing at
translates to establish divisibility of a subgroup arising from a point of maximal
transcendence degree.
-/

module
public import P.Consequences.M.MaximalTranscendenceDegreeTranslations
public import P.Consequences.M.MultiplicationFormulasAndStabilizers
public import P.Consequences.V.ValuationControlledAlgebraExtension

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.ClosedSubgroupFiniteIndexModel
open MvPolynomial importedLogForms
variable (S : ProductCompatibility)

section
variable {K L : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

private theorem aeval_eq_zero_iff_of_has_coords2 {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M] {P : S.G.RationalPoint2 M}
    {x y : Fin (S.r + 1) → M} (hx : P.Has2 x) (hy : P.Has2 y) {q : MvPolynomial (Fin (S.r + 1)) S.E} {e : ℕ}
    (hq : q.IsHomogeneous e) : aeval x q = 0 ↔ aeval y q = 0 := by
  obtain ⟨u, hu, rfl⟩ := hx.exists_finite_approx_smul hy
  rw [SpecialisationsClosedUnderSubAdd.aeval_smul_of_is_homogeneous4 hq, mul_eq_zero, or_iff_right (pow_ne_zero _ hu)]

private theorem has_specialised_normalized_coords {A : Type} [CommRing A] [Algebra S.E A] (i : A →ₐ[S.E] K)
    (hi : Function.Injective i) (φ : A →ₐ[S.E] L) {J : AddSubgroup (S.G.RationalPoint2 K × S.G.RationalPoint2 L)}
    (hIndexJ : ∀ P p, (P, p) ∈ J ↔ ∃ z : Fin (S.r + 1) → A, P.Has2 (fun l => i (z l)) ∧ p.Has2 fun l => φ (z l))
    {P : S.G.RationalPoint2 K} {p : S.G.RationalPoint2 L} (h : (P, p) ∈ J) {x : Fin (S.r + 1) → A} {o : Fin (S.r + 1)} (hxo : x o = 1)
    (hP : P.Has2 fun l => i (x l)) : p.Has2 fun l => φ (x l) := by
  obtain ⟨z, hPz, hpz⟩ := (hIndexJ P p).1 h
  obtain ⟨u, -, hz⟩ := hP.exists_finite_approx_smul hPz
  have hzEq : ∀ l, z l = z o * x l := by
    intro l
    apply hi
    have h1 := congrFun hz l
    have h2 := congrFun hz o
    simp only [Pi.smul_apply, smul_eq_mul, hxo, map_one, mul_one] at h1 h2
    rw [map_mul, h1, h2]
  have hHasScaled : p.Has2 (φ (z o) • fun l => φ (x l)) := by
    convert hpz using 1
    funext l
    rw [hzEq l, map_mul]
    rfl
  have hc : φ (z o) ≠ 0 := by
    intro h0
    obtain ⟨hNonzero, -⟩ := hHasScaled
    exact hNonzero (by rw [h0, zero_smul])
  have := hHasScaled.smul (inv_ne_zero hc)
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this

private theorem exists_point_of_mapped_chart {A : Type} [CommRing A] [Algebra S.E A] (i : A →ₐ[S.E] K)
    (hi : Function.Injective i) (φ : A →ₐ[S.E] L) {x : Fin (S.r + 1) → A} {o : Fin (S.r + 1)}
    (ho : S.ω.InChart2 o fun l => i (x l)) : ∃ p : S.G.RationalPoint2 L, p.Has2 fun l => φ (x l) := by
  refine RationalPoint2.exists_point_of_equations S.homogeneous (fun j => ?_) ⟨o, ho.1, ?_⟩
  · have h1 : aeval (fun l => i (x l)) (map (algebraMap S.k S.E) (S.ρ j)) = 0 := by
      rw [aeval_map_algebraMap]
      exact ho.2.2 j
    rw [SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4] at h1
    have h2 : aeval x (map (algebraMap S.k S.E) (S.ρ j)) = 0 := hi (h1.trans (map_zero i).symm)
    have h3 := SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4 φ x (map (algebraMap S.k S.E) (S.ρ j))
    rwa [h2, map_zero, aeval_map_algebraMap] at h3
  · have hxo : x o = 1 := hi (by rw [map_one]; exact ho.2.1)
    show φ (x o) ≠ 0
    rw [hxo, map_one]
    exact one_ne_zero

private theorem adjoin_fg_of_finite {s : Set K} (hs : s.Finite) : (Algebra.adjoin S.E s).FG :=
  ⟨hs.toFinset, by rw [Set.Finite.coe_toFinset]⟩

private theorem exists_alg_hom_of_fg2 (T : Subalgebra S.E K) (hT : T.FG) : Nonempty (T →ₐ[S.E] S.E) := by
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  haveI : Algebra.FiniteType S.E T := (Subalgebra.fg_iff_finiteType T).1 hT
  obtain ⟨f, hfNe8, hControl13⟩ := valuation_controlled_extension S.E T (algebraMap S.E T).injective
  obtain ⟨ψ, hψ, -⟩ := hControl13 S.E (RingHom.id S.E) hfNe8
  exact ⟨{ ψ with commutes' := fun e => RingHom.congr_fun hψ e }⟩

private theorem specialises_nsmul_of_subgroup {Z : S.G.RationalPoint2 K} {H₀ : AddSubgroup (S.G.RationalPoint2 S.E)} (hDataZ : S.specialisations Z = H₀)
    (m : ℕ) : Z.Specialises2 S.E (m • Z) := by
  have h1 : S.zariskiDominated (S.specialisations Z) Z := (ProductCompatibility.SpecialisationLemmas.locus_vanishing_iff_specialises S Z Z).2 fun _ _ _ h => h
  have h2 := SelfStepsFromUnitMultiplier.zariskiClosure_zsmul S h1 (m : ℤ)
  rw [natCast_zsmul] at h2
  refine (ProductCompatibility.SpecialisationLemmas.locus_vanishing_iff_specialises S Z (m • Z)).1 fun q e hq hEvalZero => h2 q e hq ?_
  rintro _ ⟨p, hp, rfl⟩
  apply hEvalZero
  rw [hDataZ] at hp ⊢
  exact H₀.zsmul_mem hp m

private theorem nsmul_specialises_of_generates {Z : S.G.RationalPoint2 K} (hDataZ : S.Generates2 Z) {m : ℕ} (hm : m ≠ 0)
    (h : Z.Specialises2 S.E (m • Z)) : (m • Z).Specialises2 S.E Z := by
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap S.E K).injective
  obtain ⟨o, x, ho, hx⟩ := RationalPoint2.exists_normalized_rep S.homogeneous (m • Z)
  obtain ⟨b, y, -, hy⟩ := RationalPoint2.exists_normalized_rep S.homogeneous Z
  have hyo : y o ≠ 0 := h.ne_zero_of_ne_zero hy hx (by rw [ho.2.1]; exact one_ne_zero)
  have hξ : Z.Has2 ((y o)⁻¹ • y) := hy.smul (inv_ne_zero hyo)
  have hXiBase : ((y o)⁻¹ • y) o = 1 := by simp [hyo]
  have hNormalizedChart : S.ω.InChart2 o ((y o)⁻¹ • y) := ⟨ho.1, hXiBase, fun i => hξ.satisfies_equations S.homogeneous i⟩
  have htop := ProductCompatibility.SpecialisationLemmas.Generates2.adjoin_eq_top2 S hDataZ hξ
  set K' := IntermediateField.adjoin S.E (Set.range x)
  haveI : CharZero K' := charZero_of_injective_algebraMap (algebraMap S.E K').injective
  have hD : ∀ (D : Derivation K' K K) t, D t = 0 := by
    intro D t
    set D₁ : Derivation S.E K K := D.restrictScalars S.E
    have hLogDerivativeEq : ∀ a, S.G.tripleForm S.homogeneous a (D₁.restrictScalars S.k) Z = 0 := by
      intro a
      have h1 : S.G.tripleForm S.homogeneous a (D₁.restrictScalars S.k) (m • Z) = 0 := by
        rw [importedLogForms.importedGroupLaw.sum_term_eq_triple_form S.G S.homogeneous a _ hx ho]
        refine Finset.sum_eq_zero fun l _ => ?_
        have hxl : D (x l) = 0 :=
          D.map_algebraMap (⟨x l, IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩⟩ : K')
        simp [D₁, hxl]
      rw [map_nsmul, nsmul_eq_mul] at h1
      exact (mul_eq_zero.1 h1).resolve_left (Nat.cast_ne_zero.2 hm)
    have homogeneous_eq_span_variable_pow := S.spanning K o _ hNormalizedChart (D₁.restrictScalars S.k) fun a => by
      rw [← importedLogForms.importedGroupLaw.sum_term_eq_triple_form S.G S.homogeneous a _ hξ hNormalizedChart]
      exact hLogDerivativeEq a
    have ht : t ∈ IntermediateField.adjoin S.E (Set.range ((y o)⁻¹ • y)) := htop ▸ IntermediateField.mem_top
    exact FieldDerivations.derivation_zero_of_algebraic_adjoin D₁ (S := Set.range ((y o)⁻¹ • y))
      (by rintro _ ⟨l, rfl⟩; exact homogeneous_eq_span_variable_pow l)
      (isAlgebraic_algebraMap (⟨t, ht⟩ : IntermediateField.adjoin S.E (Set.range ((y o)⁻¹ • y))))
  haveI : Algebra.IsAlgebraic K' K :=
    ⟨fun t => FieldDerivations.isAlgebraic_of_derivations_zero (E := K') fun D => hD D t⟩
  have hStepError : Algebra.trdeg S.E K = Algebra.trdeg S.E K' := by
    rw [← trdeg_add_eq (R := S.E) (S := K') (A := K), trdeg_eq_zero (R := K') (A := K), add_zero]
  refine h.reverse_of_trdeg_le hξ hx hXiBase ho.2.1 (le_of_eq ?_)
  rw [htop, IntermediateField.topEquiv.trdeg_eq, hStepError]

private theorem exists_homogeneous_witness_of_nsmul_specialises {Z : S.G.RationalPoint2 K} {m : ℕ} (h : (m • Z).Specialises2 S.E Z) :
    ∃ (G : MvPolynomial (Fin (S.r + 1)) S.E) (e : ℕ), G.IsHomogeneous e ∧ aeval (m • Z).1.rep G ≠ 0 ∧
      ∀ p ∈ S.specialisations (m • Z), aeval p.1.rep G ≠ 0 → ∃ a ∈ S.specialisations Z, m • a = p := by
  classical
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  obtain ⟨o, y, ho, hy⟩ := RationalPoint2.exists_normalized_rep S.homogeneous Z
  have hwo : (m • Z).1.rep o ≠ 0 := h.ne_zero_of_ne_zero (RationalPoint2.has_rep _) hy (by rw [ho.2.1]; exact one_ne_zero)
  set y' : Fin (S.r + 1) → K := ((m • Z).1.rep o)⁻¹ • (m • Z).1.rep
  have hy' : (m • Z).Has2 y' := (RationalPoint2.has_rep _).smul (inv_ne_zero hwo)
  have hyPrime2 : y' o = 1 := by simp [y', hwo]
  set R := (aeval y' : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] K).range
  set T := Algebra.adjoin S.E (Set.range y ∪ Set.range y')
  have hRT : R ≤ T := by
    have hR : R = Algebra.adjoin S.E (Set.range y') := (Algebra.adjoin_range_eq_range_aeval S.E y').symm
    rw [hR]
    exact Algebra.adjoin_mono Set.subset_union_right
  letI : Algebra R T := (Subalgebra.inclusion hRT).toRingHom.toAlgebra
  haveI : IsScalarTower S.E R T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.FiniteType S.E T := (Subalgebra.fg_iff_finiteType T).1
    (adjoin_fg_of_finite S ((Set.finite_range y).union (Set.finite_range y')))
  haveI : Algebra.FiniteType R T := Algebra.FiniteType.of_restrictScalars_finiteType S.E R T
  obtain ⟨f, hfNe8, hControl13⟩ := valuation_controlled_extension R T (Subalgebra.inclusion_injective hRT)
  obtain ⟨F, hF⟩ := (AlgHom.mem_range _).1 f.2
  obtain ⟨homogenized, hCard, hRealization⟩ := exists_homogeneous_chart_extension F o F.totalDegree le_rfl
  have hG := (isHomogeneous_X S.E o).mul hCard
  refine ⟨X o * homogenized, 1 + F.totalDegree, hG, ?_, ?_⟩
  · have hf : (f : K) ≠ 0 := fun h0 => hfNe8 (Subtype.ext h0)
    rw [Ne, aeval_eq_zero_iff_of_has_coords2 S (RationalPoint2.has_rep _) hy' hG, map_mul, aeval_X, hyPrime2, one_mul, hRealization K y' hyPrime2, hF]
    exact hf
  intro p hp hPowPos
  have hpo : p.1.rep o ≠ 0 := fun h0 => hPowPos (by simp [h0])
  set x := (p.1.rep o)⁻¹ • p.1.rep
  have hx : p.Has2 x := (RationalPoint2.has_rep p).smul (inv_ne_zero hpo)
  have hxo : x o = 1 := by simp [x, hpo]
  obtain ⟨φ, hφ⟩ := SpecialisationsClosedUnderSubAdd.exists_lift_of_relations (E := S.E) y' x
    ((RationalPoint2.specialises_iff_normalized_aeval hy' hx hyPrime2 hxo).1 hp)
  have hPhiEq5 : φ.comp (aeval y').rangeRestrict = aeval x := MvPolynomial.algHom_ext fun l => by
    rw [AlgHom.comp_apply, aeval_X, ← hφ l]
    congr 1
    exact Subtype.ext (aeval_X y' l)
  have hPhiFNe : φ f ≠ 0 := by
    have hfq : f = (aeval y').rangeRestrict F := Subtype.ext hF.symm
    rw [hfq, ← AlgHom.comp_apply, hPhiEq5, ← hRealization S.E x hxo]
    intro h0
    apply hPowPos
    rw [aeval_eq_zero_iff_of_has_coords2 S (RationalPoint2.has_rep p) hx hG, map_mul, h0, mul_zero]
  obtain ⟨ψ, hψ, -⟩ := hControl13 S.E φ.toRingHom hPhiFNe
  have hPsiRel : ∀ r : R, ψ (algebraMap R T r) = φ r := fun r => RingHom.congr_fun hψ r
  have hcomm : ∀ e : S.E, ψ (algebraMap S.E T e) = e := fun e => by
    have := hPsiRel (algebraMap S.E R e)
    rw [← IsScalarTower.algebraMap_apply, AlgHom.commutes] at this
    exact this
  let χ : T →ₐ[S.E] S.E := { ψ with commutes' := hcomm }
  let scaledProfile : Fin (S.r + 1) → T := fun l => ⟨y l, Algebra.subset_adjoin (Or.inl ⟨l, rfl⟩)⟩
  let rangeCoords : Fin (S.r + 1) → R := fun l => ⟨y' l, X l, aeval_X y' l⟩
  obtain ⟨J, hIndexJ, -⟩ := ProductCompatibility.SpecialisationLemmas.exists_coupling S T.val Subtype.val_injective χ
  obtain ⟨v', hv'⟩ := exists_point_of_mapped_chart S T.val Subtype.val_injective χ (x := scaledProfile) ho
  have hMemJ : (Z, v') ∈ J := (hIndexJ Z v').2 ⟨scaledProfile, hy, hv'⟩
  have hCardSmall : (m • Z, m • v') ∈ J := J.nsmul_mem hMemJ m
  have hMapEq := has_specialised_normalized_coords S T.val Subtype.val_injective χ hIndexJ hCardSmall (x := fun l => algebraMap R T (rangeCoords l))
    (o := o) (Subtype.ext hyPrime2) hy'
  have hCoord : (fun l => χ (algebraMap R T (rangeCoords l))) = x := funext fun l => (hPsiRel _).trans (hφ l)
  rw [hCoord] at hMapEq
  exact ⟨v', RationalPoint2.specialises_of_common_coordinates T.val Subtype.val_injective χ scaledProfile hy hv', RationalPoint2.Has2.ext hMapEq hx⟩

private theorem exists_nonvanishing_translate_pair {W : S.G.RationalPoint2 K} {H₀ : AddSubgroup (S.G.RationalPoint2 S.E)} (hW : S.specialisations W = H₀)
    {G : MvPolynomial (Fin (S.r + 1)) S.E} {e : ℕ} (hG : G.IsHomogeneous e) (hEvalNe47 : aeval W.1.rep G ≠ 0)
    {v : S.G.RationalPoint2 S.E} (hWitness : v ∈ H₀) : ∃ u ∈ H₀, aeval u.1.rep G ≠ 0 ∧ aeval (u + v).1.rep G ≠ 0 := by
  classical
  have hMapEq12 : ∀ t : S.G.RationalPoint2 S.E, S.const S.E t = t := fun t => S.G.map_toAlgHom_self S.homogeneous t
  have hsub : S.specialisations W ⊆ S.specialisations (W + S.const K v) := by
    intro p hp
    have hvAux6 : p - v ∈ S.specialisations W := by
      rw [hW] at hp ⊢
      exact H₀.sub_mem hp hWitness
    have := ProductCompatibility.SpecialisationLemmas.specialises_add_const S hvAux6 v
    rwa [hMapEq12, sub_add_cancel] at this
  have hWSpecialises : (W + S.const K v).Specialises2 S.E W :=
    (ProductCompatibility.SpecialisationLemmas.locus_vanishing_iff_specialises S _ W).1 fun q e hq h0 =>
      (ProductCompatibility.SpecialisationLemmas.locus_vanishing_iff_specialises S W W).2 (fun _ _ _ h => h) q e hq fun p hp => h0 p (hsub hp)
  have hEvalGNe : aeval (W + S.const K v).1.rep G ≠ 0 := fun h0 => hEvalNe47 (hWSpecialises G e hG h0)
  obtain ⟨o, w, ho, hw⟩ := RationalPoint2.exists_normalized_rep S.homogeneous W
  obtain ⟨o', w', ho', hw'⟩ := RationalPoint2.exists_normalized_rep S.homogeneous (W + S.const K v)
  have hg : aeval w G ≠ 0 := by rwa [Ne, ← aeval_eq_zero_iff_of_has_coords2 S (RationalPoint2.has_rep W) hw hG]
  have hg' : aeval w' G ≠ 0 := by rwa [Ne, ← aeval_eq_zero_iff_of_has_coords2 S (RationalPoint2.has_rep _) hw' hG]
  set T := Algebra.adjoin S.E (Set.range w ∪ Set.range w' ∪ {(aeval w G * aeval w' G)⁻¹})
  obtain ⟨χ⟩ := exists_alg_hom_of_fg2 S T (adjoin_fg_of_finite S
    (((Set.finite_range w).union (Set.finite_range w')).union (Set.finite_singleton _)))
  let wLift : Fin (S.r + 1) → T := fun l => ⟨w l, Algebra.subset_adjoin (Or.inl (Or.inl ⟨l, rfl⟩))⟩
  let adjoinedCoords : Fin (S.r + 1) → T := fun l => ⟨w' l, Algebra.subset_adjoin (Or.inl (Or.inr ⟨l, rfl⟩))⟩
  let hTerm2 : T := ⟨_, Algebra.subset_adjoin (Or.inr rfl)⟩
  have e1 : ((aeval wLift G : T) : K) = aeval w G := (SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4 T.val wLift G).symm
  have e2 : ((aeval adjoinedCoords G : T) : K) = aeval w' G := (SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4 T.val adjoinedCoords G).symm
  have hunit : aeval wLift G * aeval adjoinedCoords G * hTerm2 = 1 := Subtype.ext (by
    rw [Subalgebra.coe_mul, Subalgebra.coe_mul, e1, e2, Subalgebra.coe_one]
    exact mul_inv_cancel₀ (mul_ne_zero hg hg'))
  have hχ := congrArg χ hunit
  rw [map_mul, map_mul, map_one] at hχ
  have hc1 : χ (aeval wLift G) ≠ 0 := fun h0 => by
    rw [h0, zero_mul, zero_mul] at hχ
    exact zero_ne_one hχ
  have hcBound3 : χ (aeval adjoinedCoords G) ≠ 0 := fun h0 => by
    rw [h0, mul_zero, zero_mul] at hχ
    exact zero_ne_one hχ
  obtain ⟨J, hIndexJ, hc⟩ := ProductCompatibility.SpecialisationLemmas.exists_coupling S T.val Subtype.val_injective χ
  obtain ⟨u, hu⟩ := exists_point_of_mapped_chart S T.val Subtype.val_injective χ (x := wLift) ho
  have hWNondeg : (W, u) ∈ J := (hIndexJ W u).2 ⟨wLift, hw, hu⟩
  have hSumMemJ2 : (W + S.const K v, u + v) ∈ J := by
    have := J.add_mem hWNondeg (hc v)
    rwa [Prod.mk_add_mk, hMapEq12] at this
  have huv := has_specialised_normalized_coords S T.val Subtype.val_injective χ hIndexJ hSumMemJ2 (x := adjoinedCoords) (o := o') (Subtype.ext ho'.2.1) hw'
  refine ⟨u, ?_, ?_, ?_⟩
  · have hu' : u ∈ S.specialisations W := RationalPoint2.specialises_of_common_coordinates T.val Subtype.val_injective χ wLift hw hu
    rwa [hW] at hu'
  · rw [Ne, aeval_eq_zero_iff_of_has_coords2 S (RationalPoint2.has_rep u) hu hG, SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4]
    exact hc1
  · rw [Ne, aeval_eq_zero_iff_of_has_coords2 S (RationalPoint2.has_rep _) huv hG, SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4]
    exact hcBound3

end

theorem divisible_of_maximal_trdeg (H : AddSubgroup (S.G.RationalPoint2 S.E))
    (hH : ∀ p : S.G.RationalPoint2 S.E, S.zariskiDominated (H : Set (S.G.RationalPoint2 S.E)) p → p ∈ H) {d : ℕ}
    (hd : ChartTrdegBound S (H : Set (S.G.RationalPoint2 S.E)) d) {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K]
    [IsScalarTower S.k S.E K] {Z : S.G.RationalPoint2 K}
    (hDataZ : S.zariskiDominated (H : Set (S.G.RationalPoint2 S.E)) Z) {b : Fin (S.r + 1)} {y : Fin (S.r + 1) → K}
    (hy : Z.Has2 y) (hb : S.ω.InChart2 b y) (hTrdegGe : (d : Cardinal) ≤ Algebra.trdeg S.E (IntermediateField.adjoin S.E (Set.range y)))
    (H₀ : AddSubgroup (S.G.RationalPoint2 S.E)) (hInitialHeightNonneg : S.specialisations Z = H₀) : isDivisibleSubgroup H₀ := by
  intro m hm v hWitness
  obtain ⟨K₀, Z₀, hgen, hMapEq12⟩ := ProductCompatibility.SpecialisationLemmas.exists_generating_model S Z
  have hloc : S.specialisations Z₀ = H₀ := by rw [← hInitialHeightNonneg, ← hMapEq12, ProductCompatibility.SpecialisationLemmas.locus_map_eq]
  have h1 := specialises_nsmul_of_subgroup S hloc m
  have h2 := nsmul_specialises_of_generates S hgen hm h1
  have hLocEq : S.specialisations (m • Z₀) = H₀ := by
    rw [← hloc]
    ext p
    exact ⟨fun hp => h1.trans hp, fun hp => h2.trans hp⟩
  obtain ⟨G, e, hG, hEvalNe47, hControl13⟩ := exists_homogeneous_witness_of_nsmul_specialises S h2
  obtain ⟨u, hu, hSwap3, huSpec8⟩ := exists_nonvanishing_translate_pair S hLocEq hG hEvalNe47 hWitness
  obtain ⟨a, ha, hau⟩ := hControl13 u (hLocEq ▸ hu) hSwap3
  obtain ⟨c, hc, hcu⟩ := hControl13 (u + v) (hLocEq ▸ H₀.add_mem hu hWitness) huSpec8
  rw [hloc] at ha hc
  exact ⟨c - a, H₀.sub_mem hc ha, by rw [nsmul_sub, hcu, hau, add_sub_cancel_left]⟩

end ArithmeticResults.LogCotangent2.ClosedSubgroupFiniteIndexModel
