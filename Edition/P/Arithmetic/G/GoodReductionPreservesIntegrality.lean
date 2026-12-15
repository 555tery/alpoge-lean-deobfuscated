/- Reading edition
Uses monic equations over the base valuation ring to show that good reduction preserves
integrality over the parameter and controls evaluations at finite places.
-/

module
public import P.Arithmetic.R.ReductionFramesAndIntegralCoordinates
public import P.Arithmetic.G.GoodReductionFrameConstruction
public import P.Arithmetic.P.PoleDivisorsAndRegularFunctionSpaces

@[expose] public section

noncomputable section

namespace ArithmeticCore.FrobeniusProjectiveFiltration

open coordinateData.V FunctionFields IntermediateField Module Polynomial

namespace FrobeniusPointReduction

variable {k L residueField6 boundedField : Type} [Field k] [Field L] [Algebra k L] [Field residueField6] [Field boundedField] [Algebra residueField6 boundedField]
  {R : FrobeniusPointReduction k L residueField6 boundedField}
variable [IsAlgClosed k] [hasGraphSizeBound k L] [IsAlgClosed residueField6] [hasGraphSizeBound residueField6 boundedField]

variable {t f : L}

private theorem valuation_aeval_le_one11 {K M : Type} [Field K] [Field M] [Algebra K M] (P : Place2 K M) {x : M}
    (hx : P.1 x ≤ 1) (q : K[X]) : P.1 (aeval x q) ≤ 1 := by
  rw [aeval_eq_sum_range]
  refine P.1.map_sum_le fun i _ => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  refine mul_le_one' ?_ (pow_le_one' hx _)
  rcases eq_or_ne (q.coeff i) 0 with h | h
  · simp [h]
  · exact (P.2.2 _ h).le

private theorem valuation_monic_root_le_one2 {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) {q : K[X]} (hq : q.Monic) (hc : ∀ i, v (q.coeff i) ≤ 1) {y : K} (hy : q.eval y = 0) :
    v y ≤ 1 := by
  have hl : q ∈ lifts v.integer.subtype := (lifts_iff_coeff_lifts q).2 fun i => ⟨⟨_, hc i⟩, rfl⟩
  obtain ⟨q', hq', -, hm⟩ := lifts_and_natDegree_eq_and_monic hl hq
  refine (Valuation.integer.integers v).mem_of_integral ⟨q', hm, ?_⟩
  rw [← hy, ← hq', eval_map]
  rfl

private theorem aeval_aeval_eq_eval_map6 {A B : Type} [CommRing A] [CommRing B] [Algebra A B] (x y : B)
    (G : A[X][X]) : aevalAeval x y G = (G.map (aeval x : A[X] →ₐ[A] B).toRingHom).eval y := by
  have h : ((aevalAeval x y : A[X][X] →ₐ[A] B) : A[X][X] →+* B) =
      (evalRingHom y).comp (mapRingHom (aeval x : A[X] →ₐ[A] B).toRingHom) :=
    ringHom_ext (fun a => by simp) (by simp)
  exact congrArg (fun φ : A[X][X] →+* B => φ G) h

omit [IsAlgClosed residueField6] in
theorem IsGoodReductionParameter.exists_monic_aeval_aeval_eq_zero (ht : R.IsGoodReductionParameter t) (hf : f ∈ affineRegularRing k t) (hW : f ∈ R.W) :
    ∃ p : R.baseValuationSubring[X][X], p.Monic ∧ aevalAeval t f p = 0 := by
  classical
  have hStepError : Transcendental k t := transcendental_of_residue_transcendental ht.transcendental
  obtain ⟨n, y, hy⟩ := ht.exists_frame2
  let _ : Algebra k[X] L := (aeval t : k[X] →ₐ[k] L).toRingHom.toAlgebra
  let _ : Algebra k[X] k⟮t⟯ := (aeval (AdjoinSimple.gen k t) : k[X] →ₐ[k] k⟮t⟯).toRingHom.toAlgebra
  have : IsScalarTower k[X] k⟮t⟯ L := IsScalarTower.of_algebraMap_eq fun q => by
    change aeval t q = algebraMap k⟮t⟯ L (aeval (AdjoinSimple.gen k t) q)
    rw [← aeval_algebraMap_apply]
    rfl
  have : IsFractionRing k[X] k⟮t⟯ :=
    IsLocalization.isLocalization_of_algEquiv (nonZeroDivisors k[X])
      (AlgEquiv.ofRingEquiv (f := (RatFunc.algEquivOfTranscendental t hStepError).toRingEquiv) fun q => by
        change RatFunc.algEquivOfTranscendental t hStepError (algebraMap k[X] (RatFunc k) q) = _
        rw [RatFunc.algEquivOfTranscendental_algebraMap]
        rfl)
  have hint : IsIntegral k[X] f := by
    let A : Subalgebra k L := (aeval t : k[X] →ₐ[k] L).range
    have htA : t ∈ A := ⟨X, aeval_X t⟩
    obtain ⟨q, hqm, hq⟩ := isIntegral_of_valuation_bounds A (fun P hP => hf P (hP t htA)) ⟨t, htA, hStepError⟩
    let φ : k[X] →+* A := ((aeval t : k[X] →ₐ[k] L).rangeRestrict : k[X] →+* A)
    have hl : q ∈ lifts φ := (lifts_iff_coeff_lifts q).2 fun i =>
      (aeval t : k[X] →ₐ[k] L).rangeRestrict_surjective (q.coeff i)
    obtain ⟨q', hMapEq19, -, hMonic3⟩ := lifts_and_natDegree_eq_and_monic hl hqm
    refine ⟨q', hMonic3, ?_⟩
    rw [← hMapEq19, eval₂_map] at hq
    exact hq
  have hMin2 := minpoly.isIntegrallyClosed_eq_field_fractions' k⟮t⟯ hint
  have hcoeff : ∀ i j, ((minpoly k[X] f).coeff i).coeff j ∈ R.baseValuationSubring := fun i j => by
    have h1 := hy.minpoly_coeff_mem hW i
    rw [hMin2, coeff_map] at h1
    have h2 : ((algebraMap k[X] k⟮t⟯ ((minpoly k[X] f).coeff i) : k⟮t⟯) : L) =
        aeval t ((minpoly k[X] f).coeff i) := (IsScalarTower.algebraMap_apply k[X] k⟮t⟯ L _).symm
    rw [h2] at h1
    exact ValuationSubring.mem_comap.mpr (mem_iff_valuation_le_one.mpr
      (((valuation_aeval_eq_max_coeff ht.transcendental _).1 j).trans (mem_iff_valuation_le_one.mp h1)))
  have hl : minpoly k[X] f ∈ lifts (mapRingHom (algebraMap R.baseValuationSubring k)) :=
    (lifts_iff_coeff_lifts _).2 fun i => by
      obtain ⟨c, hc, -⟩ := exists_poly_lift_of_coeff_mem (hcoeff i)
      exact ⟨c, hc⟩
  obtain ⟨p, hMaxIdeal2, -, hpPow⟩ := lifts_and_natDegree_eq_and_monic hl (minpoly.monic hint)
  refine ⟨p, hpPow, ?_⟩
  have hE : ((aevalAeval t f : R.baseValuationSubring[X][X] →ₐ[R.baseValuationSubring] L) : R.baseValuationSubring[X][X] →+* L) =
      (eval₂RingHom (algebraMap k[X] L) f).comp (mapRingHom (mapRingHom (algebraMap R.baseValuationSubring k))) := by
    refine ringHom_ext (fun a => ?_) ?_
    · simp only [RingHom.coe_coe, aevalAeval_C, RingHom.comp_apply, coe_mapRingHom, map_C, coe_eval₂RingHom,
        eval₂_C]
      change _ = aeval t _
      rw [aeval_map_algebraMap]
    · simp
  have h3 := congrArg (fun φ : R.baseValuationSubring[X][X] →+* L => φ p) hE
  simp only [RingHom.coe_coe, RingHom.comp_apply, coe_mapRingHom, coe_eval₂RingHom] at h3
  rw [h3, hMaxIdeal2, ← aeval_def, minpoly.aeval]

omit [IsAlgClosed residueField6] in
theorem IsGoodReductionParameter.reduce_mem_integral_closure (ht : R.IsGoodReductionParameter t) (hf : f ∈ affineRegularRing k t) :
    R.residueMap8 f ∈ affineRegularRing residueField6 (R.residueMap8 t) := by
  by_cases hW : f ∈ R.W
  · obtain ⟨p, hpPow, hp⟩ := ht.exists_monic_aeval_aeval_eq_zero hf hW
    have h := (aevalAeval_mem_and_reduce ht.mem hW p).2
    rw [hp, reduce_zero2] at h
    intro P hP
    rw [aeval_aeval_eq_eval_map6] at h
    refine valuation_monic_root_le_one2 P.1 ((hpPow.map _).map _) (fun i => ?_) h.symm
    rw [coeff_map]
    exact valuation_aeval_le_one11 P hP _
  · rw [reduce_of_not_mem hW]
    exact zero_mem _

omit [IsAlgClosed residueField6] in
theorem IsGoodReductionParameter.ev_mem_base_valuation_subring (ht : R.IsGoodReductionParameter t) (hf : f ∈ affineRegularRing k t) (hW : f ∈ R.W) {P : Place2 k L}
    (hP : P.1 t ≤ 1) (hWitness : P.ev t ∈ R.baseValuationSubring) : P.ev f ∈ R.baseValuationSubring := by
  obtain ⟨p, hpPow, hp⟩ := ht.exists_monic_aeval_aeval_eq_zero hf hW
  obtain ⟨φ, hφ⟩ := P.exists_residue_ring_hom
  let ι : k →+* P.1.valuationSubring :=
    (algebraMap k L).codRestrict P.1.valuationSubring fun a => (Valuation.mem_valuationSubring_iff _ _).2 (by
      rcases eq_or_ne a 0 with rfl | h
      · simp
      · exact (P.2.2 a h).le)
  have hPhiIota : ∀ a, φ (ι a) = a := fun a => (hφ _).trans (P.ev_eq_of_residue (by simp [ι]))
  let a : R.baseValuationSubring := ⟨P.ev t, hWitness⟩
  let E : R.baseValuationSubring[X][X] →+* P.1.valuationSubring :=
    eval₂RingHom (eval₂RingHom (ι.comp R.baseValuationSubring.subtype) ⟨t, hP⟩) ⟨f, hf P hP⟩
  have hE : ∀ u, (E u : L) = aevalAeval t f u := by
    have h : P.1.valuationSubring.subtype.comp E =
        ((aevalAeval t f : R.baseValuationSubring[X][X] →ₐ[R.baseValuationSubring] L) : R.baseValuationSubring[X][X] →+* L) := by
      refine ringHom_ext (fun b => ?_) (by simp [E])
      simp only [RingHom.comp_apply, E, coe_eval₂RingHom, eval₂_C, RingHom.coe_coe, aevalAeval_C]
      rw [aeval_def, hom_eval₂]
      rfl
    exact fun u => congrArg (fun φ : R.baseValuationSubring[X][X] →+* L => φ u) h
  have hPhiCompat5 : φ.comp E = (eval₂RingHom (algebraMap R.baseValuationSubring k) (P.ev f)).comp (mapRingHom (evalRingHom a)) := by
    refine ringHom_ext (fun b => ?_) ?_
    · simp only [RingHom.comp_apply, E, coe_eval₂RingHom, eval₂_C, coe_mapRingHom, map_C, coe_evalRingHom]
      rw [hom_eval₂]
      have hc : φ.comp (ι.comp R.baseValuationSubring.subtype) = algebraMap R.baseValuationSubring k :=
        RingHom.ext fun c => hPhiIota c
      rw [hc, hφ]
      exact eval₂_at_apply (algebraMap R.baseValuationSubring k) a
    · simp [E, hφ]
  have h0 : eval₂ (algebraMap R.baseValuationSubring k) (P.ev f) (p.map (evalRingHom a)) = 0 := by
    have h := congrArg (fun g : R.baseValuationSubring[X][X] →+* k => g p) hPhiCompat5
    simp only [RingHom.comp_apply, coe_eval₂RingHom, coe_mapRingHom] at h
    rw [← h, hφ, hE, hp]
    exact P.ev_eq_of_residue (by simp)
  obtain ⟨b, hb⟩ := IsIntegrallyClosed.isIntegral_iff.mp ⟨_, hpPow.map _, h0⟩
  rw [← hb]
  exact b.2

end FrobeniusPointReduction

end ArithmeticCore.FrobeniusProjectiveFiltration
