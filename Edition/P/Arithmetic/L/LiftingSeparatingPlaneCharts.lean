/- Reading edition
Lifts chart conditions and good reduction from specialized data, obtaining separating
plane equations with integral coefficients, compatible reductions and power basis frames.
-/

module
public import P.Arithmetic.P.PolynomialIntegralityAndFrameDescent
public import P.Arithmetic.L.LiftingSeparatingResidueParameters
public import P.Arithmetic.D.DivisorSpecializationAndReduction
public import P.Arithmetic.C.ChartPoleDivisorsAndDerivativeSections

@[expose] public section

noncomputable section

namespace ArithmeticCore.FrobeniusProjectiveFiltration

open coordinateData.V FunctionFields IntermediateField Module Polynomial
open scoped Polynomial.Bivariate

namespace FrobeniusPointReduction

variable {k L residueField6 boundedField : Type} [Field k] [Field L] [Algebra k L] [Field residueField6] [Field boundedField] [Algebra residueField6 boundedField]
  {R : FrobeniusPointReduction k L residueField6 boundedField}

theorem aeval_aeval_map_algebra_map {A B C : Type} [CommRing A] [CommRing B] [CommRing C] [Algebra A B]
    [Algebra B C] [Algebra A C] [IsScalarTower A B C] (x y : C) (p : A[X][Y]) :
    aevalAeval x y (p.map (mapRingHom (algebraMap A B))) = aevalAeval x y p := by
  have h : ((aevalAeval x y : B[X][Y] →ₐ[B] C) : B[X][Y] →+* C).comp (mapRingHom (mapRingHom (algebraMap A B))) =
      ((aevalAeval x y : A[X][Y] →ₐ[A] C) : A[X][Y] →+* C) :=
    ringHom_ext (fun a => by simp [aeval_map_algebraMap]) (by simp)
  exact congrArg (fun φ : A[X][Y] →+* C => φ p) h

theorem algebra_map_aeval_aeval {A B C : Type} [CommRing A] [CommRing B] [CommRing C] [Algebra A B]
    [Algebra B C] [Algebra A C] [IsScalarTower A B C] (x y : B) (p : A[X][Y]) :
    algebraMap B C (aevalAeval x y p) = aevalAeval (algebraMap B C x) (algebraMap B C y) p := by
  have h : (algebraMap B C).comp ((aevalAeval x y : A[X][Y] →ₐ[A] B) : A[X][Y] →+* B) =
      ((aevalAeval (algebraMap B C x) (algebraMap B C y) : A[X][Y] →ₐ[A] C) : A[X][Y] →+* C) :=
    ringHom_ext (fun a => by simp [aeval_algebraMap_apply]) (by simp)
  exact congrArg (fun φ : A[X][Y] →+* C => φ p) h

theorem degree_x_pow_sub_monic_lt {A : Type} [CommRing A] [Nontrivial A] {G : A[X]} (h : G.Monic) :
    (X ^ G.natDegree - G).degree < (G.natDegree : WithBot ℕ) := by
  have h1 : (X ^ G.natDegree : A[X]).degree = G.natDegree := degree_X_pow _
  calc _ < (X ^ G.natDegree : A[X]).degree :=
        degree_sub_lt_left (by rw [h1, degree_eq_natDegree h.ne_zero]) (monic_X_pow _).ne_zero
          (by rw [leadingCoeff_X_pow, h.leadingCoeff])
    _ = _ := h1

theorem reduce_eval_linear_form {io : Type} [Fintype io] {c : ℕ} {e : io → L} (he : ∀ a, e a ∈ R.W)
    (la : io → Fin (c + 1)) :
    evalLinearForm e la ∈ R.W ∧ R.residueMap8 (evalLinearForm e la) = evalLinearForm (fun a => R.residueMap8 (e a)) la := by
  have hn : ∀ m : ℕ, (m : L) ∈ R.W ∧ R.residueMap8 (m : L) = m := fun m => by
    have h := R.reduce_coe (m : R.W)
    rw [map_natCast] at h
    exact ⟨(m : R.W).2, by simpa using h⟩
  have hmem : ∀ a, ((la a : ℕ) : L) * e a ∈ R.W := fun a => mul_mem (hn _).1 (he a)
  refine ⟨R.W.sum_mem fun a _ => hmem a, ?_⟩
  unfold evalLinearForm
  rw [R.reduce_sum2 fun a _ => hmem a]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [R.reduce_mul3 (hn _).1 (he a), (hn _).2]

variable [IsAlgClosed k] [hasGraphSizeBound k L] [IsAlgClosed residueField6] [hasGraphSizeBound residueField6 boundedField] {sp : Place2 k L → Place2 residueField6 boundedField} {A : Divisor3 k L} {s : Fin 3 → L}

theorem preservesStageValues.attains_divisor_bound_of_reduction (homogeneous_eq_span_variable_pow : R.preservesStageValues sp) {f : L} (hf : f ∈ combinedStageValue A) {P : Place2 k L}
    (hP : AttainsDivisorBound (A.mapDomain sp) (R.residueMap8 f) (sp P)) : AttainsDivisorBound A f P := by
  have h0 : R.residueMap8 f ≠ 0 := hP.ne_zero_of_ne_zero
  have hfNe : f ≠ 0 := by
    rintro rfl
    exact h0 (by simp)
  exact (nonvanishing_iff_order_eq hfNe).2 (homogeneous_eq_span_variable_pow.order_eq_of_reduced_order_eq hf h0 ((nonvanishing_iff_order_eq h0).1 hP))

theorem preservesStageValues.chart_and_frame_of_reduced_chart (homogeneous_eq_span_variable_pow : R.preservesStageValues sp) (hs : ∀ i, s i ∈ combinedStageValue A)
    (hW : ∀ i, s i ∈ R.W) (hc : BasePointFreeGeneratingTriple (A.mapDomain sp) fun i => R.residueMap8 (s i)) :
    BasePointFreeGeneratingTriple A s ∧ chartY s ∈ R.W ∧ R.residueMap8 (chartX s) = chartX (fun i => R.residueMap8 (s i)) ∧
      R.residueMap8 (chartY s) = chartY (fun i => R.residueMap8 (s i)) ∧
      R.IsFrame2 (chartX s) fun j : Fin (finrank k⟮chartX s⟯ L) => chartY s ^ (j : ℕ) := by
  have hc0 := hc.ne_zero_of_ne_zero
  have h0 : R.valuation4 (s 0) = 1 := R.reduce_ne_zero_iff_valuation_eq_one.1 hc0.1
  obtain ⟨hxW, hxr⟩ := R.div_mem_and_reduce_div (hW 1) h0
  obtain ⟨hyAux8, hyr⟩ := R.div_mem_and_reduce_div (hW 2) h0
  have hMapX : R.residueMap8 (chartX s) = chartX fun i => R.residueMap8 (s i) := hxr
  have hxWAux : chartX s ∈ R.W := hxW
  have hyW : chartY s ∈ R.W := hyAux8
  have hMapY2 : R.residueMap8 (chartY s) = chartY fun i => R.residueMap8 (s i) := hyr
  have hNonzero : ∀ i, R.residueMap8 (s i) ≠ 0 → s i ≠ 0 := fun i h h' => h (by rw [h']; simp)
  have hVanish : ∀ P, AttainsDivisorBound A (s 0) P ∨ AttainsDivisorBound A (s 1) P := fun P =>
    (hc.free (sp P)).imp (homogeneous_eq_span_variable_pow.attains_divisor_bound_of_reduction (hs 0)) (homogeneous_eq_span_variable_pow.attains_divisor_bound_of_reduction (hs 1))
  have hStepError : Transcendental residueField6 (R.residueMap8 (chartX s)) := hMapX ▸ hc.transcendental
  have projHeight_factorial : R.IsGoodReductionParameter (chartX s) := by
    refine ⟨hxWAux, hStepError, ?_⟩
    have h1 := hc.finrank_eq_degree
    have h2 : ((principalDivisorOfFunction k (s 1 / s 0))⁻).degree = finrank k⟮chartX s⟯ L :=
      degree_pole_divisor_eq_finrank (transcendental_of_residue_transcendental hStepError)
    rw [pole_divisor_ratio_of_no_common_zero (hs 0) (hs 1) (hNonzero 0 hc0.1) (hNonzero 1 hc0.2) hVanish, map_add, degree_principal_divisor, zero_add] at h2
    rw [degree_map_domain2, ← hMapX] at h1
    exact_mod_cast h1.trans h2
  have hfr := projHeight_factorial.power_frame_of_adjoin_eq_top hyW (by rw [hMapX, hMapY2]; exact hc.heightBound22)
  refine ⟨⟨hs, hVanish, transcendental_of_residue_transcendental hStepError, ?_⟩, hyW, hMapX, hMapY2, hfr⟩
  rw [eq_top_iff]
  intro f _
  have hf : f ∈ Submodule.span k⟮chartX s⟯ (Set.range fun j : Fin (finrank k⟮chartX s⟯ L) =>
      chartY s ^ (j : ℕ)) := by
    rw [hfr.span_eq_top3]
    trivial
  have hle : k⟮chartX s⟯ ≤ adjoin k {chartX s, chartY s} :=
    adjoin.mono k _ _ (Set.singleton_subset_iff.2 (by simp))
  refine Submodule.span_induction ?_ (zero_mem _) (fun _ _ _ _ ha hb => add_mem ha hb) ?_ hf
  · rintro _ ⟨j, rfl⟩
    exact pow_mem (subset_adjoin _ _ (by simp)) _
  · intro c a _ ha
    rw [Algebra.smul_def]
    exact mul_mem (hle c.2) ha

theorem preservesStageValues.lift_separating_plane_chart [CharZero k] (homogeneous_eq_span_variable_pow : R.preservesStageValues sp)
    (hs : ∀ i, s i ∈ combinedStageValue A) (hW : ∀ i, s i ∈ R.W) {frobeniusPower : residueField6[X][Y]}
    (hc : IsSeparatingPlaneChart (A.mapDomain sp) (fun i => R.residueMap8 (s i)) frobeniusPower) :
    ∃ G : R.baseValuationSubring[X][Y], IsSeparatingPlaneChart A s (G.map (mapRingHom (algebraMap R.baseValuationSubring k))) ∧
      G.map (mapRingHom R.baseMap9) = frobeniusPower ∧ R.IsSeparatingReduction (chartX s) ∧
      R.valuation4 (aevalAeval (chartX s) (chartY s) (derivative G)) = 1 := by
  classical
  obtain ⟨hch, hyAux8, hxr, hyr, hfr⟩ := homogeneous_eq_span_variable_pow.chart_and_frame_of_reduced_chart hs hW hc.toBasePointFreeGeneratingTriple
  have hIndexWeightEq : (frobeniusPower.natDegree : ℤ) = A.degree := by rw [hc.natDegree_eq3, degree_map_domain2]
  have hpos := hc.importedPlaneHeightTheorem.nat_degree_pos
  obtain ⟨hG7, hGNonneg⟩ := hch.exists_chart_model (by rw [← hIndexWeightEq, Int.cast_natCast]; exact Nat.cast_ne_zero.2 hpos.ne')
  have hn : hG7.natDegree = finrank k⟮chartX s⟯ L := hGNonneg.importedPlaneHeightTheorem.natDegree_eq
  have hMon : hG7.Monic := hGNonneg.importedPlaneHeightTheorem.monic
  rw [← hn] at hfr
  have hq := degree_x_pow_sub_monic_lt hMon
  have hqW : aevalAeval (chartX s) (chartY s) (X ^ hG7.natDegree - hG7) ∈ R.W := by
    rw [map_sub, hGNonneg.importedPlaneHeightTheorem.aeval_eq_zero, sub_zero, map_pow, aevalAeval_Y]
    exact pow_mem hyAux8 _
  have hqc := (hfr.aeval_aeval_mem_iff_coeff_mem hq).1 hqW
  have hc0 : ∀ j i, (hG7.coeff j).coeff i ∈ R.baseValuationSubring := fun j i => by
    have h : hG7 = X ^ hG7.natDegree - (X ^ hG7.natDegree - hG7) := by ring
    rw [h, coeff_sub, coeff_sub, coeff_X_pow]
    refine sub_mem ?_ (hqc j i)
    split_ifs
    · rw [coeff_one]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
    · rw [coeff_zero]
      exact zero_mem _
  obtain ⟨G, hG⟩ := exists_bivariate_over_base_valuation hc0
  have hinj : Function.Injective (mapRingHom (mapRingHom (algebraMap R.baseValuationSubring k))) :=
    map_injective _ (map_injective _ Subtype.val_injective)
  have hGAux2 : G.Monic := monic_of_injective (map_injective _ Subtype.val_injective) (hG ▸ hMon)
  have hDegreeEq : G.natDegree = hG7.natDegree := by
    rw [← hG, natDegree_map_eq_of_injective (map_injective _ Subtype.val_injective)]
  have hRealization : aevalAeval (chartX s) (chartY s) G = aevalAeval (chartX s) (chartY s) hG7 := by
    rw [← hG, aeval_aeval_map_algebra_map]
  have hxW := hfr.regular4.mem
  have hres := R.aevalAeval_mem_and_reduce hxW hyAux8 G
  have hCoeffBound2 : G.map (mapRingHom R.baseMap9) = frobeniusPower := by
    refine eq_of_monic_of_dvd_of_natDegree_le hc.importedPlaneHeightTheorem.monic (hGAux2.map _) ?_ ?_
    · rw [← hc.importedPlaneHeightTheorem.aeval_aeval_eq_zero_iff_dvd, ← hxr, ← hyr, ← hres.2, hRealization, hGNonneg.importedPlaneHeightTheorem.aeval_eq_zero]
      simp
    · rw [hGAux2.natDegree_map, hDegreeEq, hn, hc.importedPlaneHeightTheorem.natDegree_eq, ← hxr, hfr.regular4.finrank_eq]
  refine ⟨G, hG ▸ hGNonneg, hCoeffBound2, hfr.regular4.isSeparatingReduction_of_good hGNonneg.is_separating_parameter2 (hxr ▸ hc.is_separating_parameter2), ?_⟩
  refine R.reduce_ne_zero_iff_valuation_eq_one.1 ?_
  rw [(R.aevalAeval_mem_and_reduce hxW hyAux8 (derivative G)).2, ← derivative_map, hCoeffBound2, hxr, hyr]
  exact hc.importedPlaneHeightTheorem.derivative_ne_zero_iff_separating.2 hc.is_separating_parameter2

theorem preservesStageValues.good_reduction_of_specialization (homogeneous_eq_span_variable_pow : R.preservesStageValues sp) (hW : ∀ i, s i ∈ R.W)
    {G : R.baseValuationSubring[X][Y]} (hG : IsSeparatingPlaneChart A s (G.map (mapRingHom (algebraMap R.baseValuationSubring k))))
    (hc : IsSeparatingPlaneChart (A.mapDomain sp) (fun i => R.residueMap8 (s i)) (G.map (mapRingHom R.baseMap9))) {P : Place2 k L}
    (hP : IsRegularChartAt (chartX fun i => R.residueMap8 (s i)) (chartY fun i => R.residueMap8 (s i))
      (G.map (mapRingHom R.baseMap9)) (sp P)) :
    IsRegularChartAt (chartX s) (chartY s) (G.map (mapRingHom (algebraMap R.baseValuationSubring k))) P := by
  have hc0 := hc.ne_zero_of_ne_zero
  have h0 : R.valuation4 (s 0) = 1 := R.reduce_ne_zero_iff_valuation_eq_one.1 hc0.1
  obtain ⟨hxW, hxr⟩ := R.div_mem_and_reduce_div (hW 1) h0
  obtain ⟨hyAux8, hyr⟩ := R.div_mem_and_reduce_div (hW 2) h0
  have hxWAux : chartX s ∈ R.W := hxW
  have hyW : chartY s ∈ R.W := hyAux8
  have hMapX : R.residueMap8 (chartX s) = chartX fun i => R.residueMap8 (s i) := hxr
  have hMapY2 : R.residueMap8 (chartY s) = chartY fun i => R.residueMap8 (s i) := hyr
  have hMappedDegree : (G.map (mapRingHom R.baseMap9)).natDegree =
      (G.map (mapRingHom (algebraMap R.baseValuationSubring k))).natDegree := by
    have h1 := hc.natDegree_eq3
    rw [degree_map_domain2] at h1
    exact_mod_cast h1.trans hG.natDegree_eq3.symm
  have hDerivative := R.aevalAeval_mem_and_reduce hxWAux hyW (derivative G)
  have hres : R.residueMap8 (scaledPlaneDerivative s (G.map (mapRingHom (algebraMap R.baseValuationSubring k)))) =
      scaledPlaneDerivative (fun i => R.residueMap8 (s i)) (G.map (mapRingHom R.baseMap9)) := by
    unfold scaledPlaneDerivative
    rw [derivative_map, aeval_aeval_map_algebra_map, R.reduce_mul3 (pow_mem (hW 0) _) hDerivative.1, R.reduce_pow2,
      hDerivative.2, derivative_map, hMappedDegree, hMapX, hMapY2]
  rw [← hG.nonvanishing_iff_good_reduction]
  rw [← hc.nonvanishing_iff_good_reduction] at hP
  refine homogeneous_eq_span_variable_pow.attains_divisor_bound_of_reduction hG.derivative_section_mem_riemann_roch ?_
  rw [hres, Finsupp.mapDomain_smul, ← hMappedDegree]
  exact hP

variable {F K : Type} [Field F] [Field K] [Algebra F K] [Algebra F k] [Algebra K L] [Algebra F L]
  [IsScalarTower F K L] [IsScalarTower F k L]
  [Algebra.IsPushout F K k L]

variable (F) in
theorem preservesStageValues.lift_separating_chart_over_base [CharZero k] (homogeneous_eq_span_variable_pow : R.preservesStageValues sp) {s : Fin 3 → K}
    (hs : ∀ i, algebraMap K L (s i) ∈ combinedStageValue A) (hW : ∀ i, algebraMap K L (s i) ∈ R.W) {frobeniusPower : residueField6[X][Y]}
    (hc : IsSeparatingPlaneChart (A.mapDomain sp) (fun i => R.residueMap8 (algebraMap K L (s i))) frobeniusPower) :
    ∃ G : F[X][Y], IsSeparatingPlaneChart A (fun i => algebraMap K L (s i)) (G.map (mapRingHom (algebraMap F k))) ∧
      (∀ j i, algebraMap F L ((G.coeff j).coeff i) ∈ R.W ∧
        R.reduceBase (algebraMap F k ((G.coeff j).coeff i)) = (frobeniusPower.coeff j).coeff i) ∧
      (R.IsFrame2 (algebraMap K L (s 1 / s 0)) fun j : Fin G.natDegree => algebraMap K L (s 2 / s 0) ^ (j : ℕ)) ∧
      algebraMap K L (s 2 / s 0) ∈ R.W ∧ R.IsSeparatingReduction (algebraMap K L (s 1 / s 0)) ∧
      R.valuation4 (algebraMap K L (aevalAeval (s 1 / s 0) (s 2 / s 0) (derivative G))) = 1 := by
  obtain ⟨G, hG, hCoeffBound2, hprim, hWitness⟩ := homogeneous_eq_span_variable_pow.lift_separating_plane_chart hs hW hc
  obtain ⟨-, hyAux8, -, -, hfr⟩ := homogeneous_eq_span_variable_pow.chart_and_frame_of_reduced_chart hs hW hc.toBasePointFreeGeneratingTriple
  obtain ⟨hgLe2, hGrowth5⟩ : ∃ hgLe2, G.map (mapRingHom (algebraMap R.baseValuationSubring k)) = hgLe2 := ⟨_, rfl⟩
  rw [hGrowth5] at hG
  have hx : algebraMap K L (s 1 / s 0) = chartX fun i => algebraMap K L (s i) := map_div₀ _ _ _
  have hy : algebraMap K L (s 2 / s 0) = chartY fun i => algebraMap K L (s i) := map_div₀ _ _ _
  have hMon : hgLe2.Monic := hG.importedPlaneHeightTheorem.monic
  have hLabelBound : IsPlaneModel (algebraMap K L (s 1 / s 0)) (algebraMap K L (s 2 / s 0)) hgLe2 := by
    rw [hx, hy]
    exact hG.importedPlaneHeightTheorem
  have hBallData : R.IsFrame2 (algebraMap K L (s 1 / s 0))
      fun j : Fin hgLe2.natDegree => algebraMap K L (s 2 / s 0) ^ (j : ℕ) := by
    rw [hx, hy, hG.importedPlaneHeightTheorem.natDegree_eq]
    exact hfr
  obtain ⟨q₀, hq₀, -⟩ := hBallData.exists_bivariate_descent_of_pushout F (degree_x_pow_sub_monic_lt hMon)
    (f := (s 2 / s 0) ^ hgLe2.natDegree)
    (by rw [map_sub, hLabelBound.aeval_eq_zero, sub_zero, map_pow, aevalAeval_Y, map_pow])
  have hG₀ : (X ^ hgLe2.natDegree - q₀).map (mapRingHom (algebraMap F k)) = hgLe2 := by
    rw [Polynomial.map_sub, hq₀, Polynomial.map_pow, map_X, sub_sub_cancel]
  have hIndexWeightEq : (X ^ hgLe2.natDegree - q₀).natDegree = hgLe2.natDegree :=
    (natDegree_map_eq_of_injective (map_injective _ (algebraMap F k).injective) _).symm.trans
      (congrArg natDegree hG₀)
  have hCoeffBound : ∀ j i, algebraMap F k (((X ^ hgLe2.natDegree - q₀).coeff j).coeff i) = ((G.coeff j).coeff i : k) :=
    fun j i => by
      have h := congrArg (fun p : k[X][Y] => (p.coeff j).coeff i) (hG₀.trans hGrowth5.symm)
      simp only [coeff_map, coe_mapRingHom] at h
      exact h
  refine ⟨X ^ hgLe2.natDegree - q₀, hG₀ ▸ hG, fun j i => ⟨?_, ?_⟩, ?_, hy ▸ hyAux8, hx ▸ hprim, ?_⟩
  · rw [IsScalarTower.algebraMap_apply F k L, hCoeffBound]
    exact ((G.coeff j).coeff i).2
  · rw [hCoeffBound, reduceBase_coe, ← hCoeffBound2]
    simp only [coeff_map, coe_mapRingHom]
  · rw [hIndexWeightEq]
    exact hBallData
  · rw [algebra_map_aeval_aeval, hx, hy, ← aeval_aeval_map_algebra_map (B := k), ← derivative_map, hG₀, ← hGrowth5,
      derivative_map, aeval_aeval_map_algebra_map]
    exact hWitness

end FrobeniusPointReduction

end ArithmeticCore.FrobeniusProjectiveFiltration
