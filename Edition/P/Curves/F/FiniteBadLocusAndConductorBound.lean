/- Reading edition
Shows monic separable polynomials have good reduction at all but finitely many places.
Combines this with model inputs to bound bad loci, then derives the height conductor
inequality from pointed height bounds.
-/

import P.Curves.P.PointedCurveHeightConjectures

noncomputable section
namespace ArithmeticCore.SmoothCurveData
open MilnorWood2 Module NumberField Height IsDedekindDomain Polynomial

theorem bad_reduction_places_finite {F : Type} [Field F] [NumberField F] {f : F[X]} (hf : f.Monic) (sep : f.Separable) :
    {w : FinitePlace F | ¬ HasGoodReductionAt4 f w}.Finite := by
  have additional_joint_input_proof : f.discr ≠ 0 := by
    rcases (Polynomial.zero_le_degree_iff.2 hf.ne_zero).eq_or_lt with h | h
    · rw [Polynomial.eq_C_of_degree_eq_zero h.symm, discr_C]
      exact one_ne_zero
    · intro e
      have h₁ := resultant_deriv h
      rw [e, mul_zero, ← natDegree_derivative f] at h₁
      exact resultant_ne_zero f _ sep h₁
  refine ((FinitePlace.hasFiniteMulSupport additional_joint_input_proof).union (f.support.finite_toSet.biUnion
    (t := fun i => {w : FinitePlace F | w (f.coeff i) ≠ 1}) fun i hi =>
      FinitePlace.hasFiniteMulSupport (mem_support_iff.1 hi))).subset fun w hw => ?_
  by_contra no
  simp only [Set.mem_union, Function.mem_mulSupport, Set.mem_iUnion, not_or, not_not, not_exists, Set.mem_ofPred_eq] at no
  refine hw ⟨1, 0, 1, f, one_ne_zero, by simp, hf, fun i => ?_, no.1⟩
  by_cases hi : i ∈ f.support
  · exact (no.2 i hi).le
  · simp [notMem_support_iff.1 hi]

theorem bad_locus_finite_of_inputs (curve_existence_of_inputs : DegreeTwoPairsAndGoodOutside) (lines :
    GenusZeroMonicModels) (red : PairGoodReductionCriteria)
    (ring : ∀ (F : Type) [Field F] [NumberField F] (l : HeightOneSpectrum (𝓞 F)) (c : F),
      c ∈ (l.valuation F).valuationSubring ↔ FinitePlace.mk l c ≤ 1) : BadLocusFinite := by
  intro F _ _ P
  obtain zero | pos := P.C.genus2.eq_zero_or_pos
  · obtain ⟨u, f, hu⟩ := ((lines F).1 P).1.1 zero
    refine ((bad_reduction_places_finite hu.2.2.1 (((lines F).1 P).2 u f hu).1).image FinitePlace.maximalIdeal).subset
      fun l hl => ⟨FinitePlace.mk l, fun good => hl ?_, FinitePlace.maximalIdeal_mk l⟩
    exact ((red F P (FinitePlace.mk l) _ (ring F l)).2 u f hu).2 good
  · obtain ⟨S, hS⟩ := (curve_existence_of_inputs F).2 P pos
    exact S.finite_toSet.subset fun l hl => by_contra fun no => hl (hS l no)

theorem good_outside_bad_locus_bound {F : Type} [Field F] [NumberField F] {P : Pair F} (fin : P.badPlaces.Finite) (a B : ℝ) :
    P.IsGoodOutside2 fin.toFinset ∧ bound fin.toFinset a a B = finrank ℚ F * (a * P.normalizedLogConductor2) + B := by
  refine ⟨fun l hl => by_contra fun no => hl (fin.mem_toFinset.2 no), ?_⟩
  have : (finrank ℚ F : ℝ) ≠ 0 := by exact_mod_cast finrank_pos.ne'
  rw [bound, Pair.normalizedLogConductor2, finsum_mem_eq_finite_toFinset_sum _ fin]
  field_simp

theorem height_conductor_of_pointed (fin : BadLocusFinite) (H : ∀ g n, 2 < 2 * g + n → PointedHeight2 g n) :
    HeightConductorInequality := by
  rintro γ n d hn - hyp ε hε h ⟨Φ, ν, ν', s, r, k, c, common_condition_proof, exists_independent_annihilator_tuple,
      hk, exists_decomp2, all⟩
  obtain ⟨B, hB⟩ := H γ (n - 1) (by omega) Φ ν ν' s r k common_condition_proof exists_independent_annihilator_tuple
      hk exists_decomp2 d ε hε
  refine ⟨|B| + c, fun F _ _ deg P gen card => ?_⟩
  obtain ⟨w, ⟨E, _, _, _, σ, t, i, a, b, h₁, h₂, h₃, h₄, rfl⟩, controlled_approx_of_same_point⟩ := all F P gen card
  obtain ⟨good, eq⟩ := good_outside_bad_locus_bound (fin F P) (1 + ε) B
  have le := hB F E P σ _ deg gen good t i a b h₁ h₂ h₃ h₄
  have one : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast finrank_pos
  have pos : (0 : ℝ) < finrank ℚ E := by exact_mod_cast finrank_pos
  have expTower : (finrank ℚ F : ℝ) * finrank F E = finrank ℚ E := by exact_mod_cast finrank_mul_finrank ℚ F E
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have : (logHeight a - logHeight b) / (k * finrank ℚ E) ≤ (1 + ε) * P.normalizedLogConductor2 + |B| := by
    rw [div_le_iff₀ (by positivity), ← expTower]
    refine le.trans ?_
    rw [eq]
    have : B ≤ finrank ℚ F * |B| := (le_abs_self B).trans (le_mul_of_one_le_left (abs_nonneg B) one)
    calc _ ≤ k * finrank F E * (finrank ℚ F * ((1 + ε) * P.normalizedLogConductor2) + finrank ℚ F * |B|) := by gcongr
      _ = _ := by ring
  linarith [(abs_le.1 controlled_approx_of_same_point).2]

end ArithmeticCore.SmoothCurveData
