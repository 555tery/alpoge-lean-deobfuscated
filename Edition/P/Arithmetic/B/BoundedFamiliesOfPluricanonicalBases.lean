/- Reading edition
Constructs fibrewise pluricanonical bases with controlled rational representations,
obtains a common rescaling of four canonical sections, and lifts spanning coefficients to
the height controlled ring.
-/

module
public import P.Arithmetic.U.UniformPlaneEquationAndCoordinates
public import P.Arithmetic.H.HeightControlledRationalLinearAlgebra
public import P.Arithmetic.T.TwoChartRelationsForPluricanonicalSpans

@[expose] public section

noncomputable section

namespace ArithmeticCore.FrobeniusProjectiveFiltration

open NumberField StatementData Polynomial coordinateData.V FunctionFields
open scoped Polynomial.Bivariate

variable {g d : ℕ} {Ω : Type} {X : Ω → Datum3 g d} {J : Ω → ℝ} {e : ∀ o, Fin (gridDimension g d) → (X o).K} {c : ℕ}
  {la la' : Fin 3 → Fin (gridDimension g d) → Fin (c + 1)}

variable (X J e la) in
structure BoundedSectionFamily (k : ℕ) (s : ∀ o, (X o).K) : Prop where
  mem : ∀ o, s o ∈ (X o).indexedComponent k
  bounded : (fun o => s o / derivativeWrt (X o).F (X o).x (chartX (evalLinearTriple (e o) la)) ^ k) ∈
    rationalFamilyRing (fun o => (X o).F) J (fun o => chartX (evalLinearTriple (e o) la))
      fun o => chartY (evalLinearTriple (e o) la)

variable (hg : 2 ≤ g) (he : ∀ o, (X o).IsHeightBoundedBasis (J o) (e o))
include hg he

theorem BoundedSectionFamily.exists_numerator_of_change_of_chart (h : ∀ o, ∃ G, (X o).IsFourCanonicalChart (e o) la G)
    {G' : (heightControlledRing (fun o => (X o).F) J)[X][Y]}
    (h' : ∀ o, (X o).IsFourCanonicalChart (e o) la' (G'.map (mapRingHom (heightControlledRing.value2 o)))) {k : ℕ} (hk : 0 < k)
    {s : ∀ o, (X o).K} (hs : BoundedSectionFamily X J e la k s) :
    ∃ N : (heightControlledRing (fun o => (X o).F) J)[X][Y], N.degree < (8 * g - 8 : ℕ) ∧
      TotalDegreeLE (k * (8 * g - 8) ^ 2) N ∧ ∀ o, (X o).PluricanonicalNumerator (chartX (evalLinearTriple (e o) la'))
        (chartY (evalLinearTriple (e o) la')) (G'.map (mapRingHom (heightControlledRing.value2 o))) k (s o)
        (N.map (mapRingHom (heightControlledRing.value2 o))) := by
  obtain ⟨frobeniusPower, -, -, hCoeffBound2⟩ := exists_uniform_monic_plane_equation hg he h
  have hG := fun o => (hCoeffBound2 o).plane_model
  obtain ⟨hu', hv'⟩ := chart_ratios_mem_chart_ring hg he h la'
  have hD := rationalFamilyRing.derivation_ratio_mem hG (fun o => derivativeWrt (X o).F (X o).x) hu'
  have hY := rationalFamilyRing.eval_mem_of_mem hu' hv' (derivative G')
  have hw := rationalFamilyRing.div_mem_regularSubalgebra (mul_mem hs.bounded (pow_mem hY (k * (8 * g - 8)))) (pow_mem hD k)
  have hN : ∀ o, ∃ q : (X o).F[X][Y], q.degree < (8 * g - 8 : ℕ) ∧ TotalDegreeLE (k * (8 * g - 8) ^ 2) q ∧
      (s / (fun o => derivativeWrt (X o).F (X o).x (chartX (evalLinearTriple (e o) la)) ^ k) *
        (fun o => evalBivariateAt (fun o => chartX (evalLinearTriple (e o) la')) (fun o => chartY (evalLinearTriple (e o) la')) o
          (derivative G')) ^ (k * (8 * g - 8)) /
        (fun o => derivativeWrt (X o).F (X o).x (chartX (evalLinearTriple (e o) la')) /
          derivativeWrt (X o).F (X o).x (chartX (evalLinearTriple (e o) la))) ^ k) o =
        aevalAeval (chartX (evalLinearTriple (e o) la')) (chartY (evalLinearTriple (e o) la')) q := by
    intro o
    obtain ⟨N, hN⟩ := (h' o).exists_pluricanonical_numerator hg hk (hs.mem o)
    refine ⟨N, hN.degree_lt, hN.total_degree_le, ?_⟩
    obtain ⟨G, hOrder7⟩ := h o
    have h1 := hOrder7.ne_zero_of_ne_zero.2.2
    have h2 := (h' o).ne_zero_of_ne_zero.2.2
    have he := hN.eq
    simp only [Pi.div_apply, Pi.mul_apply, Pi.pow_apply, evalBivariateAt_eq, ← derivative_map]
    rw [eq_comm, ← mul_left_inj' (pow_ne_zero k h2), he]
    simp only [div_pow]
    field_simp
  obtain ⟨q, hq, hHeightLe2_2, hqBound2⟩ := rationalFamilyRing.exists_uniform_bivariate_rep hG hu' hv' hw hN
  refine ⟨q, hq, hHeightLe2_2, fun o => ⟨(degree_map_le).trans_lt hq, hHeightLe2_2.map _, ?_⟩⟩
  obtain ⟨G, hOrder7⟩ := h o
  have h1 := hOrder7.ne_zero_of_ne_zero.2.2
  have h2 := (h' o).ne_zero_of_ne_zero.2.2
  have hq := hqBound2 o
  simp only [Pi.mul_apply, Pi.pow_apply, evalBivariateAt_eq] at hq
  rw [derivative_map, ← hq]
  simp only [div_pow]
  field_simp

theorem exists_bounded_section_basis (h : ∀ o, ∃ G G', (X o).IsFourCanonicalChart (e o) la G ∧ (X o).IsFourCanonicalChart (e o) la' G' ∧
      (X o).IsChartPairCover (e o) la la' G G') {k : ℕ} (hk : 2 ≤ k) :
    ∃ b : Fin ((2 * k - 1) * (g - 1)) → ∀ o, (X o).K, (∀ a, BoundedSectionFamily X J e la k (b a)) ∧ ∀ o,
      LinearIndependent (X o).F (fun a => b a o) ∧
        Submodule.span (X o).F (Set.range fun a => b a o) = (X o).indexedComponent k := by
  have hla : ∀ o, ∃ G, (X o).IsFourCanonicalChart (e o) la G := fun o => by
    obtain ⟨G, -, hG, -⟩ := h o
    exact ⟨G, hG⟩
  have hLambdaPrime2 : ∀ o, ∃ G', (X o).IsFourCanonicalChart (e o) la' G' := fun o => by
    obtain ⟨-, G', -, hG', -⟩ := h o
    exact ⟨G', hG'⟩
  obtain ⟨frobeniusPower, -, -, hCoeffBound2⟩ := exists_uniform_monic_plane_equation hg he hla
  have hG := fun o => (hCoeffBound2 o).plane_model
  obtain ⟨secondPoly, -, -, hTwoPEq⟩ := exists_uniform_monic_plane_equation hg he hLambdaPrime2
  have hcov : ∀ o, (X o).IsChartPairCover (e o) la la' (frobeniusPower.map (mapRingHom (heightControlledRing.value2 o)))
      (secondPoly.map (mapRingHom (heightControlledRing.value2 o))) := fun o => by
    obtain ⟨G, G', h1, h2, h3⟩ := h o
    rwa [h1.plane_model.unique2 (hCoeffBound2 o).plane_model, h2.plane_model.unique2 (hTwoPEq o).plane_model] at h3
  obtain ⟨hu', hv'⟩ := chart_ratios_mem_chart_ring hg he hla la'
  have hq := rationalFamilyRing.derivation_ratio_mem hG (fun o => derivativeWrt (X o).F (X o).x) hu'
  have hY := rationalFamilyRing.eval_mem2 (F := fun o => (X o).F) (H := J) (x := fun o => chartX (evalLinearTriple (e o) la))
    (y := fun o => chartY (evalLinearTriple (e o) la)) (derivative frobeniusPower)
  have hY' := rationalFamilyRing.eval_mem_of_mem hu' hv' (derivative secondPoly)
  have hmono : ∀ {u v : ∀ o, (X o).K} {D n : ℕ} (t : Fin (D + 1) × Fin n),
      u ∈ rationalFamilyRing (fun o => (X o).F) J (fun o => chartX (evalLinearTriple (e o) la))
        (fun o => chartY (evalLinearTriple (e o) la)) →
      v ∈ rationalFamilyRing (fun o => (X o).F) J (fun o => chartX (evalLinearTriple (e o) la))
        (fun o => chartY (evalLinearTriple (e o) la)) →
      (fun o => boundedMonomialValue D n (u o) (v o) t) ∈ rationalFamilyRing (fun o => (X o).F) J
        (fun o => chartX (evalLinearTriple (e o) la)) (fun o => chartY (evalLinearTriple (e o) la)) := fun {u v D n} t hu hWitness => by
    by_cases ht : (t.1 : ℕ) + t.2 ≤ D
    · simp only [boundedMonomialValue, ht, ↓reduceIte]
      exact mul_mem (pow_mem hu _) (pow_mem hWitness _)
    · simp only [boundedMonomialValue, ht, ↓reduceIte]
      exact zero_mem _
  have hf : ∀ i, (fun o => Datum3.chartRelationTerm (e o) la la' (frobeniusPower.map (mapRingHom (heightControlledRing.value2 o)))
      (secondPoly.map (mapRingHom (heightControlledRing.value2 o))) k i) ∈ rationalFamilyRing (fun o => (X o).F) J
        (fun o => chartX (evalLinearTriple (e o) la)) (fun o => chartY (evalLinearTriple (e o) la)) := by
    rintro (t | t)
    · have := rationalFamilyRing.div_mem_regularSubalgebra (hmono t rationalFamilyRing.x_mem rationalFamilyRing.y_mem)
        (pow_mem hY (k * (8 * g - 8)))
      simpa [Datum3.chartRelationTerm, evalBivariateAt_eq, derivative_map] using this
    · have := rationalFamilyRing.div_mem_regularSubalgebra (mul_mem (hmono t hu' hv') (pow_mem hq k)) (pow_mem hY' (k * (8 * g - 8)))
      convert neg_mem this using 1
      funext o
      simp [Datum3.chartRelationTerm, evalBivariateAt_eq, derivative_map]
  obtain ⟨z, hz⟩ := rationalFamilyRing.exists_common_relation_generators hG (fun (_ : Unit) => _) fun _ => hf
  have hKey5 := fun o => Datum3.span_sections_of_chart_relations hg (hCoeffBound2 o) (hTwoPEq o) (hcov o) (by omega) (fun a i => (z a i).1 o)
    fun c => by simpa using hz o c
  have hD : ∀ o, derivativeWrt (X o).F (X o).x (chartX (evalLinearTriple (e o) la)) ^ k ≠ 0 := fun o => pow_ne_zero _ (hCoeffBound2 o).ne_zero_of_ne_zero.2.2
  have hinj : ∀ o, Function.Injective (LinearMap.mulRight (X o).F (derivativeWrt (X o).F (X o).x (chartX (evalLinearTriple (e o) la)) ^ k)) :=
    fun o x y hxy => mul_right_cancel₀ (hD o) (by simpa using hxy)
  have hw := fun a => rationalFamilyRing.sum_smul_mem_rationalFamilyRing (fun t => z a (Sum.inl t)) fun t => hf (Sum.inl t)
  obtain ⟨b, hb, hbo⟩ := rationalFamilyRing.exists_fibrewise_basis_of_constant_rank _ hw (r := (2 * k - 1) * (g - 1)) fun o => by
    rw [(Submodule.equivMapOfInjective _ (hinj o) _).finrank_eq, ← span_range_mul_right, hKey5 o,
      finrank_regularFunctions_eq (hx := (X o).transcendental) (hn := hk) (hg := by rw [(X o).genusEq]; exact hg), (X o).genusEq]
  have hMapEq12 : ∀ o, Submodule.span (X o).F (Set.range fun a => b a o * derivativeWrt (X o).F (X o).x (chartX (evalLinearTriple (e o) la)) ^ k) = (X o).indexedComponent k := fun o => by
    rw [span_range_mul_right, (hbo o).2, ← span_range_mul_right, hKey5 o]
  refine ⟨fun a o => b a o * derivativeWrt (X o).F (X o).x (chartX (evalLinearTriple (e o) la)) ^ k, fun a => ⟨fun o => ?_, ?_⟩, fun o => ⟨?_, hMapEq12 o⟩⟩
  · rw [← hMapEq12 o]
    exact Submodule.subset_span ⟨a, rfl⟩
  · convert hb a using 1
    funext o
    exact mul_div_cancel_right₀ _ (hD o)
  · exact (hbo o).1.map' _ (LinearMap.ker_eq_bot.2 (hinj o))

theorem exists_bounded_four_canonical_scaling (h : ∀ o, ∃ G G', (X o).IsFourCanonicalChart (e o) la G ∧
      (X o).IsFourCanonicalChart (e o) la' G' ∧ (X o).IsChartPairCover (e o) la la' G G') :
    ∃ t : ∀ o, (X o).F, (∀ o, t o ≠ 0) ∧ ∀ a, BoundedSectionFamily X J e la 4 fun o => t o • e o a := by
  have hla : ∀ o, ∃ G, (X o).IsFourCanonicalChart (e o) la G := fun o => by
    obtain ⟨G, -, hG, -⟩ := h o
    exact ⟨G, hG⟩
  have hLambdaPrime2 : ∀ o, ∃ G', (X o).IsFourCanonicalChart (e o) la' G' := fun o => by
    obtain ⟨-, G', -, hG', -⟩ := h o
    exact ⟨G', hG'⟩
  obtain ⟨frobeniusPower, -, -, hCoeffBound2⟩ := exists_uniform_monic_plane_equation hg he hla
  have hG := fun o => (hCoeffBound2 o).plane_model
  obtain ⟨b, hb, hbo⟩ := exists_bounded_section_basis hg he h (k := 4) (by norm_num)
  have hρ := normalized_coord_mem_chart_ring hg he hla
  have hD : ∀ o, derivativeWrt (X o).F (X o).x (chartX (evalLinearTriple (e o) la)) ^ 4 ≠ 0 := fun o => pow_ne_zero _ (hCoeffBound2 o).ne_zero_of_ne_zero.2.2
  have hs0 : ∀ o, evalLinearTriple (e o) la 0 ≠ 0 := fun o => (hCoeffBound2 o).ne_zero_of_ne_zero.1
  let upperUnit : Fin (gridDimension g d) → Fin ((2 * 4 - 1) * (g - 1)) ⊕ (Fin (gridDimension g d) × Fin ((2 * 4 - 1) * (g - 1))) →
      ∀ o, (X o).K := fun a => Sum.elim (fun i o => b i o / derivativeWrt (X o).F (X o).x (chartX (evalLinearTriple (e o) la)) ^ 4 * (e o a / evalLinearTriple (e o) la 0))
    fun p o => if p.1 = a then -(b p.2 o / derivativeWrt (X o).F (X o).x (chartX (evalLinearTriple (e o) la)) ^ 4) else 0
  have hu : ∀ a i, upperUnit a i ∈ rationalFamilyRing (fun o => (X o).F) J (fun o => chartX (evalLinearTriple (e o) la))
      (fun o => chartY (evalLinearTriple (e o) la)) := by
    rintro a (i | ⟨a', i⟩)
    · exact mul_mem (hb i).bounded (hρ a)
    · by_cases ha : a' = a
      · simp only [upperUnit, ha, ↓reduceIte, Sum.elim_inr]
        exact neg_mem (hb i).bounded
      · simp only [upperUnit, ha, ↓reduceIte, Sum.elim_inr]
        exact zero_mem _
  obtain ⟨z, hz⟩ := rationalFamilyRing.exists_common_relation_generators hG upperUnit hu
  have hsum : ∀ o (c : Fin ((2 * 4 - 1) * (g - 1)) ⊕ (Fin (gridDimension g d) × Fin ((2 * 4 - 1) * (g - 1))) → (X o).F) a,
      ∑ i, c i • upperUnit a i o = ((∑ i, c (Sum.inl i) • b i o) * (e o a / evalLinearTriple (e o) la 0) -
        ∑ i, c (Sum.inr (a, i)) • b i o) / derivativeWrt (X o).F (X o).x (chartX (evalLinearTriple (e o) la)) ^ 4 := by
    intro o c a
    simp only [upperUnit, Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr, smul_ite, smul_zero,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Finset.sum_mul, smul_mul_assoc, smul_neg, Finset.sum_neg_distrib,
      sub_eq_add_neg, div_mul_eq_mul_div]
    simp only [add_div, neg_div, Finset.sum_div, smul_div_assoc]
  have hrel : ∀ o (c : Fin ((2 * 4 - 1) * (g - 1)) ⊕ (Fin (gridDimension g d) × Fin ((2 * 4 - 1) * (g - 1))) → (X o).F),
      c ∈ Submodule.span (X o).F (Set.range fun a i => (z a i).1 o) ↔ ∀ a,
        (∑ i, c (Sum.inl i) • b i o) * (e o a / evalLinearTriple (e o) la 0) = ∑ i, c (Sum.inr (a, i)) • b i o := by
    intro o c
    rw [← hz o c]
    refine forall_congr' fun a => ?_
    rw [hsum, div_eq_zero_iff, or_iff_left (hD o), sub_eq_zero]
  have hex : ∀ o, ∃ a, ∑ i, (z a (Sum.inl i)).1 o • b i o ≠ 0 := by
    intro o
    by_contra hex
    have imported_bound_spec : ∀ a, ∑ i, (z a (Sum.inl i)).1 o • b i o = 0 := fun a => by_contra fun hNonzero => hex ⟨a, hNonzero⟩
    have hmem : ∀ s ∈ (X o).indexedComponent 4, s ∈ Submodule.span (X o).F (Set.range fun i => b i o) := by
      rw [(hbo o).2]
      exact fun s hs => hs
    have hEpsilonFour : ∀ a, e o a ∈ (X o).indexedComponent 4 := fun a => (he o).span_eq ▸ Submodule.subset_span ⟨a, rfl⟩
    have hCoeffMem23 : evalLinearTriple (e o) la 0 ∈ (X o).indexedComponent 4 := by
      rw [← (he o).span_eq]
      simp only [evalLinearTriple, evalLinearForm]
      refine Submodule.sum_mem _ fun a _ => ?_
      rw [← nsmul_eq_mul]
      exact Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
    obtain ⟨c0, hc0⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (hmem _ hCoeffMem23)
    choose γ hγ using fun a => (Submodule.mem_span_range_iff_exists_fun _).1 (hmem _ (hEpsilonFour a))
    let ψ : (Fin ((2 * 4 - 1) * (g - 1)) ⊕ (Fin (gridDimension g d) × Fin ((2 * 4 - 1) * (g - 1))) → (X o).F) →ₗ[(X o).F]
        (X o).K := ∑ i, (LinearMap.proj (R := (X o).F) (φ := fun _ => (X o).F)
          (Sum.inl i : Fin ((2 * 4 - 1) * (g - 1)) ⊕ (Fin (gridDimension g d) × Fin ((2 * 4 - 1) * (g - 1))))).smulRight
            (b i o)
    have hψ : ∀ c, ψ c = ∑ i, c (Sum.inl i) • b i o := fun c => by simp [ψ]
    have hle : Submodule.span (X o).F (Set.range fun a i => (z a i).1 o) ≤ LinearMap.ker ψ := by
      rw [Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      exact (hψ _).trans (imported_bound_spec a)
    have hc : Sum.elim c0 (fun p => γ p.1 p.2) ∈ Submodule.span (X o).F (Set.range fun a i => (z a i).1 o) := by
      rw [hrel]
      intro a
      simp only [Sum.elim_inl, Sum.elim_inr, hc0, hγ]
      exact mul_div_cancel₀ _ (hs0 o)
    have := (hψ _).symm.trans (hle hc)
    simp only [Sum.elim_inl, hc0] at this
    exact hs0 o this
  choose a0 ha0 using hex
  have hmul : ∀ o a, (∑ i, (z (a0 o) (Sum.inl i)).1 o • b i o) * (e o a / evalLinearTriple (e o) la 0) =
      ∑ i, (z (a0 o) (Sum.inr (a, i))).1 o • b i o := fun o =>
    (hrel o _).1 (Submodule.subset_span ⟨a0 o, rfl⟩)
  choose t ht using fun o => Datum3.exists_smul_of_preserves_four_space hg (he o).span_eq (hs0 o) fun a =>
    (hmul o a).symm ▸ Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ((hb i).mem o)
  have key : ∀ o a, t o • e o a = ∑ i, (z (a0 o) (Sum.inr (a, i))).1 o • b i o := fun o a => by
    rw [← hmul, ht o, smul_mul_assoc, mul_div_cancel₀ _ (hs0 o)]
  refine ⟨t, fun o h0 => ha0 o (by rw [ht o, h0, zero_smul]), fun a => ⟨fun o => ?_, ?_⟩⟩
  · rw [key]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ((hb i).mem o)
  · convert rationalFamilyRing.finite_selection_mem _ (fun a' => rationalFamilyRing.sum_smul_mem_rationalFamilyRing
      (fun i => z a' (Sum.inr (a, i))) fun i => (hb i).bounded) a0 using 1
    funext o
    simp only [key, Finset.sum_div, smul_div_assoc]

theorem BoundedSectionFamily.exists_coeffs_of_fibrewise_span (h : ∀ o, ∃ G, (X o).IsFourCanonicalChart (e o) la G) {k : ℕ} {ι : Type} [Fintype ι]
    {b : ι → ∀ o, (X o).K} (hb : ∀ i, BoundedSectionFamily X J e la k (b i)) {s : ∀ o, (X o).K}
    (hs : BoundedSectionFamily X J e la k s)
    (hSpan : ∀ o, s o ∈ Submodule.span (X o).F (Set.range fun i => b i o)) :
    ∃ t : ι → heightControlledRing (fun o => (X o).F) J, ∀ o, s o = ∑ i, (t i).1 o • b i o := by
  obtain ⟨frobeniusPower, -, -, hCoeffBound2⟩ := exists_uniform_monic_plane_equation hg he h
  have hG := fun o => (hCoeffBound2 o).plane_model
  have hNonzero : ∀ o, derivativeWrt (X o).F (X o).x (chartX (evalLinearTriple (e o) la)) ^ k ≠ 0 := fun o =>
    pow_ne_zero _ (h o).choose_spec.ne_zero_of_ne_zero.2.2
  obtain ⟨t, ht⟩ := rationalFamilyRing.exists_coeffs_of_fibrewise_span hG
    (fun i o => b i o / derivativeWrt (X o).F (X o).x (chartX (evalLinearTriple (e o) la)) ^ k) (fun i => (hb i).bounded) hs.bounded fun o => by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (hSpan o)
    refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨c, ?_⟩
    simp only [← hc, Finset.sum_div, smul_div_assoc]
  refine ⟨t, fun o => ?_⟩
  have := congrArg (· * derivativeWrt (X o).F (X o).x (chartX (evalLinearTriple (e o) la)) ^ k) (ht o)
  simpa only [div_mul_cancel₀ _ (hNonzero o), Finset.sum_mul, smul_mul_assoc] using this

end ArithmeticCore.FrobeniusProjectiveFiltration
