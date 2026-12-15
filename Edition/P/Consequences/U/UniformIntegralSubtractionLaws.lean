/- Reading edition
Uses polynomial equations enforcing invertible chart coordinates to find finitely many
coefficients whose integrality guarantees a subtraction law with integral coordinates and
a unit chart coordinate.
-/

module
public import P.Consequences.L.LogCotangentIntermediateStatements
public import P.Consequences.I.IntegralDifferencesFromChartEquations

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open MvPolynomial

namespace UniformIntegralGroupLaws
variable (S : ProductCompatibility)

def differenceChartEquations (o o' : Fin (S.r + 1)) : Set (MvPolynomial ((Fin (S.r + 1) ⊕ Fin (S.r + 1)) ⊕ Bool) S.k) :=
  Set.range (fun i => rename (Sum.inl ∘ Sum.inl) (S.ρ i)) ∪ Set.range (fun i => rename (Sum.inl ∘ Sum.inr) (S.ρ i)) ∪
    {X (Sum.inr false) * X (Sum.inl (Sum.inl o)) - 1, X (Sum.inr true) * X (Sum.inl (Sum.inr o')) - 1} ∪
    {q | ∃ j chartIdx, S.ω.Λ chartIdx = ∅ ∧ q = rename Sum.inl (S.G.law j chartIdx)}

theorem span_difference_equations_eq_top {o o' : Fin (S.r + 1)} (ho : S.ω.Λ o = ∅) (ho' : S.ω.Λ o' = ∅) :
    Ideal.span (differenceChartEquations S o o') = ⊤ := by
  by_contra hNonzero
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hNonzero
  letI := Ideal.Quotient.field M
  set e := (Ideal.Quotient.mkₐ S.k M) ∘ X
  have hZeroTerm : ∀ q ∈ differenceChartEquations S o o', aeval e q = 0 := fun q hq => by
    rw [← DFunLike.congr_fun (aeval_unique (Ideal.Quotient.mkₐ S.k M)) q, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem]
    exact hle (Ideal.subset_span hq)
  have hunit : ∀ (b : Bool) (s : Fin (S.r + 1) ⊕ Fin (S.r + 1)),
      X (Sum.inr b) * X (Sum.inl s) - 1 ∈ differenceChartEquations S o o' → e (Sum.inl s) ≠ 0 := by
    intro b s hs h0
    have h := hZeroTerm _ hs
    rw [map_sub, map_mul, aeval_X, aeval_X, map_one, h0, mul_zero, zero_sub, neg_eq_zero] at h
    exact one_ne_zero h
  have hx : ∀ i, aeval ((e ∘ Sum.inl) ∘ Sum.inl) (S.ρ i) = 0 := fun i => by
    have h := hZeroTerm _ (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩)))
    rw [aeval_rename] at h
    exact h
  have hy : ∀ i, aeval ((e ∘ Sum.inl) ∘ Sum.inr) (S.ρ i) = 0 := fun i => by
    have h := hZeroTerm _ (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))
    rw [aeval_rename] at h
    exact h
  obtain ⟨P, hP⟩ := importedLogForms.RationalPoint2.exists_point_of_equations S.homogeneous hx
    ⟨o, ho, hunit false _ (Or.inl (Or.inr (Or.inl rfl)))⟩
  obtain ⟨Q, hQ⟩ := importedLogForms.RationalPoint2.exists_point_of_equations S.homogeneous hy
    ⟨o', ho', hunit true _ (Or.inl (Or.inr (Or.inr rfl)))⟩
  obtain ⟨j, l, hjl⟩ := S.G.complete _ P Q _ _ hP hQ
  obtain ⟨chartIdx, hoBound, hz⟩ := (S.G.sound _ P Q _ _ hP hQ j l hjl).has_open_chart
  apply hz
  have h := hZeroTerm _ (Or.inr ⟨j, chartIdx, hoBound, rfl⟩)
  rw [aeval_rename] at h
  rw [Sum.elim_comp_inl_inr]
  exact h

theorem exists_coeffs_for_integral_subtraction : ∃ T : Finset S.E, ∀ O : ValuationSubring S.E, (∀ t ∈ T, t ∈ O) →
    ∀ (p q : S.G.RationalPoint2 S.E) x y, p.Has2 x → q.Has2 y → S.isNormalizedIntegral O x → S.isNormalizedIntegral O y →
      ∃ j, S.isNormalizedIntegral O fun l => aeval (Sum.elim x y) (S.G.law j l) := by
  classical
  have hc : ∀ o o' : Fin (S.r + 1), ∃ (n : ℕ)
      (f g : Fin n → MvPolynomial ((Fin (S.r + 1) ⊕ Fin (S.r + 1)) ⊕ Bool) S.k),
      S.ω.Λ o = ∅ → S.ω.Λ o' = ∅ → (∀ i, g i ∈ differenceChartEquations S o o') ∧ ∑ i, f i * g i = 1 := by
    intro o o'
    by_cases h : S.ω.Λ o = ∅ ∧ S.ω.Λ o' = ∅
    · have h1 : (1 : MvPolynomial ((Fin (S.r + 1) ⊕ Fin (S.r + 1)) ⊕ Bool) S.k) ∈ Ideal.span (differenceChartEquations S o o') := by
        rw [span_difference_equations_eq_top S h.1 h.2]
        exact Submodule.mem_top
      obtain ⟨n, f, g, hfg⟩ := Submodule.mem_span_set'.mp h1
      exact ⟨n, f, fun i => g i, fun _ _ => ⟨fun i => (g i).2, hfg⟩⟩
    · exact ⟨0, Fin.elim0, Fin.elim0, fun ho ho' => (h ⟨ho, ho'⟩).elim⟩
  choose n f g hfg using hc
  refine ⟨(Finset.univ.biUnion fun p : Fin (S.r + 1) × Fin (S.r + 1) =>
      Finset.univ.biUnion fun i => (f p.1 p.2 i).coeffs.image (algebraMap S.k S.E)) ∪
    (Finset.univ.biUnion fun p : Fin S.G.n × Fin (S.r + 1) => (S.G.law p.1 p.2).coeffs.image (algebraMap S.k S.E)),
    fun O hT p q x y hp hq hx hy => ?_⟩
  have hf : ∀ o o' i, ∀ t ∈ (f o o' i).coeffs, algebraMap S.k S.E t ∈ O := fun o o' i t ht =>
    hT _ (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨(o, o'), Finset.mem_univ _,
      Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ ht⟩⟩))
  have hDistEq : ∀ j l, ∀ t ∈ (S.G.law j l).coeffs, algebraMap S.k S.E t ∈ O := fun j l t ht =>
    hT _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨(j, l), Finset.mem_univ _,
      Finset.mem_image_of_mem _ ht⟩))
  obtain ⟨hXIntegral, o, ho, hxo⟩ := hx
  obtain ⟨hY5, o', ho', hyo⟩ := hy
  obtain ⟨hg, hfg'⟩ := hfg o o' ho ho'
  have hNeZero7 : x o ≠ 0 := fun h => by simp [h] at hxo
  have hYNe2 : y o' ≠ 0 := fun h => by simp [h] at hyo
  set w : (Fin (S.r + 1) ⊕ Fin (S.r + 1)) ⊕ Bool → S.E :=
    Sum.elim (Sum.elim x y) fun b => if b then (y o')⁻¹ else (x o)⁻¹ with hw
  have hSumMem8 : ∀ s, Sum.elim x y s ∈ O := fun s => by cases s <;> simp [hXIntegral, hY5]
  have hWMem3 : ∀ s, w s ∈ O := by
    rintro (s | (_ | _))
    · exact hSumMem8 s
    · rw [← O.valuation_le_one_iff]
      simp [hw, hxo]
    · rw [← O.valuation_le_one_iff]
      simp [hw, hyo]
  have hrel : ∀ q ∈ differenceChartEquations S o o', aeval w q = 0 ∨
      ∃ j chartIdx, S.ω.Λ chartIdx = ∅ ∧ aeval w q = aeval (Sum.elim x y) (S.G.law j chartIdx) := by
    rintro q (((⟨i, rfl⟩ | ⟨i, rfl⟩) | hq) | ⟨j, chartIdx, hoBound, rfl⟩)
    · left
      rw [aeval_rename]
      exact importedLogForms.RationalPoint2.Has2.satisfies_equations S.homogeneous hp i
    · left
      rw [aeval_rename]
      exact importedLogForms.RationalPoint2.Has2.satisfies_equations S.homogeneous hq i
    · left
      rcases hq with rfl | rfl
      · simp [hw, hNeZero7]
      · simp [hw, hYNe2]
    · exact Or.inr ⟨j, chartIdx, hoBound, by rw [aeval_rename]; rfl⟩
  obtain ⟨j, chartIdx, hoBound, hv1⟩ : ∃ j chartIdx, S.ω.Λ chartIdx = ∅ ∧
      1 ≤ O.valuation (aeval (Sum.elim x y) (S.G.law j chartIdx)) := by
    by_contra hno
    push_neg at hno
    have hsum : O.valuation (∑ i, aeval w (f o o' i) * aeval w (g o o' i)) < 1 := by
      refine Valuation.map_sum_lt _ one_ne_zero fun i _ => ?_
      rcases hrel _ (hg i) with h0 | ⟨j, chartIdx, hoBound, hgi⟩
      · rw [h0, mul_zero, map_zero]
        exact zero_lt_one
      · rw [map_mul, hgi]
        exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2
          (IntegralDifferenceTransfer.aeval_mem_valuation_subring5 O _ (hf o o' i) hWMem3))).trans_lt (hno j chartIdx hoBound)
    have h1 := congrArg (aeval w) hfg'
    simp only [map_sum, map_mul, map_one] at h1
    rw [h1, map_one] at hsum
    exact lt_irrefl _ hsum
  exact ⟨j, fun l => IntegralDifferenceTransfer.aeval_mem_valuation_subring5 O _ (hDistEq j l) hSumMem8, chartIdx, hoBound,
    le_antisymm ((O.valuation_le_one_iff _).2 (IntegralDifferenceTransfer.aeval_mem_valuation_subring5 O _ (hDistEq j chartIdx) hSumMem8)) hv1⟩

end UniformIntegralGroupLaws

theorem uniform_integral_group_laws : UniformIntegralGroupLaws := by
  intro S
  classical
  obtain ⟨T, hT⟩ := UniformIntegralGroupLaws.exists_coeffs_for_integral_subtraction S
  obtain ⟨pt0, hZeroChart, hz₀⟩ := (0 : S.G.RationalPoint2 S.k).2.2
  set z₀ := (0 : S.G.RationalPoint2 S.k).1.rep
  refine ⟨T ∪ (Finset.univ.biUnion fun p : Fin S.G.n × Fin (S.r + 1) =>
      (S.G.law p.1 p.2).coeffs.image (algebraMap S.k S.E)) ∪
    Finset.univ.image (fun l => algebraMap S.k S.E (z₀ l / z₀ pt0)), fun O hO => ⟨fun j l α => ?_, ?_,
      hT O fun t ht => hO t (Finset.mem_union_left _ (Finset.mem_union_left _ ht))⟩⟩
  · by_cases h : α ∈ (S.G.law j l).support
    · exact hO _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨(j, l),
        Finset.mem_univ _, Finset.mem_image_of_mem _ (coeff_mem_coeffs _ (mem_support_iff.1 h))⟩)))
    · rw [notMem_support_iff.1 h, map_zero]
      exact O.zero_mem
  · have h := S.G.map_has_coords S.homogeneous (Algebra.ofId S.k S.E) (importedLogForms.RationalPoint2.has_rep (0 : S.G.RationalPoint2 S.k))
    rw [map_zero] at h
    have hu : (algebraMap S.k S.E (z₀ pt0))⁻¹ ≠ 0 := inv_ne_zero ((map_ne_zero _).2 hz₀)
    have hWitness : ∀ l, (algebraMap S.k S.E (z₀ pt0))⁻¹ * algebraMap S.k S.E (z₀ l) =
        algebraMap S.k S.E (z₀ l / z₀ pt0) := fun l => by
      rw [map_div₀, div_eq_inv_mul]
    refine ⟨_, h.smul hu, fun l => ?_, pt0, hZeroChart, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, Algebra.ofId_apply]
      exact hO _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨l, Finset.mem_univ _, (hWitness l).symm⟩))
    · have h1 : (algebraMap S.k S.E (z₀ pt0))⁻¹ * algebraMap S.k S.E (z₀ pt0) = 1 :=
        inv_mul_cancel₀ ((map_ne_zero _).2 hz₀)
      simp only [Pi.smul_apply, smul_eq_mul, Algebra.ofId_apply]
      exact (congrArg O.valuation h1).trans (map_one _)

end ArithmeticResults.LogCotangent2
