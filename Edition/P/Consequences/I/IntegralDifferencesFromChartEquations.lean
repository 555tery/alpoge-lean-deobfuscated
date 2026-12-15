/- Reading edition
Shows that chart equations and subtraction coordinates generate the unit ideal, then uses
a polynomial identity to obtain integral representatives of differences.
-/

module
public import P.Consequences.L.LogCotangentSpecializationStatements
public import P.Consequences.P.ProjectivePointsAndInvariantFormEvaluation

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open MvPolynomial importedLogForms

namespace IntegralDifferenceTransfer
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : importedLogForms ρ}

def differenceChartEquations (G : ω.importedGroupLaw) (o o' : Fin (r + 1)) : Set (MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) :=
  Set.range (fun i => rename Sum.inl (ρ i)) ∪ Set.range (fun i => rename Sum.inr (ρ i)) ∪
    {X (Sum.inl o) - 1, X (Sum.inr o') - 1} ∪ {q | ∃ j chartIdx, ω.Λ chartIdx = ∅ ∧ q = G.law j chartIdx}

theorem aeval_eq_zero_or_difference_law (G : ω.importedGroupLaw) {o o' : Fin (r + 1)} {L : Type} [Field L] [Algebra k L]
    {x y : Fin (r + 1) → L} (hx : ω.InChart2 o x) (hy : ω.InChart2 o' y) {q} (hq : q ∈ differenceChartEquations G o o') :
    aeval (Sum.elim x y) q = 0 ∨ ∃ j chartIdx, ω.Λ chartIdx = ∅ ∧ q = G.law j chartIdx := by
  rcases hq with ((⟨i, rfl⟩ | ⟨i, rfl⟩) | hq) | hq
  · left
    rw [aeval_rename, Sum.elim_comp_inl]
    exact hx.2.2 i
  · left
    rw [aeval_rename, Sum.elim_comp_inr]
    exact hy.2.2 i
  · left
    rcases hq with rfl | rfl
    · simp [hx.2.1]
    · simp [hy.2.1]
  · exact Or.inr hq

theorem span_difference_equations_eq_top (hρ : Homogeneous2 ρ) (G : ω.importedGroupLaw) {o o' : Fin (r + 1)} (ho : ω.Λ o = ∅)
    (ho' : ω.Λ o' = ∅) : Ideal.span (differenceChartEquations G o o') = ⊤ := by
  by_contra hNonzero
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hNonzero
  letI := Ideal.Quotient.field M
  set e := (Ideal.Quotient.mkₐ k M) ∘ X
  have hZeroTerm : ∀ q ∈ differenceChartEquations G o o', aeval e q = 0 := fun q hq => by
    rw [← DFunLike.congr_fun (aeval_unique (Ideal.Quotient.mkₐ k M)) q, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem]
    exact hle (Ideal.subset_span hq)
  have hRecover : ∀ (b : Fin (r + 1)) (s : Fin (r + 1) → Fin (r + 1) ⊕ Fin (r + 1)), ω.Λ b = ∅ →
      (∀ i, rename s (ρ i) ∈ differenceChartEquations G o o') → X (s b) - 1 ∈ differenceChartEquations G o o' → ω.InChart2 b (e ∘ s) := by
    intro b s hb hRhoAux5 hs
    refine ⟨hb, ?_, fun i => ?_⟩
    · have h := hZeroTerm _ hs
      rwa [map_sub, aeval_X, map_one, sub_eq_zero] at h
    · rw [← aeval_rename]
      exact hZeroTerm _ (hRhoAux5 i)
  have hx := hRecover o Sum.inl ho (fun i => Or.inl (Or.inl (Or.inl ⟨i, rfl⟩))) (Or.inl (Or.inr (Or.inl rfl)))
  have hy := hRecover o' Sum.inr ho' (fun i => Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))
    (Or.inl (Or.inr (Or.inr rfl)))
  obtain ⟨P, hP⟩ := RationalPoint2.exists_point_of_equations hρ hx.2.2 ⟨o, ho, by rw [hx.2.1]; exact one_ne_zero⟩
  obtain ⟨Q, hQ⟩ := RationalPoint2.exists_point_of_equations hρ hy.2.2 ⟨o', ho', by rw [hy.2.1]; exact one_ne_zero⟩
  obtain ⟨j, l, hjl⟩ := G.complete _ P Q _ _ hP hQ
  obtain ⟨chartIdx, hoBound, hz⟩ := (G.sound _ P Q _ _ hP hQ j l hjl).has_open_chart
  apply hz
  rw [Sum.elim_comp_inl_inr]
  exact hZeroTerm _ (Or.inr ⟨j, chartIdx, hoBound, rfl⟩)

theorem aeval_mem_valuation_subring5 {σ L : Type} [Field L] [Algebra k L] (O : ValuationSubring L) (p : MvPolynomial σ k)
    (hp : ∀ t ∈ p.coeffs, algebraMap k L t ∈ O) {x : σ → L} (hx : ∀ i, x i ∈ O) : aeval x p ∈ O := by
  rw [aeval_def, eval₂_eq]
  exact sum_mem fun m hm => mul_mem (hp _ (coeff_mem_coeffs m (mem_support_iff.mp hm)))
    (prod_mem fun i _ => pow_mem (hx i) _)

theorem integral_at_of_same_point {L : Type} [Field L] [Algebra k L] {O : ValuationSubring L} {P : ω.RationalPoint2 L} {x y}
    (hx : P.Has2 x) (hy : P.Has2 y) (h : HasIntegralChartWithEmptyBoundary ω.Λ O x) : HasIntegralChartWithEmptyBoundary ω.Λ O y := by
  obtain ⟨u, hu, rfl⟩ := hx.exists_finite_approx_smul hy
  obtain ⟨o, ho, hxo, hO⟩ := h
  refine ⟨o, ho, by simp [hu, hxo], fun l => ?_⟩
  simpa [mul_div_mul_left _ _ hu] using hO l

theorem exists_integral_chart_rep (hρ : Homogeneous2 ρ) {L : Type} [Field L] [Algebra k L]
    {O : ValuationSubring L} {P : ω.RationalPoint2 L} {x} (hP : P.Has2 x) (hx : HasIntegralChartWithEmptyBoundary ω.Λ O x) :
    ∃ o x', ω.InChart2 o x' ∧ P.Has2 x' ∧ ∀ l, x' l ∈ O := by
  obtain ⟨o, ho, hxo, hO⟩ := hx
  have h := hP.smul (inv_ne_zero hxo)
  refine ⟨o, _, ⟨ho, ?_, RationalPoint2.Has2.satisfies_equations hρ h⟩, h, fun l => ?_⟩
  · simp [hxo]
  · simpa [div_eq_inv_mul] using hO l

theorem integral_difference_of_sum_eq_one (G : ω.importedGroupLaw) {o o' : Fin (r + 1)} {n : ℕ}
    {f g : Fin n → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k} (hg : ∀ i, g i ∈ differenceChartEquations G o o')
    (hfg : ∑ i, f i * g i = 1) {L : Type} [Field L] [Algebra k L] (O : ValuationSubring L)
    (hf : ∀ i, ∀ t ∈ (f i).coeffs, algebraMap k L t ∈ O)
    (hDistEq : ∀ j l, ∀ t ∈ (G.law j l).coeffs, algebraMap k L t ∈ O) {P Q : G.RationalPoint2 L} {x y}
    (hx : ω.InChart2 o x) (hy : ω.InChart2 o' y) (hPx : P.Has2 x) (hQLe8 : Q.Has2 y) (hXIntegral : ∀ l, x l ∈ O)
    (hY5 : ∀ l, y l ∈ O) : ∃ z, (P - Q).Has2 z ∧ HasIntegralChartWithEmptyBoundary ω.Λ O z := by
  have hMemWitt : ∀ s, Sum.elim x y s ∈ O := fun s => by cases s <;> simp [hXIntegral, hY5]
  obtain ⟨j, chartIdx, hoBound, hv1⟩ : ∃ j chartIdx, ω.Λ chartIdx = ∅ ∧ 1 ≤ O.valuation (aeval (Sum.elim x y) (G.law j chartIdx)) := by
    by_contra hno
    push_neg at hno
    have hsum : O.valuation (∑ i, aeval (Sum.elim x y) (f i) * aeval (Sum.elim x y) (g i)) < 1 := by
      refine Valuation.map_sum_lt _ one_ne_zero fun i _ => ?_
      rcases aeval_eq_zero_or_difference_law G hx hy (hg i) with h0 | ⟨j, chartIdx, hoBound, hgi⟩
      · rw [h0, mul_zero, map_zero]
        exact zero_lt_one
      · rw [map_mul, hgi]
        exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (aeval_mem_valuation_subring5 O _ (hf i) hMemWitt))).trans_lt
          (hno j chartIdx hoBound)
    have h1 := congrArg (aeval (Sum.elim x y)) hfg
    simp only [map_sum, map_mul, map_one] at h1
    rw [h1, map_one] at hsum
    exact lt_irrefl _ hsum
  have hle : O.valuation (aeval (Sum.elim x y) (G.law j chartIdx)) ≤ 1 :=
    (O.valuation_le_one_iff _).2 (aeval_mem_valuation_subring5 O _ (hDistEq j chartIdx) hMemWitt)
  have h1 := le_antisymm hle hv1
  have hz : aeval (Sum.elim x y) (G.law j chartIdx) ≠ 0 := fun h0 => by
    rw [h0, map_zero] at h1
    exact zero_ne_one h1
  have hinv : (aeval (Sum.elim x y) (G.law j chartIdx))⁻¹ ∈ O := by
    rw [← O.valuation_le_one_iff, map_inv₀, h1, inv_one]
  refine ⟨_, G.sound L P Q x y hPx hQLe8 j chartIdx hz, chartIdx, hoBound, hz, fun l => ?_⟩
  rw [div_eq_mul_inv]
  exact mul_mem (aeval_mem_valuation_subring5 O _ (hDistEq j l) hMemWitt) hinv

end IntegralDifferenceTransfer

open IntegralDifferenceTransfer in
theorem integral_difference_transfer : IntegralDifferenceTransfer := by
  intro k _ r ι ρ hρ ω G
  classical
  have hc : ∀ o o' : Fin (r + 1), ∃ (n : ℕ) (f g : Fin n → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k),
      ω.Λ o = ∅ → ω.Λ o' = ∅ → (∀ i, g i ∈ differenceChartEquations G o o') ∧ ∑ i, f i * g i = 1 := by
    intro o o'
    by_cases h : ω.Λ o = ∅ ∧ ω.Λ o' = ∅
    · have h1 : (1 : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) ∈ Ideal.span (differenceChartEquations G o o') := by
        rw [span_difference_equations_eq_top hρ G h.1 h.2]
        exact Submodule.mem_top
      obtain ⟨n, f, g, hfg⟩ := Submodule.mem_span_set'.mp h1
      exact ⟨n, f, fun i => g i, fun _ _ => ⟨fun i => (g i).2, hfg⟩⟩
    · exact ⟨0, Fin.elim0, Fin.elim0, fun ho ho' => (h ⟨ho, ho'⟩).elim⟩
  choose n f g hfg using hc
  obtain ⟨pt0, hZeroChart, hz₀⟩ := (0 : G.RationalPoint2 k).2.2
  set z₀ := (0 : G.RationalPoint2 k).1.rep
  refine ⟨(Finset.univ.biUnion fun p : Fin (r + 1) × Fin (r + 1) =>
      Finset.univ.biUnion fun i => (f p.1 p.2 i).coeffs) ∪
    (Finset.univ.biUnion fun p : Fin G.n × Fin (r + 1) => (G.law p.1 p.2).coeffs) ∪
    Finset.univ.image (fun l => z₀ l / z₀ pt0), fun L _ _ O hT => ?_⟩
  have hf : ∀ o o' i, ∀ t ∈ (f o o' i).coeffs, algebraMap k L t ∈ O := fun o o' i t ht =>
    hT t (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_biUnion.2 ⟨(o, o'), Finset.mem_univ _, Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, ht⟩⟩)))
  have hDistEq : ∀ j l, ∀ t ∈ (G.law j l).coeffs, algebraMap k L t ∈ O := fun j l t ht =>
    hT t (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨(j, l), Finset.mem_univ _, ht⟩)))
  have hsub : ∀ P Q : G.RationalPoint2 L, (∃ x, P.Has2 x ∧ HasIntegralChartWithEmptyBoundary ω.Λ O x) → (∃ x, Q.Has2 x ∧ HasIntegralChartWithEmptyBoundary ω.Λ O x) →
      ∃ z, (P - Q).Has2 z ∧ HasIntegralChartWithEmptyBoundary ω.Λ O z := by
    rintro P Q ⟨x, hPx, hx⟩ ⟨y, hQLe8, hy⟩
    obtain ⟨o, x', hx', hPointAux3, hXIntegral⟩ := exists_integral_chart_rep hρ hPx hx
    obtain ⟨o', y', hy', hyPrimeAux, hY5⟩ := exists_integral_chart_rep hρ hQLe8 hy
    obtain ⟨hg, hfg'⟩ := hfg o o' hx'.1 hy'.1
    exact integral_difference_of_sum_eq_one G hg hfg' O (hf o o') hDistEq hx' hy' hPointAux3 hyPrimeAux hXIntegral hY5
  have hZeroTerm : ∃ x, (0 : G.RationalPoint2 L).Has2 x ∧ HasIntegralChartWithEmptyBoundary ω.Λ O x := by
    have h := G.map_has_coords hρ (Algebra.ofId k L) (RationalPoint2.has_rep (0 : G.RationalPoint2 k))
    rw [map_zero] at h
    refine ⟨_, h, pt0, hZeroChart, (map_ne_zero _).2 hz₀, fun l => ?_⟩
    rw [← map_div₀]
    exact hT _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨l, Finset.mem_univ _, rfl⟩))
  refine ⟨AddSubgroup.ofSub {P | ∃ x, P.Has2 x ∧ HasIntegralChartWithEmptyBoundary ω.Λ O x} ⟨0, hZeroTerm⟩ fun P hP Q hQ => ?_,
    fun P x hP => ⟨fun ⟨y, hy, hI⟩ => integral_at_of_same_point hy hP hI, fun hI => ⟨x, hP, hI⟩⟩⟩
  obtain ⟨z, hz, hI⟩ := hsub P Q hP hQ
  exact ⟨z, by rwa [← sub_eq_add_neg], hI⟩

end ArithmeticResults.LogCotangent2
