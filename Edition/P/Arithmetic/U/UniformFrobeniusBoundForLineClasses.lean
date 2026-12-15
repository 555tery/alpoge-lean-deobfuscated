/- Reading edition
Derives a uniform Frobenius bound for the selected entries and convolution matrix of a
valid line class chart with finitely many labels.
-/

module
public import P.Arithmetic.L.LineClassFrobeniusTraceFormula
public import P.Arithmetic.U.UniformFilteredTracePolynomials

@[expose] public section

noncomputable section

open AuxiliaryTheory coordinateData.V FunctionFields Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

theorem LineClassChart.Valid2.has_uniform_frobenius_bound {s : WeightedBasisSetup} {φ A : Type} [Finite φ] [CommRing A] {t : LineClassChart s φ A}
    {c : LineClassSelection s φ} (h : t.Valid2 c) : hasUniformFrobeniusBound (t.selectiveStack c) (t.convolveMatrix c) := by
  classical
  rcases isEmpty_or_nonempty φ with hφ | ⟨⟨f₀⟩⟩
  · exact ⟨0, fun p _ _ _ => ⟨1, one_ne_zero, fun f => (IsEmpty.false f).elim⟩⟩
  have := Fintype.ofFinite φ
  obtain ⟨D, hD⟩ := h.classes.exists_uniform_filtered_trace_poly h.base
  set K₀ := Fintype.card (ExtendedBasisIndex s.σ.g) * s.traceExponentCount with hK₀
  refine ⟨s.σ.chartDegree2 + c.A + 13 + D * (3 + K₀), fun p _ hp x₀ => ?_⟩
  have hp3 : 3 ≤ p := by omega
  obtain ⟨m, j, hM, hj, hj', hmp⟩ := exists_frobenius_weight_split (n := 4) (by norm_num) hp3
  have hg := s.σ.two_le
  let w : PluricanonicalIndex s.σ.g := ⟨j, by simp only [Finset.mem_Icc]; omega⟩
  have hC : ∀ x : WittPoint p A, Nonempty (RectangleRealization (t.filtrationRingMap x.residueMap8).base.core) := fun x =>
    (h.map x.residueMap8).base.core.exists_compatible_realization2 (nonzero_nat_casts_of_lt_char _ (by omega))
  let KernelTestBounds : ∀ x : WittPoint p A, RectangleRealization (t.filtrationRingMap x.residueMap8).base.core := fun x => (hC x).some
  have hf : ∀ x : WittPoint p A, pluricanonicalSpace (PrimeCoordinates.PrimeFieldClosure p) (KernelTestBounds x).ξ 4 ≤
      Submodule.span (PrimeCoordinates.PrimeFieldClosure p) (Set.range ((t.filtrationRingMap x.residueMap8).fourCanonicalBasisValue (KernelTestBounds x))) :=
    fun x =>
    (h.map x.residueMap8).base.pluricanonical_le_span_basisValues (KernelTestBounds x) (PluricanonicalIndex.four2 s.σ.g s.σ.two_le)
  have hα : ∀ x : WittPoint p A, ∀ f, RepresentsResiduePairings (PrimeCoordinates.PrimeFieldClosure p) (KernelTestBounds x).ξ ((t.filtrationRingMap x.residueMap8).fourCanonicalBasisValue (KernelTestBounds x))
      (fun a => if a = c.pivot then 1 else 0) ((t.filtrationRingMap x.residueMap8).lineClassRepresentative c (KernelTestBounds x) f) := fun x f =>
    (h.map x.residueMap8).representative_dual_to_pivot (KernelTestBounds x) f
  have hη : pluricanonicalSpace (PrimeCoordinates.PrimeFieldClosure p) (KernelTestBounds x₀).ξ j ≤ Submodule.span (PrimeCoordinates.PrimeFieldClosure p)
      (Set.range fun a => (t.filtrationRingMap x₀.residueMap8).base.basisValue (KernelTestBounds x₀) ⟨w, a⟩) :=
    (h.map x₀.residueMap8).base.pluricanonical_le_span_basisValues (KernelTestBounds x₀) w
  have hKronecker := (t.filtrationRingMap x₀.residueMap8).base.basisValue_mem_pluricanonical (KernelTestBounds x₀) ⟨PluricanonicalIndex.four2 s.σ.g s.σ.two_le, c.pivot⟩
  have hδ : (if c.pivot = c.pivot then (1 : PrimeCoordinates.PrimeFieldClosure p) else 0) ≠ 0 := by simp
  obtain ⟨τ, a, hNonzero⟩ := RepresentsResiduePairings.exists_nonzero_product_pairing
    ((t.filtrationRingMap x₀.residueMap8).base.base_parameter_separating (KernelTestBounds x₀))
    ((t.filtrationRingMap x₀.residueMap8).base.two_le_genus (KernelTestBounds x₀)) (n := 4) (m := m) (j := j) (by norm_num) hj hM (hf x₀)
    hη (hα x₀ f₀) hKronecker hδ
  let Φ : RealizationFunctionRing p A := fun x => residueSum (PrimeCoordinates.PrimeFieldClosure p) (KernelTestBounds x).ξ
    (((∏ n, (t.filtrationRingMap x.residueMap8).fourCanonicalBasisValue (KernelTestBounds x) (τ n)) *
      (t.filtrationRingMap x.residueMap8).base.basisValue (KernelTestBounds x) ⟨w, a⟩) • (t.filtrationRingMap x.residueMap8).lineClassRepresentative c (KernelTestBounds x) f₀ ^ p)
  refine ⟨Φ, hNonzero, fun f => ?_⟩
  obtain ⟨r, hr⟩ : ∃ r, 8 * p = 8 * m + c.A + p + r := ⟨8 * p - (8 * m + c.A + p), by omega⟩
  choose Q hMemQ hQ using fun l => hD p f (c.line f l) (c.line_family_mem_cone f l) (c.frobeniusTraceExponents p f l τ ⟨w, a⟩)
  have hDataZ : t.classes.selectiveStack c.toLineSelection t.base f ⊆ t.selectiveStack c f := fun z hz =>
    Set.mem_union_left _ (Set.mem_union_left _ hz)
  have hComp2 : ∀ z ∈ t.selectiveStack c f, residueEvaluation p z ∈ weightedLevel p (t.selectiveStack c f) 1 := fun z hz => liftToZero_mem_evaluatedFiltration hz
  have hcoeff : ∀ l, (Q l).coeff (p * (c.index f l + 1) - 1) ∈
      weightedLevel p (t.selectiveStack c f) (D * (m + 1 + p + p * K₀ + 1)) := by
    intro l
    have hle : D * (∑ i, c.frobeniusTraceExponents p f l τ ⟨w, a⟩ i + 1) ≤ D * (m + 1 + p + p * K₀ + 1) :=
      Nat.mul_le_mul_left D (by have := c.sum_frobeniusTraceExponents_le p f l τ ⟨w, a⟩; rw [← hK₀] at this; omega)
    by_cases hi : p * (c.index f l + 1) - 1 ≤ D * (∑ i, c.frobeniusTraceExponents p f l τ ⟨w, a⟩ i + 1)
    · exact weighted_level_mono hDataZ (by omega) (((hMemQ l) _).1 hi)
    · rw [((hMemQ l) _).2 (by omega)]
      exact Submodule.zero_mem _
  refine ⟨residueEvaluation p (t.base.scale33 ^ c.ε f) ^ r * (∏ n, residueEvaluation p (t.θ f (τ n))) *
      ∑ l, residueEvaluation p (t.M f l) ^ p * (Q l).coeff (p * (c.index f l + 1) - 1), ?_, ?_⟩
  · have h1 : residueEvaluation p (t.base.scale33 ^ c.ε f) ^ r ∈ weightedLevel p (t.selectiveStack c f) (r * 1) :=
      pow_mem_weighted_level (hComp2 _ (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_insert _ _)))) r
    have h2 : ∏ n, residueEvaluation p (t.θ f (τ n)) ∈ weightedLevel p (t.selectiveStack c f) (∑ _n : Fin m, 1) :=
      prod_mem_weighted_level _ fun n _ => hComp2 _ (Set.mem_union_left _ (Set.mem_union_right _ ⟨τ n, rfl⟩))
    have h3 : ∑ l, residueEvaluation p (t.M f l) ^ p * (Q l).coeff (p * (c.index f l + 1) - 1) ∈
        weightedLevel p (t.selectiveStack c f) (p * 1 + D * (m + 1 + p + p * K₀ + 1)) :=
      Submodule.sum_mem _ fun l _ =>
        mul_mem_weighted_level (pow_mem_weighted_level (hComp2 _ (Set.mem_union_right _ ⟨l, rfl⟩)) p) (hcoeff l)
    refine weighted_level_mono subset_rfl ?_ (mul_mem_weighted_level (mul_mem_weighted_level h1 h2) h3)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    have hN : D * (m + 1 + p + p * K₀ + 1) ≤ D * (3 + K₀) * p := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left D (by nlinarith)
    nlinarith
  · funext x
    have hx := (t.filtrationRingMap x.residueMap8).base.base_parameter_separating (KernelTestBounds x)
    have hmono := prod_mul_mem_pluricanonical_space (k := PrimeCoordinates.PrimeFieldClosure p) (x := (KernelTestBounds x).ξ) (n := 4) (j := j)
      (f := fun n => (t.filtrationRingMap x.residueMap8).fourCanonicalBasisValue (KernelTestBounds x) (τ n))
      (fun n => (t.filtrationRingMap x.residueMap8).base.basisValue_mem_pluricanonical (KernelTestBounds x) ⟨PluricanonicalIndex.four2 s.σ.g s.σ.two_le, τ n⟩)
      ((t.filtrationRingMap x.residueMap8).base.basisValue_mem_pluricanonical (KernelTestBounds x) ⟨w, a⟩)
    have h4 : 4 * m + j + p = p * 4 + 1 := hM
    have hMult : (t.filtrationRingMap x.residueMap8).convolveMatrix c f = x.residueMap8 (t.convolveMatrix c f) := by
      simp only [LineClassChart.convolveMatrix, LineClassChart.filtrationRingMap, ChartBranchData.filtrationRingMap, map_mul, map_pow]
    change residueSum _ _ _ = _
    rw [RepresentsResiduePairings.pth_power_pairing_eq hx h4 (hf x) (hα x f₀) (hα x f) hmono,
      (h.map x.residueMap8).frobenius_pairing_eq_trace_sum (KernelTestBounds x) f τ ⟨w, a⟩ (show 6 ≤ j by omega) (show j ≤ 9 by omega)
        (show 4 * m + j + p = p * 4 + 1 from hM) hr (fun l => hQ l x (KernelTestBounds x)), hMult]
    have hL : ∀ z, residueEvaluation p z x = x.residueMap8 z := fun _ => rfl
    simp only [Pi.mul_apply, Pi.pow_apply, Finset.prod_apply, Finset.sum_apply, coeff_map, Pi.evalRingHom_apply, hL,
      map_pow]
    rfl

end ArithmeticCore.FrobeniusProjectiveFiltration
