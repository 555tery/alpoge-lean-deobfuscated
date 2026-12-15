/- Reading edition
Shows that small positive integers remain nonzero in residue fields and lifts separating
plane charts of reduced integral spanning bases to four-canonical charts.
-/

module
public import P.Arithmetic.W.WeightedChartLineFrames
public import P.Arithmetic.L.LiftingSeparatingPlaneCharts
public import P.Arithmetic.I.IntegralPluricanonicalSectionReduction
public import P.Arithmetic.R.RectangleAtlasConstruction

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module StatementData Polynomial IntermediateField coordinateData.V FunctionFields
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

theorem Datum3.nonzero_nat_casts_through_at_place {g d c : ℕ} {X : Datum3 g d} (hX : X.hasNoSmallResidueChars c)
    {l : HeightOneSpectrum (𝓞 X.F)} (hl : l ∉ X.S) : NonzeroNatCastsThrough (X.place l hl).derivationConstants c := by
  intro i hi hic h0
  have hVal2 : ∀ a : X.F, a ≠ 0 → l.valuation X.F a = 1 → (X.place l hl).reduction.valuation4 (algebraMap X.F X.L a) = 1 := by
    intro a ha hWitness
    have hmem : algebraMap X.F X.L a ∈ (X.place l hl).reduction.W := ((X.place l hl).liesOver a).2 hWitness.le
    have hinv : algebraMap X.F X.L a⁻¹ ∈ (X.place l hl).reduction.W :=
      ((X.place l hl).liesOver a⁻¹).2 (by rw [map_inv₀, hWitness, inv_one])
    have hu : IsUnit (⟨algebraMap X.F X.L a, hmem⟩ : (X.place l hl).reduction.W) :=
      isUnit_iff_exists_inv.2 ⟨⟨_, hinv⟩, Subtype.ext (by simp; exact mul_inv_cancel₀ ((_root_.map_ne_zero _).2 ha))⟩
    exact ((X.place l hl).reduction.W.valuation_eq_one_iff _).1 hu
  have hWitness : l.valuation X.F (i : X.F) = 1 := by
    have := (HeightOneSpectrum.valuation_eq_one_iff_notMem (K := X.F) (v := l)).2 (hX l hl i hi hic)
    simpa using this
  have h1 := hVal2 (i : X.F) (Nat.cast_ne_zero.2 hi.ne') hWitness
  rw [map_natCast, ← FrobeniusPointReduction.reduce_ne_zero_iff_valuation_eq_one] at h1
  apply h1
  have hn : (X.place l hl).reduction.residueMap8 (i : X.L) = i := by
    have h := (X.place l hl).reduction.reduce_coe (i : (X.place l hl).reduction.W)
    rw [map_natCast] at h
    simpa using h
  rw [hn, ← map_natCast (algebraMap (X.place l hl).derivationConstants (X.place l hl).functionField3), h0, map_zero]

theorem Datum3.exists_four_canonical_chart_of_reduction {g d : ℕ} {X : Datum3 g d} {J : ℝ}
    {e : Fin (gridDimension g d) → X.K} (he : X.IsIntegralSpanningBasis J e) {l : HeightOneSpectrum (𝓞 X.F)} (hl : l ∉ X.S)
    {la : ExtendedGridPoint g d} {frobeniusPower : (X.place l hl).derivationConstants[X][Y]}
    (hG : IsSeparatingPlaneChart (((4 : ℕ) : ℤ) • differentialDivisor (X.place l hl).derivationConstants
      ((X.place l hl).reduction.residueMap8 (algebraMap X.K X.L (X.place l hl).coord)))
      (evalLinearTriple (fun a => (X.place l hl).reduction.residueMap8
        (algebraMap X.K X.L (e a / derivativeWrt X.F X.x (X.place l hl).coord ^ 4))) la) frobeniusPower) :
    ∃ G, X.IsFourCanonicalChart e la G := by
  classical
  have hx := X.transcendental
  have hz := (X.place l hl).isPrimitive
  have hGood := (X.place l hl).good.is_good_reduction
  obtain ⟨sp, homogeneous_eq_span_variable_pow⟩ := hGood.exists_preserving_specialization
  have hD : derivativeWrt X.F X.x (X.place l hl).coord ≠ 0 := FrobeniusPointReduction.IsSeparatingReduction.differential_x_functional_ne_zero hx hz
  have hSection : ∀ a, e a ∈ X.indexedComponent 4 := fun a => he.span_eq ▸ Submodule.subset_span ⟨a, rfl⟩
  have hExpAux3 : ∀ a, e a ∈ X.levelLattice l hl 4 := fun a => by
    rw [← he.unitSublatticeEq l hl]
    exact ⟨Pi.single a 1, fun b => by by_cases h : b = a <;> simp [h], by
      simp [Pi.single_apply]⟩
  have heAux5 : ∀ a, algebraMap X.K X.L (e a / derivativeWrt X.F X.x (X.place l hl).coord ^ 4) ∈
      (X.place l hl).reduction.W := fun a =>
    (show (X.place l hl).reduction.IsIntegralSection X.F X.x (X.place l hl).coord 4 (e a) from hExpAux3 a).mem
  have hCoordsMem3 : ∀ i, evalLinearTriple e la i ∈ X.indexedComponent 4 := fun i => by
    simp only [evalLinearTriple, evalLinearForm]
    exact Submodule.sum_mem _ fun a _ => by rw [← nsmul_eq_mul]; exact nsmul_mem (hSection a) _
  set s : Fin 3 → X.K := fun i => evalLinearTriple e la i / derivativeWrt X.F X.x (X.place l hl).coord ^ 4 with hs
  have hMapCoords : ∀ i, algebraMap X.K X.L (s i) =
      evalLinearForm (fun a => algebraMap X.K X.L (e a / derivativeWrt X.F X.x (X.place l hl).coord ^ 4)) (la i) := fun i => by
    simp only [hs, evalLinearTriple, evalLinearForm, Finset.sum_div, mul_div_assoc, map_sum, map_mul, map_natCast]
  have hsAux3 : ∀ i, algebraMap X.K X.L (s i) ∈ (X.place l hl).reduction.W := fun i => by
    rw [hMapCoords]; exact (FrobeniusPointReduction.reduce_eval_linear_form heAux5 _).1
  have hsL : ∀ i, algebraMap X.K X.L (s i) ∈
      combinedStageValue (((4 : ℕ) : ℤ) • differentialDivisor X.closure2 (algebraMap X.K X.L (X.place l hl).coord)) := fun i =>
    (FrobeniusPointReduction.div_deriv_pow_mem_sections_iff (k := X.closure2) (L := X.L) hx
      (FrobeniusPointReduction.IsSeparatingReduction.transcendental_of_map X.F hz) (n := 4)).2 (hCoordsMem3 i)
  have hres : (fun i => (X.place l hl).reduction.residueMap8 (algebraMap X.K X.L (s i))) =
      evalLinearTriple (fun a => (X.place l hl).reduction.residueMap8
        (algebraMap X.K X.L (e a / derivativeWrt X.F X.x (X.place l hl).coord ^ 4))) la := funext fun i => by
    rw [hMapCoords, (FrobeniusPointReduction.reduce_eval_linear_form heAux5 _).2]
    rfl
  have hA : (((4 : ℕ) : ℤ) • differentialDivisor X.closure2 (algebraMap X.K X.L (X.place l hl).coord)).mapDomain sp =
      ((4 : ℕ) : ℤ) • differentialDivisor (X.place l hl).derivationConstants
        ((X.place l hl).reduction.residueMap8 (algebraMap X.K X.L (X.place l hl).coord)) := by
    rw [Finsupp.mapDomain_smul, homogeneous_eq_span_variable_pow.differential_divisor_reduction hGood hz]
  have hc : IsSeparatingPlaneChart ((((4 : ℕ) : ℤ) • differentialDivisor X.closure2 (algebraMap X.K X.L (X.place l hl).coord)).mapDomain sp)
      (fun i => (X.place l hl).reduction.residueMap8 (algebraMap X.K X.L (s i))) frobeniusPower := by
    rw [hA, hres]
    exact hG
  obtain ⟨G₀, hG₀, -⟩ := homogeneous_eq_span_variable_pow.lift_separating_chart_over_base X.F hsL hsAux3 hc
  have hxs := separating_of_transcendental_map X.closure2 X.L hx
  have hw : algebraMap X.K X.L (derivativeWrt X.F X.x (X.place l hl).coord) ≠ 0 :=
    (_root_.map_ne_zero _).2 hD
  obtain ⟨hm, -, -⟩ := hG₀.rescale_and_ratios_eq (pow_ne_zero 4 hw)
  have hDivEq2 : ((4 : ℕ) : ℤ) • differentialDivisor X.closure2 (algebraMap X.K X.L (X.place l hl).coord) -
      principalDivisorOfFunction X.closure2 (algebraMap X.K X.L (derivativeWrt X.F X.x (X.place l hl).coord) ^ 4) = X.fourCanonicalDivisor := by
    rw [Datum3.fourCanonicalDivisor, differentialDivisor_change hxs hz.isSeparating, ← differential_base_change X.closure2 X.L hx,
      ← zpow_natCast, principal_divisor_zpow]
    simp only [smul_add, Nat.cast_ofNat]
    abel
  have hFun : (fun j => algebraMap X.K X.L (s j) * algebraMap X.K X.L (derivativeWrt X.F X.x (X.place l hl).coord) ^ 4) =
      evalLinearTriple (fun a => algebraMap X.K X.L (e a)) la := funext fun j => by
    rw [← Datum3.algebraMap_section_triple, hs, ← map_pow (algebraMap X.K X.L), ← map_mul (algebraMap X.K X.L),
      div_mul_cancel₀ _ (pow_ne_zero 4 hD)]
  rw [hDivEq2, hFun] at hm
  obtain ⟨G, -, hG'⟩ := Datum3.exists_chart_equation hm
  exact ⟨G, hG'⟩

end ArithmeticCore.FrobeniusProjectiveFiltration
