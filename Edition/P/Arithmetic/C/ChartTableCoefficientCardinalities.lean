/- Reading edition
Bounds the cardinalities of equation trace constraint coefficients and selected entry sets
for scaled charts, arithmetic data, line classes and chart pairs.
-/

module
public import P.Arithmetic.C.ChartBranchSizeBounds
public import P.Arithmetic.G.GrowthBoundsForCoefficientSets

@[expose] public section

noncomputable section

open ArithmeticCore.V.Vojta Polynomial
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {R : Type} [CommRing R] {ν : RingSize2 R} {G : ℕ → ℕ} (hG : Good G) {i b : ℕ} {s : WeightedBasisSetup} {ψ φ : Type}
include hG

theorem EquationTraceTable.PolynomialSizeBound.constraint_coeffs_encard_le {t : EquationTraceTable
    (ExtendedBasisIndex s.σ.g) s.traceExponentCount R}
    (ht : t.PolynomialSizeBound ν (G^[i] b)) (hs : s.PolynomialSizeBound (G^[i] b)) : t.constraintCoeffs.encard ≤ (G^[i + 15] b : ℕ) := by
  have hκ : Nat.card (ExtendedBasisIndex s.σ.g) ≤ G^[i + 12] b :=
      hG.up (card_extended_basis_index_le_iterate hG hs.model.genus2) (by omega)
  have hχ : (⋃ c, bivariateCoeffSet (t.χ c)).encard ≤ (G^[i + 13] b : ℕ) :=
    hG.encard_i_union_le_iterate hκ fun c => hG.encard_le_iterate_mono (ν.encard_bivariateCoeffSet_le_iterate hG (ht.eqn c)) (by omega)
  have hτ : (⋃ γ, coeffRange (t.τ γ)).encard ≤ (G^[i + 13] b : ℕ) :=
    hG.encard_i_union_le_iterate (WeightedBasisSetup.PolynomialSizeBound.card_trace_multiindex_le_iterate hG hs) fun γ =>
      hG.encard_le_iterate_mono (ν.encard_coeffs_le_iterate hG (ht.trace γ)) (by omega)
  exact hG.encard_le_iterate_mono (hG.encard_union_le_iterate hχ hτ) (by omega)

theorem ScaledChartTables.PolynomialSizeBound.selective_stack_encard_le {t : ScaledChartTables s φ R} (ht :
    t.PolynomialSizeBound ν (G^[i] b))
    (hs : s.PolynomialSizeBound (G^[i] b)) (c : LineSelection s φ) (u : ChartBranchData s R) (f : φ) :
    (t.selectiveStack c u f).encard ≤ (G^[i + 18] b : ℕ) := by
  have hL : Nat.card s.LineIndex ≤ G^[i + 16] b := hG.up
      (WeightedBasisSetup.PolynomialSizeBound.card_line_index_le_iterate hG hs) (by omega)
  have hU : (⋃ η ∈ c.lines f, (t.table f η).constraintCoeffs).encard ≤ (G^[i + 17] b : ℕ) :=
    hG.encard_bi_union_le_iterate hL _ fun η =>
      hG.encard_le_iterate_mono (EquationTraceTable.PolynomialSizeBound.constraint_coeffs_encard_le hG (ht.table f η) hs) (by omega)
  exact hG.encard_insert_le_iterate _ hU

theorem RationalEquationData.PolynomialSizeBound.selective_stack_encard_le {P : RationalEquationData R} {u :
    ChartBranchData s R} (hP : P.PolynomialSizeBound ν (G^[i] b))
    (hu : u.PolynomialSizeBound ν (G^[i] b)) (hs : s.PolynomialSizeBound (G^[i] b)) (A : s.σ.Γ) {e : ℕ} (he : e ≤ G^[i] b) :
    (P.selectiveStack u A e).encard ≤ (G^[i + 36] b : ℕ) := by
  have hE := ChartBranchData.PolynomialSizeBound.size_equation_le hG hu hs A
  have hN := ν.doubleCoverPoly.twice_pow_le hG (i :=
      i + 2) (RationalEquationData.PolynomialSizeBound.size_normalizedConstCoeff_le hG hP) (hG.up he (by omega))
  have hB : Nat.card (WeightedBasisIndex s.σ.g) ≤ G^[i + 23] b :=
      hG.up (card_weighted_basis_index_le_iterate hG hs.model.genus2) (by omega)
  have hI : (⋃ k, bivariateCoeffSet (u.chartNumerator A (s.basis k) %ₘ u.equation2 A)).encard ≤ (G^[i + 24] b : ℕ) :=
    hG.encard_i_union_le_iterate hB fun k =>
      ν.encard_bivariateCoeffSet_le_iterate hG (ν.doubleCoverPoly.mod_by_monic_size_le hG
          (ChartBranchData.PolynomialSizeBound.size_coordinateNumerator_le hG hu hs A (s.basis k)) hE)
  have h₁ := ν.encard_bivariateCoeffSet_le_iterate hG hE
  have h₂ := hG.encard_union_le_iterate h₁ (hG.encard_le_iterate_mono (ν.encard_bivariateCoeffSet_le_iterate hG hP.num) (by omega))
  have h₃ := hG.encard_union_le_iterate h₂ (hG.encard_le_iterate_mono (ν.encard_bivariateCoeffSet_le_iterate hG hP.den) (by omega))
  have h₄ := hG.encard_union_le_iterate h₃ (hG.encard_le_iterate_mono (ν.encard_bivariateCoeffSet_le_iterate hG hP.leftPoly3) (by omega))
  have h₅ := hG.encard_union_le_iterate h₄ (hG.encard_le_iterate_mono (ν.encard_bivariateCoeffSet_le_iterate hG hP.rightPoly3) (by omega))
  have h₆ := hG.encard_union_le_iterate h₅ (hG.encard_le_iterate_mono (ν.encard_coeffs_le_iterate hG hP.poly) (by omega))
  have h₇ := hG.encard_union_le_iterate h₆ (hG.encard_le_iterate_mono (ν.encard_coeffs_le_iterate hG hP.inverse) (by omega))
  have h₈ := hG.encard_union_le_iterate h₇ (hG.encard_le_iterate_mono (ν.encard_coeffs_le_iterate hG hN) (by omega))
  have h₉ := hG.encard_union_le_iterate (hG.encard_le_iterate_mono h₈ (by omega)) hI
  exact hG.encard_le_iterate_mono (hG.encard_insert_le_iterate _ h₉) (by omega)

theorem LineClassChart.PolynomialSizeBound.selective_stack_encard_le {t : LineClassChart s φ R} (ht : t.PolynomialSizeBound ν (G^[i] b))
    (hs : s.PolynomialSizeBound (G^[i] b)) (c : LineClassSelection s φ) (f : φ) : (t.selectiveStack c f).encard ≤ (G^[i + 40] b : ℕ) := by
  have hd : Nat.card (Fin (weightSpaceDimension s.σ.g 4)) ≤ G^[i + 18] b :=
    hG.natCard_fin_le_iterate (hG.up (weightSpaceDimension_le_iterate hG (i := i + 2) (hG.up hs.model.genus2 (by omega))
      (hG.le_iterate_add_two_of_le_thousand2 (by norm_num))) (by omega))
  have h₁ := hG.encard_union_le_iterate (ScaledChartTables.PolynomialSizeBound.selective_stack_encard_le hG
      ht.classes hs c.toLineSelection t.base f)
    (hG.encard_range_le_iterate hd (t.θ f))
  have h₂ := hG.encard_union_le_iterate h₁ (hG.encard_le_iterate_mono (hG.encard_range_le_iterate hd (t.M f)) (by omega))
  exact hG.encard_le_iterate_mono h₂ (by omega)

theorem ChartPairTables.PolynomialSizeBound.selective_stack_encard_le {t : ChartPairTables s ψ φ R} (ht :
    t.PolynomialSizeBound ν (G^[i] b))
    (hs : s.PolynomialSizeBound (G^[i] b)) {c : ChartPairSelection s ψ φ} (hc : c.PolynomialSizeBound (G^[i] b)) (f : ψ ⊕ φ) :
    (t.selectiveStack c f).encard ≤ (G^[i + 40] b : ℕ) := by
  rcases f with f | f
  · exact hG.encard_le_iterate_mono (RationalEquationData.PolynomialSizeBound.selective_stack_encard_le hG
      (ht.pair f) ht.base hs (c.first f) hc.power) (by omega)
  · have hr : Nat.card (Fin s.β.r) ≤ G^[i] b := hG.natCard_fin_le_iterate hs.branch.values
    have hq : Nat.card (IndexQuadruple (Fin s.β.r)) ≤ G^[i + 18] b :=
      hG.up (WeightedBasisSetup.PolynomialSizeBound.card_vertex_quadruple_le_iterate hG hs) (by omega)
    have hrSq : Nat.card (Fin s.β.r × Fin s.β.r) ≤ G^[i + 19] b := hG.up (hG.card_prod_le_iterate_succ hr hr) (by omega)
    have h₁ := hG.encard_union_le_iterate (ScaledChartTables.PolynomialSizeBound.selective_stack_encard_le hG
        ht.classes hs c.toLineSelection t.base f)
      (hG.encard_image_le_iterate hq t.base.ratio_const_of_sq_eq (c.vertices f))
    have h₂ := hG.encard_union_le_iterate h₁ (hG.encard_range_le_iterate hrSq fun ij => t.part f ij.1 ij.2)
    have h₃ := hG.encard_union_le_iterate h₂ (hG.encard_le_iterate_mono (hG.encard_range_le_iterate hrSq fun ij =>
        t.complement2 f ij.1 ij.2) (by omega))
    exact hG.encard_le_iterate_mono (hG.encard_insert_le_iterate (t.small c f) h₃) (by omega)

end ArithmeticCore.FrobeniusProjectiveFiltration
