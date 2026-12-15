/- Reading edition
Encodes model and branch indices by finite sums and products to bound their cardinalities,
basis dimensions, trace exponents, and node errors by growth iterates.
-/

module
public import P.Arithmetic.B.BivariatePolynomialGrowthBounds
public import P.Arithmetic.B.BoundedDatumFamiliesAndReindexing
public import P.Arithmetic.L.LocalTraceMatrixScalingData
public import P.Arithmetic.F.FiniteChartPairSelectionPatterns
public import P.Arithmetic.C.CoverCertificateReductionData

@[expose] public section

noncomputable section

namespace ArithmeticCore.FrobeniusProjectiveFiltration
open ArithmeticCore.V.Vojta

structure RectangleRepresentation.PolynomialSizeBound (σ : RectangleRepresentation) (n : ℕ) : Prop where
  genus2 : σ.g ≤ n
  toImportedCharts : Nat.card σ.Γ ≤ n
  sections : Nat.card σ.coefficientSpace ≤ n
  weight : ∀ t, σ.wt t ≤ n

structure BranchSetup.PolynomialSizeBound {σ : RectangleRepresentation} (β : BranchSetup σ) (n : ℕ) : Prop where
  values : β.r ≤ n
  degree : β.d ≤ n
  eta : β.m ≤ n
  hCoeffDvd2 : β.M ≤ n

structure WeightedBasisSetup.PolynomialSizeBound (s : WeightedBasisSetup) (n : ℕ) : Prop where
  model : s.σ.PolynomialSizeBound n
  branch : s.β.PolynomialSizeBound n

structure LineClassSelection.PolynomialSizeBound {s : WeightedBasisSetup} {φ : Type} (c : LineClassSelection s φ) (n : ℕ) : Prop where
  gradingScaleHom : c.A ≤ n
  index : ∀ f l, c.index f l ≤ n

structure ChartPairSelection.PolynomialSizeBound {s : WeightedBasisSetup} {ψ φ : Type} (c : ChartPairSelection s ψ φ) (n : ℕ) : Prop where
  gradingScaleHom : c.A ≤ n
  power : c.power ≤ n
  raise : ∀ f k l, c.raise f k l ≤ n
  lower : ∀ f k l, c.lower f k l ≤ n

variable {m n : ℕ}

theorem RectangleRepresentation.PolynomialSizeBound.mono {σ : RectangleRepresentation} (h : σ.PolynomialSizeBound m) (hm : m ≤ n) : σ.PolynomialSizeBound n :=
  ⟨h.genus2.trans hm, h.toImportedCharts.trans hm, h.sections.trans hm, fun t => (h.weight t).trans hm⟩

theorem BranchSetup.PolynomialSizeBound.mono {σ : RectangleRepresentation} {β : BranchSetup σ} (h : β.PolynomialSizeBound m) (hm : m ≤ n) : β.PolynomialSizeBound n :=
  ⟨h.values.trans hm, h.degree.trans hm, h.eta.trans hm, h.hCoeffDvd2.trans hm⟩

theorem WeightedBasisSetup.PolynomialSizeBound.mono {s : WeightedBasisSetup} (h : s.PolynomialSizeBound m) (hm : m ≤ n) : s.PolynomialSizeBound n :=
  ⟨h.model.mono hm, h.branch.mono hm⟩

theorem LineClassSelection.PolynomialSizeBound.mono {s : WeightedBasisSetup} {φ : Type} {c : LineClassSelection s φ} (h : c.PolynomialSizeBound m) (hm : m ≤ n) :
    c.PolynomialSizeBound n :=
  ⟨h.gradingScaleHom.trans hm, fun f l => (h.index f l).trans hm⟩

theorem ChartPairSelection.PolynomialSizeBound.mono {s : WeightedBasisSetup} {ψ φ : Type} {c : ChartPairSelection s ψ φ} (h : c.PolynomialSizeBound m) (hm : m ≤ n) :
    c.PolynomialSizeBound n :=
  ⟨h.gradingScaleHom.trans hm, h.power.trans hm, fun f k l => (h.raise f k l).trans hm, fun f k l => (h.lower f k l).trans hm⟩

private abbrev CoreIndexEncoding (σ : RectangleRepresentation) : Type :=
  (σ.Γ × BivariateCoeffIndex σ.chartDegree2) ⊕ (σ.Γ × Σ s : σ.coefficientSpace, BivariateCoeffIndex (σ.wt s * σ.chartDegree2 ^ 2)) ⊕
    (σ.Γ × BivariateCoeffIndex (σ.chartDegree2 + 8)) ⊕ (Fin 2 × Fin 3 × Fin 2 × BivariateCoeffIndex (3 * σ.chartDegree2 + 1)) ⊕
    (σ.Γ × (Fin (σ.chartDegree2 + 1) × Fin (σ.chartDegree2 - 1)) × BivariateCoeffIndex (4 * σ.chartDegree2)) ⊕
    (σ.Γ × BivariateCoeffIndex (4 * σ.chartDegree2 ^ 3))

private def encodeCoreIndex {σ : RectangleRepresentation} : σ.ChartParameterIndex → CoreIndexEncoding σ
  | .eqn c q => .inl (c, q)
  | .num c s q => .inr (.inl (c, ⟨s, q⟩))
  | .unit c q => .inr (.inr (.inl (c, q)))
  | .cover b j b' q => .inr (.inr (.inr (.inl (b, j, b', q))))
  | .irred c a q => .inr (.inr (.inr (.inr (.inl (c, a, q)))))
  | .nonzero c q => .inr (.inr (.inr (.inr (.inr (c, q)))))

private theorem encodeCoreIndex_injective {σ : RectangleRepresentation} : Function.Injective (encodeCoreIndex (σ := σ)) := by
  intro x y hxy
  cases x <;> cases y <;> simp_all [encodeCoreIndex]

private def encodeBranchIndex {σ : RectangleRepresentation} {β : BranchSetup σ} : β.BranchParameterIndex → Fin β.d ⊕ Fin β.r ⊕ Fin β.r × Fin β.r
  | .coeff j => .inl j
  | .value k => .inr (.inl k)
  | .inverse k l => .inr (.inr (k, l))

private theorem encodeBranchIndex_injective {σ : RectangleRepresentation} {β : BranchSetup σ} :
    Function.Injective (encodeBranchIndex (β := β)) := by
  intro x y hxy
  cases x <;> cases y <;> simp_all [encodeBranchIndex]

variable {G : ℕ → ℕ} (hG : Good G) {i b : ℕ}
include hG

section Genus2
variable {g d k : ℕ} (hg : g ≤ G^[i] b)
include hg

theorem eight_genus_sub_eight_le_iterate : 8 * g - 8 ≤ G^[i + 3] b :=
  hG.scheme_sub_le_sum_pair (hG.val_prod_le_add (hG.le_iterate_add_two_of_le_thousand2 (i := i) (by norm_num)) (hG.up hg (by omega)))

theorem eight_mul_degree_fourth_le_iterate : gridCoefficientBound g ≤ G^[i + 5] b := by
  have hFourBound : (8 * g - 8) ^ 4 ≤ G^[i + 4] b :=
    hG.twice_pow_le (eight_genus_sub_eight_le_iterate hG hg) (hG.le_iterate_add_two_of_le_thousand2 (i := i + 1) (by norm_num))
  show 8 * (8 * g - 8) ^ 4 ≤ G^[i + 5] b
  exact hG.val_prod_le_add (hG.le_iterate_add_two_of_le_thousand2 (i := i + 2) (by norm_num)) hFourBound

theorem excessComplexity_le_iterate (hd : d ≤ G^[i] b) : gridDimension g d ≤ G^[i + 4] b := by
  have h₁ : d + 1 ≤ G^[i + 3] b := hG.up (hG.add_one_le_iterate_succ hd) (by omega)
  have h₇ : 7 * (g - 1) ≤ G^[i + 3] b :=
    hG.val_prod_le_add (hG.le_iterate_add_two_of_le_thousand2 (i := i) (by norm_num)) (hG.scheme_sub_le_sum_pair (hG.up hg (by omega)))
  show (d + 1) * (7 * (g - 1)) ≤ G^[i + 4] b
  exact hG.val_prod_le_add h₁ h₇

theorem card_extended_grid_point_le_iterate (hd : d ≤ G^[i] b) : Nat.card (ExtendedGridPoint g d) ≤ G^[i + 8] b := by
  have hF : Nat.card (Fin (gridDimension g d)) ≤ G^[i + 6] b :=
    hG.natCard_fin_le_iterate (hG.up (excessComplexity_le_iterate hG hg hd) (by omega))
  have hS : Nat.card (Fin (gridCoefficientBound g + 1)) ≤ G^[i + 6] b := hG.natCard_fin_le_iterate (hG.add_one_le_iterate_succ (eight_mul_degree_fourth_le_iterate hG hg))
  have h₃ : Nat.card (Fin 3) ≤ G^[i + 7] b := hG.natCard_fin_le_iterate (hG.le_iterate_add_two_of_le_thousand2 (i := i + 5) (by norm_num))
  exact hG.natCard_fun_le_iterate h₃ (hG.natCard_fun_le_iterate hF hS)

theorem weightSpaceDimension_le_iterate (hk : k ≤ G^[i] b) : weightSpaceDimension g k ≤ G^[i + 4] b := by
  have h₂ : 2 * k ≤ G^[i + 3] b := hG.val_prod_le_add (hG.le_iterate_add_two_of_le_thousand2 (i := i) (by norm_num)) (hG.up hk (by omega))
  show (2 * k - 1) * (g - 1) ≤ G^[i + 4] b
  exact hG.val_prod_le_add (hG.scheme_sub_le_sum_pair h₂) (hG.scheme_sub_le_sum_pair (hG.up hg (by omega)))

private theorem weight_upper_endpoint_le_iterate : 8 * (8 * g - 8) + 2 ≤ G^[i + 5] b :=
  hG.val_add_le (hG.val_prod_le_add (hG.le_iterate_add_two_of_le_thousand2 (i := i + 1) (by norm_num)) (eight_genus_sub_eight_le_iterate hG hg))
    (hG.le_iterate_add_two_of_le_thousand2 (i := i + 2) (by norm_num))

theorem index_le_iterate2 (k : PluricanonicalIndex g) : k.1 ≤ G^[i + 5] b :=
  (Finset.mem_Icc.1 k.2).2.trans (weight_upper_endpoint_le_iterate hG hg)

theorem card_weight_range_le_iterate : Nat.card (PluricanonicalIndex g) ≤ G^[i + 6] b := by
  rw [Nat.card_eq_finsetCard, Nat.card_Icc]
  exact (Nat.sub_le _ _).trans (hG.add_one_le_iterate_succ (weight_upper_endpoint_le_iterate hG hg))

theorem card_weighted_basis_index_le_iterate : Nat.card (WeightedBasisIndex g) ≤ G^[i + 10] b :=
  hG.natCard_sigma_le_iterate (hG.up (card_weight_range_le_iterate hG hg) (by omega)) fun k =>
    hG.natCard_fin_le_iterate (weightSpaceDimension_le_iterate hG (i := i + 5) (hG.up hg (by omega)) (index_le_iterate2 hG hg k))

theorem card_extended_basis_index_le_iterate : Nat.card (ExtendedBasisIndex g) ≤ G^[i + 11] b :=
  hG.natCard_sum_le_iterate (card_weighted_basis_index_le_iterate hG hg) (hG.natCard_bool_le_iterate (i := i + 9))

end Genus2

namespace RectangleRepresentation.PolynomialSizeBound
variable {σ : RectangleRepresentation} (h : σ.PolynomialSizeBound (G^[i] b))
include h

theorem plane_degree_le_iterate : σ.chartDegree2 ≤ G^[i + 3] b := eight_genus_sub_eight_le_iterate hG h.genus2

theorem weight_mul_degree_sq_le_iterate (t : σ.coefficientSpace) : σ.wt t * σ.chartDegree2 ^ 2 ≤ G^[i + 5] b :=
  hG.val_prod_le_add (hG.up (h.weight t) (by omega)) (hG.twice_pow_le (h.plane_degree_le_iterate hG) (hG.le_iterate_add_two_of_le_thousand2 (i := i + 1) (by norm_num)))

theorem card_core_index_le_iterate : Nat.card σ.ChartParameterIndex ≤ G^[i + 16] b := by
  have hp := h.plane_degree_le_iterate hG
  have hΓ : Nat.card σ.Γ ≤ G^[i + 10] b := hG.up h.toImportedCharts (by omega)
  have hT : ∀ {d j : ℕ}, d ≤ G^[j] b → j + 2 ≤ i + 10 → Nat.card (BivariateCoeffIndex d) ≤ G^[i + 10] b :=
    fun hd hj => hG.up (hG.card_bivariate_coeff_index_le hd) hj
  have hA : Nat.card (σ.Γ × BivariateCoeffIndex σ.chartDegree2) ≤ G^[i + 11] b := hG.card_prod_le_iterate_succ hΓ (hT hp (by omega))
  have hSections : Nat.card σ.coefficientSpace ≤ G^[i + 9] b := hG.up h.sections (by omega)
  have hB : Nat.card (σ.Γ × Σ s : σ.coefficientSpace, BivariateCoeffIndex (σ.wt s * σ.chartDegree2 ^ 2)) ≤ G^[i + 11] b :=
    hG.card_prod_le_iterate_succ hΓ (hG.natCard_sigma_le_iterate hSections fun t => hG.up (hG.card_bivariate_coeff_index_le (h.weight_mul_degree_sq_le_iterate hG t)) (by omega))
  have hC : Nat.card (σ.Γ × BivariateCoeffIndex (σ.chartDegree2 + 8)) ≤ G^[i + 11] b :=
    hG.card_prod_le_iterate_succ hΓ (hT (hG.val_add_le hp (hG.le_iterate_add_two_of_le_thousand2 (i := i + 1) (by norm_num))) (by omega))
  have hD : Nat.card (Fin 2 × Fin 3 × Fin 2 × BivariateCoeffIndex (3 * σ.chartDegree2 + 1)) ≤ G^[i + 11] b := by
    have h3 : 3 * σ.chartDegree2 + 1 ≤ G^[i + 5] b :=
      hG.add_one_le_iterate_succ (hG.val_prod_le_add (hG.le_iterate_add_two_of_le_thousand2 (i := i + 1) (by norm_num)) hp)
    have hn : ∀ {n : ℕ}, n ≤ 3 → Nat.card (Fin n) ≤ G^[i + 8] b :=
      fun hn => hG.natCard_fin_le_iterate (hG.le_iterate_add_two_of_le_thousand2 (i := i + 6) (by omega))
    have hTCube : Nat.card (BivariateCoeffIndex (3 * σ.chartDegree2 + 1)) ≤ G^[i + 8] b := hG.up (hG.card_bivariate_coeff_index_le h3) (by omega)
    have h₁ : Nat.card (Fin 2 × BivariateCoeffIndex (3 * σ.chartDegree2 + 1)) ≤ G^[i + 9] b := hG.card_prod_le_iterate_succ (hn (by norm_num)) hTCube
    have h₂ : Nat.card (Fin 3 × Fin 2 × BivariateCoeffIndex (3 * σ.chartDegree2 + 1)) ≤ G^[i + 10] b :=
      hG.card_prod_le_iterate_succ (hG.up (hn (n := 3) le_rfl) (by omega)) h₁
    exact hG.card_prod_le_iterate_succ (hG.up (hn (n := 2) (by norm_num)) (by omega)) h₂
  have hE : Nat.card (σ.Γ × (Fin (σ.chartDegree2 + 1) × Fin (σ.chartDegree2 - 1)) × BivariateCoeffIndex (4 * σ.chartDegree2)) ≤
      G^[i + 11] b := by
    have h4 : 4 * σ.chartDegree2 ≤ G^[i + 4] b := hG.val_prod_le_add (hG.le_iterate_add_two_of_le_thousand2 (i := i + 1) (by norm_num)) hp
    have hp₁ : Nat.card (Fin (σ.chartDegree2 + 1)) ≤ G^[i + 4] b := hG.natCard_fin_le_iterate (hG.add_one_le_iterate_succ hp)
    have hp₂ : Nat.card (Fin (σ.chartDegree2 - 1)) ≤ G^[i + 4] b := hG.natCard_fin_le_iterate (hG.up (hG.scheme_sub_le_sum_pair hp) (by omega))
    have hProduct3 : Nat.card (Fin (σ.chartDegree2 + 1) × Fin (σ.chartDegree2 - 1)) ≤ G^[i + 9] b :=
      hG.up (hG.card_prod_le_iterate_succ hp₁ hp₂) (by omega)
    have hFourLe : Nat.card (BivariateCoeffIndex (4 * σ.chartDegree2)) ≤ G^[i + 9] b := hG.up (hG.card_bivariate_coeff_index_le h4) (by omega)
    have h₁ : Nat.card ((Fin (σ.chartDegree2 + 1) × Fin (σ.chartDegree2 - 1)) × BivariateCoeffIndex (4 * σ.chartDegree2)) ≤ G^[i + 10] b :=
      hG.card_prod_le_iterate_succ hProduct3 hFourLe
    exact hG.card_prod_le_iterate_succ hΓ h₁
  have hF : Nat.card (σ.Γ × BivariateCoeffIndex (4 * σ.chartDegree2 ^ 3)) ≤ G^[i + 11] b := by
    have hFourthPower : 4 * σ.chartDegree2 ^ 3 ≤ G^[i + 5] b :=
      hG.val_prod_le_add (hG.le_iterate_add_two_of_le_thousand2 (i := i + 2) (by norm_num)) (hG.twice_pow_le hp (hG.le_iterate_add_two_of_le_thousand2 (i := i + 1) (by norm_num)))
    exact hG.card_prod_le_iterate_succ hΓ (hT hFourthPower (by omega))
  have hsum : Nat.card (CoreIndexEncoding σ) ≤ G^[i + 16] b :=
    hG.natCard_sum_le_iterate (hG.up hA (by omega)) (hG.natCard_sum_le_iterate (hG.up hB (by omega)) (hG.natCard_sum_le_iterate (hG.up hC (by omega))
      (hG.natCard_sum_le_iterate (hG.up hD (by omega)) (hG.natCard_sum_le_iterate hE hF))))
  exact hG.natCard_le_iterate_of_injective encodeCoreIndex_injective hsum

end RectangleRepresentation.PolynomialSizeBound

theorem BranchSetup.PolynomialSizeBound.card_branch_index_le_iterate {σ : RectangleRepresentation} {β : BranchSetup σ} (h : β.PolynomialSizeBound (G^[i] b)) :
    Nat.card β.BranchParameterIndex ≤ G^[i + 3] b := by
  have hd : Nat.card (Fin β.d) ≤ G^[i + 2] b := hG.natCard_fin_le_iterate (hG.up h.degree (by omega))
  have hr : Nat.card (Fin β.r) ≤ G^[i] b := hG.natCard_fin_le_iterate h.values
  have hrSq : Nat.card (Fin β.r ⊕ Fin β.r × Fin β.r) ≤ G^[i + 2] b :=
    hG.natCard_sum_le_iterate (hG.up hr (by omega)) (hG.card_prod_le_iterate_succ hr hr)
  exact hG.natCard_le_iterate_of_injective encodeBranchIndex_injective (hG.natCard_sum_le_iterate hd hrSq)

namespace WeightedBasisSetup.PolynomialSizeBound
variable {s : WeightedBasisSetup} (h : s.PolynomialSizeBound (G^[i] b))
include h

theorem traceExponentCount_le_iterate : s.traceExponentCount ≤ G^[i + 5] b :=
  hG.add_one_le_iterate_succ (hG.val_prod_le_add (h.model.plane_degree_le_iterate hG) (hG.up h.branch.degree (by omega)))

theorem lineDegree_le_iterate (η : s.LineIndex) : s.lineDegree η ≤ G^[i + 1] b := by
  cases η with
  | inl c => exact hG.one_le_bound3
  | inr v => exact hG.up h.branch.degree (by omega)

theorem generatorWeight_le_iterate (c : ExtendedBasisIndex s.σ.g) : s.generatorWeight c ≤ G^[i + 5] b := by
  cases c with
  | inl k => exact index_le_iterate2 hG h.model.genus2 k.1
  | inr _ => exact Nat.zero_le _

theorem card_branch_vertex_le_iterate : Nat.card (MarkedBranchSet (Fin s.β.r)) ≤ G^[i + 3] b := by
  have hr : Nat.card (Fin s.β.r) ≤ G^[i] b := hG.natCard_fin_le_iterate h.branch.values
  exact hG.up (hG.natCard_subtype_le_iterate _ (hG.card_prod_le_iterate_succ (hG.natCard_finset_le_iterate hr) (hG.card_prod_le_iterate_succ hr hr)))
    (by omega)

theorem card_vertex_quadruple_le_iterate : Nat.card (IndexQuadruple (Fin s.β.r)) ≤ G^[i + 3] b := by
  have hr : Nat.card (Fin s.β.r) ≤ G^[i] b := hG.natCard_fin_le_iterate h.branch.values
  exact hG.card_prod_le_iterate_succ (hG.up hr (by omega)) (hG.card_prod_le_iterate_succ (hG.up hr (by omega)) (hG.card_prod_le_iterate_succ hr hr))

theorem card_line_index_le_iterate : Nat.card s.LineIndex ≤ G^[i + 4] b :=
  hG.natCard_sum_le_iterate (hG.up h.model.toImportedCharts (by omega)) (h.card_branch_vertex_le_iterate hG)

theorem card_trace_multiindex_le_iterate : Nat.card (ExtendedBasisIndex s.σ.g → Fin s.traceExponentCount) ≤ G^[i + 12] b :=
  hG.natCard_fun_le_iterate (card_extended_basis_index_le_iterate hG h.model.genus2) (hG.natCard_fin_le_iterate (hG.up (h.traceExponentCount_le_iterate hG) (by omega)))

theorem pair_power_le_iterate : s.coverExponent ≤ G^[i + 5] b :=
  hG.val_prod_le_add (hG.le_iterate_add_two_of_le_thousand2 (i := i + 2) (by norm_num))
    (hG.twice_pow_le (h.model.plane_degree_le_iterate hG) (hG.le_iterate_add_two_of_le_thousand2 (i := i + 1) (by norm_num)))

private theorem degree_sq_add_values_le_fifth_iterate : s.degreeSquaredAddRank ≤ G^[i + 5] b :=
  hG.val_add_le (hG.twice_pow_le (h.model.plane_degree_le_iterate hG) (hG.le_iterate_add_two_of_le_thousand2 (i := i + 1) (by norm_num)))
    (hG.up h.branch.values (by omega))

theorem degree_sq_add_values_le_iterate : s.degreeSquaredAddRank ≤ G^[i + 12] b := hG.up (h.degree_sq_add_values_le_fifth_iterate hG) (by omega)

theorem nodeErrorBound_le_iterate : s.nodeErrorBound ≤ G^[i + 20] b := by
  have hF : Fintype.card (ExtendedBasisIndex s.σ.g) ≤ G^[i + 11] b := by
    rw [← Nat.card_eq_fintype_card]; exact card_extended_basis_index_le_iterate hG h.model.genus2
  have hT : s.traceExponentCount ≤ G^[i + 11] b := hG.up (h.traceExponentCount_le_iterate hG) (by omega)
  have hAuxBound : 8 * s.σ.chartDegree2 + 2 ≤ G^[i + 5] b :=
    hG.val_add_le (hG.val_prod_le_add (hG.le_iterate_add_two_of_le_thousand2 (i := i + 1) (by norm_num)) (h.model.plane_degree_le_iterate hG))
      (hG.le_iterate_add_two_of_le_thousand2 (i := i + 2) (by norm_num))
  have hP : (8 * s.σ.chartDegree2 + 2) * s.degreeSquaredAddRank ≤ G^[i + 12] b :=
    hG.up (hG.val_prod_le_add hAuxBound (h.degree_sq_add_values_le_fifth_iterate hG)) (by omega)
  unfold WeightedBasisSetup.nodeErrorBound
  exact hG.up (hG.val_prod_le_add (hG.val_prod_le_add hF hT) hP) (by omega)

end WeightedBasisSetup.PolynomialSizeBound

end ArithmeticCore.FrobeniusProjectiveFiltration
