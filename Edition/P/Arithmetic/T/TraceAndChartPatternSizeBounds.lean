/- Reading edition
Bounds cardinalities of trace patterns and chart-pair components and derives polynomial
size bounds for their associated selections using the growth jump.
-/

module
public import P.Arithmetic.W.WeightedBasisCombinatorialBounds
public import P.Vojta.C.ComputableGrowthJumps

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module StatementData Polynomial IntermediateField coordinateData.V FunctionFields
open ArithmeticCore.V.Vojta
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {G : ℕ → ℕ} {s : WeightedBasisSetup} {b : ℕ}

theorem TraceMatrixPattern.card_le_bound (hG : Good G) (hs : s.PolynomialSizeBound b) (Λ : Set (TraceMatrixPattern s)) :
    Nat.card Λ ≤ jump2 G b := by
  have hs₀ : s.PolynomialSizeBound (G^[0] b) := hs
  have hD : Nat.card (Fin (weightSpaceDimension s.σ.g 4)) ≤ G^[6] b :=
    hG.natCard_fin_le_iterate (weightSpaceDimension_le_iterate hG (i := 2) (hG.of_le2 2 hs.model.genus2)
        (hG.le_iterate_add_two_of_le_thousand2 (i := 0) (by norm_num)))
  have hL : Nat.card s.LineIndex ≤ G^[4] b := hs₀.card_line_index_le_iterate hG
  have hE : Nat.card (ExtendedBasisIndex s.σ.g → Fin s.traceExponentCount) ≤ G^[12] b := hs₀.card_trace_multiindex_le_iterate hG
  have hN : Nat.card (Fin (s.nodeErrorBound + 1)) ≤ G^[21] b := hG.natCard_fin_le_iterate (hG.add_one_le_iterate_succ
      (hs₀.nodeErrorBound_le_iterate hG))
  have hCardIter : Nat.card (Fin (weightSpaceDimension s.σ.g 4) → s.LineIndex) ≤ G^[7] b :=
    hG.natCard_fun_le_iterate hD (hG.up hL (by norm_num))
  have hLabelCard : Nat.card (Fin (weightSpaceDimension s.σ.g 4) → ExtendedBasisIndex s.σ.g → Fin s.traceExponentCount) ≤ G^[13] b :=
    hG.natCard_fun_le_iterate (hG.up hD (by norm_num)) hE
  have hCardBound9 : Nat.card (Fin (weightSpaceDimension s.σ.g 4) → Fin (weightSpaceDimension s.σ.g 4) →
      ExtendedBasisIndex s.σ.g → Fin s.traceExponentCount) ≤
      G^[14] b :=
    hG.natCard_fun_le_iterate (hG.up hD (by norm_num)) hLabelCard
  have hErrorCard : Nat.card (Fin (weightSpaceDimension s.σ.g 4) → Fin (s.nodeErrorBound + 1)) ≤ G^[22] b :=
    hG.natCard_fun_le_iterate (hG.up hD (by norm_num)) hN
  have hB : ∀ {j : ℕ}, Nat.card Bool ≤ G^[j + 1] b := hG.natCard_bool_le_iterate
  have hProduct11 := hG.card_prod_le_iterate_succ (hB (j := 26)) <| hG.card_prod_le_iterate_succ (hB (j := 25)) <|
    hG.card_prod_le_iterate_succ (hG.up (hG.natCard_set_le_iterate hL) (j := 25) (by norm_num)) <|
    hG.card_prod_le_iterate_succ (hG.up hCardIter (j := 24) (by norm_num)) <| hG.card_prod_le_iterate_succ
        (hG.up hLabelCard (j := 23) (by norm_num)) <|
    hG.card_prod_le_iterate_succ (hG.up hCardBound9 (j := 22) (by norm_num)) hErrorCard
  have hinj : Function.Injective
      (fun t : TraceMatrixPattern s => (t.infinite, t.good, t.lines, t.line, t.to_exp_poly, t.hIntIndicator, t.index)) := fun t t' h => by
    simp only [Prod.mk.injEq] at h
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := h
    exact TraceMatrixPattern.ext h₁ h₂ h₃ h₄ h₅ h₆ h₇
  exact hG.le_jump_of_billion_iterates (n := 28) (by norm_num) (hG.natCard_subtype_le_iterate (· ∈ Λ)
      (hG.natCard_le_iterate_of_injective hinj hProduct11))

theorem TraceMatrixPattern.selection_size_bound (hG : Good G) (hs : s.PolynomialSizeBound b) (Λ :
    Set (TraceMatrixPattern s)) {A : ℕ} (hA : A ≤ b)
    (pivot : Fin (weightSpaceDimension s.σ.g 4)) : (TraceMatrixPattern.toSelection Λ A pivot).PolynomialSizeBound (jump2 G b) := by
  have hs₀ : s.PolynomialSizeBound (G^[0] b) := hs
  exact ⟨hG.le_jump_of_billion_iterates (n := 0) (by norm_num) hA, fun f l =>
    hG.le_jump_of_billion_iterates (n := 20) (by norm_num) ((Fin.is_le (f.1.index l)).trans (hs₀.nodeErrorBound_le_iterate hG))⟩

variable {R : ℕ}

theorem ChartPairPattern.card_chart_pairs_le_jump (hG : Good G) (hs : s.PolynomialSizeBound b) (τ :
    ChartPairPattern s R) : Nat.card τ.2.1 ≤ jump2 G b :=
  hG.le_jump_of_billion_iterates (n := 1) (by norm_num)
    (hG.natCard_subtype_le_iterate (· ∈ τ.2.1) (hG.card_prod_le_iterate_succ (i :=
        0) hs.model.toImportedCharts hs.model.toImportedCharts))

theorem ChartPairPattern.card_family_le_jump (hG : Good G) (hs : s.PolynomialSizeBound b) (hR : R ≤ b) (τ : ChartPairPattern s R) :
    Nat.card τ.2.2 ≤ jump2 G b := by
  have hs₀ : s.PolynomialSizeBound (G^[0] b) := hs
  have hr : Nat.card (Fin s.β.r) ≤ G^[0] b := hG.natCard_fin_le_iterate hs.branch.values
  have hR₁ : Nat.card (Fin (R + 1)) ≤ G^[1] b := hG.natCard_fin_le_iterate (hG.add_one_le_iterate_succ (i := 0) hR)
  have hVectorCard : Nat.card (Fin s.β.r → Fin (R + 1)) ≤ G^[2] b := hG.natCard_fun_le_iterate (hG.up hr (by norm_num)) hR₁
  have hMatrixCard : Nat.card (Fin s.β.r → Fin s.β.r → Fin (R + 1)) ≤ G^[3] b :=
    hG.natCard_fun_le_iterate (hG.up hr (by norm_num)) hVectorCard
  have hDataCard : Nat.card (BranchClassPattern s.β.r R) ≤ G^[6] b :=
    hG.card_prod_le_iterate_succ (hG.natCard_bool_le_iterate (i := 4)) <|
      hG.card_prod_le_iterate_succ (hG.natCard_set_le_iterate (hs₀.card_vertex_quadruple_le_iterate hG))
          (hG.card_prod_le_iterate_succ hMatrixCard hMatrixCard)
  exact hG.le_jump_of_billion_iterates (n := 6) (by norm_num) (hG.natCard_subtype_le_iterate (· ∈ τ.2.2) hDataCard)

theorem ChartPairPattern.selection_size_bound (hG : Good G) (hs : s.PolynomialSizeBound b) (hR : R ≤ b) (τ :
    ChartPairPattern s R) {A : ℕ} (hA : A ≤ b)
    {root : Fin s.β.r} (hτ : τ.HasNondegenerateShiftChains root) : (τ.toSelection A root hτ).PolynomialSizeBound (jump2 G b) := by
  have hs₀ : s.PolynomialSizeBound (G^[0] b) := hs
  have truncatedSupportFiber : ∀ x : Fin (R + 1), (x : ℕ) ≤ jump2 G b := fun x =>
    hG.le_jump_of_billion_iterates (n := 0) (by norm_num) ((Fin.is_le x).trans hR)
  exact ⟨hG.le_jump_of_billion_iterates (n := 0) (by norm_num) hA, hG.le_jump_of_billion_iterates (n :=
      5) (by norm_num) (hs₀.pair_power_le_iterate hG),
    fun f k l => truncatedSupportFiber (f.1.2.2.1 k l), fun f k l => truncatedSupportFiber (f.1.2.2.2 k l)⟩

end ArithmeticCore.FrobeniusProjectiveFiltration
