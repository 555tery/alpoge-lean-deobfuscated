/- Reading edition
Constructs bounded coefficient sets whose small lifts yield polynomially bounded lifts of
scaled chart tables and line class charts.
-/

module
public import P.Arithmetic.S.SmallPreimageLiftingOfChartData
public import P.Arithmetic.C.ChartTableCoefficientCardinalities

@[expose] public section

noncomputable section

open ArithmeticCore.V.Vojta Polynomial
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {S : Type} [CommRing S] {G : ℕ → ℕ} (hG : Good G) {i b : ℕ} {s : WeightedBasisSetup} {φ : Type} [Finite φ]
include hG

private theorem EquationTraceTable.PolynomialSizeBound.exists_bounded_lift {κ : Type} {N : ℕ} {t : EquationTraceTable κ N S}
    (ht : t.PolynomialSizeBound (trivialSize S) (G^[i] b)) {R : Type} [CommRing R] {ν : RingSize2 R} {ρ : R →+* S}
    (h : ν.HasSmallLifts ρ t.constraintCoeffs) : ∃ t₀ : EquationTraceTable κ N R, t₀.filtrationRingMap ρ = t ∧
        t₀.PolynomialSizeBound ν (G^[i + 5] b) := by
  choose χ hχ hχs using fun c => (h.mono fun x hx => Set.mem_union_left _ (Set.mem_iUnion.2 ⟨c, hx⟩)).exists_renaming_transport
    hG (ht.eqn c)
  choose τ hτ hTauLe5 using fun γ => (h.mono fun x hx => Set.mem_union_right _ (Set.mem_iUnion.2 ⟨γ,
      hx⟩)).exists_poly_lift_size_le_iterate
    hG (ht.trace γ)
  refine ⟨⟨χ, τ⟩, ?_, ⟨hχs, hTauLe5⟩⟩
  cases t
  simp only [EquationTraceTable.filtrationRingMap, hχ, hτ]

theorem ScaledChartTables.PolynomialSizeBound.exists_bounded_lift {t : ScaledChartTables s φ S} (ht :
    t.PolynomialSizeBound (trivialSize S) (G^[i] b))
    (hs : s.PolynomialSizeBound (G^[i] b)) (hφ : Nat.card φ ≤ G^[i] b) :
    ∃ Z : Set S, Z.encard ≤ (G^[i + 30] b : ℕ) ∧
      ∀ (R : Type) [CommRing R] (ν : RingSize2 R) (ρ : R →+* S), ν.HasSmallLifts ρ Z →
        ∃ t₀ : ScaledChartTables s φ R, t₀.filtrationRingMap ρ = t ∧ t₀.PolynomialSizeBound ν (G^[i + 5] b) := by
  refine ⟨(⋃ f, ⋃ η, (t.table f η).constraintCoeffs) ∪ ⋃ f, Set.range (t.scale f), ?_, fun R _ ν ρ h => ?_⟩
  · have hη : Nat.card s.LineIndex ≤ G^[i + 15] b := hG.up (hs.card_line_index_le_iterate hG) (by omega)
    have h1 : (⋃ f, ⋃ η, (t.table f η).constraintCoeffs).encard ≤ (G^[i + 17] b : ℕ) :=
      hG.encard_i_union_le_iterate (hG.up hφ (by omega)) fun f =>
        hG.encard_i_union_le_iterate hη fun η => (ht.table f η).constraint_coeffs_encard_le hG hs
    have h2 : (⋃ f, Set.range (t.scale f)).encard ≤ (G^[i + 17] b : ℕ) :=
      hG.encard_i_union_le_iterate (hG.up hφ (by omega)) fun f =>
        hG.encard_range_le_iterate (hG.up (card_extended_basis_index_le_iterate hG hs.model.genus2) (by omega)) _
    exact hG.encard_le_iterate_mono (hG.encard_union_le_iterate h1 h2) (by omega)
  · choose sc hScaled8 hScale31 using fun f c =>
      h.exists_preimage_size_le_iterate hG (i := i) (Set.mem_union_right _ (Set.mem_iUnion.2 ⟨f, c, rfl⟩))
    choose tb htBound5 hTable using fun f η => EquationTraceTable.PolynomialSizeBound.exists_bounded_lift hG (ht.table f η)
      (h.mono fun x hx => Set.mem_union_left _ (Set.mem_iUnion.2 ⟨f, Set.mem_iUnion.2 ⟨η, hx⟩⟩))
    refine ⟨⟨sc, tb⟩, ?_, ⟨hScale31, hTable⟩⟩
    cases t
    simp only [ScaledChartTables.filtrationRingMap, hScaled8, htBound5]

theorem LineClassChart.PolynomialSizeBound.exists_bounded_lift {t : LineClassChart s φ S} (ht :
    t.PolynomialSizeBound (trivialSize S) (G^[i] b))
    (hs : s.PolynomialSizeBound (G^[i] b)) (hφ : Nat.card φ ≤ G^[i] b) :
    ∃ Z : Set S, Z.encard ≤ (G^[i + 40] b : ℕ) ∧
      ∀ (R : Type) [CommRing R] (ν : RingSize2 R) (ρ : R →+* S), ν.HasSmallLifts ρ Z →
        ∃ t₀ : LineClassChart s φ R, t₀.filtrationRingMap ρ = t ∧ t₀.PolynomialSizeBound ν (G^[i + 5] b) := by
  obtain ⟨AlgebraicIntegers, hFamilyAux, hb⟩ := ChartBranchData.PolynomialSizeBound.exists_bounded_lift hG ht.base hs
  obtain ⟨transport2, hZc, hc⟩ := ScaledChartTables.PolynomialSizeBound.exists_bounded_lift hG ht.classes hs hφ
  refine ⟨AlgebraicIntegers ∪ transport2 ∪ (⋃ f, Set.range (t.θ f)) ∪ ⋃ f, Set.range (t.M f), ?_, fun R _ ν ρ h => ?_⟩
  · have hd : Nat.card (Fin (weightSpaceDimension s.σ.g 4)) ≤ G^[i + 31] b := hG.natCard_fin_le_iterate (hG.up
      (weightSpaceDimension_le_iterate hG (i := i + 2) (hG.up hs.model.genus2 (by omega))
          (hG.le_iterate_add_two_of_le_thousand2 (by norm_num))) (by omega))
    have hφ' : Nat.card φ ≤ G^[i + 31] b := hG.up hφ (by omega)
    have hθ : (⋃ f, Set.range (t.θ f)).encard ≤ (G^[i + 32] b : ℕ) :=
      hG.encard_i_union_le_iterate hφ' fun f => hG.encard_range_le_iterate hd _
    have hM : (⋃ f, Set.range (t.M f)).encard ≤ (G^[i + 33] b : ℕ) :=
      hG.encard_le_iterate_mono (hG.encard_i_union_le_iterate hφ' fun f => hG.encard_range_le_iterate hd _) (by omega)
    have hbc : (AlgebraicIntegers ∪ transport2 ∪ ⋃ f, Set.range (t.θ f)).encard ≤ (G^[i + 33] b : ℕ) :=
      hG.encard_union_le_iterate (hG.encard_le_iterate_mono (hG.encard_union_le_iterate hFamilyAux hZc) (by omega)) hθ
    exact hG.encard_le_iterate_mono (hG.encard_union_le_iterate hbc hM) (by omega)
  · obtain ⟨b₀, hb₀, hbZeroSpec⟩ := hb R ν ρ (h.mono fun x hx => Or.inl (Or.inl (Or.inl hx)))
    obtain ⟨c₀, hc₀, hcZeroSpec⟩ := hc R ν ρ (h.mono fun x hx => Or.inl (Or.inl (Or.inr hx)))
    choose θ hθ hθs using fun f a =>
      h.exists_preimage_size_le_iterate hG (i := i) (Set.mem_union_left _ (Set.mem_union_right _ (Set.mem_iUnion.2 ⟨f, a, rfl⟩)))
    choose M hM hMs using fun f a =>
      h.exists_preimage_size_le_iterate hG (i := i) (Set.mem_union_right _ (Set.mem_iUnion.2 ⟨f, a, rfl⟩))
    refine ⟨⟨b₀, c₀, θ, M⟩, ?_, ⟨hbZeroSpec, hcZeroSpec, hθs, hMs⟩⟩
    cases t
    simp only [LineClassChart.filtrationRingMap, hb₀, hc₀, hθ, hM]

end ArithmeticCore.FrobeniusProjectiveFiltration
