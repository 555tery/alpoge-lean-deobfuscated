/- Reading edition
Encodes chart pair selections by a pivot, chart pairs, and bounded branch patterns, then
constructs an admissible pattern under the stated smallness hypothesis.
-/

module
public import P.Arithmetic.U.UniformScalingAndDifferenceBounds
public import P.Arithmetic.I.IntegralityOfSelectiveStackElements

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module StatementData Polynomial IntermediateField coordinateData.V FunctionFields
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

abbrev BranchClassPattern (r R : ℕ) : Type :=
  Bool × Set (IndexQuadruple (Fin r)) × (Fin r → Fin r → Fin (R + 1)) × (Fin r → Fin r → Fin (R + 1))

abbrev ChartPairPattern (s : WeightedBasisSetup) (R : ℕ) : Type :=
  Fin (weightSpaceDimension s.σ.g (4 * (8 * s.σ.g - 8))) × Set (s.σ.Γ × s.σ.Γ) × Set (BranchClassPattern s.β.r R)

variable {s : WeightedBasisSetup} {R : ℕ}

def ChartPairPattern.HasNondegenerateShiftChains (τ : ChartPairPattern s R) (root : Fin s.β.r) : Prop :=
  ∀ f ∈ τ.2.2, Difference.ShiftChainCondition f.2.1 Finset.univ root ∧ ∀ q ∈ f.2.1, q.2.2.1 ≠ q.2.2.2

def ChartPairPattern.toSelection (τ : ChartPairPattern s R) (A : ℕ) (root : Fin s.β.r) (h : τ.HasNondegenerateShiftChains root) : ChartPairSelection s τ.2.1 τ.2.2 where
  lines f := ChartFrameData.selectedBranchLines f.1.2.1
  ε f := if f.1.1 then 1 else 0
  epsilon_le_one_hundredth f := by split_ifs <;> simp
  A := A
  pivot := τ.1
  first p := p.1.1
  second p := p.1.2
  power := s.coverExponent
  power_pos := by
    have := s.σ.eight_le_chartDegree
    unfold WeightedBasisSetup.coverExponent
    positivity
  vertices f := f.1.2.1
  root := root
  pairModel_property f := (h f.1 f.2).1
  ne_of_mem f := (h f.1 f.2).2
  vertexMemLines f v hWitness := ⟨v, hWitness, rfl⟩
  raise f i j := f.1.2.2.1 i j
  lower f i j := f.1.2.2.2 i j

theorem ChartFrameData.ScaleParameterBounds.exists_shift_chain_witness (hT : ChartTreeHypotheses) {d : ℕ} {la : s.σ.Γ → ExtendedGridPoint s.σ.g d} {X : Datum3 s.σ.g d}
    {e : Fin (gridDimension s.σ.g d) → X.K} {C : ChartFrameData la X e} {lam : WeightedBasisIndex s.σ.g → ℝ} {B : ℝ} {A U q : ℕ}
    (h : C.ScaleParameterBounds lam B R A U q) {a : Fin (weightSpaceDimension s.σ.g (4 * (8 * s.σ.g - 8)))}
    (ha : lam ⟨PluricanonicalIndex.fourfoldDegree s.σ.g s.σ.two_le, a⟩ ≤ Real.exp (-B)) (root : Fin s.β.r) :
    ∃ (τ : ChartPairPattern s R) (hτ : τ.HasNondegenerateShiftChains root), Nonempty (C.BranchScalingData (τ.toSelection A root hτ) lam B) := by
  classical
  have hfin : ∀ l ∈ X.S, ∃ m n : Fin s.β.r → Fin s.β.r → Fin (R + 1),
      ScaledDifferenceBounds (FinitePlace.mk l).1 (U : X.F) C.a (fun i j => m i j) fun i j => n i j := by
    intro l hl
    have hU3 : (U : X.F) ≠ 0 := Nat.cast_ne_zero.2 (by have := h.hUGe3; omega)
    exact scaled_difference_bounds_of_log_bound hT _ hU3 (h.small l hl).1 C.injective (h.small l hl).2
  have hinf : ∀ v : InfinitePlace X.F, ∃ m n : Fin s.β.r → Fin s.β.r → Fin (R + 1),
      ScaledDifferenceBounds v.1 (U : X.F)⁻¹ C.a (fun i j => m i j) fun i j => n i j := by
    intro v
    have hU : (2 : ℝ) ≤ U := by exact_mod_cast h.hUGe3
    have hvU : v.1 (U : X.F) = U := InfinitePlace.map_natCast v U
    have hw : v.1 (U : X.F)⁻¹ = (U : ℝ)⁻¹ := by rw [map_inv₀, hvU]
    have hU3 : (U : X.F)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 (by have := h.hUGe3; omega))
    refine scaled_difference_bounds_of_log_bound hT _ hU3 ?_ C.injective fun i j hij => ?_
    · rw [hw]
      exact inv_lt_one_of_one_lt₀ (by linarith)
    · rw [hw, Real.log_inv, abs_neg, abs_of_nonneg (Real.log_nonneg (by linarith : (1 : ℝ) ≤ U))]
      exact h.injective10 v i j hij
  choose nf binaryEquiv hmf using hfin
  choose m768693 hInfDist hmi using hinf
  let finiteData : ∀ l, l ∈ X.S → BranchClassPattern s.β.r R := fun l hl => (false, C.finitePlaceQuadruples l, nf l hl, binaryEquiv l hl)
  let infiniteData : InfinitePlace X.F → BranchClassPattern s.β.r R := fun v => (true, C.infinitePlaceQuadruples v, m768693 v, hInfDist v)
  let τ : ChartPairPattern s R := (a, {p | ∃ l ∉ X.S, C.pair l = p},
    {f | (∃ l, ∃ hl : l ∈ X.S, finiteData l hl = f) ∨ ∃ v, infiniteData v = f})
  have hτ : τ.HasNondegenerateShiftChains root := by
    rintro f (⟨l, hl, rfl⟩ | ⟨v, rfl⟩)
    · exact ⟨C.finite_place_shift_chain hT l root, fun q hq => hq.1⟩
    · exact ⟨C.infinite_place_shift_chain hT v root, fun q hq => hq.1⟩
  refine ⟨τ, hτ, ⟨{
    U := U
    q := q
    finiteLabel := fun l => if hl : l ∈ X.S then .inr ⟨finiteData l hl, Or.inl ⟨l, hl, rfl⟩⟩
      else .inl ⟨C.pair l, l, hl, rfl⟩
    infiniteLabel := fun v => ⟨infiniteData v, Or.inr ⟨v, rfl⟩⟩
    hUGe3 := h.hUGe3
    hqGe3 := h.hqGe3
    pow_le := h.pow_le
    lam_four_le_exp := h.lam_four_le_exp
    auxiliary_structure_of_components := h.auxiliary_structure_of_components
    hLamBound6 := ha
    good := fun l hl => ⟨⟨C.pair l, l, hl, rfl⟩, by simp [hl], rfl⟩
    used := fun p => by
      obtain ⟨l, hl, hp⟩ := p.2
      exact ⟨l, hl, hp⟩
    badLocus := fun l hl => ⟨⟨finiteData l hl, Or.inl ⟨l, hl, rfl⟩⟩, by simp [hl], rfl, rfl, hmf l hl⟩
    infinite := fun v => ⟨rfl, rfl, hmi v⟩ }⟩⟩

end ArithmeticCore.FrobeniusProjectiveFiltration
