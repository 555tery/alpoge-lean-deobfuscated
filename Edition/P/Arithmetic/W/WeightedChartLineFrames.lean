/- Reading edition
Constructs frames from chart coordinates and normalized branch values, computes their
field extension degrees, and selects families of lines at finite and infinite places.
-/

module
public import P.Arithmetic.W.WeightedBasisAndChartTableData
public import P.Arithmetic.F.FourCanonicalChartDescentAndCover
public import P.Arithmetic.F.FrameSystemsAndLocalNorms
public import P.Arithmetic.P.PolynomialTraceThroughPlaneModels

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module StatementData Polynomial IntermediateField coordinateData.V FunctionFields
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

abbrev gridCoefficientBound (g : ℕ) : ℕ := 8 * (8 * g - 8) ^ 4

abbrev ExtendedGridPoint (g d : ℕ) : Type := Fin 3 → Fin (gridDimension g d) → Fin (gridCoefficientBound g + 1)

def Datum3.HasReducedChartPair {g d : ℕ} (X : Datum3 g d) (e : Fin (gridDimension g d) → X.K) {l : HeightOneSpectrum (𝓞 X.F)}
    (r : GoodReductionWithPrimitiveCoord X.K X.closure2 X.L l) (la la' : ExtendedGridPoint g d) : Prop :=
  ∃ (e' : Fin (gridDimension g d) → r.functionField3) (G G' : r.derivationConstants[X][Y]),
    (∀ a, e' a = r.reduction.residueMap8 (algebraMap X.K X.L (e a / derivativeWrt X.F X.x r.coord ^ 4))) ∧
    IsSeparatingPlaneChart (((4 : ℕ) : ℤ) • differentialDivisor r.derivationConstants (r.reduction.residueMap8 (algebraMap X.K X.L r.coord)))
      (evalLinearTriple e' la) G ∧
    IsSeparatingPlaneChart (((4 : ℕ) : ℤ) • differentialDivisor r.derivationConstants (r.reduction.residueMap8 (algebraMap X.K X.L r.coord)))
      (evalLinearTriple e' la') G' ∧
    ∀ P : Place2 r.derivationConstants r.functionField3,
      (P.1 (chartX (evalLinearTriple e' la)) ≤ 1 ∧ P.1 (aeval (chartX (evalLinearTriple e' la)) (derivativeResultant2 (8 * g - 8) G)) = 1) ∨
        IsRegularChartAt (chartX (evalLinearTriple e' la')) (chartY (evalLinearTriple e' la')) G' P

variable {s : WeightedBasisSetup} {d : ℕ}

structure ChartFrameData (la : s.σ.Γ → ExtendedGridPoint s.σ.g d) (X : Datum3 s.σ.g d) (e : Fin (gridDimension s.σ.g d) → X.K) where
  G : s.σ.Γ → X.F[X][Y]
  π : X.F[X]
  a : Fin s.β.r → X.F
  pair : HeightOneSpectrum (𝓞 X.F) → s.σ.Γ × s.σ.Γ
  localCharts : ∀ c, X.IsFourCanonicalChart e (la c) (G c)
  covers : X.IsChartPairCover e (la (s.σ.base 0)) (la (s.σ.base 1)) (G (s.σ.base 0)) (G (s.σ.base 1))
  simple : ∀ P : Place2 X.closure2 X.L,
    P.ord2 (algebraMap X.K X.L (evalLinearTriple e (la s.σ.baseChart) 0)) + X.fourCanonicalDivisor P ≤ 1
  monic : MonicOfDegree s.β.d π
  two_le : 2 ≤ s.β.r
  injective : Function.Injective a
  branch : ∀ t : X.L, t = algebraMap X.K X.L (aeval (chartX (evalLinearTriple e (la s.σ.baseChart))) π) →
    ∀ P : Place2 X.closure2 X.L, P.1 (algebraMap X.K X.L (chartX (evalLinearTriple e (la s.σ.baseChart)))) ≤ 1 →
      (∀ i, P.ev t ≠ algebraMap X.F X.closure2 (a i)) → P.ord2 (t - algebraMap X.closure2 X.L (P.ev t)) = 1
  agreeOn : ∀ l (hl : l ∉ X.S), X.HasReducedChartPair e (X.place l hl) (la (pair l).1) (la (pair l).2)

private theorem Datum3.differential_change_mul_reverse {g d : ℕ} (X : Datum3 g d) {T : X.K} (hT : Transcendental X.F T) :
    derivativeWrt X.F T X.x * derivativeWrt X.F X.x T = 1 := by
  apply (algebraMap X.K X.L).injective
  have hTs := separating_of_transcendental_map X.closure2 X.L hT
  have h := derivative_chain_rule2 hTs (separating_of_transcendental_map X.closure2 X.L X.transcendental) (algebraMap X.K X.L T)
  rw [derivative_self hTs] at h
  rw [map_mul, map_one, differential_base_change X.closure2 X.L hT, differential_base_change X.closure2 X.L X.transcendental]
  exact h.symm

private theorem shift_polynomial_ne_zero {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] (r : IndexQuadruple ι → F)
    (v : MarkedBranchSet ι) : markedSetPolynomial r v ≠ 0 := by
  refine Finset.prod_ne_zero_iff.2 fun l _ => ?_
  unfold Difference.chartFactor
  split_ifs
  · exact X_sub_C_ne_zero _
  · intro h
    have h0 := congrArg (fun p => coeff p 0) h
    simp at h0

def WeightedBasisSetup.degreeSquaredAddRank (s : WeightedBasisSetup) : ℕ := s.σ.chartDegree2 ^ 2 + s.β.r

def WeightedBasisSetup.nodeErrorBound (s : WeightedBasisSetup) : ℕ :=
  Fintype.card (ExtendedBasisIndex s.σ.g) * s.traceExponentCount * ((8 * s.σ.chartDegree2 + 2) * s.degreeSquaredAddRank)

namespace ChartFrameData

variable {la : s.σ.Γ → ExtendedGridPoint s.σ.g d} {X : Datum3 s.σ.g d} {e : Fin (gridDimension s.σ.g d) → X.K} (C : ChartFrameData la X e)

abbrev chartX3 (_C : ChartFrameData la X e) (c : s.σ.Γ) : X.K := chartX (evalLinearTriple e (la c))

abbrev chartY3 (_C : ChartFrameData la X e) (c : s.σ.Γ) : X.K := chartY (evalLinearTriple e (la c))

abbrev chartDerivative2 (c : s.σ.Γ) : X.K := aevalAeval (C.chartX3 c) (C.chartY3 c) (derivative (C.G c))

def lineParameter2 : s.LineIndex → X.K
  | .inl c => C.chartX3 c
  | .inr v => (aeval (C.chartX3 s.σ.baseChart) C.π - algebraMap X.F X.K (C.a v.1.2.1)) /
      algebraMap X.F X.K (C.a v.1.2.2 - C.a v.1.2.1)

def lineMultiplier : s.LineIndex → X.K
  | .inl c => C.chartDerivative2 c ^ s.σ.chartDegree2
  | .inr v => aeval (C.lineParameter2 (.inr v)) (markedSetPolynomial (Difference.differenceRatio C.a) v)

private theorem chart_degree_pos : 0 < s.σ.chartDegree2 := by
  have := s.σ.two_le
  unfold RectangleRepresentation.chartDegree2
  omega

private theorem chart_equation_monic_degree (c : s.σ.Γ) : MonicOfDegree s.σ.chartDegree2 (C.G c) := by
  have e : (C.G c).natDegree = s.σ.chartDegree2 := (C.localCharts c).natDegree_eq3 s.σ.two_le
  refine ⟨?_, e.le⟩
  rw [← e]
  exact (C.localCharts c).plane_model.monic.coeff_natDegree

private theorem mapped_branch_difference_ne_zero (v : MarkedBranchSet (Fin s.β.r)) :
    algebraMap X.F X.K (C.a v.1.2.2 - C.a v.1.2.1) ≠ 0 :=
  (_root_.map_ne_zero _).2 (sub_ne_zero.2 (C.injective.ne v.2.1.symm))

private theorem branch_eval_eq_affine_line_eval (v : MarkedBranchSet (Fin s.β.r)) : aeval (C.chartX3 s.σ.baseChart) C.π =
    aeval (C.lineParameter2 (.inr v)) (Polynomial.C (C.a v.1.2.2 - C.a v.1.2.1) * Polynomial.X + Polynomial.C (C.a v.1.2.1)) := by
  rw [map_add, map_mul, aeval_C, aeval_C, aeval_X]
  simp only [lineParameter2]
  rw [mul_div_cancel₀ _ (C.mapped_branch_difference_ne_zero v), sub_add_cancel]

private theorem adjoin_line_eq_adjoin_branch_eval (v : MarkedBranchSet (Fin s.β.r)) :
    X.F⟮C.lineParameter2 (.inr v)⟯ = X.F⟮aeval (C.chartX3 s.σ.baseChart) C.π⟯ := by
  refine le_antisymm (adjoin_simple_le_iff.2 ?_) (adjoin_simple_le_iff.2 ?_)
  · simp only [lineParameter2]
    exact div_mem (sub_mem (mem_adjoin_simple_self _ _) (IntermediateField.algebraMap_mem _ _)) (IntermediateField.algebraMap_mem _ _)
  · rw [C.branch_eval_eq_affine_line_eval v, map_add, map_mul, aeval_C, aeval_C, aeval_X]
    exact add_mem (mul_mem (IntermediateField.algebraMap_mem _ _) (mem_adjoin_simple_self _ _)) (IntermediateField.algebraMap_mem _ _)

theorem line_coord_transcendental (η : s.LineIndex) : Transcendental X.F (C.lineParameter2 η) := by
  cases η with
  | inl c => exact (C.localCharts c).plane_model.transcendental
  | inr v =>
    have H := (C.localCharts s.σ.baseChart).plane_model.transcendental_aeval_of_monic s.β.d_pos C.monic
    rw [C.branch_eval_eq_affine_line_eval v] at H
    exact (transcendental_aeval_iff.1 H).1

theorem finrank_adjoin_line_coord (η : s.LineIndex) : finrank X.F⟮C.lineParameter2 η⟯ X.K = s.σ.chartDegree2 * s.lineDegree η := by
  cases η with
  | inl c =>
    change finrank X.F⟮C.chartX3 c⟯ X.K = s.σ.chartDegree2 * 1
    rw [mul_one, ← (C.localCharts c).plane_model.natDegree_eq]
    exact (C.localCharts c).natDegree_eq3 s.σ.two_le
  | inr v =>
    change finrank X.F⟮C.lineParameter2 (.inr v)⟯ X.K = s.σ.chartDegree2 * s.β.d
    rw [C.adjoin_line_eq_adjoin_branch_eval v]
    exact (C.localCharts s.σ.baseChart).plane_model.finrank_over_adjoin_aeval (C.chart_equation_monic_degree _) chart_degree_pos s.β.d_pos C.monic

theorem finiteDimensional_adjoin_line_coord (η : s.LineIndex) : FiniteDimensional X.F⟮C.lineParameter2 η⟯ X.K := by
  have hd : 0 < s.lineDegree η := by cases η <;> simp [WeightedBasisSetup.lineDegree, s.β.d_pos]
  exact Module.finite_of_finrank_pos (by rw [C.finrank_adjoin_line_coord]; exact Nat.mul_pos chart_degree_pos hd)

theorem line_multiplier_ne_zero (η : s.LineIndex) : C.lineMultiplier η ≠ 0 := by
  cases η with
  | inl c => exact pow_ne_zero _ (C.localCharts c).ne_zero_of_ne_zero.2.1
  | inr v => exact fun h => C.line_coord_transcendental (.inr v) ⟨_, shift_polynomial_ne_zero _ v, h⟩

theorem line_differential_reciprocal (η : s.LineIndex) :
    derivativeWrt X.F (C.lineParameter2 η) X.x ≠ 0 ∧ derivativeWrt X.F (C.lineParameter2 η) X.x * derivativeWrt X.F X.x (C.lineParameter2 η) = 1 := by
  have h := X.differential_change_mul_reverse (C.line_coord_transcendental η)
  exact ⟨left_ne_zero_of_mul_eq_one h, h⟩

def eventual_base_mem (η : s.LineIndex) : Frame X.F X.K where
  T := C.lineParameter2 η
  μ := C.lineMultiplier η * derivativeWrt X.F (C.lineParameter2 η) X.x
  transcendental := C.line_coord_transcendental η
  finite := C.finiteDimensional_adjoin_line_coord η
  hMuNe2 := mul_ne_zero (C.line_multiplier_ne_zero η) (C.line_differential_reciprocal η).1

def finitePlaceQuadruples (l : HeightOneSpectrum (𝓞 X.F)) : Set (IndexQuadruple (Fin s.β.r)) :=
  Difference.boundedRatios (FinitePlace.mk l).1 C.a 1

def infinitePlaceQuadruples (v : InfinitePlace X.F) : Set (IndexQuadruple (Fin s.β.r)) :=
  Difference.boundedRatios v.1 C.a (Fintype.card (Fin s.β.r) + 1)

def selectedBranchLines (Q : Set (IndexQuadruple (Fin s.β.r))) : Set s.LineIndex := Sum.inr '' {v | IsAdmissibleMarkedSet Q v}

theorem finite_place_shift_chain (hT : ChartTreeHypotheses) (l : HeightOneSpectrum (𝓞 X.F)) (i : Fin s.β.r) :
    Difference.ShiftChainCondition (C.finitePlaceQuadruples l) Finset.univ i := by
  have hna : IsNonarchimedean (FinitePlace.mk l).1 := fun x y => by
    simpa [FinitePlace.coe_apply] using (FinitePlace.mk l).add_le x y
  exact hT.injCase (Fin s.β.r) X.F _ C.a C.injective hna i

theorem infinite_place_shift_chain (hT : ChartTreeHypotheses) (v : InfinitePlace X.F) (i : Fin s.β.r) :
    Difference.ShiftChainCondition (C.infinitePlaceQuadruples v) Finset.univ i :=
  hT.injEval (Fin s.β.r) X.F v.1 C.a C.injective i

open Classical in
def selectedLineFrames (hT : ChartTreeHypotheses) : FrameSystem X.F X.K s.LineIndex where
  frame := C.eventual_base_mem
  initialData6 l := if l ∈ X.S then selectedBranchLines (C.finitePlaceQuadruples l) else {.inl (C.pair l).1}
  parameterData v := selectedBranchLines (C.infinitePlaceQuadruples v)
  cellNonempty l := by
    split_ifs
    · obtain ⟨v, hWitness⟩ := exists_admissible_marked_set (C.finite_place_shift_chain hT l ⟨0, by have := C.two_le; omega⟩)
        (by rw [Finset.card_univ, Fintype.card_fin]; exact C.two_le)
      exact ⟨_, v, hWitness, rfl⟩
    · exact Set.singleton_nonempty _
  vertNonempty v := by
    obtain ⟨w, hw⟩ := exists_admissible_marked_set (C.infinite_place_shift_chain hT v ⟨0, by have := C.two_le; omega⟩)
      (by rw [Finset.card_univ, Fintype.card_fin]; exact C.two_le)
    exact ⟨_, w, hw, rfl⟩

def extendedFrameValues (f : WeightedBasisIndex s.σ.g → X.K) (η : s.LineIndex) : ExtendedBasisIndex s.σ.g → X.K
  | .inl i => (C.eventual_base_mem η).triv i.1.1 (f i)
  | .inr true => C.lineMultiplier η
  | .inr false => C.chartY3 (s.lineChart η)

structure CompatibleBranchData (f : WeightedBasisIndex s.σ.g → X.K) (b : ChartBranchData s X.F) : Prop where
  valid_of_compatible_branch_data : b.Valid2
  equation2 : ∀ c, b.equation2 c = C.G c
  poly : BranchSetup.branchPolynomial b.branch = C.π
  value : b.value2 = C.a
  chartNumerator : ∀ c i, aevalAeval (C.chartX3 c) (C.chartY3 c) (b.chartNumerator c (s.basis i)) * derivativeWrt X.F X.x (C.chartX3 c) ^ i.1.1 =
    f i * C.chartDerivative2 c ^ (i.1.1 * s.σ.chartDegree2)
  chart2 : ∃ t : X.F, t ≠ 0 ∧ ∀ c c' j,
    aevalAeval (C.chartX3 c) (C.chartY3 c) (b.chartNumerator c (s.σ.s c' j)) * derivativeWrt X.F X.x (C.chartX3 c) ^ 4 =
      t • evalLinearTriple e (la c') j * C.chartDerivative2 c ^ (4 * s.σ.chartDegree2)

end ChartFrameData

end ArithmeticCore.FrobeniusProjectiveFiltration
