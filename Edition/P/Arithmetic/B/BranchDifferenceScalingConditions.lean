/- Reading edition
Defines rescaled branch differences and packages absolute value bounds, place assignments,
and compatibility conditions for scaled frame tables and branch data.
-/

module
public import P.Arithmetic.C.ChartPairArithmeticTables
public import P.Arithmetic.C.CanonicalTraceTablesAndPlaceBounds

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module StatementData Polynomial IntermediateField coordinateData.V FunctionFields
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

def rescaleByPowers {F : Type} [Field F] (x u : F) (m n : ℕ) : F := x * u ^ m / u ^ n

def ScaledDifferenceBounds {F ι : Type} [Field F] (w : AbsoluteValue F ℝ) (u : F) (a : ι → F) (m n : ι → ι → ℕ) : Prop :=
  ∀ i j, i ≠ j → w (rescaleByPowers (a j - a i) u (m i j) (n i j)) ≤ 1 ∧
    w (u / rescaleByPowers (a j - a i) u (m i j) (n i j)) ≤ 1

variable {s : WeightedBasisSetup} {d : ℕ} {la : s.σ.Γ → ExtendedGridPoint s.σ.g d} {X : Datum3 s.σ.g d}
  {e : Fin (gridDimension s.σ.g d) → X.K} {ψ φ : Type}

open Classical in
def ChartPairSelection.scale_transfer_props (c : ChartPairSelection s ψ φ) {R : Type} [CommRing R] (q scale33 : R) (f : φ) : ExtendedBasisIndex s.σ.g → R
  | .inl i => if i = c.pivotIndex2 then q ^ (8 * (8 * s.σ.g - 8) * c.ε f) else scale33 ^ (c.A * c.ε f)
  | .inr true => 1
  | .inr false => 0

def WeightedBasisSetup.frameScalingBound (s : WeightedBasisSetup) : ℝ :=
  lagrangeCoeffConstant s.nodeErrorBound * 2 ^ (s.σ.chartDegree2 * s.β.d) *
    (((s.β.r : ℝ) + 2) ^ s.β.r) ^ (s.σ.chartDegree2 * s.β.d + Fintype.card (ExtendedBasisIndex s.σ.g) * s.traceExponentCount) + (s.β.r + 2)

namespace ChartFrameData

variable (C : ChartFrameData la X e)

structure ScaleParameterBounds (lam : WeightedBasisIndex s.σ.g → ℝ) (B : ℝ) (R A U q : ℕ) : Prop where
  hUGe3 : 2 ≤ U
  hqGe3 : 2 ≤ q
  small : ∀ l ∈ X.S, FinitePlace.mk l (U : X.F) < 1 ∧ ∀ i j, i ≠ j →
    |Real.log (FinitePlace.mk l (C.a j - C.a i))| ≤ R * |Real.log (FinitePlace.mk l (U : X.F))|
  injective10 : ∀ (v : InfinitePlace X.F) i j, i ≠ j → |Real.log (v (C.a j - C.a i))| ≤ R * Real.log U
  pow_le : (q : ℝ) ^ (8 * (8 * s.σ.g - 8)) ≤ Real.exp B
  lam_four_le_exp : ∀ i, lam i ≤ (q : ℝ) ^ A
  auxiliary_structure_of_components : B / (32 * (8 * s.σ.g - 8 : ℕ)) ≤ Real.log q - 2 * Real.log U

structure BranchScalingData (c : ChartPairSelection s ψ φ) (lam : WeightedBasisIndex s.σ.g → ℝ) (B : ℝ) where
  U : ℕ
  q : ℕ
  finiteLabel : HeightOneSpectrum (𝓞 X.F) → ψ ⊕ φ
  infiniteLabel : InfinitePlace X.F → φ
  hUGe3 : 2 ≤ U
  hqGe3 : 2 ≤ q
  pow_le : (q : ℝ) ^ (8 * (8 * s.σ.g - 8)) ≤ Real.exp B
  lam_four_le_exp : ∀ i, lam i ≤ (q : ℝ) ^ c.A
  auxiliary_structure_of_components : B / (32 * (8 * s.σ.g - 8 : ℕ)) ≤ Real.log q - 2 * Real.log U
  hLamBound6 : lam c.pivotIndex2 ≤ Real.exp (-B)
  good : ∀ l ∉ X.S, ∃ p, finiteLabel l = .inl p ∧ C.pair l = (c.first p, c.second p)
  used : ∀ p, ∃ l ∉ X.S, C.pair l = (c.first p, c.second p)
  badLocus : ∀ l ∈ X.S, ∃ f, finiteLabel l = .inr f ∧ c.ε f = 0 ∧ c.vertices f = C.finitePlaceQuadruples l ∧
    ScaledDifferenceBounds (FinitePlace.mk l).1 (U : X.F) C.a (c.raise f) (c.lower f)
  infinite : ∀ v, c.ε (infiniteLabel v) = 1 ∧ c.vertices (infiniteLabel v) = C.infinitePlaceQuadruples v ∧
    ScaledDifferenceBounds v.1 (U : X.F)⁻¹ C.a (c.raise (infiniteLabel v)) (c.lower (infiniteLabel v))

structure CompatibleScaledChartData (c : ChartPairSelection s ψ φ) (f : WeightedBasisIndex s.σ.g → X.K) (U q : ℕ) (t : ChartPairTables s ψ φ X.F) : Prop where
  isProjective : C.CompatibleBranchData f t.base
  U_eq : t.base.U = U
  baseInvU : t.base.invU = (U : X.F)⁻¹
  mk_eq_of_eventuallyEq : t.base.q = q
  baseInvQ : t.base.scale33 = (q : X.F)⁻¹
  canonical : ∀ i η, (t.classes.table i η).RepresentsEquationsAndTraces (C.eventual_base_mem η)
    fun j => c.scale_transfer_props (q : X.F) (q : X.F)⁻¹ i j • C.extendedFrameValues f η j
  multiplicity_slice_apply : ∀ i j k, t.part i j k = rescaleByPowers (C.a k - C.a j) (t.small c i) (c.raise i j k) (c.lower i j k)
  ratioEq : ∀ i j k, t.complement2 i j k = t.small c i / t.part i j k
  pair : ∀ p, ∀ l ∉ X.S, C.pair l = (c.first p, c.second p) → ∀ z ∈ t.selectiveStack c (.inl p), FinitePlace.mk l z ≤ 1

end ChartFrameData

end ArithmeticCore.FrobeniusProjectiveFiltration
