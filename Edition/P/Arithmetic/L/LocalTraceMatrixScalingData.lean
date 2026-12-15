/- Reading edition
Defines finite patterns for scaled trace coefficient matrices and packages local bounds on
frame values and pivot rows of left inverses across all places.
-/

module
public import P.Arithmetic.L.LineClassChartData
public import P.Arithmetic.C.CanonicalTraceTablesAndPlaceBounds

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module StatementData Polynomial IntermediateField coordinateData.V FunctionFields
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

@[ext] structure TraceMatrixPattern (s : WeightedBasisSetup) where
  infinite : Bool
  good : Bool
  lines : Set s.LineIndex
  line : Fin (weightSpaceDimension s.σ.g 4) → s.LineIndex
  to_exp_poly : Fin (weightSpaceDimension s.σ.g 4) → ExtendedBasisIndex s.σ.g → Fin s.traceExponentCount
  hIntIndicator : Fin (weightSpaceDimension s.σ.g 4) → Fin (weightSpaceDimension s.σ.g 4) → ExtendedBasisIndex s.σ.g → Fin s.traceExponentCount
  index : Fin (weightSpaceDimension s.σ.g 4) → Fin (s.nodeErrorBound + 1)
  line_family_mem_cone : ∀ l, line l ∈ lines
  indicator_eq2 : ∀ l c i, (hIntIndicator l c i : ℕ) = to_exp_poly l i + if i = s.pivotBasisIndex c then 1 else 0

namespace TraceMatrixPattern

variable {s : WeightedBasisSetup}

instance : Finite (TraceMatrixPattern s) :=
  Finite.of_injective (fun t : TraceMatrixPattern s => (t.infinite, t.good, t.lines, t.line, t.to_exp_poly, t.hIntIndicator, t.index))
    fun t t' h => by
      simp only [Prod.mk.injEq] at h
      obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := h
      exact TraceMatrixPattern.ext h₁ h₂ h₃ h₄ h₅ h₆ h₇

def infiniteIndicator (t : TraceMatrixPattern s) : ℕ := if t.infinite then 1 else 0

def scale_transfer_props {R : Type} [CommRing R] (t : TraceMatrixPattern s) (A : ℕ) (tendsto_inv_one : WeightedBasisIndex s.σ.g → R) (scale33 : R) :
    ExtendedBasisIndex s.σ.g → R
  | .inl i => if t.infinite then (if i.1.1 = 4 then tendsto_inv_one i else scale33 ^ A) else 1
  | .inr true => 1
  | .inr false => if t.good then 1 else 0

def toSelection (Λ : Set (TraceMatrixPattern s)) (A : ℕ) (pivot : Fin (weightSpaceDimension s.σ.g 4)) : LineClassSelection s Λ where
  lines f := f.1.lines
  ε f := f.1.infiniteIndicator
  epsilon_le_one_hundredth f := by unfold infiniteIndicator; split_ifs <;> simp
  A := A
  pivot := pivot
  line f := f.1.line
  line_family_mem_cone f := f.1.line_family_mem_cone
  to_exp_poly f := f.1.to_exp_poly
  hIntIndicator f := f.1.hIntIndicator
  indicator_eq2 f := f.1.indicator_eq2
  index f l := f.1.index l

end TraceMatrixPattern

namespace ChartFrameData

variable {s : WeightedBasisSetup} {d : ℕ} {la : s.σ.Γ → ExtendedGridPoint s.σ.g d} {X : Datum3 s.σ.g d}
  {e : Fin (gridDimension s.σ.g d) → X.K} (C : ChartFrameData la X e) (f : WeightedBasisIndex s.σ.g → X.K) (t : TraceMatrixPattern s)
  (sc : ExtendedBasisIndex s.σ.g → X.F)

def traceCoefficientMatrix : Matrix (Fin (weightSpaceDimension s.σ.g 4)) (Fin (weightSpaceDimension s.σ.g 4)) X.F := Matrix.of fun l a =>
  ((C.eventual_base_mem (t.line l)).tracePoly (∏ c, (sc c • C.extendedFrameValues f (t.line l) c) ^ (t.hIntIndicator l a c : ℕ))).coeff (t.index l)

variable (z : X.F) (pivot : Fin (weightSpaceDimension s.σ.g 4))

structure FinitePlaceMatrixBounds (l : HeightOneSpectrum (𝓞 X.F)) : Prop where
  finite : t.infinite = false
  mem : ∀ η ∈ t.lines, ∀ c, sc c • C.extendedFrameValues f η c ∈ (C.eventual_base_mem η).localIntegralClosure l
  inverse : ∃ N, N * C.traceCoefficientMatrix f t sc = 1 ∧ ∀ j, l.valuation X.F (z * sc (s.pivotBasisIndex pivot) * N pivot j) ≤ 1

structure InfinitePlaceMatrixBounds (v : InfinitePlace X.F) (B : ℝ) : Prop where
  infinite : t.infinite = true
  norm_le : ∀ η ∈ t.lines, ∀ c, (C.eventual_base_mem η).matrixHeight v s.nodeErrorBound (sc c • C.extendedFrameValues f η c) ≤ (s.β.r + 2) ^ s.β.r
  inverse : ∃ N, N * C.traceCoefficientMatrix f t sc = 1 ∧ ∀ j, v (z * sc (s.pivotBasisIndex pivot) * N pivot j) ≤ B

end ChartFrameData

variable {hT : ChartTreeHypotheses} {s : WeightedBasisSetup} {d : ℕ} {Ω : Type}

structure LocalTraceScalingData (V : ReducedBasisFamily hT s d Ω) (pivot : Fin (weightSpaceDimension s.σ.g 4)) (A : ℕ) (c δ : ℝ) (o : Ω) where
  q : ℕ
  U : ℕ
  t : WeightedBasisIndex s.σ.g → (V.X o).F
  initialData6 : HeightOneSpectrum (𝓞 (V.X o).F) → TraceMatrixPattern s
  parameterData : InfinitePlace (V.X o).F → TraceMatrixPattern s
  q_pos : 0 < q
  uCondition : 0 < U
  single_one_ne_zero2 : ∀ i, t i ≠ 0
  eventually_log_q_le_log_J_mul : Real.log q ≤ c * V.J o
  log_U_le : Real.log U ≤ c * V.J o
  indexCondition : ∀ i, ht (t i) ≤ c * V.J o
  globalCondition : δ * V.J o / 8 ≤ Real.log q
  archimedean_assembly_bound : ∀ (v : InfinitePlace (V.X o).F) a,
    v (t ⟨PluricanonicalIndex.four2 s.σ.g s.σ.two_le, a⟩ * (q : (V.X o).F)⁻¹ ^ 8) ≤ 2
  localCondition : ∀ l, (V.C o).FinitePlaceMatrixBounds (V.f o) (initialData6 l)
    ((initialData6 l).scale_transfer_props A (fun i => (t i)⁻¹) (q : (V.X o).F)⁻¹) U pivot l
  finalEstimate : ∀ v, (V.C o).InfinitePlaceMatrixBounds (V.f o) (parameterData v)
    ((parameterData v).scale_transfer_props A (fun i => (t i)⁻¹) (q : (V.X o).F)⁻¹) (U * (q : (V.X o).F) ^ 8) pivot v
    (Real.exp (c * (V.X o).size))

namespace LocalTraceScalingData

variable {V : ReducedBasisFamily hT s d Ω} {pivot : Fin (weightSpaceDimension s.σ.g 4)} {A : ℕ} {c δ : ℝ} {o : Ω}
  (h : LocalTraceScalingData V pivot A c δ o)

def to_classWord : Set (TraceMatrixPattern s) := Set.range h.initialData6 ∪ Set.range h.parameterData

abbrev scale_transfer_props (t : TraceMatrixPattern s) : ExtendedBasisIndex s.σ.g → (V.X o).F :=
  t.scale_transfer_props A (fun i => (h.t i)⁻¹) (h.q : (V.X o).F)⁻¹

structure IsCompatibleLineClassChart {Λ : Set (TraceMatrixPattern s)} (D : LineClassChart s Λ (V.X o).F) : Prop where
  invU : D.base.invU = (h.U : (V.X o).F)⁻¹
  scale33 : D.base.scale33 = (h.q : (V.X o).F)⁻¹
  table : ∀ f η, (D.classes.table f η).RepresentsEquationsAndTraces ((V.C o).eventual_base_mem η)
    fun i => h.scale_transfer_props f.1 i • (V.C o).extendedFrameValues (V.f o) η i
  θ : ∀ f a, D.θ f a =
    if f.1.infinite then h.t ⟨PluricanonicalIndex.four2 s.σ.g s.σ.two_le, a⟩ * (h.q : (V.X o).F)⁻¹ ^ 8 else 1
  M : ∀ f N, N * (V.C o).traceCoefficientMatrix (V.f o) f.1 (h.scale_transfer_props f.1) = 1 → ∀ j, D.M f j =
    h.U * (h.q : (V.X o).F) ^ (8 * f.1.infiniteIndicator) * h.scale_transfer_props f.1 (s.pivotBasisIndex pivot) * N pivot j

end LocalTraceScalingData

end ArithmeticCore.FrobeniusProjectiveFiltration
