/- Reading edition
Extends a polynomially bounded datum family to a reduced basis family with size controlled
by six iterations of the growth jump under chart tree hypotheses.
-/

module
public import P.Arithmetic.B.BoundedRationalBasisRepresentations
public import P.Arithmetic.W.WeightedBasisCombinatorialBounds
public import P.Vojta.C.ComputableGrowthJumps
public import P.Arithmetic.R.ReducedBasesForBoundedDatumFamilies
public import P.Arithmetic.R.ReducedBasisForChartJacobian
public import P.Arithmetic.C.ChartFrameRationalExpressionBounds
public import P.Arithmetic.G.GrowthFunctionAndFamilyMembership

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module StatementData Polynomial IntermediateField coordinateData.V FunctionFields
open ArithmeticCore.V.Vojta
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {G : ℕ → ℕ} {s : WeightedBasisSetup} {d b : ℕ} {Ω : Type}

theorem BoundedDatumFamily.PolynomialSizeBound.exists_reduced_basis_family (hG : Good G) (hT : ChartTreeHypotheses) (hs : s.PolynomialSizeBound b) (hd : d ≤ b)
    {V : BoundedDatumFamily s d Ω} (hV : V.PolynomialSizeBound b) :
    ∃ W : ReducedBasisFamily hT s d Ω, W.toBoundedDatumFamily = V ∧ W.PolynomialSizeBound (jump2^[6] G b) := by
  have hbSq : b ≤ jump2^[5] G b := hG.le_iterated_jump_of_le 5 le_rfl
  have key : ∀ (k : PluricanonicalIndex s.σ.g) (o : Ω), ∃ (f : Fin (weightSpaceDimension s.σ.g k.1) → (V.X o).K)
      (lam : Fin (weightSpaceDimension s.σ.g k.1) → ℝ),
      IsReducedBasis ((V.X o).indexedComponent k.1) (((V.C o).selectedLineFrames hT).levelLattice ((V.X o).indexedComponent k.1) k.1)
        (((V.C o).selectedLineFrames hT).norm s.nodeErrorBound k.1)
        ((jump2^[5] G (jump2^[5] G b) : ℕ) * ((discr (V.X o).F).natAbs : ℝ) ^ jump2^[5] G (jump2^[5] G b)) f lam ∧
      ∀ a, (V.X o).BoundedSectionRepresentation (V.J o) (V.e o) (V.exists_bounded_coeffs_det_ne_zero s.σ.baseChart) k.1 (jump2^[5] G (jump2^[5] G b)) (f a) ∧
        0 < lam a ∧ |Real.log (lam a)| ≤ (jump2^[5] G (jump2^[5] G b) : ℕ) * V.J o := fun k o =>
    (hV.chart_frame_bounds_of_family hG hs hd o).exists_integral_basis_pair_of_bounds hG (hs.mono hbSq) hT (hd.trans hbSq) (V.weight_four_span_and_bound o)
      (V.size_le o) k
  choose f lam hf using key
  have hL : jump2^[5] G (jump2^[5] G b) ≤ jump2^[6] G b := by
    have h1 := hG.le_succ_iterate_of_le_jump_level (i := 1) (k := 5) (l := 5) (b := b)
      (x := jump2^[5] G ((jump2^[5] G)^[1] b)) le_rfl le_rfl
    rw [Function.iterate_one] at h1
    exact hG.le_next_jump_of_billion_iterates (k := 5) (n := 1 + 1) (by norm_num) h1
  generalize jump2^[5] G (jump2^[5] G b) = L at hf hL
  refine ⟨{ toBoundedDatumFamily := V
            f := fun o i => f i.1 o i.2
            lam := fun o i => lam i.1 o i.2
            transferCost := L
            patchState := (L : ℝ)
            reduced := fun o k => (hf k o).1
            bounded := fun i => bounded_section_family_of_forall fun o => ((hf i.1 o).2 i.2).1
            coeffMem2 := fun o i => ((hf i.1 o).2 i.2).2.1
            valuePos := fun o i => ((hf i.1 o).2 i.2).2.2 }, rfl, ?_⟩
  exact ⟨hV.mono (hG.le_iterated_jump_of_le 6 le_rfl), fun o i => ((hf i.1 o).2 i.2).1.mono hL, hL, Nat.cast_le.2 hL⟩

end ArithmeticCore.FrobeniusProjectiveFiltration
