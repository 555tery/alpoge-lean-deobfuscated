/- Reading edition
Assembles nondegeneracy, root bounds, subsequence splitting and modular periodicity
hypotheses into effective bounds for zeros of integer linear recurrences. Also transfers
computability of the parameter functions to the resulting bounds.
-/

module
public import P.Roth.S.SkolemProblemSpecifications

@[expose] public section

namespace ArithmeticCore.Roth2.Subspace2

theorem recurrence_bound_of_hypotheses (hPullZero : ExpPolySumUniquenessSpec)
    (hPullAux : PolyExpRecurrenceSolutionSpec) (hMain6 : RecSeqCharAndUniquenessSpec) (hRoot : CharRootIntegralHouseBoundSpec)
    (hEval18 : ExpPolyInterpolationFromUnique) (hEvalConv : RecSeqExpPolyReprReduction) (hEvalAux22 : IntRootHouseBoundSpec)
    (hBetaPowLe2 : FormHeightLeLogHouseSpec) (hSplit4 : ExpPolyNondegenSubseqSpec) (hDerivedCondition : ExpPolyResidueCollapseReduction)
    (hInitialStep3 : LastNonzeroZerosPeriodicReduction) (hAddStep : RecSeqTrailingZeroShiftSpec) (hFixedPt : SkolemPeriodicZeroBoundReduction)
    (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) : SkolemPeriodicBoundFromAux A C := fun hA hC =>
  hFixedPt A C hAddStep <| hInitialStep3 A C (hEvalConv hPullAux hMain6 hRoot (hEval18 hPullZero)) <|
    hDerivedCondition A C hEvalAux22 hBetaPowLe2 hSplit4 hA hC

theorem recurrence_bound_with_modular (hPullZero : ExpPolySumUniquenessSpec)
    (hPullAux : PolyExpRecurrenceSolutionSpec) (hMain6 : RecSeqCharAndUniquenessSpec) (hRoot : CharRootIntegralHouseBoundSpec)
    (hEval18 : ExpPolyInterpolationFromUnique) (hEvalConv : RecSeqExpPolyReprReduction) (hEvalAux22 : IntRootHouseBoundSpec)
    (hBetaPowLe2 : FormHeightLeLogHouseSpec) (hSplit4 : ExpPolyNondegenSubseqSpec) (hDerivedCondition : ExpPolyResidueCollapseReduction)
    (hInitialStep3 : LastNonzeroZerosPeriodicReduction) (hAddStep : RecSeqTrailingZeroShiftSpec) (hFixedPt : SkolemPeriodicZeroBoundReduction)
    (hModular : SkolemBoundOfPeriodicZerosSpec) (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) :
    SkolemBoundFromAux A C := fun hA hC =>
  hModular _ _ (recurrence_bound_of_hypotheses hPullZero hPullAux hMain6 hRoot hEval18 hEvalConv
    hEvalAux22 hBetaPowLe2 hSplit4 hDerivedCondition hInitialStep3 hAddStep hFixedPt A C hA hC)

private theorem computable_curry_three {A : ℕ × ℕ × ℕ → ℕ} (hA : Computable A) :
    Computable fun q : ℕ × ℕ × ℕ => (fun n e d => A (n, e, d)) q.1 q.2.1 q.2.2 :=
  hA.of_eq fun _ => rfl

private theorem computable_curry_two {C : ℕ × ℕ → ℕ} (hC : Computable C) :
    Computable fun q : ℕ × ℕ => (fun n d => C (n, d)) q.1 q.2 :=
  hC.of_eq fun _ => rfl

theorem recurrence_bound_computable (hPullZero : ExpPolySumUniquenessSpec)
    (hPullAux : PolyExpRecurrenceSolutionSpec) (hMain6 : RecSeqCharAndUniquenessSpec) (hRoot : CharRootIntegralHouseBoundSpec)
    (hEval18 : ExpPolyInterpolationFromUnique) (hEvalConv : RecSeqExpPolyReprReduction) (hEvalAux22 : IntRootHouseBoundSpec)
    (hBetaPowLe2 : FormHeightLeLogHouseSpec) (hSplit4 : ExpPolyNondegenSubseqSpec) (hDerivedCondition : ExpPolyResidueCollapseReduction)
    (hInitialStep3 : LastNonzeroZerosPeriodicReduction) (hAddStep : RecSeqTrailingZeroShiftSpec) (hFixedPt : SkolemPeriodicZeroBoundReduction)
    (hModular : SkolemBoundOfPeriodicZerosSpec) (hComp : SkolemBoundsComputableSpec) : SkolemBoundExistsFromAux := by
  rintro ⟨A, hCeilBound3, hA⟩ ⟨C, hCAux, hC⟩
  exact ⟨zeroSearchCutoff (fun n e d => A (n, e, d)) (fun n d => C (n, d)),
    (hComp (fun n e d => A (n, e, d)) (fun n d => C (n, d))
      (computable_curry_three hCeilBound3) (computable_curry_two hCAux)).2.2,
    recurrence_bound_with_modular hPullZero hPullAux hMain6 hRoot hEval18 hEvalConv hEvalAux22 hBetaPowLe2 hSplit4
      hDerivedCondition hInitialStep3 hAddStep hFixedPt hModular _ _ hA hC⟩

theorem recurrence_effective_with_heights (hPullZero : ExpPolySumUniquenessSpec)
    (hPullAux : PolyExpRecurrenceSolutionSpec) (hMain6 : RecSeqCharAndUniquenessSpec) (hRoot : CharRootIntegralHouseBoundSpec)
    (hEval18 : ExpPolyInterpolationFromUnique) (hEvalConv : RecSeqExpPolyReprReduction) (hEvalAux22 : IntRootHouseBoundSpec)
    (hBetaPowLe2 : FormHeightLeLogHouseSpec) (hSplit4 : ExpPolyNondegenSubseqSpec) (hDerivedCondition : ExpPolyResidueCollapseReduction)
    (hInitialStep3 : LastNonzeroZerosPeriodicReduction) (hAddStep : RecSeqTrailingZeroShiftSpec) (hFixedPt : SkolemPeriodicZeroBoundReduction)
    (hModular : SkolemBoundOfPeriodicZerosSpec) (hComp : SkolemBoundsComputableSpec)
    (listHeight2 : RecSeqListComputableSpec) (hHeightAux26 : SkolemDecidableOfBoundSpec) : SkolemDecidableFromAux :=
  fun hA hC => by
    obtain ⟨B, hBc, hB⟩ := recurrence_bound_computable hPullZero hPullAux hMain6 hRoot hEval18 hEvalConv
      hEvalAux22 hBetaPowLe2 hSplit4 hDerivedCondition hInitialStep3 hAddStep hFixedPt hModular hComp hA hC
    exact hHeightAux26 listHeight2 B hBc hB

theorem recurrence_effective_with_columns (hPullZero : ExpPolySumUniquenessSpec)
    (hPullAux : PolyExpRecurrenceSolutionSpec) (hMain6 : RecSeqCharAndUniquenessSpec) (hRoot : CharRootIntegralHouseBoundSpec)
    (hEval18 : ExpPolyInterpolationFromUnique) (hEvalConv : RecSeqExpPolyReprReduction) (hEvalAux22 : IntRootHouseBoundSpec)
    (hBetaPowLe2 : FormHeightLeLogHouseSpec) (hSplit4 : ExpPolyNondegenSubseqSpec) (hDerivedCondition : ExpPolyResidueCollapseReduction)
    (hInitialStep3 : LastNonzeroZerosPeriodicReduction) (hAddStep : RecSeqTrailingZeroShiftSpec) (hFixedPt : SkolemPeriodicZeroBoundReduction)
    (hComp : SkolemBoundsComputableSpec) (listHeight2 : RecSeqListComputableSpec)
    (hInitialColumn : SkolemZeroSetOfPeriodicSpec) : SkolemZeroSetFromAux := by
  rintro ⟨A, hCeilBound3, hA⟩ ⟨C, hCAux, hC⟩
  have hc := hComp (fun n e d => A (n, e, d)) (fun n d => C (n, d))
      (computable_curry_three hCeilBound3) (computable_curry_two hCAux)
  exact hInitialColumn listHeight2 _ _ hc.1 hc.2.1
    (recurrence_bound_of_hypotheses hPullZero hPullAux hMain6 hRoot hEval18 hEvalConv hEvalAux22
      hBetaPowLe2 hSplit4 hDerivedCondition hInitialStep3 hAddStep hFixedPt _ _ hA hC)

end ArithmeticCore.Roth2.Subspace2
