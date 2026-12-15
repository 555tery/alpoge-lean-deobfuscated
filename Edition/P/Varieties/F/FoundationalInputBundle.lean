/- Reading edition
Defines a bundle of foundational inputs on local matrices, actions, filtrations, convexity
and invariants, and extracts the smaller core input bundle used later.
-/

import P.Varieties.A.AdelicSlopesAndInvariants

namespace ProjectiveVarieties2.K

structure FoundationalInputs : Prop where
  loc : Local2
  base5 : TensorActionLaws
  local2 : Local2 → SubmodularDegreeExists
  regular2 : ExistsMaximalDestabilizing
  extend : Local2 → SubmodularDegreeExists → ExistsMaximalDestabilizing → GaloisExtensionCompatibility
  minNormPoint : ConvexMinNormPoint
  hMaxDist : TensorActionLaws → ConvexMinNormPoint → LeadingTermSemistable
  diagonalBlocks : BlockSmithDecomposition
  diagonal4 : TensorActionLaws → BlockSmithDecomposition → ValuativeSemistabilityBound
  fibers : FischerPairingLaws
  invariant : TensorActionLaws → ValuativeSemistabilityBound → FischerPairingLaws → InvariantPolynomialExistence
  transfer8 : Local2 → TensorActionLaws → SubmodularDegreeExists → HeightBoundFromInvariant
  tensor : TensorActionLaws → GaloisExtensionCompatibility → LeadingTermSemistable → InvariantPolynomialExistence → HeightBoundFromInvariant → TensorSlopeBound
  split : Local2 → SubmodularDegreeExists → ExistsMaximalDestabilizing → SlopeSplittingStatement

structure SlopeInputs2 : Prop where
  loc : Local2
  base5 : TensorActionLaws
  local2 : SubmodularDegreeExists
  tensor : TensorSlopeBound
  split : SlopeSplittingStatement

theorem core_inputs_of_foundational (q : FoundationalInputs) : SlopeInputs2 :=
  have hLocal8 := q.loc
  have hBase13 := q.base5
  have hLocalData3 := q.local2 hLocal8
  have hRegular15 := q.regular2
  have hValuationExtension := q.extend hLocal8 hLocalData3 hRegular15
  have hAux1 := q.minNormPoint
  have hLipData := q.hMaxDist hBase13 hAux1
  have hAux2_2 := q.diagonalBlocks
  have hDiag3 := q.diagonal4 hBase13 hAux2_2
  have hFibers := q.fibers
  have hInvariant11 := q.invariant hBase13 hDiag3 hFibers
  have hTransfer20 := q.transfer8 hLocal8 hBase13 hLocalData3
  have hTensor := q.tensor hBase13 hValuationExtension hLipData hInvariant11 hTransfer20
  have hSplit4 := q.split hLocal8 hLocalData3 hRegular15
  ⟨hLocal8, hBase13, hLocalData3, hTensor, hSplit4⟩

end ProjectiveVarieties2.K
