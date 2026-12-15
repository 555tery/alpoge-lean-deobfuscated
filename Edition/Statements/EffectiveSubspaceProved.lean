/- Reading edition
Check the norms and heights before identifying the public statement with the theorem about
frames.
-/

import Statements.EffectiveSubspace
import P.ExplicitBounds.E.ExplicitSubspaceHeightConclusion

theorem EffectiveSubspaceProof.definitions_eq :
    @EffectiveSubspace.Arithmetic.Roth.Subspace.infiniteNorm = @_root_.ArithmeticCore.Roth2.Subspace2.infiniteNorm2 ∧
    @EffectiveSubspace.Arithmetic.Roth.Subspace.finiteNorm = @_root_.ArithmeticCore.Roth2.Subspace2.finiteNorm2 ∧
    @EffectiveSubspace.Arithmetic.Roth.Subspace.relativeLogHeight = @_root_.ArithmeticCore.Roth2.Subspace2.relativeLogHeight2 ∧
    @EffectiveSubspace.Arithmetic.Roth.Subspace.affineHeight = @_root_.ArithmeticCore.Roth2.Subspace2.affineHeight2 ∧
    @EffectiveSubspace.Arithmetic.Roth.Subspace.formHeight = @_root_.ArithmeticCore.Roth2.Subspace2.formHeight2 ∧
    @EffectiveSubspace.Arithmetic.Roth.Subspace.listHeight = @_root_.ArithmeticCore.Roth2.Subspace2.listHeight2 ∧
    @EffectiveSubspace.Arithmetic.Roth.Subspace.leftHandSide = @_root_.ArithmeticCore.Roth2.Subspace2.lhs ∧
    @EffectiveSubspace.Arithmetic.Roth.Subspace.Frames = @_root_.ArithmeticCore.Roth2.Subspace2.PlacewiseLinearIndependent ∧
    @EffectiveSubspace.Arithmetic.Roth.Subspace.singleBound = @_root_.ArithmeticCore.Roth2.Subspace2.subspaceHeightThresholdFactor :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem EffectiveSubspaceProof.target_matches :
    EffectiveSubspace.Statement = (type_of% @ArithBounds.SubspaceTheorem2.effective_subspace_annihilator) :=
  rfl

theorem EffectiveSubspaceProof.published_result : EffectiveSubspace.Statement :=
  @ArithBounds.SubspaceTheorem2.effective_subspace_annihilator
