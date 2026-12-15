/- Reading edition
Shows that base change preserves relative dimension, constructs equivariant transport
under a compatibility hypothesis and extends Frobenius point reductions from finite
fields.
-/

import P.NumberFields.F.FrobeniusReductionScalarRestriction
import P.Auxiliary.A.AlgebraicBaseChangeOfDimensionTheories
import P.Auxiliary.M.MeasuredSystemsOverAlgebraicExtensions

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields
open AuxiliaryTheory

theorem left_mul_matrix_map_aut {K F n : Type} [Field K] [Field F] [Algebra K F] [Fintype n] [DecidableEq n]
    (b : Module.Basis n K F) (φ : F ≃ₐ[K] F) (x : F) :
    Algebra.leftMulMatrix (b.map φ.toLinearEquiv) (φ x) = Algebra.leftMulMatrix b x := by
  ext i j
  simp [Algebra.leftMulMatrix_eq_repr_mul, ← map_mul]

variable {K K' : Type} [Field K] [Field K'] [Algebra K K']

def baseChangeOrderHom {M : FiniteRankModel.{0} K} {N : FiniteRankModel.{0} K'} (B : FiniteRankModel.BaseChange M N)
    (ι : Type) [Fintype ι] :
    M.Sub ι →o N.Sub ι :=
  ⟨B.app ι, OrderHomClass.mono _⟩

theorem base_change_rel {M : FiniteRankModel.{0} K} {N : FiniteRankModel.{0} K'} (B : FiniteRankModel.BaseChange M N)
    {ι : Type} [Fintype ι]
    (S S' : M.Sub ι) : N.rel (B.app ι S) (B.app ι S') = M.rel S S' := by
  simp only [FiniteRankModel.rel_eq_ofReal, ValuedLattice.rel, FiniteRankModel.val_eq_dim, ← InfHomClass.map_inf, B.hDimPreserved]

variable [Algebra.IsAlgebraic K K']

theorem equivariant_of_base_change (A : EquivariantModel K) {N : FiniteRankModel.{0} K'} (B : FiniteRankModel.BaseChange A.M N)
    {b : FiniteRankModel.GroupAction2 (finiteRenamingGroup CoordSlot) N}
    (hb : ∀ g S, (b.hom g).app Unit (B.app Unit S) = B.app Unit ((A.act.hom g).app Unit S)) :
    A.ModelTransportData N (baseChangeOrderHom B Unit) b where
  size2 := B.hDimPreserved Unit
  top := (B.app Unit).map_top'
  act := hb
  pair _ _ _ _ _ _ := (congrArg val ((B.app Unit).map_inf' _ _).symm).trans (B.hDimPreserved Unit _)
  power c _ κ _ _ v x a hx :=
    B.congr (fun i : κ => (A.F (c.pow (x i))).step (a i))
      (fun i => (A.F (PartitionPath.listSum2 (List.ofFn (x i)))).step (a i))
      (fun t j => A.power c t (fun i => x (j i)) (fun i => a (j i)) fun i => hx (j i)) v id

theorem base_change_map_dim_bound [Fintype K] {M : FiniteRankModel.{0} K} {N : FiniteRankModel.{0} K'} (B :
    FiniteRankModel.BaseChange M N)
    {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K') (S : M.Sub ι) :
    FiniteRankModel.size2 (M := N) ((B.app ι S).map (t.map fun x => x ^ Fintype.card K)) = FiniteRankModel.size2 (M :=
        N) ((B.app ι S).map t) := by
  obtain ⟨F, _, s, -, rfl⟩ := ScalarExtension.exists_finite_field_lift_matrix t (⊥ : IntermediateField K K')
  let φ := FiniteField.frobeniusAlgEquivOfAlgebraic K F
  let b := Module.finBasis K F
  have hs : (s.map F.val).map (fun x => x ^ Fintype.card K) = (s.map φ).map F.val := by
    ext k i
    simp [φ, FiniteField.coe_frobeniusAlgEquivOfAlgebraic]
  rw [hs]
  refine mul_left_cancel₀ (ScalarExtension.card_slotIndex b).ne' ?_
  rw [B.reg F (b.map φ.toLinearEquiv) (s.map φ) S, B.reg F b s S]
  congr 2
  ext k i
  simp only [Matrix.of_apply, Matrix.map_apply]
  rw [left_mul_matrix_map_aut]

theorem exists_frobenius_base_change [Fintype K] {A : EquivariantModel ℚ} {T : Closed2} {b : PlaceEmbedding A.M T}
    (r : FrobeniusPointReduction A b K) :
    ∃ r' : FrobeniusPointReduction A b K', ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K') (S : A.M.Sub ι),
      FiniteRankModel.size2 (M := r'.res.M) ((r'.red S).map (t.map fun x => x ^ Fintype.card K)) =
        FiniteRankModel.size2 (M := r'.res.M) ((r'.red S).map t) := by
  obtain ⟨N, ⟨B⟩⟩ := r.res.M.exists_algebraic_base_change (K' := K')
  obtain ⟨a, ha⟩ := B.exists_lifted_group_action ⟨r.res.act, r.res.hActDim⟩
  refine ⟨{ res := (equivariant_of_base_change r.res B fun g => ha g Unit).transportModel
            red := (baseChangeOrderHom B _).comp r.red
            dim_red := fun S => (B.hDimPreserved _ _).trans (r.dim_red S)
            redStep := fun x c hx => congrArg (B.app Unit) (r.redStep x c hx)
            map_renaming_eq_action := fun g ι _ S => (congrArg (B.app ι) (r.map_renaming_eq_action g ι S)).trans (ha g ι _).symm
            red_add := fun S S' => (congrArg (B.app _) (r.red_add S S')).trans (B.app_prod _ _)
            red_shift_bounds := fun t S => ?_ }, fun t S => base_change_map_dim_bound B t (r.red S)⟩
  obtain ⟨le, rel⟩ := r.red_shift_bounds t S
  have e := B.mapComm (intMatrixCast K t) (r.red S)
  rw [intMatrixCast_map_algebraMap] at e
  exact ⟨e.symm.trans_le (OrderHomClass.mono (B.app _) le),
    (congrArg (N.rel _) e.symm).trans_le ((base_change_rel B _ _).trans_le rel)⟩

end ArithmeticCore.NumberFields
