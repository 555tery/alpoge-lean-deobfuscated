/- Reading edition
Bounds reduction errors for joins and meets, propagates them through lattice expressions
by induction and controls the resulting distance outside a bounded exceptional set.
-/

import P.ExplicitBounds.E.ExceptionalPrimesForLatticeDefects

open scoped NNReal BigOperators

noncomputable section

namespace ArithBounds.LatticeReductionBounds
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm AuxiliaryTheory.CoordinateModels MetricCone ValuedLattice

private theorem val_reduction_eq (A : ArithmeticModel) (P : Nat.Primes) (U : A.M.Sub Unit) :
    val (A.red P U) = val U :=
  A.dim_red P U

private theorem val_red_sup_sub_val_sup_red_le (A : ArithmeticModel) (d : DegreeTheory A) (P : Nat.Primes)
    {U U' : A.M.Sub Unit} (h : A.Generated U) (h' : A.Generated U') :
    val (A.red P (U ⊔ U')) - val (A.red P U ⊔ A.red P U') ≤ A.localJoinDefect P U U' := by
  have fin := ArithmeticModel.extendedLocalDefect_ne_top P
    (d.summable (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) _ (ArithmeticModel.generated_direct_sum h h'))
  have cast : ∀ (K : Type) [CommRing K],
      intMatrixCast K (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) =
        Matrix.fromCols 1 1 :=
    fun K _ => by ext i (j | j) <;> simp
  obtain ⟨le, index⟩ := A.red_shift_bounds P (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (ArithmeticModel.blockSum2 U U')
  have bound := ENNReal.toReal_mono fin index
  rw [FiniteRankModel.rel_toReal_eq_dim_sub le, ← ArithmeticModel.localDefect_eq_toReal,
      ← ArithmeticModel.joinDefect_eq_localDefect] at bound
  simpa only [ArithmeticModel.blockSum2, cast, A.red_add, SubmoduleModel.Sub.map_blockSum_fromCols, SubmoduleModel.Sub.map_one2,
    FiniteRankModel.val_eq_dim] using bound

theorem reduction_join_meet_bounds : ReductionJoinMeetBounds := by
  intro A d P U U' h h'
  have bound := val_red_sup_sub_val_sup_red_le A d P h h'
  rw [valDist_comm, valDist_of_le ((A.red P).mono.le_map_sup U U'),
    valDist_of_le ((A.red P).mono.map_inf_le U U')]
  have := val_sup_add_val_inf2 U U'
  have := val_sup_add_val_inf2 (A.red P U) (A.red P U')
  simp only [val_reduction_eq] at *
  constructor <;> linarith

private theorem dist_sup_sup_le_add {L : Type*} [Lattice L] [ValuedLattice L] (a a' b b' : L) :
    dist2 (a ⊔ a') (b ⊔ b') ≤ dist2 a b + dist2 a' b' := by
  have := valDist_sup_le a' b' b
  rw [sup_comm a', sup_comm b'] at this
  linarith [valDist_triangle (a ⊔ a') (b ⊔ a') (b ⊔ b'), valDist_sup_le a b a']

private theorem dist_inf_inf_le_add {L : Type*} [Lattice L] [ValuedLattice L] (a a' b b' : L) :
    dist2 (a ⊓ a') (b ⊓ b') ≤ dist2 a b + dist2 a' b' := by
  have := valDist_inf_le a' b' b
  rw [inf_comm a', inf_comm b'] at this
  linarith [valDist_triangle (a ⊓ a') (b ⊓ a') (b ⊓ b'), valDist_inf_le a b a']

private theorem generated_eval_of_every_atom (A : ArithmeticModel) {α : Type} (f : α → A.M.Sub Unit) (x : LatticeExpression α)
    (hx : x.everyAtom fun a => A.Generated (f a)) : A.Generated (x.eval f) := by
  induction x with
  | atom a => exact hx
  | sup x y ihx ihy => exact ArithmeticModel.generated_sup (ihx hx.1) (ihy hx.2)
  | inf x y ihx ihy => exact ArithmeticModel.generated_inf (ihx hx.1) (ihy hx.2)

theorem expression_reduction_bound : ExpressionReductionBound := by
  intro A d P α f V x hx
  induction x with
  | atom a => simp [LatticeExpression.eval, atomSum, expressionDefect]
  | sup x y ihx ihy =>
    have e := (reduction_join_meet_bounds A d P _ _ (generated_eval_of_every_atom A f x hx.1) (generated_eval_of_every_atom A f y hx.2)).1
    simp only [LatticeExpression.eval, atomSum, expressionDefect]
    linarith [ihx hx.1, ihy hx.2, dist_sup_sup_le_add (A.red P (x.eval f)) (A.red P (y.eval f))
      (x.eval V) (y.eval V), valDist_triangle (A.red P (x.eval f ⊔ y.eval f))
      (A.red P (x.eval f) ⊔ A.red P (y.eval f)) (x.eval V ⊔ y.eval V)]
  | inf x y ihx ihy =>
    have e := (reduction_join_meet_bounds A d P _ _ (generated_eval_of_every_atom A f x hx.1) (generated_eval_of_every_atom A f y hx.2)).2
    simp only [LatticeExpression.eval, atomSum, expressionDefect]
    linarith [ihx hx.1, ihy hx.2, dist_inf_inf_le_add (A.red P (x.eval f)) (A.red P (y.eval f))
      (x.eval V) (y.eval V), valDist_triangle (A.red P (x.eval f ⊓ y.eval f))
      (A.red P (x.eval f) ⊓ A.red P (y.eval f)) (x.eval V ⊓ y.eval V)]

theorem expression_reduction_prime_bound : ExpressionReductionPrimeBound := by
  intro A d α f D η x hx hη
  obtain ⟨B, hB, hP⟩ := expression_defect_prime_bound A d α f D η x hx hη
  exact ⟨B, hB, fun P hP2 V => (expression_reduction_bound A d P α f V x (hx.mono fun _ h => h.1)).trans
    (add_le_add le_rfl (hP P hP2))⟩

end ArithBounds.LatticeReductionBounds
