/- Reading edition
Bounds reduction errors for joins and meets by local join defects and extends these
estimates to arbitrary lattice expressions by structural induction.
-/

module

public import P.Arithmetic.F.FiltrationStepAndDistanceEstimates
import P.Auxiliary.L.LocalHeightsAndReductionOfBoxSums

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticCore.E.Preliminaries
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm AuxiliaryTheory.CoordinateModels MetricCone ValuedLattice

private theorem val_red2 (A : ArithmeticModel) (P : Nat.Primes) (U : A.M.Sub Unit) : val (A.red P U) = val U := A.dim_red P U

private theorem val_red_sup_sub_val_sup_red_le2 (A : ArithmeticModel) (d : DegreeTheory A) (P : Nat.Primes) {U U' : A.M.Sub Unit}
    (h : A.Generated U) (h' : A.Generated U') :
    val (A.red P (U ⊔ U')) - val (A.red P U ⊔ A.red P U') ≤ A.localJoinDefect P U U' := by
  have fin := ArithmeticModel.extendedLocalDefect_ne_top P
    (d.summable (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) _ (ArithmeticModel.generated_direct_sum h h'))
  have cast : ∀ (K : Type) [CommRing K],
      intMatrixCast K (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) = Matrix.fromCols 1 1 :=
    fun K _ => by ext i (j | j) <;> simp
  obtain ⟨le, index⟩ := A.red_shift_bounds P (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (ArithmeticModel.blockSum2 U U')
  have bound := ENNReal.toReal_mono fin index
  rw [FiniteRankModel.rel_toReal_eq_dim_sub le, ← ArithmeticModel.localDefect_eq_toReal,
      ← ArithmeticModel.joinDefect_eq_localDefect] at bound
  simpa only [ArithmeticModel.blockSum2, cast, A.red_add, SubmoduleModel.Sub.map_blockSum_fromCols,
      SubmoduleModel.Sub.map_one2, FiniteRankModel.val_eq_dim] using bound

theorem reduction_sup_inf_dist_le : ReductionSupInfDistBound := by
  intro A d P U U' h h'
  have bound := val_red_sup_sub_val_sup_red_le2 A d P h h'
  rw [valDist_comm, valDist_of_le ((A.red P).mono.le_map_sup U U'), valDist_of_le ((A.red P).mono.map_inf_le U U')]
  refine ⟨bound, ?_⟩
  have above := val_sup_add_val_inf2 U U'
  have below := val_sup_add_val_inf2 (A.red P U) (A.red P U')
  simp only [val_red2] at bound below ⊢
  linarith

private theorem dist_sup_sup_le_add4 {L : Type*} [Lattice L] [ValuedLattice L] (a a' b b' : L) :
    dist2 (a ⊔ a') (b ⊔ b') ≤ dist2 a b + dist2 a' b' := by
  have right := valDist_sup_le a' b' b
  rw [sup_comm a', sup_comm b'] at right
  linarith [valDist_triangle (a ⊔ a') (b ⊔ a') (b ⊔ b'), valDist_sup_le a b a']

private theorem dist_inf_inf_le_add4 {L : Type*} [Lattice L] [ValuedLattice L] (a a' b b' : L) :
    dist2 (a ⊓ a') (b ⊓ b') ≤ dist2 a b + dist2 a' b' := by
  have right := valDist_inf_le a' b' b
  rw [inf_comm a', inf_comm b'] at right
  linarith [valDist_triangle (a ⊓ a') (b ⊓ a') (b ⊓ b'), valDist_inf_le a b a']

private theorem generated_eval_of_every_atom (A : ArithmeticModel) {α : Type} (f : α → A.M.Sub Unit) (x : LatticeExpression α)
    (hx : x.everyAtom (fun a => A.Generated (f a))) : A.Generated (x.eval f) := by
  induction x with
  | atom a => exact hx
  | sup x y ih ih' => exact ArithmeticModel.generated_sup (ih hx.1) (ih' hx.2)
  | inf x y ih ih' => exact ArithmeticModel.generated_inf (ih hx.1) (ih' hx.2)

theorem eval_reduction_bound_of_sup_inf : evalReductionFromSupInf := by
  intro hR1 A d P α f V x hx
  induction x with
  | atom a =>
    show dist2 (A.red P (f a)) (V a) ≤ dist2 (A.red P (f a)) (V a) + 0
    linarith
  | sup x y ih ih' =>
    have e := hR1 A d P (x.eval f) (y.eval f) (generated_eval_of_every_atom A f x hx.1) (generated_eval_of_every_atom A f y hx.2)
    have t := valDist_triangle (A.red P (x.eval f ⊔ y.eval f)) (A.red P (x.eval f) ⊔ A.red P (y.eval f))
      (x.eval V ⊔ y.eval V)
    have s := dist_sup_sup_le_add4 (A.red P (x.eval f)) (A.red P (y.eval f)) (x.eval V) (y.eval V)
    have one_le_I_two := ih hx.1
    have alpha_add_three_le_two_pow_I_two := ih' hx.2
    show dist2 (A.red P (x.eval f ⊔ y.eval f)) (x.eval V ⊔ y.eval V) ≤
      (atomSum2 (fun a => dist2 (A.red P (f a)) (V a)) x + atomSum2 (fun a => dist2 (A.red P (f a)) (V a)) y) +
      (evalDefect A P f x + evalDefect A P f y + A.localJoinDefect P (x.eval f) (y.eval f))
    linarith [e.1]
  | inf x y ih ih' =>
    have e := hR1 A d P (x.eval f) (y.eval f) (generated_eval_of_every_atom A f x hx.1) (generated_eval_of_every_atom A f y hx.2)
    have t := valDist_triangle (A.red P (x.eval f ⊓ y.eval f)) (A.red P (x.eval f) ⊓ A.red P (y.eval f))
      (x.eval V ⊓ y.eval V)
    have s := dist_inf_inf_le_add4 (A.red P (x.eval f)) (A.red P (y.eval f)) (x.eval V) (y.eval V)
    have one_le_I_two := ih hx.1
    have alpha_add_three_le_two_pow_I_two := ih' hx.2
    show dist2 (A.red P (x.eval f ⊓ y.eval f)) (x.eval V ⊓ y.eval V) ≤
      (atomSum2 (fun a => dist2 (A.red P (f a)) (V a)) x + atomSum2 (fun a => dist2 (A.red P (f a)) (V a)) y) +
      (evalDefect A P f x + evalDefect A P f y + A.localJoinDefect P (x.eval f) (y.eval f))
    linarith [e.2]

end ArithmeticCore.E.Preliminaries
