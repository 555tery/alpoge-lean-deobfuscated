/- Reading edition
Bounds the slope of a lattice expression from below by its atom count and bounds the
pairwise error for two expressions of bounded total size.
-/

import P.ExplicitBounds.L.LatticeRealizationCertificates

noncomputable section

namespace ArithBounds.LatticeRealization
open AuxiliaryTheory
open AuxiliaryTheory.CoordinateModels (LatticeExpression InfiniteDepthScaling)
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate (atomCount)

variable {T : ArithmeticCore.RuleSystem} {s : InfiniteDepthScaling} {m : ℕ} {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ}

private theorem _root_.AuxiliaryTheory.CoordinateModels.LatticeExpression.everyAtom.prelimValid_of_everyAtom_and {v :
    Option T.V} {x : LatticeExpression (StageAtom T)}
    (hx : x.everyAtom (fun a => StageAtom.IsBounded2 T m a ∧ StageAtom.matchesSlot T v a)) :
    x.everyAtom (StageAtom.IsBounded2 T m) :=
  hx.mono fun _ h => h.1

theorem AlmostSuperadditive.slope_eval_lower_bound (L : AlmostSuperadditive T s m dp w ε) (v : Option T.V)
    (x : LatticeExpression (StageAtom T))
    (hx : x.everyAtom (fun a => StageAtom.IsBounded2 T m a ∧ StageAtom.matchesSlot T v a))
    (hw : atomCount x ≤ w) :
    -((3 * (atomCount x : ℝ) - 2) * ε) ≤ L.slope v (x.eval L.value) := by
  induction x with
  | atom a =>
    have := L.boundary3 v a hx.1 hx.2
    simp only [atomCount, LatticeExpression.eval, Nat.cast_one]
    linarith
  | sup x y ihx ihy =>
    obtain ⟨hx, hy⟩ := hx
    have hw' : atomCount x + atomCount y ≤ w := hw
    have := L.topCondition v (x ⊓ y) ⟨hx.prelimValid_of_everyAtom_and, hy.prelimValid_of_everyAtom_and⟩ hw'
    have := L.monotone2 v x y
    have := L.nonneg4 x y
    have := ihx hx (by omega)
    have := ihy hy (by omega)
    simp only [atomCount, LatticeExpression.eval, LatticeExpression.eval_inf] at *
    push_cast
    linarith
  | inf x y ihx ihy =>
    obtain ⟨hx, hy⟩ := hx
    have hw' : atomCount x + atomCount y ≤ w := hw
    have := L.topCondition v (x ⊔ y) ⟨hx.prelimValid_of_everyAtom_and, hy.prelimValid_of_everyAtom_and⟩ hw'
    have := L.monotone2 v x y
    have := L.nonneg4 x y
    have := ihx hx (by omega)
    have := ihy hy (by omega)
    simp only [atomCount, LatticeExpression.eval, LatticeExpression.eval_sup] at *
    push_cast
    linarith

theorem AlmostSuperadditive.pair_error_le_three_mul_width (L : AlmostSuperadditive T s m dp w ε) (hε : 0 ≤ ε) (v : Option T.V)
    (x x' : LatticeExpression (StageAtom T))
    (hx : x.everyAtom (fun a => StageAtom.IsBounded2 T m a ∧ StageAtom.matchesSlot T v a))
    (hx' : x'.everyAtom (fun a => StageAtom.IsBounded2 T m a ∧ StageAtom.matchesSlot T v a))
    (hw : atomCount x + atomCount x' ≤ w) :
    L.io2 (x.eval L.value) (x'.eval L.value) ≤ 3 * w * ε := by
  have hsup := L.topCondition v (x ⊔ x') ⟨hx.prelimValid_of_everyAtom_and, hx'.prelimValid_of_everyAtom_and⟩ hw
  have hinf := L.topCondition v (x ⊓ x') ⟨hx.prelimValid_of_everyAtom_and, hx'.prelimValid_of_everyAtom_and⟩ hw
  have := L.monotone2 v x x'
  have := L.slope_eval_lower_bound v x hx (by omega)
  have := L.slope_eval_lower_bound v x' hx' (by omega)
  have : ((atomCount x : ℝ) + atomCount x') * ε ≤ w * ε :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hw) hε
  simp only [LatticeExpression.eval_sup, LatticeExpression.eval_inf] at hsup hinf
  nlinarith

end ArithBounds.LatticeRealization
