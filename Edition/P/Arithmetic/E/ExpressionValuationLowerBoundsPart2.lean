/- Reading edition
Shows that lattice expressions whose atoms satisfy level and variable conditions have
valuation bounded below by minus (3·size − 2)·ε, and derives a consequent bound from that
estimate.
-/

import P.Arithmetic.L.LiftedRuleEstimateSpecifications

namespace ArithmeticCore.E.LiftedConstraints.isWindowWeight
open AuxiliaryTheory
open AuxiliaryTheory.CoordinateModels (LatticeExpression)
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate (atomCount)

theorem psi_lower_bound_of_size : supportedPsiLowerBound := by
  intro T s m dp w ε L v x hx hw
  induction x with
  | atom a =>
    have h := L.hFlat8 v a hx.1 hx.2
    show -((3 * ((1 : ℕ) : ℝ) - 2) * ε) ≤ L.Ψ v (L.val a)
    push_cast
    linarith
  | sup x y ih ih' =>
    have hxy : x.everyAtom (fun a => FieldInequalityAt.withinBounds T m a ∧ FieldInequalityAt.supportedAtVertex T v a) ∧ y.everyAtom (fun a => FieldInequalityAt.withinBounds T m a ∧ FieldInequalityAt.supportedAtVertex T v a) := hx
    have hw' : atomCount x + atomCount y ≤ w := hw
    have hAtoms2 : (LatticeExpression.inf x y).everyAtom (FieldInequalityAt.withinBounds T m) :=
      (⟨hxy.1.mono fun _ h => h.1, hxy.2.mono fun _ h => h.1⟩ :
        x.everyAtom (FieldInequalityAt.withinBounds T m) ∧ y.everyAtom (FieldInequalityAt.withinBounds T m))
    have ht : L.Ψ v (x.eval L.val ⊓ y.eval L.val) ≤ ε := L.top v (LatticeExpression.inf x y) hAtoms2 hw'
    have hs := L.pairingNonneg v x y
    have hRel20 := L.ioNonneg x y
    have hx' := ih hxy.1 (by omega)
    have hy' := ih' hxy.2 (by omega)
    show -((3 * ((atomCount x + atomCount y : ℕ) : ℝ) - 2) * ε) ≤ L.Ψ v (x.eval L.val ⊔ y.eval L.val)
    push_cast
    linarith
  | inf x y ih ih' =>
    have hxy : x.everyAtom (fun a => FieldInequalityAt.withinBounds T m a ∧ FieldInequalityAt.supportedAtVertex T v a) ∧ y.everyAtom (fun a => FieldInequalityAt.withinBounds T m a ∧ FieldInequalityAt.supportedAtVertex T v a) := hx
    have hw' : atomCount x + atomCount y ≤ w := hw
    have hAtoms2 : (LatticeExpression.sup x y).everyAtom (FieldInequalityAt.withinBounds T m) :=
      (⟨hxy.1.mono fun _ h => h.1, hxy.2.mono fun _ h => h.1⟩ :
        x.everyAtom (FieldInequalityAt.withinBounds T m) ∧ y.everyAtom (FieldInequalityAt.withinBounds T m))
    have ht : L.Ψ v (x.eval L.val ⊔ y.eval L.val) ≤ ε := L.top v (LatticeExpression.sup x y) hAtoms2 hw'
    have hs := L.pairingNonneg v x y
    have hRel20 := L.ioNonneg x y
    have hx' := ih hxy.1 (by omega)
    have hy' := ih' hxy.2 (by omega)
    show -((3 * ((atomCount x + atomCount y : ℕ) : ℝ) - 2) * ε) ≤ L.Ψ v (x.eval L.val ⊓ y.eval L.val)
    push_cast
    linarith

theorem psi_bound_of_lower_bound : psiLowerBoundToIoUpperBound := by
  intro hT T s m dp w ε L hε v x x' hx hx' hw
  have hAtoms2 : ∀ y : LatticeExpression (FieldInequalityAt T), y.everyAtom (fun a => FieldInequalityAt.withinBounds T m a ∧ FieldInequalityAt.supportedAtVertex T v a) → y.everyAtom (FieldInequalityAt.withinBounds T m) :=
    fun y hy => hy.mono fun _ h => h.1
  have hsup : L.Ψ v (x.eval L.val ⊔ x'.eval L.val) ≤ ε :=
    L.top v (LatticeExpression.sup x x') (⟨hAtoms2 x hx, hAtoms2 x' hx'⟩ : x.everyAtom (FieldInequalityAt.withinBounds T m) ∧ x'.everyAtom (FieldInequalityAt.withinBounds T m)) hw
  have hinf : L.Ψ v (x.eval L.val ⊓ x'.eval L.val) ≤ ε :=
    L.top v (LatticeExpression.inf x x') (⟨hAtoms2 x hx, hAtoms2 x' hx'⟩ : x.everyAtom (FieldInequalityAt.withinBounds T m) ∧ x'.everyAtom (FieldInequalityAt.withinBounds T m)) hw
  have hs := L.pairingNonneg v x x'
  have h1 := hT T s m dp w ε L v x hx (by omega)
  have h2 := hT T s m dp w ε L v x' hx' (by omega)
  have hcast : ((atomCount x : ℝ) + (atomCount x' : ℝ)) * ε ≤ (w : ℝ) * ε :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hw) hε
  nlinarith

end ArithmeticCore.E.LiftedConstraints.isWindowWeight
