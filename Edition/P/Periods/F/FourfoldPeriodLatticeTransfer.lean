/- Reading edition
Defines the fourfold block diagonal period matrix and a computable transfer condition
relating lattice properties to representatives of its period lattice.
-/

import P.Periods.E.EndomorphismRingsAndPeriodLattices

namespace PeriodLatticeRealization

open Matrix

def fourBlockIndexEquiv (h : ℕ) : Fin (h * 4) ≃ Σ _ : Fin 4, Fin h :=
  finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans (Equiv.sigmaEquivProd _ _).symm)

def fourfoldBlockDiagonal {h : ℕ} (Ω : Matrix (Fin h) (Fin h) ℂ) : Matrix (Fin (h * 4)) (Fin (h * 4)) ℂ :=
  (blockDiagonal' fun _ : Fin 4 => Ω).submatrix (fourBlockIndexEquiv h) (fourBlockIndexEquiv h)

def EffectiveFourfoldLatticeTransfer : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ n, HoldsForBoundedPeriodLattices n fun {g} Λ =>
  ∃ Ω : Matrix (Fin (8 * g)) _ ℂ, IsSiegelLatticeEmbedding Λ Ω ∧ ∀ P : ∀ {g}, AddSubgroup (Fin g → ℂ) → Prop,
    HoldsForBoundedPeriodLattices (H n) P → ∃ Λ', P Λ' ∧ ComplexLinearlyEquivalent Λ' (periodLattice3 (fourfoldBlockDiagonal Ω))

end PeriodLatticeRealization
