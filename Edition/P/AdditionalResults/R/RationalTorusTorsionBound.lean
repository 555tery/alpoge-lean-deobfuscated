/- Reading edition
Proves that for any nonzero natural number N, the N-torsion subset of the rational
symplectic space modulo the integer lattice is finite with cardinality at most N^(2g).
-/

import P.AdditionalResults.G.GaloisActionOnAbelianVarietyPoints
import P.AdditionalResults.R.RationalLatticeResiduesAndCharacters
import P.AdditionalResults.C.ComputableFunctionAndPredicateRules
import P.AdditionalResults.E.EtaleIdentityChartsAndDimension

open AbelianVarietyArithmetic Hypotheses Transcendence.K Torsion5 Matrix Module
noncomputable section
namespace diagonalEqualizer.stepFiber

variable {K M L : ComplexSubfield} [NumberField K] [NumberField M] [NumberField L] {A : AbelianVariety3 K} {e : AlgNumbers →+* ℂ}
  {ε : ℚ → AlgNumbers} {g l : ℕ} {π : RatCharSpace (Fin g) →+ Hypotheses.GeometricPoint2 A} {n ι : Type} [Fintype n] [DecidableEq n]
  [Fintype ι] {W : Matrix n n ℂ} {φ : ι → RatCharSpace n →ₗ[ℚ] RatCharSpace (Fin g)}

theorem quotient_torsion_finite_and_card_le {N g : ℕ} (hNNeZero7 : N ≠ 0) : {y : RatCharSpace (Fin g) ⧸ Torsion5.intLattice (Fin g) | N • y = 0}.Finite ∧
    {y : RatCharSpace (Fin g) ⧸ Torsion5.intLattice (Fin g) | N • y = 0}.ncard ≤ N ^ (2 * g) := by
  have s : {y : RatCharSpace (Fin g) ⧸ Torsion5.intLattice (Fin g) | N • y = 0} ⊆
      Set.range fun b : LayeredIndex (Fin g) N => (hpq2 b : RatCharSpace (Fin g) ⧸ Torsion5.intLattice (Fin g)) := fun y q => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨b, k⟩ := LatticeResidues.exists_residue_mod_lattice hNNeZero7 ((QuotientAddGroup.eq_zero_iff (N • a)).1 q)
    exact ⟨b, (QuotientAddGroup.eq_iff_sub_mem.2 k).symm⟩
  refine ⟨(Set.finite_range _).subset s, (Set.ncard_le_ncard s).trans ?_⟩
  rw [← Set.image_univ]
  refine (Set.ncard_image_le).trans_eq ?_
  simp [Set.ncard_univ, two_mul, pow_add]

end diagonalEqualizer.stepFiber

end
