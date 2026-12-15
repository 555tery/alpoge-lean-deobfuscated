/- Reading edition
Identifies coordinate copying with polynomial renaming and shows that copying preserves
weight bounds while Frobenius lifts have weight bounded by total degree.
-/

import P.Arithmetic.S.StageCopyCoordinateEmbeddings
import P.CoordinateModels.R.ReindexingAndWeightFiltrations
import P.CoordinateModels.P.PolynomialSubstitutionWeightBounds
import P.CoordinateModels.F.FrobeniusDescentForWittPolynomials

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.ConstantTuple2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

section Weighted2
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s : ℕ} {p : ℕ} [Fact p.Prime]

omit [Fintype ι] [Fintype κ] [Fintype φ] in
theorem copyIndex_eq_rename :
    copyIndex (κ := κ) (φ := φ) (s := s) p n =
      rename (SevenSlotEmbedding.mapCoordIndex (depPrime := fun _ : ι => n) (dep := coordinateDepth ι κ φ n s) (fun l => Sum.inl l)
        (fun _ => rfl)) := rfl

theorem copy_index_mem_weight_le {γ : ℝ} {Q : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n)} (hQ : Q ∈ weightAtMost p _ _ 1 γ) :
    copyIndex (κ := κ) (φ := φ) (s := s) p n Q ∈ weightAtMost p (coordinateDepth ι κ φ n s) (PrimeCoordinates.PrimeFieldClosure p) 1 γ := by
  rw [copyIndex_eq_rename]
  exact SevenSlotEmbedding.rename_mem_weightedSubmodule _ hQ

theorem frobeniusLift_mem_weightAtMost3 (hn : 0 < n) {k : ℕ} (P : MvPolynomial ι (PrimeCoordinates.PrimeFieldClosure p))
    (hP : P.totalDegree ≤ k) :
    wittFrobeniusSubstitution p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p) P ∈ weightAtMost p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p) 1 k := by
  classical
  rw [← MvPolynomial.sum_homogeneousComponent P, map_sum]
  refine Submodule.sum_mem _ fun δ hδ => ?_
  have h := homogeneous_lift_exactWeight (p := p) (K := PrimeCoordinates.PrimeFieldClosure p) (dep := fun _ : ι => n) (fun _ => hn)
    (homogeneousComponent_isHomogeneous δ P)
  refine mem_weightAtMost_iff.2 fun a ha => ?_
  rw [mem_exactWeight_iff.1 h a ha]
  have hDeltaLeK : δ ≤ k := Nat.le_trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hδ)) hP
  exact_mod_cast hDeltaLeK

end Weighted2

end ArithmeticCore.ConstantTuple2
