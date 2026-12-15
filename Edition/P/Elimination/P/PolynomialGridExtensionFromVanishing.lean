/- Reading edition
Applies grid vanishing to derivative evaluations to extend translated weight bounds along
integer polynomial maps from a finite grid to all integer points.
-/

import P.Elimination.W.WittEliminationAndGridExtensionAssembly
import P.CoordinateModels.P.PolynomialSubstitutionWeightBounds

open MvPolynomial Finsupp
noncomputable section
namespace ArithmeticCore.PolynomialElimination
open AuxiliaryTheory.CoordinateModels.WittPolynomials

theorem gridExtensionFromZeroCriterion : GridExtensionOfVanishing := by
  intro hSetup d n M p _ hp K _ _ _ ι _ _ dep Ξ e₀ T N θ θ' Q hn hTAux hθ hN hQ hω z
  refine mem_vanishing_iff_ev_diff_eq_zero.2 fun I hI => ?_
  have hDMem : D p K I Q ∈ weightAtMost p dep K 1 N := mem_weightAtMost_iff.2 fun a ha =>
    (mem_weightAtMost_iff.1 (deriv_mem_weightedDegLe I hQ) a ha).trans (sub_le_self _ (indexWeight_nonneg (fun _ => zero_le_one) I))
  have hind : ∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ gridBound d n M) →
      D p K I Q ∈ translatedWeightAbove dep K (integerWittPoint p K fun l => eval ω (Ξ l)) 1 θ := fun ω h =>
          mem_weight_gt_iff.2 fun a ha => by
    have h1 := mem_weight_gt_iff.1 (diff_mem_vanishing_space I (hω ω h)) a ha
    have h2 : indexWeight p (indicatorWeight2 T) a ≤ indexWeight p 1 a :=
        indexWeight_mono (fun l => by unfold indicatorWeight2; split_ifs <;> simp) a
    linarith
  have hsub : ev K dep (FiltrationTransfer.residue_partition_sum_mem p n K dep Ξ) (D p K I Q) ∈ weightAtMost p
      (constantDepth d n) K 1 (M * θ) :=
    mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 (FiltrationTransfer.substitution_weightAtMost
        hn hTAux hDMem) a ha).trans hN
  have h0 := hSetup d n M p hp K θ _ hθ hsub fun ω h => FiltrationTransfer.substitution_translatedWeightAbove hn ω (hind ω h)
  rw [← FiltrationTransfer.ev_substitution_integer hn z, h0, map_zero]

end ArithmeticCore.PolynomialElimination
