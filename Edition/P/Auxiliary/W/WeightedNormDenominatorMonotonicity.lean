/- Reading edition
Proves that increasing a positive denominator decreases the weighted coefficient norm and
preserves the associated conditions on a family of algebra elements.
-/

module

public import P.Auxiliary.W.WeightedLaurentNormsAndTruncation

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct
open Finset FiniteConstructions Classical
open Fintype (card)
noncomputable section

lemma norm_antitone_denominator {D D' : ℕ} (h0 : 0 < D) (h : D ≤ D') (w : LaurentPoly) : norm2 D' w ≤ norm2 D w := by
  unfold norm2 Finsupp.sum
  refine sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two ?_) (abs_nonneg _)
  have : (0 : ℝ) < D := by exact_mod_cast h0
  gcongr
lemma IsSplitGadget.lower_left_trace_eq_zero {D D' i : ℕ} {p : GadgetParams} {I : Prop} {g : TriState →
    LaurentPoly} (H : IsSplitGadget D i p I g) (h0 : 0 < D) (h : D ≤ D') :
    IsSplitGadget D' i p I g := ⟨H.f670928, H.sum, H.small, H.pole, H.div, fun s => (norm_antitone_denominator h0 h _).trans (H.norm s)⟩

end
end AuxiliaryTheory.SignedSumProduct
