/- Reading edition
Combines an addition law hypothesis with a comparison result for number field Laurent
subalgebras to derive the stated field bound.
-/

import P.GeometricBounds.F.FunctionFieldReductionChain
import P.GeometricBounds.P.PrimeSelectionBounds

noncomputable section

open NumberField Module IntermediateField
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.Field
open Genus2 Genus2.LaurentFiltrations

theorem field_bound_of_addition_laws : PlacesAndFormsGiveBound := by
  classical
  intro additionLawsExistIff image scheme_geometric_inputs g r ε B hg h0 h1 form F E K _ _ _ _ _ _ _ j S hr genus2 t good m hm
  obtain ⟨saturated_of_lift_base, reduce⟩ := scheme_geometric_inputs F K g j hg genus2 t
  have hpos : 0 < small g := by unfold small; positivity
  have hT : {w : FinitePlace F | w (small g) ≠ 1}.Finite :=
    FinitePlace.hasFiniteMulSupport (K := F) (Nat.cast_ne_zero.mpr hpos.ne')
  have key := image E m _ _ (form F E hr _ (S ∪ hT.toFinset) saturated_of_lift_base (fun w hw => by
    rw [Finset.mem_union, not_or, Set.Finite.mem_toFinset] at hw
    exact reduce w (not_not.mp hw.2) (good w hw.1)) m hm)
  have hsum : primeSum2 ((S ∪ hT.toFinset : Finset _) : Set (FinitePlace F)) ≤
      primeSum2 (S : Set (FinitePlace F)) + r * small g := by
    have hu := finsum_mem_union_inter (f := fun w : FinitePlace F => Real.log (Ideal.absNorm w.maximalIdeal.asIdeal))
      S.finite_toSet hT
    have hi := (additionLawsExistIff.1 F (S ∩ {w : FinitePlace F | w (small g) ≠ 1}) ∅).1
    have hb := AbcCriteria.PrimeSelectionBound2.prime_sum_le_log_nat (small g) hpos hT
    have hl : (finrank ℚ F : ℝ) * Real.log (small g) ≤ r * small g :=
      mul_le_mul (Nat.cast_le.mpr hr) (Real.log_le_self (Nat.cast_nonneg _)) (Real.log_natCast_nonneg _)
        (Nat.cast_nonneg _)
    rw [Finset.coe_union, Set.Finite.coe_toFinset]
    unfold primeSum2 at hi hb ⊢
    linarith
  intro n η a b h₁ h₂ h₃ h₄ h₅
  refine (key n η a b h₁ h₂ h₃ h₄ h₅).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have : (0 : ℝ) ≤ r * small g := by positivity
  nlinarith

end ArithmeticCore.MilnorWood2.Field
