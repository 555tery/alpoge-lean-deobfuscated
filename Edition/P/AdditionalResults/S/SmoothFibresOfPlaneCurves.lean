/- Reading edition
Shows that a plane curve in characteristic zero has at most 2m³ singular points with
respect to the second variable, and that each split, nondegenerate smooth vertical fibre
contains exactly the second partial degree many points.
-/

import Mathlib
import P.AdditionalResults.B.BidegreeBoxesAndPlaneCurves
import P.AdditionalResults.B.BidegreeBoxSubmoduleAndCoordinates
import P.AdditionalResults.D.DivisibilityAndRestrictionToCurves

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace TwoEmbeddingInterpolation

open Polynomial

variable {L : Type} [Field L]

theorem generic_split_fiber_card [CharZero L] {m : ℕ} {SampleDomain : L[X][X]} (hPointProp : IsAdmissibleCurve m SampleDomain) :
    ((zeroLocus3 SampleDomain ∩ zeroLocus3 (derivative SampleDomain)).Finite ∧
        (zeroLocus3 SampleDomain ∩ zeroLocus3 (derivative SampleDomain)).ncard ≤ 2 * m ^ 3) ∧
      ∀ x : L, SampleDomain.leadingCoeff.eval x ≠ 0 → (SampleDomain.map (evalRingHom x)).Splits →
        (∀ y : L, (x, y) ∈ zeroLocus3 SampleDomain → (x, y) ∉ zeroLocus3 (derivative SampleDomain)) →
        {y : L | (x, y) ∈ zeroLocus3 SampleDomain}.ncard = yDegree SampleDomain := by
  classical
  refine ⟨?_, ?_⟩
  · have hDerivBox : derivative SampleDomain ∈ box m m := by
      show degreeInX (derivative SampleDomain) ≤ m ∧ yDegree (derivative SampleDomain) ≤ m
      refine ⟨C.xDegree_le_iff.mpr (fun j => ?_), ?_⟩
      · rw [coeff_derivative, ← Nat.cast_succ]
        refine natDegree_mul_le.trans ?_
        rw [natDegree_natCast, add_zero]
        exact (C.xDegree_le_iff.mp le_rfl (j + 1)).trans hPointProp.2.2.1
      · exact (natDegree_derivative_le SampleDomain).trans ((Nat.sub_le _ _).trans hPointProp.2.2.2.2)
    have hdvd : ¬ SampleDomain ∣ derivative SampleDomain := by
      intro h
      have hb : 1 ≤ yDegree SampleDomain := hPointProp.2.2.2.1
      have hDegNe3 : SampleDomain.natDegree ≠ 0 := by
        intro h0
        have : yDegree SampleDomain = 0 := h0
        omega
      have hDerivNe : derivative SampleDomain ≠ 0 := fun h0 => hDegNe3 (natDegree_eq_zero_of_derivative_eq_zero h0)
      have e1 := natDegree_le_of_dvd h hDerivNe
      have e2 := natDegree_derivative_lt hDegNe3
      omega
    have hfin : (zeroLocus3 SampleDomain ∩ zeroLocus3 (derivative SampleDomain)).Finite := by
      by_contra hinf
      obtain ⟨t, ht, htc⟩ := Set.Infinite.exists_subset_card_eq hinf (m ^ 2 * (m + m) + 1)
      have := card_common_zeros_le_of_not_dvd hPointProp hDerivBox hdvd t (fun z hz => ht hz)
      omega
    refine ⟨hfin, ?_⟩
    rw [Set.ncard_eq_toFinset_card _ hfin]
    have := card_common_zeros_le_of_not_dvd hPointProp hDerivBox hdvd hfin.toFinset (fun z hz => (Set.Finite.mem_toFinset hfin).1 hz)
    calc _ ≤ m ^ 2 * (m + m) := this
      _ = 2 * m ^ 3 := by ring
  · intro x hlc hNonsing hno
    obtain ⟨f, hf⟩ : ∃ f : L[X], f = SampleDomain.map (evalRingHom x) := ⟨_, rfl⟩
    rw [← hf] at hNonsing
    have hDegNe3 : f.natDegree = yDegree SampleDomain := by
      rw [hf]
      exact natDegree_map_of_leadingCoeff_ne_zero _ (by rwa [coe_evalRingHom])
    have hfne : f ≠ 0 := by
      intro h0
      rw [h0, natDegree_zero] at hDegNe3
      have := hPointProp.2.2.2.1
      omega
    have hEvalF : ∀ y, f.eval y = evalEval x y SampleDomain := fun y => by rw [hf, map_evalRingHom_eval]
    have hDerivEval : ∀ y, (derivative f).eval y = evalEval x y (derivative SampleDomain) := fun y => by
      rw [hf, derivative_map, map_evalRingHom_eval]
    have hNodup : f.roots.Nodup := by
      rw [Multiset.nodup_iff_count_le_one]
      intro y
      rw [count_roots]
      by_contra hlt
      push_neg at hlt
      obtain ⟨hr, hdr⟩ := (one_lt_rootMultiplicity_iff_isRoot hfne).1 hlt
      rw [IsRoot.def, hEvalF] at hr
      rw [IsRoot.def, hDerivEval] at hdr
      exact hno y hr hdr
    have hFiber : {y : L | (x, y) ∈ zeroLocus3 SampleDomain} = ↑f.roots.toFinset := by
      ext y
      rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hfne, IsRoot.def, hEvalF]
      exact Iff.rfl
    rw [hFiber, Set.ncard_coe_finset, Multiset.toFinset_card_of_nodup hNodup,
      ← hNonsing.natDegree_eq_card_roots, hDegNe3]

end TwoEmbeddingInterpolation
