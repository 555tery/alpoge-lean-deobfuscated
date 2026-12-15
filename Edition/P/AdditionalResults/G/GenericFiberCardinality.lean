/- Reading edition
Instantiates the statement that, outside a finite exceptional set of size at most 2m³+m, a
split generic fibre of a curve polynomial has exactly the expected number of points.
-/

import Mathlib
import P.AdditionalResults.A.ArithmeticAndBivariateIngredientStatements
import P.AdditionalResults.S.SmoothFibresOfPlaneCurves

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace TwoEmbeddingInterpolation

open Polynomial

namespace C

theorem generic_fibre_card_eq_degree : TwoEmbeddingInterpolation.Resultant3.generic_split_fiber_card := by
  intro L _ _ m SampleDomain hMeas3
  classical
  obtain ⟨⟨hfin, hcard⟩, hFiberSum⟩ := TwoEmbeddingInterpolation.generic_split_fiber_card hMeas3
  have hNonzero : SampleDomain ≠ 0 := hMeas3.1.ne_zero
  have hlc : SampleDomain.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hNonzero
  refine ⟨SampleDomain.leadingCoeff.roots.toFinset ∪ hfin.toFinset.image Prod.fst, ?_, ?_⟩
  · have h1 : SampleDomain.leadingCoeff.roots.toFinset.card ≤ m :=
      (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
        ((C.xDegree_le_iff.mp le_rfl SampleDomain.natDegree).trans hMeas3.2.2.1))
    have h2 : (hfin.toFinset.image Prod.fst).card ≤ 2 * m ^ 3 :=
      Finset.card_image_le.trans (by rw [← Set.ncard_eq_toFinset_card _ hfin]; exact hcard)
    have := Finset.card_union_le SampleDomain.leadingCoeff.roots.toFinset (hfin.toFinset.image Prod.fst)
    omega
  · intro x hx homogeneous_eq_span_variable_pow
    rw [Finset.mem_union, not_or] at hx
    have hLogX : SampleDomain.leadingCoeff.eval x ≠ 0 := fun h0 =>
      hx.1 (Multiset.mem_toFinset.2 ((mem_roots hlc).2 h0))
    have hno : ∀ y, (x, y) ∈ zeroLocus3 SampleDomain → (x, y) ∉ zeroLocus3 (derivative SampleDomain) := fun y h1 h2 =>
      hx.2 (Finset.mem_image.2 ⟨(x, y), (Set.Finite.mem_toFinset hfin).2 ⟨h1, h2⟩, rfl⟩)
    have hfne : eval2 SampleDomain x ≠ 0 := C.map_eval_ne_zero hMeas3 x
    have hLevelSet : (↑(periodPoints2 SampleDomain x) : Set L) = {y : L | (x, y) ∈ zeroLocus3 SampleDomain} := by
      ext y
      rw [Finset.mem_coe]
      unfold periodPoints2
      rw [Multiset.mem_toFinset, mem_roots hfne, IsRoot.def]
      unfold eval2
      rw [map_evalRingHom_eval]
      exact Iff.rfl
    rw [← Set.ncard_coe_finset, hLevelSet]
    exact hFiberSum x hLogX homogeneous_eq_span_variable_pow hno

end C

end TwoEmbeddingInterpolation
