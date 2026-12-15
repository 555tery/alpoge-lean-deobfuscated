/- Reading edition
Establishes a specialized selection result controlling valuations of the substituted
combined Taylor remainder relative to a power of the coordinate difference.
-/

import Mathlib
import P.AdditionalResults.C.CountingAdaptedDiscreteValuations
import P.AdditionalResults.S.SimultaneousCubicRemainderSelection
import P.AdditionalResults.V.ValuationBoundViaLastVariable

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.X.AdaptedValuationBounds

open MvPolynomial CyclicIsogenyBounds.E CyclicIsogenyBounds.G

theorem specialized_remainder_selection : CyclicIsogenyBounds.X.boundConstant := by
  intro F _ _ z δ ξ lam m hδ indexField _ _ η hG w hw relationPoly hRelLead hRelDegree ht hRelAux
  classical
  obtain ⟨-, hind, -, -, hfd, hrk, -⟩ := hG
  have hEtaTranscendental : Transcendental (predecessorField z η) (η w) := AuxPolynomials.transcendental_last_base z η w hw hind
  have hfr : Module.finrank (IntermediateField.adjoin (predecessorField z η) {η w}) indexField ≤ δ ^ 10 := by
    rw [AuxPolynomials.finrank_adjoin_last_eq z η w hw]
    simpa [rho2] using hrk
  have hfin : FiniteDimensional (IntermediateField.adjoin (predecessorField z η) {η w}) indexField := by
    apply FiniteDimensional.of_finrank_pos
    rw [AuxPolynomials.finrank_adjoin_last_eq z η w hw]
    exact Module.finrank_pos
  have hRelVarsSubset : relationPoly.vars ⊆ lowerIndexFinset z := by
    intro i hi
    have h1 := hRelLead.1.1 hi
    simp only [indicesLe, lowerIndexFinset, Finset.mem_filter, Finset.mem_univ, true_and] at h1 ⊢
    have h2 : i.val ≤ w.val := h1
    omega
  have hPolyNeZero3 : relationPoly ≠ 0 := by
    intro h
    apply hRelLead.1.2
    rw [h]
    simp
  set N := aeval (AuxPolynomials.specializeToLine z η w) relationPoly with hN
  have hEvalNEq : Polynomial.aeval (η w) N = aeval η relationPoly := AuxPolynomials.aeval_specialize_eq z η w hw relationPoly hRelVarsSubset
  have hNe : aeval η relationPoly ≠ 0 := AuxPolynomials.aeval_ne_zero_of_algebraicIndependent6 z η hind relationPoly hRelVarsSubset hPolyNeZero3
  have hNNeZero : N ≠ 0 := by
    intro h
    apply hNe
    rw [← hEvalNEq, h, map_zero]
  have hNatDegreeNLe : N.natDegree ≤ δ ^ 14 := (AuxPolynomials.natDegree_aeval_specialize_le z η w relationPoly).trans hRelDegree
  let ι := {nu : AddValuation indexField (WithTop ℤ) //
    (∃ π, IsAdaptedValuation (κ := predecessorField z η) (η w) nu π) ∧ 0 < nu (aeval η relationPoly)}
  have hbound : ∀ s : Finset ι, s.card ≤ δ ^ 24 := by
    intro s
    have h := valuation_count_bound (predecessorField z η) indexField (η w) hEtaTranscendental hfin N (δ ^ 10) (δ ^ 14) hNNeZero hNatDegreeNLe hfr s
      (fun j => j.1.1) (fun j => j.1.2.1.choose) (fun a b h => Subtype.ext (Subtype.ext h))
      (fun j => j.1.2.1.choose_spec) (fun j => by rw [hEvalNEq]; exact j.1.2.2)
    rw [Fintype.card_coe] at h
    calc s.card ≤ δ ^ 14 * δ ^ 10 := h
      _ = δ ^ 24 := by ring
  have hfinite : Finite ι := by
    by_contra hinf
    rw [not_finite_iff_infinite] at hinf
    obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq ι (δ ^ 24 + 1)
    have := hbound s
    omega
  have : Fintype ι := Fintype.ofFinite ι
  have hCardLe : Fintype.card ι ≤ δ ^ 24 := by simpa using hbound Finset.univ
  set x : Fin 10 → indexField := fun i => aeval η (lam i) with hx
  have hEvalBindLam : ∀ P : MvPolynomial (Fin 10) ℤ, aeval η (bind₁ lam P) = aeval x P := fun P => by
    rw [aeval_bind₁]
  have htx : firstCoordGap lam η = aeval x firstCoordinateDifference := by simp [firstCoordGap, secondBlockPoint, firstHalfEval, firstCoordinateDifference, secondBlockVariable, firstBlockVariable, hx]
  have hIndexVanishNat : ∀ j : ι, ∀ r : ℕ, r ≠ 0 → j.1 (r : indexField) = 0 := by
    intro j r hr
    obtain ⟨π, hπ⟩ := j.2.1
    have h := hπ.1 (r : predecessorField z η) (by exact_mod_cast hr)
    simpa using h
  obtain ⟨c, hc, hCSpec, hCAux⟩ := simultaneous_remainder_selection indexField ι (fun j => j.1) hIndexVanishNat x (finalDegreeBound δ)
    (by rw [← htx]; exact ht) (by
      intro j hj
      obtain ⟨π, hπ⟩ := j.2.1
      obtain ⟨i, hi, hgi⟩ := hRelAux j.1 π hπ (by rw [htx]; exact hj)
      refine ⟨i, hi, ?_⟩
      rw [AddValuation.map_div, hIndexVanishNat j _ (Nat.factorial_ne_zero _), sub_zero, hEvalBindLam] at hgi
      exact hgi)
  refine ⟨c, hc.trans (by omega), by rw [hEvalBindLam]; exact hCSpec, ?_⟩
  intro nu π hπ hpos
  obtain ⟨h1, h2⟩ := hCAux ⟨nu, ⟨π, hπ⟩, hpos⟩
  simp only [hEvalBindLam, htx]
  exact ⟨h1, h2⟩

end CyclicIsogenyBounds.X.AdaptedValuationBounds

namespace CyclicIsogenyBounds.X

theorem main_valuation_bound : boundConstant := AdaptedValuationBounds.specialized_remainder_selection

end CyclicIsogenyBounds.X
