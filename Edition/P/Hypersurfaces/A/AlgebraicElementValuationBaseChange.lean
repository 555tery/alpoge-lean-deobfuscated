/- Reading edition
Transfers the given valuation result for algebraic elements in algebraically closed fields
to a general field by embedding it into its algebraic closure.
-/

import P.Hypersurfaces.H.HypersurfaceReductionAssembly

set_option autoImplicit false

namespace SmoothHypersurfaces2

open ArithmeticCore

theorem valuation_result_of_algebraic_closure : ImportedLogarithmicSpecialAck.AlgebraicLogDifferentialMemSpan → LogDerivativeExpansion := by
  intro hs k K _ _ _ _ O y hO
  classical
  let φ : K →ₐ[k] AlgebraicClosure K := IsScalarTower.toAlgHom k K (AlgebraicClosure K)
  let E : IntermediateField k (AlgebraicClosure K) := φ.fieldRange
  let ψ : K →+* E := (algebraMap K (AlgebraicClosure K)).codRestrict E fun x => ⟨x, rfl⟩
  have hy : IsAlgebraic E y :=
    (Algebra.IsAlgebraic.isAlgebraic (R := K) y).ringHom_of_comp_eq ψ (RingHom.id _) ψ.injective
      (RingHom.ext fun _ => rfl)
  obtain ⟨q, c, g, hg⟩ := Submodule.mem_span_set'.1 (hs k (AlgebraicClosure K) O E y hO hy)
  have hz : ∀ i, ∃ z : K, ImportedLogarithmicSpecialAck.logDifferential2 k (algebraMap K (AlgebraicClosure K) z) = (g i).1 := by
    intro i
    obtain ⟨e, ⟨z, hz⟩, he⟩ := (g i).2
    exact ⟨z, by rw [← he, ← hz]; rfl⟩
  choose z hz using hz
  refine ⟨q, fun i => if z i = 0 then 1 else z i, fun i => c i, fun i => ⟨?_, (c i).2⟩, fun D => ?_⟩
  · by_cases h : z i = 0
    · simp only [h, if_true]; exact one_ne_zero
    · simp only [h, if_false]; exact h
  · have key : ∀ w : AlgebraicClosure K, D.liftKaehlerDifferential (ImportedLogarithmicSpecialAck.logDifferential2 k w) = D w / w := by
      intro w
      unfold ImportedLogarithmicSpecialAck.logDifferential2
      rw [map_smul, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul, div_eq_inv_mul]
    rw [← key y, ← hg, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e1 : c i • (g i).1 = (c i : AlgebraicClosure K) • (g i).1 := rfl
    rw [e1, map_smul, smul_eq_mul, ← hz i, key]
    by_cases h : z i = 0
    · simp only [h, if_true, map_zero, map_one, Derivation.map_one_eq_zero, zero_div]
    · simp only [h, if_false]

end SmoothHypersurfaces2
