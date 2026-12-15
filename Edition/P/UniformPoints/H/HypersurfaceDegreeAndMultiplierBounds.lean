/- Reading edition
Uses a nonzero polynomial relation over algebraically independent coordinates to bound the
extension degree and obtain a common valuation multiplier for the remaining coordinate.
-/

import Mathlib
set_option autoImplicit false

namespace UniformPoints2.UniformBoundReduction.W
open MvPolynomial IntermediateField Set Module
theorem complex_uncountable : Uncountable ℂ := Complex.ofReal_injective.uncountable
theorem hyp {k K : Type} [Field k] [Field K] [Algebra k K] {n s : ℕ} {z : Fin (n + 1) →
    K} (i : AlgebraicIndependent k (z ∘ Fin.succ)) (top : adjoin k (insert (z 0) (range (z ∘ Fin.succ))) = ⊤)
    {P : MvPolynomial (Fin (n + 1)) k} (P0 : P ≠ 0) (Ps : P.totalDegree ≤ s) (isIntPolyFamily : aeval z P =
        0) : finrank (adjoin k (range (z ∘ Fin.succ))) K ≤ s ∧ ∃ φ ≠ (0 : K),
      ∀ (O : ValuationSubring K) γ, (∀ q : MvPolynomial (Fin n) k, q.totalDegree ≤ s → O.valuation (aeval (z ∘
          Fin.succ) q) ≤ γ) → O.valuation φ ≤ γ ∧ O.valuation φ * O.valuation (z 0) ≤ γ := by
  obtain ⟨Q, hQZero2, Qs, heightScale, posDef2⟩ : ∃ Q : Polynomial (MvPolynomial (Fin n) k), Q ≠ 0 ∧
      Q.natDegree ≤ s ∧ (∀ j, (Q.coeff j).totalDegree ≤ s) ∧
      Q.eval₂ (aeval (z ∘ Fin.succ) : MvPolynomial (Fin n) k →ₐ[k] K).toRingHom (z 0) = 0 := by
    refine ⟨finSuccEquiv k n P, (map_ne_zero_iff _ (finSuccEquiv k n).injective).2 P0,
        (natDegree_finSuccEquiv P).trans_le ((degreeOf_le_totalDegree P 0).trans Ps), fun j => ?_, ?_⟩
    · by_cases o : (finSuccEquiv k n P).coeff j = 0
      · rw [o]
        exact Nat.zero_le _
      · exact (Nat.le_add_right _ j).trans ((totalDegree_coeff_finSuccEquiv_add_le P j o).trans Ps)
    · have : (Polynomial.eval₂RingHom (aeval (z ∘ Fin.succ) : MvPolynomial (Fin n) k →ₐ[k] K).toRingHom
        (z 0)).comp (finSuccEquiv k n).toAlgHom.toRingHom =
          (aeval z : MvPolynomial (Fin (n + 1)) k →ₐ[k] K).toRingHom :=
        MvPolynomial.ringHom_ext (fun a => by simp [finSuccEquiv_apply]) (Fin.cases
            (by simp [finSuccEquiv_X_zero]) fun i => by simp [finSuccEquiv_X_succ])
      exact (RingHom.congr_fun this P).trans isIntPolyFamily
  generalize z ∘ Fin.succ = y at i top posDef2
  generalize z 0 = θ at top posDef2
  have relativeMass : aeval y Q.leadingCoeff ≠ 0 := (map_ne_zero_iff _ i).2 (Polynomial.leadingCoeff_ne_zero.2 hQZero2)
  refine ⟨?_, _, relativeMass, fun O γ h => ⟨h _ (heightScale _), not_lt.1 fun l => ?_⟩⟩
  · obtain ⟨g, hg⟩ : ∃ g : MvPolynomial (Fin n) k →ₐ[k] adjoin k (range y), (adjoin k (range y)).val.comp g = aeval y :=
      ⟨aeval fun j => ⟨y j, subset_adjoin _ _ ⟨j, rfl⟩⟩, algHom_ext fun j => by simp⟩
    have gi : Function.Injective g := Function.Injective.of_comp (f := (adjoin k (range y)).val)
        (show Function.Injective ((adjoin k (range y)).val.comp g) from hg ▸ i)
    have m0 : Q.map g.toRingHom ≠ 0 := (Polynomial.map_ne_zero_iff gi).2 hQZero2
    have hMemSet : Polynomial.aeval θ (Q.map g.toRingHom) = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← posDef2, ← hg]
      rfl
    have t : adjoin (adjoin k (range y)) {θ} = ⊤ := restrictScalars_injective k (by rw [adjoin_adjoin_left, union_singleton, top]; rfl)
    rw [← finrank_top', ← t, adjoin.finrank (IsAlgebraic.isIntegral ⟨_, m0, hMemSet⟩)]
    exact (Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero _ θ m0 hMemSet)).trans (Polynomial.natDegree_map_le.trans Qs)
  · have one_le_y : 1 < O.valuation θ := not_le.1 fun q => l.not_ge ((mul_le_of_le_one_right' q).trans (h _ (heightScale _)))
    have hyPos := zero_lt_one.trans one_le_y
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, ← eq_neg_iff_add_eq_zero] at posDef2
    have := O.valuation.map_sum_lt (s := Finset.range Q.natDegree) (f := fun j => aeval y (Q.coeff j) * θ ^ j) (g :=
        O.valuation (aeval y Q.leadingCoeff * θ ^ Q.natDegree))
      (O.valuation.ne_zero_iff.2 (mul_ne_zero relativeMass (pow_ne_zero _ (O.valuation.pos_iff.1 hyPos)))) fun j m => by
        rw [map_mul, map_pow]
        refine (mul_lt_mul_of_pos_right ((h _ (heightScale j)).trans_lt l) (pow_pos hyPos j)).trans_le ?_
        rw [map_mul, map_pow, mul_assoc, ← pow_succ']
        exact mul_le_mul' le_rfl (pow_le_pow_right₀ one_le_y.le (Finset.mem_range.1 m))
    rw [show ∑ j ∈ Finset.range Q.natDegree, aeval y (Q.coeff j) * θ ^ j = -(aeval y Q.leadingCoeff *
        θ ^ Q.natDegree) from posDef2, Valuation.map_neg] at this
    exact this.false
end UniformPoints2.UniformBoundReduction.W
