/- Reading edition
Uses a polynomial kernel description and the penultimate consequence for evaluated
polynomial families to derive the next required implication.
-/

import P.Hypersurfaces.H.HypersurfaceReductionAssembly
import P.Hypersurfaces.P.PolynomialDescentAndCoordinateBounds
set_option autoImplicit false

namespace SmoothHypersurfaces2
open ArithmeticCore.Hyperbolic2

theorem kernel_reduction_of_penultimate : DominationOfLinearCombinationBound → IndependentSectionsOfPeriodBounds := by
  intro dom k E _ _ _ _ p M m j r x ξ t Δ Z X S intCast_mulVec_eq hX ind hS
  obtain ⟨hDEq2, ⟨P, hParam3, -, ker⟩, -⟩ := id intCast_mulVec_eq
  choose T hT using fun i => PolynomialEvaluationDescent.exists_finsupp_basis_expansion (Module.Basis.ofVectorSpace k ℂ) (S i)
  have normExponent : (complexifyPolynomial P).Monic := hParam3 ▸ Z.monic
  have queryTagVar : ∀ g : MvPolynomial (Fin p) k, evalPolynomialAtParams ξ t (Polynomial.C g) = MvPolynomial.aeval ξ g := fun g => Polynomial.eval₂_C _ _
  have D_one_pos : MvPolynomial.aeval ξ Δ ≠ 0 := fun z => by
    have d : complexifyPolynomial P ∣ complexifyPolynomial (Polynomial.C Δ) := Polynomial.map_dvd _ ((ker _).1 ((queryTagVar Δ).trans z))
    rw [← hParam3, show complexifyPolynomial (Polynomial.C Δ) = Polynomial.C Z.additional_joint_input_proof from (Polynomial.map_C _).trans (congrArg _ hDEq2.symm)] at d
    have := Polynomial.natDegree_le_of_dvd d (Polynomial.C_ne_zero.2 Z.hDisc7)
    rw [Polynomial.natDegree_C] at this
    exact Z.degree_pos.not_ge this
  obtain ⟨f, li⟩ := PolynomialEvaluationDescent.exists_basis_rank_le_card_sq (K := ℂ) normExponent ξ t (fun U => (ker U).1) ind (fun i => (hS i).1.trans_eq (congrArg _ hParam3)) (fun a : Σ i, (T i).support => T a.1 a.2) fun i => by
    rw [hT i]
    exact sum_mem fun a m => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, a, m⟩, rfl⟩)
  refine ⟨_, li, fun a b O hO => ?_⟩
  show ∃ l, O.valuation (evalPolynomialAtParams ξ t (T (f a).1 (f a).2) * x b ^ m) ≤ O.valuation ((Fin.cons 1 ξ : Fin (p + 1) → E) l ^ j)
  generalize f a = u
  obtain ⟨i, a⟩ := u
  obtain ⟨B, hB⟩ := (hS i).2
  obtain ⟨l, h⟩ := dom k E (Fin (p + 1)) (T i).support p ξ t Δ Z (fun a => Module.Basis.ofVectorSpace k ℂ a) (fun a => T i a * X b ^ m)
    (fun l => Polynomial.C (Δ ^ m * (Fin.cons 1 MvPolynomial.X : Fin (p + 1) → MvPolynomial (Fin p) k) l ^ j)) (|B| * (p + 1 : ℕ) ^ j) intCast_mulVec_eq
    ((Module.Basis.ofVectorSpace k ℂ).linearIndependent.comp _ Subtype.val_injective) (fun q hq => by
      have e1 : ∑ a : (T i).support, Module.Basis.ofVectorSpace k ℂ a * evalAt4 (complexifyPolynomial (T i a * X b ^ m)) q = evalAt4 (S i) q * evalAt4 (complexifyPolynomial (X b)) q ^ m := by
        conv_rhs => rw [hT i, Finsupp.sum, ← Finset.sum_coe_sort, evalAt4, Polynomial.eval₂_finsetSum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [PolynomialEvaluationDescent.smul_eq_C_C_mul]
        simp only [evalAt4, complexifyPolynomial, Polynomial.map_mul, Polynomial.map_pow, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_C, MvPolynomial.eval_C, mul_assoc]
      have e2 : ∀ g : MvPolynomial (Fin p) k, evalAt4 (complexifyPolynomial (Polynomial.C g : Polynomial (MvPolynomial (Fin p) k))) q = MvPolynomial.aeval q.1 g := fun g => by
        rw [evalAt4, complexifyPolynomial, Polynomial.map_C, Polynomial.eval₂_C, MvPolynomial.eval_map]; rfl
      have e3 : MvPolynomial.aeval q.1 Δ = MvPolynomial.eval q.1 Z.additional_joint_input_proof := by rw [hDEq2, MvPolynomial.eval_map]; rfl
      beta_reduce
      rw [e1]
      refine (PolynomialEvaluationDescent.rowSchedule (x := fun b => evalAt4 (complexifyPolynomial (X b)) q) hq.2 (hB q hq) b).trans_eq (congrArg _ (Finset.sum_congr rfl fun l _ => ?_))
      beta_reduce
      rw [e2, map_mul, map_pow, map_pow, e3, PolynomialEvaluationDescent.aeval_cons_one_X]) a O hO
  refine ⟨l, le_of_mul_le_mul_left ?_ (pow_pos (zero_lt_iff.2 ((map_ne_zero O.valuation).2 D_one_pos)) m)⟩
  have e : evalPolynomialAtParams ξ t (T i a * X b ^ m) = MvPolynomial.aeval ξ Δ ^ m * (evalPolynomialAtParams ξ t (T i a) * x b ^ m) := by
    rw [mul_left_comm, ← mul_pow, ← hX b]
    exact (Polynomial.eval₂_mul _ _).trans (congrArg _ (Polynomial.eval₂_pow _ _ _))
  have h2 : O.valuation (evalPolynomialAtParams ξ t (T i a * X b ^ m)) ≤ O.valuation (evalPolynomialAtParams ξ t (Polynomial.C (Δ ^ m * (Fin.cons 1 MvPolynomial.X : Fin (p + 1) → MvPolynomial (Fin p) k) l ^ j))) := h
  rw [e, queryTagVar, map_mul (MvPolynomial.aeval (R := k) ξ), map_pow (MvPolynomial.aeval (R := k) ξ), map_pow (MvPolynomial.aeval (R := k) ξ), PolynomialEvaluationDescent.aeval_cons_one_X, map_mul O.valuation (_ ^ m), map_mul O.valuation (_ ^ m), map_pow O.valuation _ m] at h2
  exact h2

end SmoothHypersurfaces2
