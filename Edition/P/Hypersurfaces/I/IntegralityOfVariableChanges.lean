/- Reading edition
Uses polynomial evaluation under substitution and maximal entry valuations to establish
integrality of a change of variables and its inverse under the stated local hypotheses.
-/

import P.Hypersurfaces.I.IntegralOrbitCompanionHypotheses
import P.Hypersurfaces.V.ValuationBoundsForInverseMatrices
set_option autoImplicit false

noncomputable section

open MvPolynomial Matrix

namespace SmoothHypersurfaces2.Vojta

namespace ReductionTheory
variable {n d : ℕ} {L : Type} [Field L] (O : ValuationSubring L)

theorem eval_subst_eq_eval_mulVec (h : Matrix (Fin n) (Fin n) L) (x : Fin n → L) (G : MvPolynomial (Fin n) L) :
    eval x (subst h G) = eval (h *ᵥ x) G := by
  unfold subst
  induction G using MvPolynomial.induction_on with
  | C c => rw [aeval_C, algebraMap_eq, eval_C, eval_C]
  | add p q a b => rw [map_add, map_add, map_add, a, b]
  | mul_X p j a =>
    rw [map_mul, map_mul, map_mul, a, aeval_X, eval_X, map_sum]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [map_mul, eval_C, eval_X]

theorem one_le_valuation_eval_or_pderiv {F : MvPolynomial (Fin n) L} (g : GoodReduction3 O F) (x : Fin n → L) (u : ∀ i, x i ∈ O) {i : Fin n} (v : x i = 1) :
    1 ≤ O.valuation (eval x F) ∨ ∃ j, 1 ≤ O.valuation (eval x (pderiv j F)) := by
  obtain ⟨F₀, rfl, hF0Prop⟩ := g
  let y : Fin n → O := fun i => ⟨x i, u i⟩
  have r : ∀ P : MvPolynomial (Fin n) O, O.valuation (eval (O.subtype ∘ y) (map O.subtype P)) < 1 →
      eval₂ (IsLocalRing.residue O) (IsLocalRing.residue O ∘ y) P = 0 := fun P p => by
    rw [eval_map, ← eval₂_comp] at p
    rw [← eval₂_comp, IsLocalRing.residue_eq_zero_iff]
    exact (O.valuation_lt_one_iff _).2 p
  refine by_contra fun c => ?_
  have z := hF0Prop _ _ _ (r F₀ (not_le.1 fun l => c (Or.inl l))) fun j => r _ (not_le.1 fun l => c (Or.inr ⟨j, by
    rw [pderiv_map]
    exact l⟩))
  have e : y i = 1 := Subtype.ext v
  have := congrFun z i
  rw [Function.comp_apply, e, map_one] at this
  exact one_ne_zero this

theorem max_entry_valuation_lt_inverse_bound (substLaws : SubstitutionLaws) {G : MvPolynomial (Fin n) L} (hG : G.IsHomogeneous d) (d3 : 3 ≤ d) (c : GoodReduction3 O G)
    {g h : Matrix (Fin n) (Fin n) L} (e : h * g = 1) (hGood20 : GoodReduction3 O (subst h G)) {p : Fin n × Fin n}
    (hMaxEntry : ∀ i j, O.valuation (g i j) ≤ O.valuation (g p.1 p.2)) {μ : O.ValueGroup} (b : ∀ i j, O.valuation (h i j) ≤ μ)
    (p1 : 1 < O.valuation (g p.1 p.2)) : O.valuation (g p.1 p.2) < μ := by
  have p0 : 0 < O.valuation (g p.1 p.2) := zero_lt_one.trans p1
  have t0 : g p.1 p.2 ≠ 0 := (O.valuation.ne_zero_iff).1 p0.ne'
  have cG : ∀ α, G.coeff α ∈ O := fun α => by
    obtain ⟨G₀, rfl, _⟩ := c
    rw [coeff_map]
    exact (G₀.coeff α).2
  have l : ∀ i, O.valuation ((h *ᵥ fun i => g i p.2 * (g p.1 p.2)⁻¹) i) ≤ (O.valuation (g p.1 p.2))⁻¹ := fun i => by
    have : (h *ᵥ fun i => g i p.2 * (g p.1 p.2)⁻¹) i = (h * g) i p.2 * (g p.1 p.2)⁻¹ := by
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.sum_mul, mul_assoc]
    rw [this, e, map_mul, map_inv₀, Matrix.one_apply]
    refine mul_le_of_le_one_left' ?_
    split_ifs
    · exact (map_one _).le
    · exact (map_zero _).trans_le zero_le_one
  have hInvValLt : (O.valuation (g p.1 p.2))⁻¹ < 1 := inv_lt_one_of_one_lt₀ p1
  rcases one_le_valuation_eval_or_pderiv O hGood20 (fun i => g i p.2 * (g p.1 p.2)⁻¹) (fun i => (O.valuation_le_one_iff _).1 (by
    rw [map_mul, map_inv₀]
    exact mul_inv_le_one_of_le₀ (hMaxEntry _ _) p0.le)) (i := p.1) (mul_inv_cancel₀ t0) with q | ⟨j, q⟩
  · rw [eval_subst_eq_eval_mulVec] at q
    exact absurd (q.trans (ValuationMatrixBounds.bound O hG cG l)) (not_le.2 (pow_lt_one₀ (inv_pos.2 p0).le hInvValLt (by omega)))
  · rw [(substLaws n L G).2.2.2.2.2.2.2.1] at q
    have w : 1 ≤ μ * (O.valuation (g p.1 p.2))⁻¹ ^ (d - 1) := q.trans (O.valuation.map_sum_le fun i _ => by
      rw [map_mul]
      refine mul_le_mul' (b i j) (ValuationMatrixBounds.bound O hG.pderiv (fun α => ?_) l)
      rw [coeff_pderiv]
      exact mul_mem (cG _) (add_mem (natCast_mem O _) (one_mem O)))
    rw [inv_pow, le_mul_inv_iff₀ (pow_pos p0 _), one_mul] at w
    exact (lt_self_pow₀ p1 (by omega)).trans_le w

end ReductionTheory

theorem integral_change_of_variables : SubstitutionLaws → GoodReductionChangeOfVariablesIntegral := by
  intro substLaws n d L _ O F g d3 hF hHyp hNext i j
  have : Nonempty (Fin n × Fin n) := ⟨(i, j)⟩
  obtain ⟨p, hp⟩ := Finite.exists_max fun p : Fin n × Fin n => O.valuation (g.val p.1 p.2)
  obtain ⟨q, hq⟩ := Finite.exists_max fun p : Fin n × Fin n => O.valuation ((g⁻¹).val p.1 p.2)
  have a := ReductionTheory.max_entry_valuation_lt_inverse_bound O substLaws ((substLaws n L F).2.2.1 g.val d hF) d3 hNext g.inv_mul
    (by rwa [(substLaws n L F).2.1, g.mul_inv, (substLaws n L F).1]) (fun i j => hp (i, j)) fun i j => hq (i, j)
  have b := ReductionTheory.max_entry_valuation_lt_inverse_bound O substLaws hF d3 hHyp g.mul_inv hNext (fun i j => hq (i, j)) fun i j => hp (i, j)
  exact ⟨(O.valuation_le_one_iff _).1 ((hp (i, j)).trans (not_lt.1 fun c => lt_asymm (a c) (b (c.trans (a c))))),
    (O.valuation_le_one_iff _).1 ((hq (i, j)).trans (not_lt.1 fun c => lt_asymm (b c) (a (c.trans (b c)))))⟩

end SmoothHypersurfaces2.Vojta
