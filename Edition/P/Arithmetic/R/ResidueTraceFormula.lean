/- Reading edition
For a separating transcendental element, constructs linear residue functionals on the
simple extension so that residue sums of fibre-supported values equal these functionals
applied to traces.
-/

module
public import P.Arithmetic.W.WittLiftBranchSumFormula
public import P.Arithmetic.F.FilteredChartTreeDefinitions
public import P.Arithmetic.R.RectangleAtlasAndBranchConditions
public import P.Arithmetic.P.PoleSupportedTraceCoefficientFormulas
import P.AdditionalResults.P.PlacesOfASimpleFunctionField
import P.AdditionalResults.R.ResiduesOfPowersInRationalField

@[expose] public section

noncomputable section

open coordinateData.V FunctionFields Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [hasGraphSizeBound k K]

theorem exists_residue_trace_formula {t : K} (ht : IsSeparatingElement k t) :
    ∃ res : k → k⟮t⟯ →ₗ[k] k, (∀ a, Difference.IsResidueFunctional k (res a) (AdjoinSimple.gen k t) {a}) ∧
      ∀ (a : k) (g : K), residueSum k t (fiberSupportedValue t a g) = res a (Algebra.trace k⟮t⟯ K g) := by
  classical
  let := functionField_adjoin_simple (k := k) ht
  have hg := gen_isSeparating (k := k) ht
  set ξ := AdjoinSimple.gen k t with hξ
  have hB : ∀ a : k, ∃ b : Place2 k k⟮t⟯, 0 < b.ord2 (ξ - algebraMap k k⟮t⟯ a) ∧
      b.ord2 (ξ - algebraMap k k⟮t⟯ a) = 1 := fun a => (existsUnique_zero_place ht a).exists
  choose B hB using hB
  let res : k → k⟮t⟯ →ₗ[k] k := fun a =>
    { toFun := residueMap8 k ξ (B a)
      map_add' := residue_add6 hg (B a)
      map_smul' := fun c h => by
        rw [Algebra.smul_def, residue_algebraMap_mul hg, RingHom.id_apply, smul_eq_mul] }
  refine ⟨res, fun a => ?_, fun a g => ?_⟩
  · have hlt : (B a).1 (ξ - algebraMap k k⟮t⟯ a) < 1 := by
      have hNonzero : ξ - algebraMap k k⟮t⟯ a ≠ 0 := fun e => hg.1 (by
        rw [sub_eq_zero.1 e]
        exact isAlgebraic_algebraMap _)
      exact ((B a).order_pos_iff_valuation_lt_one hNonzero).1 (hB a).1
    have hValLeOne8 : (B a).1 ξ ≤ 1 := by
      rw [show ξ = (ξ - algebraMap k k⟮t⟯ a) + algebraMap k k⟮t⟯ a by ring]
      exact (B a).1.map_add_le hlt.le (valuation_constant_le_one _ a)
    refine ⟨hg.1, fun G D hD => ?_, fun b hb => ?_, fun b hb n hn => ?_⟩
    · have hEvalNe := hD a rfl
      have hdiff : (B a).1 (aeval ξ D - algebraMap k k⟮t⟯ (D.eval a)) < 1 := by
        have e : aeval ξ D - algebraMap k k⟮t⟯ (D.eval a) =
            (ξ - algebraMap k k⟮t⟯ a) * aeval ξ (D /ₘ (X - C a)) := by
          conv_lhs => rw [← modByMonic_add_div D (X - C a), modByMonic_X_sub_C_eq_C_eval]
          simp
        rw [e, map_mul]
        exact mul_lt_one_of_lt_of_le hlt (valuation_aeval_le_one4 _ hValLeOne8 _)
      have hDBound2 : (B a).1 (aeval ξ D) ≤ 1 := valuation_aeval_le_one4 _ hValLeOne8 _
      have hDiscLower : 1 ≤ (B a).1 (aeval ξ D) := by
        refine le_of_not_gt fun h => hEvalNe ?_
        rw [← (B a).ev_eq_of_residue hdiff]
        exact ((B a).ev_eq_zero_iff_lt_one hDBound2).2 h
      refine residue_eq_zero_of_valuation_le_one hg (B a) ?_
      rw [map_mul, map_div₀]
      refine mul_le_one' ?_ (valuation_derivative_le_one (B a) hValLeOne8)
      exact div_le_one_of_le₀ ((valuation_aeval_le_one4 _ hValLeOne8 _).trans hDiscLower) zero_le
    · rw [Set.mem_singleton_iff.1 hb]
      change residueMap8 k ξ (B a) _ = 1
      have := residue_inv_pow_sub_const hg a 1 (B a) (hB a).1
      rw [pow_one] at this
      rw [this, (hB a).2]
      simp
    · rw [Set.mem_singleton_iff.1 hb]
      change residueMap8 k ξ (B a) _ = 0
      rw [residue_inv_pow_sub_const hg a n (B a) (hB a).1]
      simp only [show n ≠ 1 by omega, ↓reduceIte]
  · have hPos12 : t - algebraMap k K a ≠ 0 := fun e => ht.1 (by
      rw [sub_eq_zero.1 e]
      exact isAlgebraic_algebraMap _)
    change _ = residueMap8 k ξ (B a) _
    rw [← finsum_residue_over_place_eq ht g (B a), residueSum]
    refine finsum_congr fun Q => ?_
    rw [finsum_eq_if]
    have hiff : (placeRestriction t).upper_companion Q = B a ↔ Q.1 (t - algebraMap k K a) < 1 :=
      (residue_over_zero_place ht a Q (B a) (hB a).1).trans (Q.order_pos_iff_valuation_lt_one hPos12)
    by_cases h : Q.1 (t - algebraMap k K a) < 1
    · simp only [fiberSupportedValue, h, hiff.2 h, ↓reduceIte]
    · simp only [fiberSupportedValue, h, mt hiff.1 h, ↓reduceIte]
      simpa using residue_algebraMap_mul ht Q 0 0

end ArithmeticCore.FrobeniusProjectiveFiltration
