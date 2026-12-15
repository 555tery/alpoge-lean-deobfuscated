/- Reading edition
Derives the shifted box point count bound for positive-genus absolutely irreducible curves
from the general integral point bound, translating points by an injective map and using
the bridge lemmas.
-/

module
public import P.Arithmetic.C.CurveCountingReductionStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.IntegralPointCounting2.SaturatedFiltration
open Polynomial

namespace ShiftedBoxBoundReduction

theorem eval2_algebraMap_eq_evalEval (G : ℚ[X][X]) (s t : ℚ) :
    G.eval₂ (eval₂RingHom (algebraMap ℚ ℚ) s) t = G.evalEval s t := by
  rw [show G.evalEval s t = evalRingHom s (G.eval₂ (RingHom.id _) (C t)) from rfl, hom_eval₂, coe_evalRingHom,
    eval_C]
  congr 1

theorem ne_zero_of_abs_irreducible {G : ℚ[X][X]} (hG : absolutelyIrreducible G) : G ≠ 0 := by
  rintro rfl
  exact hG.ne_zero (Polynomial.map_zero _)

def shiftedPoint3 (a b : ℤ) (p : ℤ × ℤ) : Fin 2 → ℤ := ![p.1 - a, p.2 - b]

theorem translate_pair_injective (a b : ℤ) : Function.Injective (shiftedPoint3 a b) := by
  intro p q h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [shiftedPoint3, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  exact Prod.ext (by omega) (by omega)

end ShiftedBoxBoundReduction

open ShiftedBoxBoundReduction in
theorem shifted_box_reduction_holds : ShiftedBoxBoundReduction := by
  intro V bound shift_evalEval_formula shift_preserves_degree_bound hGTransfer shift_preserves_genus
      bivariate_eval_compat_holds total_degree_bound_holds pow_mem_sup_span_of_approx hPairEstimate8 r g hLogEq
    hg G a b N hG hIndexWeightEq ⟨e, he, hGenusAux⟩ hN
  have hrhs : (0 : ℝ) ≤ V g * N ^ (1 / (g + 1) : ℝ) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (by linarith) _)
  by_cases hfin : (shiftedBoxZeros G a b N).Finite
  swap
  · rw [Set.Infinite.ncard hfin]
    simpa using hrhs
  set G₁ := shift G (a : ℚ) (b : ℚ) with hG₁
  have hGOneProp : absolutelyIrreducible G₁ := hGTransfer G a b hG
  have hGOneGenus : HasFunctionFieldGenus G₁ e := shift_preserves_genus G a b e hGenusAux
  have hGOneRelation : totalDegreeLe G₁ r := shift_preserves_degree_bound G a b r hIndexWeightEq
  have hImageFinite2 := hfin.image (shiftedPoint3 a b)
  have hcard : (shiftedBoxZeros G a b N).ncard = hImageFinite2.toFinset.card := by
    rw [← Set.ncard_eq_toFinset_card _ hImageFinite2, Set.ncard_image_of_injective _ (translate_pair_injective a b)]
  rw [hcard]
  refine bound g 2 hg N hN {doublingHom G₁} hImageFinite2.toFinset ?_ ?_ ?_
  · intro F hF
    rw [Set.mem_singleton_iff.mp hF]
    exact (total_degree_bound_holds G₁ r hGOneRelation).trans hLogEq
  · exact pow_mem_sup_span_of_approx G₁ (ne_zero_of_abs_irreducible hGOneProp)
  · intro x hx
    rw [Set.Finite.mem_toFinset] at hx
    obtain ⟨p, ⟨hpa, hNonneg3, hpb, hpbAux, hp0⟩, rfl⟩ := hx
    refine ⟨?_, ?_, ?_⟩
    · intro i
      fin_cases i
      · show |((p.1 - a : ℤ) : ℝ)| ≤ N
        have : (0 : ℝ) ≤ ((p.1 - a : ℤ) : ℝ) := by exact_mod_cast sub_nonneg.mpr hpa
        rw [abs_of_nonneg this]
        exact hNonneg3
      · show |((p.2 - b : ℤ) : ℝ)| ≤ N
        have : (0 : ℝ) ≤ ((p.2 - b : ℤ) : ℝ) := by exact_mod_cast sub_nonneg.mpr hpb
        rw [abs_of_nonneg this]
        exact hpbAux
    · intro F hF
      rw [Set.mem_singleton_iff.mp hF]
      have hPoint4 : (fun i => ((shiftedPoint3 a b p i : ℤ) : ℚ)) = ![((p.1 - a : ℤ) : ℚ), ((p.2 - b : ℤ) : ℚ)] := by
        funext i
        fin_cases i <;> rfl
      rw [hPoint4, bivariate_eval_compat_holds ℚ G₁, eval2_algebraMap_eq_evalEval, hG₁, shift_evalEval_formula]
      push_cast
      simpa using hp0
    · rintro ⟨q, ⟨i, hi⟩, -, hq⟩
      have hqPos2 : MvPolynomial.aeval q (doublingHom G₁) = 0 := hq _ (Set.mem_singleton _)
      have hqv : q = ![q 0, q 1] := by
        funext j
        fin_cases j <;> rfl
      rw [hqv, bivariate_eval_compat_holds ℚ[X] G₁] at hqPos2
      obtain ⟨h0, h1⟩ := hPairEstimate8 G₁ e (q 0) (q 1) hGOneProp hGOneGenus he hqPos2
      fin_cases i
      · exact absurd h0 (Nat.pos_iff_ne_zero.mp hi)
      · exact absurd h1 (Nat.pos_iff_ne_zero.mp hi)

end ArithmeticCore.IntegralPointCounting2.SaturatedFiltration
