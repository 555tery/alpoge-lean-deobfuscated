/- Reading edition
Uses the valuation associated with a finite place to bound the trace of a weighted root of
a monic equation by one.
-/

import P.Arithmetic.T.TraceDualDenominatorIngredients

namespace ArithmeticCore.ExtendedVars.PointBounds2.LinearPeriodBounds

open NumberField Module Polynomial IsDedekindDomain

private lemma finite_place_le_one_iff_valuation {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (a : F) :
    w a ≤ 1 ↔ (FinitePlace.maximalIdeal w).valuation F a ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding', NNReal.coe_le_one,
    WithZeroMulInt.toNNReal_le_one_iff (HeightOneSpectrum.one_lt_absNorm_nnreal _)]

theorem finite_place_trace_le_one : TraceIntegralNonarchimedeanBound := by
  intro F E _ _ _ _ _ _ w n m x ω e f he hf hω hx
  set v := (FinitePlace.maximalIdeal w).valuation F
  have hO : Valuation.Integers v v.integer := Valuation.integer.integers v
  have hIntTower : ∀ {y : E}, IsIntegral ℤ y → IsIntegral v.integer y := fun hy => hy.tower_top
  have hCoeffIntegral : ∀ k j, IsIntegral v.integer (algebraMap F E (f k j)) := fun k j => by
    have hmem : f k j ∈ v.integer := (finite_place_le_one_iff_valuation w _).1 (hf k j)
    have := isIntegral_algebraMap (R := v.integer) (A := E) (x := ⟨f k j, hmem⟩)
    rw [IsScalarTower.algebraMap_apply v.integer F E] at this
    exact this
  have hc : ∀ k, IsIntegral v.integer (∑ j, e k j * algebraMap F E (f k j)) := fun k =>
    IsIntegral.sum _ fun j _ => (hIntTower (he k j)).mul (hCoeffIntegral k j)
  have hXIntegral : IsIntegral v.integer x := by
    let c : Fin n → integralClosure v.integer E := fun k => ⟨_, hc k⟩
    have hMonic : (X ^ n + ∑ k : Fin n, C (c k) * X ^ (k : ℕ)).Monic :=
      monic_X_pow_add (degree_sum_fin_lt _)
    have hxA : IsIntegral (integralClosure v.integer E) x :=
      ⟨_, hMonic, by simpa [eval₂_finsetSum, c] using hx⟩
    exact isIntegral_trans x hxA
  have hTraceIntegral := Algebra.isIntegral_trace (L := F) ((hIntTower hω).mul hXIntegral)
  exact (finite_place_le_one_iff_valuation w _).2 (hO.isIntegral_iff_v_le_one.1 hTraceIntegral)

end ArithmeticCore.ExtendedVars.PointBounds2.LinearPeriodBounds
