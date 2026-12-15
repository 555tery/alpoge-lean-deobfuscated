/- Reading edition
Applies the fractional ideal existence hypothesis to a principal ideal to obtain a nonzero
multiplier satisfying uniform bounds at infinite places.
-/

import P.NumberFields.B.BalancedFactorizationStatements

open scoped NNReal BigOperators nonZeroDivisors
noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous.FactorExtension
open AuxiliaryTheory NumberField HeightElimination

namespace IdealBounds2

lemma balance_constant_pos (F : Type) [Field F] [NumberField F] : 0 < balanceConstant F := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  unfold balanceConstant
  positivity

lemma abs_norm_span_singleton_le_prod_exp {F : Type} [Field F] [NumberField F] (u : 𝓞 F) :
    ((FractionalIdeal.absNorm (FractionalIdeal.spanSingleton (𝓞 F)⁰ (u : F)) : ℚ) : ℝ) ≤
      ∏ w : InfinitePlace F, Real.exp (logNorm2 u) ^ w.mult := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  rw [FractionalIdeal.absNorm_span_singleton, Finset.prod_pow_eq_pow_sum, ← Real.exp_nat_mul,
    InfinitePlace.sum_mult_eq, logNorm2, mul_div_cancel₀ _ hd.ne', integerLogHeight,
    Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _)), ← Algebra.coe_norm_int]
  push_cast
  exact le_max_right _ _

end IdealBounds2

theorem balanced_multiple_of_ideal_approx : ∀ (_ : FractionalIdealApproximation), BalancedMultipleExistence := by
  intro h F _ _ u hu
  have huF : (u : F) ≠ 0 := by exact_mod_cast hu
  obtain ⟨x, hx, hxw⟩ := h F (FractionalIdeal.spanSingleton (𝓞 F)⁰ (u : F)) (fun _ => Real.exp (logNorm2 u))
    (by rwa [Ne, FractionalIdeal.spanSingleton_eq_zero_iff]) (fun _ => Real.exp_pos _) (IdealBounds2.abs_norm_span_singleton_le_prod_exp u)
  obtain ⟨v, rfl⟩ := (FractionalIdeal.mem_spanSingleton (𝓞 F)⁰).mp hx
  have hcast : ((u * v : 𝓞 F) : F) = v • (u : F) := by
    rw [Algebra.smul_def]; push_cast; ring
  refine ⟨v, ?_, fun w => by rw [hcast]; exact hxw w⟩
  rintro rfl
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  have h1 := (hxw w).1
  rw [zero_smul, map_zero] at h1
  exact absurd h1 (not_le.mpr (mul_pos (IdealBounds2.balance_constant_pos F) (Real.exp_pos _)))

end ArithmeticCore.NumberFields.PositivelyHomogeneous.FactorExtension
