/- Reading edition
Computes how pairwise derivative combinations change when dividing by the last coordinate
or scaling by constants, and shows the matched predicate survives normalization by the
last coordinate.
-/

import P.Arithmetic.D.DiagonalOcticFinitenessReductions

noncomputable section
namespace ArithmeticCore.GaussNorm
open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem wronskPair_div_last (a : Fin 4 → F) (h : a 3 ≠ 0) (i j : Fin 4) :
    derivativeBracket D (fun k => a k / a 3) i j = derivativeBracket D a i j / a 3 ^ 2 := by
  simp only [derivativeBracket, Derivation.leibniz_div, smul_eq_mul]
  field_simp
  ring

theorem matched_div_last {a : Fin 4 → F} (s : ExistsOcticWithUniqueSingularRoot.NondegenerateSolution D a) :
    ExistsOcticWithUniqueSingularRoot.NondegenerateSolution D (fun k => a k / a 3) := by
  have h3 := s.ne 3
  refine ⟨?_, fun i => div_ne_zero (s.ne i) h3, ?_, fun i j hij => ?_⟩
  · simp only [div_pow]
    rw [← add_div, ← add_div, s.eq]
  · obtain ⟨one_le_I_one, three_le_two_pow_I_one, one_le_Co⟩ := s.off
    refine ⟨?_, ?_, ?_⟩
    · simp only [div_pow]; intro e; exact one_le_I_one (by field_simp at e; linear_combination e)
    · simp only [div_pow]; intro e; exact three_le_two_pow_I_one (by field_simp at e; linear_combination e)
    · simp only [div_pow]; rw [← add_div]; exact div_ne_zero one_le_Co (pow_ne_zero _ h3)
  · rw [wronskPair_div_last a h3]; exact div_ne_zero (s.exists_nondegenerate_index i j hij) (pow_ne_zero _ h3)

theorem wronskPair_const_scale (a : Fin 4 → F) (z : K) (c : Fin 4 → K) (i j : Fin 4) :
    derivativeBracket D (fun k => algebraMap K F (c k) * a k) i j = algebraMap K F (c i * c j) * derivativeBracket D a i j := by
  simp only [derivativeBracket, Derivation.leibniz, Derivation.map_algebraMap, smul_eq_mul, map_mul]
  ring

end
end ArithmeticCore.GaussNorm
