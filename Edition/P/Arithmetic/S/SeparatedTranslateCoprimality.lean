/- Reading edition
Uses a complex root bound to prove that translates separated by more than 2H + 2 are
pairwise coprime, yielding separability of their product.
-/

module
public import P.Arithmetic.E.ExplicitWindowCountingDefinitions
public import P.Arithmetic.S.SeparabilityOfSeparatedTranslates

@[expose] public section

noncomputable section
namespace ArithmeticCore.PolynomialValues2.ExplicitInequalities2
open Polynomial ArithmeticCore.PolynomialValues2

namespace HeightSeparatedTranslateSeparable

theorem aeval_comp_X_add_C (f : ℤ[X]) (c : ℚ) (z : ℂ) :
    aeval z ((f.map (Int.castRingHom ℚ)).comp (X + C c)) = aeval (z + (c : ℂ)) f := by
  rw [aeval_comp]
  have e : f.map (Int.castRingHom ℚ) = f.map (algebraMap ℤ ℚ) := rfl
  rw [e, aeval_map_algebraMap]
  simp

theorem isCoprime_of_separated_translates (hR : ComplexRootHeightBound) {f : ℤ[X]} {H : ℕ} (hf : f ≠ 0)
    (hH : ∀ i, |f.coeff i| ≤ (H : ℤ)) {s t : ℤ} (hst : ((2 * H + 2 : ℕ) : ℤ) < |s - t|) :
    IsCoprime ((f.map (Int.castRingHom ℚ)).comp (X + C (s : ℚ)))
      ((f.map (Int.castRingHom ℚ)).comp (X + C (t : ℚ))) := by
  rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℚ ℂ]
  intro z
  by_contra h
  push Not at h
  rw [aeval_comp_X_add_C, aeval_comp_X_add_C] at h
  have hs := hR f H hf hH _ h.1
  have ht := hR f H hf hH _ h.2
  have e : (z + (((s : ℚ)) : ℂ)) - (z + (((t : ℚ)) : ℂ)) = ((s - t : ℤ) : ℂ) := by push_cast; ring
  have hle : ‖((s - t : ℤ) : ℂ)‖ ≤ 2 * (H : ℝ) + 2 := by
    rw [← e]
    calc _ ≤ ‖z + (((s : ℚ)) : ℂ)‖ + ‖z + (((t : ℚ)) : ℂ)‖ := norm_sub_le _ _
      _ ≤ _ := by linarith
  rw [Complex.norm_intCast] at hle
  have hst' : (2 * (H : ℝ) + 2) < |((s - t : ℤ) : ℝ)| := by exact_mod_cast hst
  linarith

end HeightSeparatedTranslateSeparable

theorem translate_separable_of_root_bound (hR : ComplexRootHeightBound) : HeightSeparatedTranslateSeparable := by
  intro f H hf hH S hS
  have hfNe : f ≠ 0 := by
    rintro rfl
    exact hf.ne_zero (Polynomial.map_zero _)
  rw [SeparatedTranslateProductSeparable.map_translate_product_rat]
  exact separable_prod' (fun s hs t ht hNonzero => HeightSeparatedTranslateSeparable.isCoprime_of_separated_translates
      hR hfNe hH (hS s hs t ht hNonzero))
    (fun s _ => SeparatedTranslateProductSeparable.separable_comp_X_add_C hf _)

end ArithmeticCore.PolynomialValues2.ExplicitInequalities2
