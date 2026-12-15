/- Reading edition
Characterizes span membership by vanishing against all annihilating dot products and
proves that a shared period polynomial encoding determines an isomorphism class.
-/

import Mathlib.Algebra.Module.StablyFree.Basic
import P.ExplicitBounds.A.AlgebraicHomomorphismsOfGeometricPoints
import P.Periods.P.ProjectiveEquationEncodingOfVarieties

section

open ArithBounds ArithBounds.IsArithmeticSubgroup ArithBounds.EffectiveBounds
namespace Reduction24

open Matrix Submodule

section
variable {F ι : Type} [Field F] [Fintype ι] {R : Set (ι → F)}

theorem mem_span_iff_dotProduct_vanishes {w : ι → F} :
    w ∈ span F R ↔ ∀ d, (∀ r ∈ R, d ⬝ᵥ r = 0) → d ⬝ᵥ w = 0 := by
  classical
  refine ⟨fun h d k => span_le (p := LinearMap.ker (dotProductBilin F F d)) |>.2 k h, fun h =>
    by_contra fun o => ?_⟩
  obtain ⟨φ, h₁, h₂⟩ := exists_dual_map_eq_bot_of_notMem o inferInstance
  have e (v) : (fun i => φ (Pi.single i 1)) ⬝ᵥ v = φ v := by
    conv_rhs => rw [pi_eq_sum_univ' v]
    simp [dotProduct, mul_comm]
  exact h₁ (e w ▸ h _ fun r hr => (e r).trans (h₂.le (mem_map_of_mem (subset_span hr))))

end

end Reduction24

end

section

open ArithBounds.IsArithmeticSubgroup
namespace Reduction24

theorem EncodesVariety.isomorphic_of_equivariant_period_equiv {K : AlgebraicIntermediateField2} {x : PeriodPolynomialCode} {A B : AbelianVariety5 K}
    (h : EncodesVariety x A) (k : EncodesVariety x B) :
    AreIsomorphic A B := by
  obtain ⟨-, -, c, z, h⟩ := h
  obtain ⟨-, -, c', z', k⟩ := k
  exact isomorphic_of_same_coordinates c c' (fun y => (h y).trans (k y).symm) z z'

end Reduction24

end
