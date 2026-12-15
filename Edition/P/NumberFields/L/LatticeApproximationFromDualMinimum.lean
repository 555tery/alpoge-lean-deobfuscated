/- Reading edition
Shows that if every nonzero dual vector in the real span satisfies 1 ≤ ρ‖y‖, every point
in that span lies within d√dρ/2 of the lattice.
-/

import P.NumberFields.O.OrthogonalProjectionBasisReduction
import P.NumberFields.D.DualMinimumBoundsGramSchmidtLengths
import P.NumberFields.G.GramSchmidtLatticeRounding

namespace ArithmeticCore.NumberFields
open scoped InnerProductSpace
open InnerProductSpace Submodule

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]


theorem lattice_approx_of_dual_bound {d : ℕ} (b : Fin d → E) (hb : LinearIndependent ℝ b) (ρ : ℝ)
    (hρ : ∀ y ∈ span ℝ (Set.range b), y ≠ 0 → isTraceFreeDualVector (span ℤ (Set.range b)) y → 1 ≤ ρ * ‖y‖) :
    ∀ x ∈ span ℝ (Set.range b), ∃ u ∈ span ℤ (Set.range b), ‖x - u‖ ≤ d * √d * ρ / 2 := by
  intro x hx
  obtain ⟨b', hb', hSub, hProp⟩ := exists_projection_reduced_basis E d b hb
  have hSpan : span ℝ (Set.range b') = span ℝ (Set.range b) := by
    rw [← Submodule.span_span_of_tower ℤ ℝ (Set.range b'), hSub, Submodule.span_span_of_tower]
  have hShort : ∀ y ∈ span ℝ (Set.range b'), y ≠ 0 → isTraceFreeDualVector (span ℤ (Set.range b')) y → 1 ≤ ρ * ‖y‖ := by
    rw [hSpan, hSub]
    exact hρ
  have hgs := gram_schmidt_le_of_dual_minimum E d b' ρ hb' hProp hShort
  obtain ⟨u, hu, hxu⟩ := gramSchmidt_lattice_approximation E d b' hb' x (by rw [hSpan]; exact hx)
  refine ⟨u, by rw [← hSub]; exact hu, ?_⟩
  have hc : 0 ≤ (d : ℝ) * ρ := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · exact (norm_nonneg _).trans (hgs ⟨0, hd⟩)
  have hsum : ∑ i, ‖gramSchmidt ℝ b' i‖ ^ 2 ≤ d * ((d : ℝ) * ρ) ^ 2 := by
    calc ∑ i, ‖gramSchmidt ℝ b' i‖ ^ 2 ≤ ∑ _i : Fin d, ((d : ℝ) * ρ) ^ 2 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hgs i) 2
      _ = d * ((d : ℝ) * ρ) ^ 2 := by simp
  have hR : 0 ≤ (d : ℝ) * √d * ρ / 2 := by
    nlinarith [mul_nonneg (Real.sqrt_nonneg (d : ℝ)) hc]
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) hR two_ne_zero]
  have hsq : (√(d : ℝ)) ^ 2 = d := Real.sq_sqrt (Nat.cast_nonneg d)
  calc ‖x - u‖ ^ 2 ≤ (∑ i, ‖gramSchmidt ℝ b' i‖ ^ 2) / 4 := hxu
    _ ≤ d * ((d : ℝ) * ρ) ^ 2 / 4 := by gcongr
    _ = ((d : ℝ) * √d * ρ / 2) ^ 2 := by rw [div_pow, mul_pow, mul_pow, mul_pow, hsq]; ring

end ArithmeticCore.NumberFields
