/- Reading edition
Evaluates weighted derivative determinants and defect place log-sums on the empty index
set, then proves the empty-set specialization of the system bound.
-/

import P.Arithmetic.W.WeightedMinorHeightReductions

noncomputable section
namespace ArithmeticCore.WeightedCopyFamily
open NumberField Height MvPolynomial Module HeightFunctions

namespace EmptySetBoundReduction

theorem log_deriv_det_empty {F σ ι : Type} [Field F] [Fintype σ] [DecidableEq σ] (x : ι → F) (v : σ → ι → F)
    (I J : σ → ι) : weightedMinor (∅ : Set ι) x v I J = (Matrix.of fun s t => v s (I t)).det := by
  simp [weightedMinor]

theorem defect_log_sum_empty {F : Type} [Field F] [NumberField F] {ι B : Type} (β : ι → B) (x : ι → F) :
    blockRadical β (∅ : Set ι) x = 0 := by
  simp [blockRadical]

end EmptySetBoundReduction

open EmptySetBoundReduction in
theorem empty_set_bound_reduction_holds : EmptySetBoundReduction := by
  intro e C h n σ ν L _ _ _ _ _ _ β ρ Λ hΛ hcard hUpper F _ _ x v _ _ hZeroTerm hDetAux4 hWitness hDual
  obtain rfl : Λ = ∅ := hΛ.resolve_left id
  rcases h n σ ν L β ρ hcard hUpper F x v hZeroTerm hDetAux4 hWitness hDual with hH | hle
  · exact Or.inl hH
  · right
    simp only [log_deriv_det_empty, defect_log_sum_empty]
    refine le_trans (logHeight_comp_le
      (fun p : {p : (σ → σ ⊕ ν) × (σ → σ ⊕ ν) // β ∘ p.1 = β ∘ .inl ∧ β ∘ p.2 = β ∘ .inl} =>
        (⟨p.1.1, p.2.1⟩ : {I : σ → σ ⊕ ν // β ∘ I = β ∘ .inl}))
      (fun I : {I : σ → σ ⊕ ν // β ∘ I = β ∘ .inl} => (Matrix.of fun s t => v s (I.1 t)).det)) ?_
    have hC : (C n (finrank ℚ F) : ℝ) * (1 + Real.log |(discr F : ℝ)|) =
        C n (finrank ℚ F) * Real.log |(discr F : ℝ)| + C n (finrank ℚ F) := by ring
    linarith

end ArithmeticCore.WeightedCopyFamily
