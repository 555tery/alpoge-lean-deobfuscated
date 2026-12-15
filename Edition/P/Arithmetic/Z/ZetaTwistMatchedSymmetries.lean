/- Reading edition
Shows matched quadruples remain matched under swapping middle coordinates and twisting by
an eighth root of −1, and deduces balanced pair maxima from a Wronskian criterion.
-/

import P.Arithmetic.N.NormalizationByLastCoordinate

noncomputable section
namespace ArithmeticCore.GaussNorm
open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem wronskPair_zeta_twist (a : Fin 4 → F) (ζ : F) (hc : D ζ = 0) (i j : Fin 4) :
    derivativeBracket D ![a 0, ζ * a 3, a 2, ζ * a 1] i j = ![1, ζ, 1, ζ] i * ![1, ζ, 1,
        ζ] j * derivativeBracket D a (![0, 3, 2, 1] i) (![0, 3, 2, 1] j) := by
  fin_cases i <;> fin_cases j <;> simp [derivativeBracket, Derivation.leibniz, hc] <;> ring

theorem matched_swap_middle {a : Fin 4 → F} (s : ExistsOcticWithUniqueSingularRoot.NondegenerateSolution D a) :
    ExistsOcticWithUniqueSingularRoot.NondegenerateSolution D ![a 0, a 2, a 1, a 3] := by
  obtain ⟨e, n, ⟨firstPairLogDeriv, three_le_two_pow_I_one, one_le_Co⟩, m⟩ := s
  refine ⟨?_, fun k => ?_, ⟨three_le_two_pow_I_one, firstPairLogDeriv, ?_⟩, fun k l hCeil => ?_⟩
  · simp; linear_combination e
  · fin_cases k <;> simp [n]
  · simpa using one_le_Co
  · have : derivativeBracket D ![a 0, a 2, a 1, a 3] k l = derivativeBracket D a (![0, 2, 1, 3] k) (![0, 2, 1, 3] l) := by
      fin_cases k <;> fin_cases l <;> simp [derivativeBracket]
    rw [this]; apply m
    fin_cases k <;> fin_cases l <;> simp_all

theorem matched_zeta_twist {a : Fin 4 → F} {ζ : F} (hz : ζ ^ 8 = -1) (hc : D ζ = 0) (s :
    ExistsOcticWithUniqueSingularRoot.NondegenerateSolution D a) :
    ExistsOcticWithUniqueSingularRoot.NondegenerateSolution D ![a 0, ζ * a 3, a 2, ζ * a 1] := by
  obtain ⟨e, n, ⟨firstPairLogDeriv, three_le_two_pow_I_one, one_le_Co⟩, m⟩ := s
  have hZero : ζ ≠ 0 := by rintro rfl; norm_num at hz
  have hProduct4 : ∀ x : F, (ζ * x) ^ 8 = -x ^ 8 := fun x => by rw [mul_pow, hz]; ring
  refine ⟨?_, fun k => ?_, ⟨?_, by simpa using three_le_two_pow_I_one, ?_⟩, fun k l hCeil => ?_⟩
  · simp [hProduct4]; linear_combination e
  · fin_cases k <;> simp [n, hZero]
  · simp [hProduct4]; intro h; exact one_le_Co (by linear_combination h)
  · simp [hProduct4]; intro h; exact firstPairLogDeriv (by linear_combination h)
  · rw [wronskPair_zeta_twist a ζ hc]
    have hWitness : ∀ k : Fin 4, ![1, ζ, 1, ζ] k ≠ 0 := fun k => by fin_cases k <;> simp [hZero]
    refine mul_ne_zero (mul_ne_zero (hWitness k) (hWitness l)) (m _ _ ?_)
    fin_cases k <;> fin_cases l <;> simp_all

theorem matched_weightedColumnBlocks {a : Fin 4 → F} {ζ : F} (hz : ζ ^ 8 = -1) (hc : D ζ = 0) (s :
    ExistsOcticWithUniqueSingularRoot.NondegenerateSolution D a) (i : Fin 3) :
    ExistsOcticWithUniqueSingularRoot.NondegenerateSolution D (ExistsOcticWithUniqueSingularRoot.reorderCoordinates ζ i a) := by
  fin_cases i
  · exact s
  · exact matched_swap_middle s
  · exact matched_zeta_twist hz hc s

theorem balancedPairMaxima_of_matched [CharZero K] {a : Fin 4 → F} (hf : RegularDerivationWithConstantKernel D)
    (w : ExistsOcticWithUniqueSingularRoot.OcticMinorNonvanishingAndPlaceRegularity) (s :
    ExistsOcticWithUniqueSingularRoot.NondegenerateSolution D a) :
    ExistsOcticWithUniqueSingularRoot.HasBalancedPairMaxima K a := by
  obtain ⟨e, n, ⟨firstPairLogDeriv, three_le_two_pow_I_one, one_le_Co⟩, m⟩ := s
  have h := w K F D ![1, -1, -1, 1] a hf (fun i => ⟨by fin_cases i <;> simp, n i⟩)
    (by simp [Fin.sum_univ_four]; linear_combination e)
    (fun i j hij => by
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
      all_goals first
        | exact fun h => firstPairLogDeriv (by linear_combination h)
        | exact fun h => three_le_two_pow_I_one (by linear_combination h)
        | exact fun h => one_le_Co (by linear_combination h)
        | exact fun h => firstPairLogDeriv (by linear_combination -h)
        | exact fun h => three_le_two_pow_I_one (by linear_combination -h)
        | exact fun h => one_le_Co (by linear_combination -h)
        | exact fun h => firstPairLogDeriv (by linear_combination e + h)
        | exact fun h => three_le_two_pow_I_one (by linear_combination e + h)
        | exact fun h => one_le_Co (by linear_combination e + h)
        | exact fun h => firstPairLogDeriv (by linear_combination h - e)
        | exact fun h => three_le_two_pow_I_one (by linear_combination h - e)
        | exact fun h => one_le_Co (by linear_combination h - e)
        | exact fun h => firstPairLogDeriv (by linear_combination -h - e)
        | exact fun h => three_le_two_pow_I_one (by linear_combination -h - e)
        | exact fun h => one_le_Co (by linear_combination -h - e)
        | exact fun h => firstPairLogDeriv (by linear_combination e - h)
        | exact fun h => three_le_two_pow_I_one (by linear_combination e - h)
        | exact fun h => one_le_Co (by linear_combination e - h))
    ⟨0, 1, m 0 1 (by decide)⟩
  exact h.2.1

end
end ArithmeticCore.GaussNorm
