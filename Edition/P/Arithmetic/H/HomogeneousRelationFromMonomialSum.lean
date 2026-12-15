/- Reading edition
Constructs a nonzero homogeneous polynomial with bounded coefficients from a vanishing
linear combination of distinct monomials of equal degree.
-/

module
public import P.Arithmetic.A.AuxiliaryArithmeticPrerequisites

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.Constants2.AuxiliaryParameterEstimates
open MvPolynomial NumberField
open ArithmeticCore.HeightElimination (logHouse)

namespace HomogeneousRelationOfMonomialSum

theorem logHouse_zero {F : Type} [Field F] [NumberField F] : logHouse (0 : 𝓞 F) = 0 := by
  simp [logHouse, NumberField.house]

theorem coeff_sum_monomials_of_injective {σ μ R : Type} [Fintype μ] [CommSemiring R] (mon : μ → σ →₀ ℕ)
    (hMonInj : Function.Injective mon) (c : μ → R) (b : μ) :
    (∑ i, monomial (mon i) (c i)).coeff (mon b) = c b := by
  classical
  rw [coeff_sum, Finset.sum_eq_single b]
  · simp
  · intro i _ hi
    simp [coeff_monomial, hMonInj.ne hi]
  · simp

theorem coeff_sum_monomials_of_not_mem {σ μ R : Type} [Fintype μ] [CommSemiring R] (mon : μ → σ →₀ ℕ) (c : μ → R)
    (a : σ →₀ ℕ) (ha : ∀ b, mon b ≠ a) : (∑ i, monomial (mon i) (c i)).coeff a = 0 := by
  classical
  rw [coeff_sum]
  exact Finset.sum_eq_zero fun i _ => by simp [coeff_monomial, ha i]

end HomogeneousRelationOfMonomialSum

open HomogeneousRelationOfMonomialSum in
theorem homogeneous_relation_of_monomial_sum : HomogeneousRelationOfMonomialSum := by
  intro σ μ _ κ mon hMonInj hMonAux F _ _ y L c hL hc hc0 hrel
  refine ⟨∑ b, monomial (mon b) (c b), ?_, ?_, ?_, ?_⟩
  · obtain ⟨b, hb⟩ := Function.ne_iff.mp hc0
    intro h
    exact hb (by rw [← coeff_sum_monomials_of_injective mon hMonInj c b, h]; simp)
  · exact IsHomogeneous.sum _ _ _ fun b _ => isHomogeneous_monomial (c b) (hMonAux b)
  · intro a
    by_cases ha : ∃ b, mon b = a
    · obtain ⟨b, rfl⟩ := ha
      rw [coeff_sum_monomials_of_injective mon hMonInj c b]
      exact hc b
    · push Not at ha
      rw [coeff_sum_monomials_of_not_mem mon c a ha, logHouse_zero]
      exact hL
  · simpa [map_sum, eval_monomial] using hrel

end ArithmeticCore.ExtendedVars.Constants2.AuxiliaryParameterEstimates
