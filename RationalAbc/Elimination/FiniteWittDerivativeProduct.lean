import RationalAbc.Elimination.FiniteWittDerivativeFamily

/-!
# Multiplication of restricted Witt derivatives

Project 11, P.M21505:79–89,119–146. Original mathematics:
Alpöge–Anonymous–Claude.

Apply the already translated coefficient composition theorem to the
restricted family. The resulting product formula involves only its
finite support. This is the coefficient form of the representation
law, before the passage to commutative polynomial coefficients.
-/

open MvPolynomial Finsupp
open RationalAbcReading.WeightedCount RationalAbcReading.WeightedCount.Support
open RationalAbcReading.Auxiliary RationalAbcReading.Certificates
noncomputable section
namespace RationalAbcReading.Elimination

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    {dep : ι → ℕ} {K : Type} [Field K]

theorem finiteWittDerivatives_zero (N : ℝ) :
    finiteWittDerivatives p dep K N (0 : WittMultiIndex dep) = 1 := by
  refine LinearMap.ext fun Q => Subtype.ext ?_
  rw [finiteWittDerivatives_apply, derivative_zero]
  rfl

-- Adapted from P.M21505:79–89.
theorem finiteWittDerivatives_mul (N : ℝ) (I J : WittMultiIndex dep) :
    finiteWittDerivatives p dep K N I * finiteWittDerivatives p dep K N J =
      ∑ L ∈ (finiteWittDerivatives p dep K N).support,
        (wittDerivative p K J (monomial L 1)).coeff I •
          finiteWittDerivatives p dep K N L := by
  classical
  let t := finiteWittDerivatives p dep K N
  let s := (finite_slotDegree (p := p) (slotDegree p I + slotDegree p J)).toFinset
  have hprod : t I * t J =
      ∑ L ∈ s, (wittDerivative p K J (monomial L 1)).coeff I • t L := by
    refine LinearMap.ext fun Q => Subtype.ext ?_
    simp only [t, Module.End.mul_apply, finiteWittDerivatives_apply,
      LinearMap.sum_apply, Submodule.coe_sum, LinearMap.smul_apply, Submodule.coe_smul]
    have h := congrArg (fun g : Module.End K (WittCoordinatePolynomial K dep) =>
      g (Q : WittCoordinatePolynomial K dep)) (derivative_comp (p := p) (K := K) I J)
    simpa only [Module.End.mul_apply, LinearMap.sum_apply, LinearMap.smul_apply, s] using h
  change t I * t J = ∑ L ∈ t.support, _ • t L
  rw [hprod]
  have h₁ : (∑ L ∈ s, (wittDerivative p K J (monomial L 1)).coeff I • t L) =
      ∑ L ∈ s ∪ t.support, (wittDerivative p K J (monomial L 1)).coeff I • t L := by
    refine Finset.sum_subset Finset.subset_union_left fun L _ hL => ?_
    have hz : (wittDerivative p K J (monomial L 1)).coeff I = 0 := by
      by_contra hn
      obtain ⟨b, hb, e⟩ := support_derivative (MvPolynomial.mem_support_iff.2 hn)
      rw [Finset.mem_singleton.1 (support_monomial_subset hb)] at e
      exact hL ((Set.Finite.mem_toFinset _).2 e)
    rw [hz, zero_smul]
  have h₂ : (∑ L ∈ t.support, (wittDerivative p K J (monomial L 1)).coeff I • t L) =
      ∑ L ∈ s ∪ t.support, (wittDerivative p K J (monomial L 1)).coeff I • t L := by
    refine Finset.sum_subset Finset.subset_union_right fun L _ hL => ?_
    rw [Finsupp.notMem_support_iff.mp hL, smul_zero]
  exact h₁.trans h₂.symm

end RationalAbcReading.Elimination
