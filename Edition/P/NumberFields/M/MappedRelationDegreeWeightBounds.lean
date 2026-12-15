/- Reading edition
Bounds the weighted exponent sums of monomials by a uniform weight bound times total
degree, then shows that relations mapped through a ring hom keep their degree and weight
bounds.
-/

import P.NumberFields.E.ExtendedRelationArithmeticRequirements

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField
open ArithmeticCore.E.PositivelyHomogeneous (stageCount ackermannBound2)

namespace MainProof7

theorem hLamSqBound {ι : Type} (n k : ℕ) (τ : ι → ℝ) (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) (l : ι) :
    ackermannBound2 n k τ l ≤ (n + 1) * k ^ 2 := by
  unfold ackermannBound2 stageCount
  rw [Nat.ceil_le]
  have h := (hτ l).2
  push_cast
  nlinarith [(hτ l).1, show (0 : ℝ) ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 by positivity]

theorem weight_le_bound_mul_exponent_sum {ι : Type} (w : ι → ℕ) (C : ℕ) (hw : ∀ l, w l ≤ C) (a : ι →₀ ℕ) :
    Finsupp.weight w a ≤ C * a.sum fun _ e => e := by
  rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [smul_eq_mul, mul_comm C]
  exact Nat.mul_le_mul_left _ (hw l)

end MainProof7

open MainProof7 in
theorem mapped_relation_degree_weight_bounds : mappedRelationDegreeWeightBounds := by
  intro F _ _ ι κ n k τ ρ R _ σ hτ hRho i
  have hsub := support_map_subset σ (ρ i)
  refine ⟨?_, fun a ha => ?_, ?_⟩
  · exact Finset.sup_le fun a ha => (le_totalDegree (hsub ha)).trans (hRho i)
  · exact Finset.le_sup (f := fun a => Finsupp.weight (ackermannBound2 n k τ) a) (hsub ha)
  · refine Finset.sup_le fun a ha => ?_
    calc Finsupp.weight (ackermannBound2 n k τ) a ≤ (n + 1) * k ^ 2 * a.sum fun _ e => e :=
          weight_le_bound_mul_exponent_sum _ _ (hLamSqBound n k τ hτ) a
      _ ≤ (n + 1) * k ^ 2 * k := Nat.mul_le_mul_left _ ((le_totalDegree ha).trans (hRho i))
      _ = (n + 1) * k ^ 3 := by ring

end ArithmeticCore.NumberFields.PositivelyHomogeneous
