/- Reading edition
Combines a diagonal estimate, a case split into dominance configurations, and three
case-wise bounds to derive an additive energy bound for weighted sphere points from
orthogonal pair counts.
-/

module
public import P.Arithmetic.S.SphereAdditiveEnergyCaseSplit

@[expose] public section

noncomputable section
namespace ArithmeticCore.IntegralPointCounting2.HasFourVertexRepresentation

theorem sphere_energy_of_pair_count (hQ : quadrupleSumMonotoneFacts) (hD : DegenerateEnergyBound) (hC :
    DegenerateOrPrimitiveDominance) (hS : SumLeadEnergyBound)
    (hT : secondDominantCaseBound) (hU : thirdDominantCaseBound) (C : ℝ → ℝ) (hP : orthogonalPairCountBound C) :
    sphereEnergyBound (fun ε => 3 + 3 * C ε * 4 ^ ε) := by
  intro ε hε n a hn
  set m := sphereL2NormSq 4 n a ^ 2
  have hm : 0 ≤ m := sq_nonneg _
  have h1 : (1 : ℝ) ≤ (n : ℝ) ^ ε := Real.one_le_rpow (by exact_mod_cast hn) hε.le
  have hS' := hS C hP ε hε n a hn
  have hT' := hT C hP ε hε n a hn
  have hU' := hU C hP ε hε n a hn
  have hD' := hD 4 n a
  have hmono := (hQ 4 n (fun x₁ x₂ x₃ x₄ => x₁ + x₂ = x₃ + x₄)
    (fun x₁ x₂ x₃ x₄ => (x₁ + x₂ = x₃ + x₄ ∧ (x₁ + x₂ = 0 ∨ x₁ = x₃ ∨ x₁ = x₄)) ∨
      ((x₁ + x₂ = x₃ + x₄ ∧ dominatesPrimitive (x₁ + x₂) (x₁ - x₃) (x₁ - x₄)) ∨
      ((x₁ + x₂ = x₃ + x₄ ∧ dominatesPrimitive (x₁ - x₃) (x₁ + x₂) (x₁ - x₄)) ∨
      (x₁ + x₂ = x₃ + x₄ ∧ dominatesPrimitive (x₁ - x₄) (x₁ + x₂) (x₁ - x₃))))) a).1 (by
        intro x₁ x₂ x₃ x₄ h
        rcases hC 4 x₁ x₂ x₃ x₄ h with h' | h' | h' | h' <;> tauto)
  have e1 := (hQ 4 n (fun x₁ x₂ x₃ x₄ => x₁ + x₂ = x₃ + x₄ ∧ (x₁ + x₂ = 0 ∨ x₁ = x₃ ∨ x₁ = x₄))
    (fun x₁ x₂ x₃ x₄ => (x₁ + x₂ = x₃ + x₄ ∧ dominatesPrimitive (x₁ + x₂) (x₁ - x₃) (x₁ - x₄)) ∨
      ((x₁ + x₂ = x₃ + x₄ ∧ dominatesPrimitive (x₁ - x₃) (x₁ + x₂) (x₁ - x₄)) ∨
      (x₁ + x₂ = x₃ + x₄ ∧ dominatesPrimitive (x₁ - x₄) (x₁ + x₂) (x₁ - x₃)))) a).2.1
  have e2 := (hQ 4 n (fun x₁ x₂ x₃ x₄ => x₁ + x₂ = x₃ + x₄ ∧ dominatesPrimitive (x₁ + x₂) (x₁ - x₃) (x₁ - x₄))
    (fun x₁ x₂ x₃ x₄ => (x₁ + x₂ = x₃ + x₄ ∧ dominatesPrimitive (x₁ - x₃) (x₁ + x₂) (x₁ - x₄)) ∨
      (x₁ + x₂ = x₃ + x₄ ∧ dominatesPrimitive (x₁ - x₄) (x₁ + x₂) (x₁ - x₃))) a).2.1
  have e3 := (hQ 4 n (fun x₁ x₂ x₃ x₄ => x₁ + x₂ = x₃ + x₄ ∧ dominatesPrimitive (x₁ - x₃) (x₁ + x₂) (x₁ - x₄))
    (fun x₁ x₂ x₃ x₄ => x₁ + x₂ = x₃ + x₄ ∧ dominatesPrimitive (x₁ - x₄) (x₁ + x₂) (x₁ - x₃)) a).2.1
  have h3 : 3 * m ≤ 3 * ((n : ℝ) ^ ε * m) := by nlinarith
  unfold sphereAdditiveEnergy
  nlinarith [hmono, e1, e2, e3, hS', hT', hU', hD', h3]

end ArithmeticCore.IntegralPointCounting2.HasFourVertexRepresentation
