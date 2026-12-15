/- Reading edition
Shows that a separating element defines a canonical differential divisor of degree 2g − 2
and computes the dimensions of canonical and pluricanonical spaces.
-/

module
public import P.AdditionalResults.R.ResidueSumDifferential

@[expose] public section

noncomputable section

open coordinateData.V IntermediateField
open scoped WithZero

namespace FunctionFields

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [hasGraphSizeBound k F]

theorem isCanonicalDivisor_differentialDivisor {x : F} (hx : IsSeparatingElement k x) : IsCanonicalDivisor (differentialDivisor k x) := by
  obtain ⟨ω, hω, -⟩ := exists_differential_canonical hx
  exact hω.is_canonical_divisor

theorem degree_and_dimension_differentialDivisor {x : F} (hx : IsSeparatingElement k x) :
    (differentialDivisor k x).degree = 2 * (genus2 k F : ℤ) - 2 ∧ divisorSpaceDimension (differentialDivisor k x) = genus2 k F :=
  (isCanonicalDivisor_differentialDivisor hx).indexWeight

theorem finrank_pluricanonicalSpace {x : F} (hx : IsSeparatingElement k x) {n : ℕ} (hn : 2 ≤ n) (hg : 2 ≤ genus2 k F) :
    (Module.finrank k (pluricanonicalSpace k x n) : ℤ) = (2 * n - 1) * ((genus2 k F : ℤ) - 1) := by
  obtain ⟨hXSpec, -⟩ := degree_and_dimension_differentialDivisor hx
  have hIntSmulSpec := isCanonicalDivisor_differentialDivisor hx ((n : ℤ) • differentialDivisor k x)
  have hsub : differentialDivisor k x - (n : ℤ) • differentialDivisor k x = (1 - (n : ℤ)) • differentialDivisor k x := by
    rw [sub_smul, one_smul]
  have hneg : (differentialDivisor k x - (n : ℤ) • differentialDivisor k x).degree < 0 := by
    rw [hsub, map_zsmul, hXSpec, smul_eq_mul]
    have h1 : (1 : ℤ) - n < 0 := by omega
    have h2 : (0 : ℤ) < 2 * (genus2 k F : ℤ) - 2 := by omega
    nlinarith
  have hSubSmulVanish : divisorSpaceDimension (differentialDivisor k x - (n : ℤ) • differentialDivisor k x) = 0 := by
    rw [divisorSpaceDimension, riemann_roch_eq_bot_of_degree_neg hneg, finrank_bot]
  rw [hSubSmulVanish, map_zsmul, hXSpec, smul_eq_mul] at hIntSmulSpec
  change (divisorSpaceDimension ((n : ℤ) • differentialDivisor k x) : ℤ) = _
  push_cast at hIntSmulSpec
  linear_combination hIntSmulSpec

end FunctionFields
