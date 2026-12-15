/- Reading edition
Combines the Riemann–Roch dimension formula with approximation by a single function for
nested divisors whose smaller degree is at least 2g − 1.
-/

import P.Arithmetic.H.HypothesisBundleChainFirstHalf

noncomputable section
namespace ArithmeticCore.Pipeline.LargeDegreeDivisors
open coordinateData.V

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [hasGraphSizeBound k F]

theorem dimension_add_genus_eq_degree_add_one {D : Divisor3 k F} (hD : 2 * (genus2 k F : ℤ) - 1 ≤ D.degree) :
    (divisorSpaceDimension D : ℤ) + genus2 k F = D.degree + 1 := by
  obtain ⟨ω, W, hW⟩ := exists_differential_with_divisor (k := k) (F := F)
  have c := hW.is_canonical_divisor
  obtain ⟨t, ht, -⟩ := hasGraphSizeBound.ex (k := k) (F := F)
  have d := c.indexWeight.1
  have z : divisorSpaceDimension (W - D) = 0 := by
    have : (W - D).degree < 0 := by simp; omega
    rw [divisorSpaceDimension, (DivisorTheory.IsTranscendentalParameter.mk ht).riemann_roch_eq_bot_of_degree_neg this]
    simp
  have := c D
  rw [z] at this
  simpa using this

theorem approx {D E : Divisor3 k F} (hE : E ≤ D) (h : 2 * (genus2 k F : ℤ) - 1 ≤ E.degree) {α : Place2 k F → F}
    (hα : α ∈ boundedAdeleSpace D) : ∃ x ∈ combinedStageValue D, (α - fun _ => x) ∈ boundedAdeleSpace E := by
  have top := bounded_plus_constants_eq_top_of_rr (dimension_add_genus_eq_degree_add_one h)
  have m : (⟨α, D, hα⟩ : adeleSpace k F) ∈ boundedAdelesPlusConstants E := top ▸ Submodule.mem_top
  obtain ⟨f, hf⟩ := mem_bounded_adeles_plus_constants_iff.1 m
  refine ⟨f, ?_, hf⟩
  change (fun _ => f) ∈ boundedAdeleSpace D
  have e : (fun _ => f) = α - (α - fun _ => f) := by abel
  rw [e]
  exact sub_mem hα (bounded_adeles_mono hE hf)

end ArithmeticCore.Pipeline.LargeDegreeDivisors

namespace ArithmeticCore.Pipeline

theorem large_degree_formula_and_approx (_h : HypBase) : LargeDegreeDimensionAndApproximation := by
  intro K L _ _ _ _ _ _
  exact ⟨fun D hD => LargeDegreeDivisors.dimension_add_genus_eq_degree_add_one hD, fun D E hE h α hα => LargeDegreeDivisors.approx hE h hα⟩

end ArithmeticCore.Pipeline
