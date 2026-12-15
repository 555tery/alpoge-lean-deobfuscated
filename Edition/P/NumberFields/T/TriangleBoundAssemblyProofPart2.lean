/- Reading edition
Proves monotonicity of log ℓ-weighted finite prime sums and uses it to combine per-prime
sup, inf and lower estimates with log-norm formulas and away-from-q join bounds into the
triangle inequalities.
-/

import P.NumberFields.R.RelativeHeightAndJoinDefectEstimatesPart2

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.StrictMeasuredSystem
open AuxiliaryTheory NumberField ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates ArithmeticCore.NumberFields.BoxEstimates

namespace TriangleAssembly

theorem sum_log_mul_le_sum_log_mul2 (s : Finset Nat.Primes) {f g : Nat.Primes → ℝ} (h : ∀ ℓ, f ℓ ≤ g ℓ) :
    ∑ ℓ ∈ s, Real.log ℓ * f ℓ ≤ ∑ ℓ ∈ s, Real.log ℓ * g ℓ :=
  Finset.sum_le_sum fun ℓ _ =>
    mul_le_mul_of_nonneg_left (h ℓ) (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le))

end TriangleAssembly

open TriangleAssembly in
theorem assemble_triangle : TriangleAssembly := by
  intro sup inf lower upper index_formula_away_from A q a U U' V ha hU hU'
  classical
  set s := (EffectiveMixedShimuraModelForm.FinitePlace2.supportFunction (Algebra.norm ℤ a).natAbs).erase q with hs
  have hq : q ∉ s := Finset.notMem_erase q _
  have hidx := index_formula_away_from A q U U' s hU hU' hq
  have hlen : ∀ W W', A.B.relativeHeightAwayFrom q a W W' = ∑ ℓ ∈ s, Real.log ℓ * A.B.frobeniusRelativeValue ℓ a W W' := fun W W' => by
    simp only [ArithmeticModel2.relativeHeightAwayFrom, hs]
  refine ⟨?_, ?_, ?_⟩
  · have key : ∑ ℓ ∈ s, Real.log ℓ * A.B.frobeniusRelativeValue ℓ a (U ⊔ U') V ≤
        ∑ ℓ ∈ s, Real.log ℓ * A.B.frobeniusRelativeValue ℓ a U V + ∑ ℓ ∈ s, Real.log ℓ * A.B.frobeniusRelativeValue ℓ a U' V +
          ∑ ℓ ∈ s, Real.log ℓ * A.B.localJoinDefect ℓ U U' := by
      simp only [← Finset.sum_add_distrib, ← mul_add]
      exact sum_log_mul_le_sum_log_mul2 s fun ℓ => sup A ℓ a U U' V ha hU hU'
    rw [hlen, hlen, hlen]
    linarith
  · have key : ∑ ℓ ∈ s, Real.log ℓ * A.B.frobeniusRelativeValue ℓ a V (U ⊓ U') ≤
        ∑ ℓ ∈ s, Real.log ℓ * A.B.frobeniusRelativeValue ℓ a V U + ∑ ℓ ∈ s, Real.log ℓ * A.B.frobeniusRelativeValue ℓ a V U' +
          ∑ ℓ ∈ s, Real.log ℓ * A.B.localJoinDefect ℓ U U' := by
      simp only [← Finset.sum_add_distrib, ← mul_add]
      exact sum_log_mul_le_sum_log_mul2 s fun ℓ => inf A ℓ a U U' V ha hU hU'
    rw [hlen, hlen, hlen]
    linarith
  · have hRel := (upper A.F q a ha).2
    have key : logNormAwayFrom q a * ValuedLattice.rel U U' ≤
        ∑ ℓ ∈ s, Real.log ℓ * A.B.frobeniusRelativeValue ℓ a U U' + ∑ ℓ ∈ s, Real.log ℓ * A.B.localJoinDefect ℓ U U' := by
      rw [hRel, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun ℓ _ => ?_
      rw [mul_assoc, ← mul_add]
      exact mul_le_mul_of_nonneg_left (lower A ℓ a U U' ha hU hU')
        (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le))
    rw [hlen]
    linarith

end ArithmeticCore.NumberFields.BoxEstimates.StrictMeasuredSystem
