/- Reading edition
Defines per-prime statements for lift intersections, join defect sums away from q, and
upper, sup, inf and lower relative height bounds. Proves lift intersection compatibility
and assembles them into the triangle inequalities.
-/

import P.NumberFields.R.RelativeHeightAndFiberEstimateStatements

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.StrictMeasuredSystem
open AuxiliaryTheory NumberField ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates ArithmeticCore.NumberFields.BoxEstimates

def LiftInfCompat : Prop :=
  ∀ (A : LocalExpansionData) (ℓ : Nat.Primes) (U U' : A.M.Sub Unit), A.B.placeImage ℓ (U ⊓ U') =
      A.B.placeImage ℓ U ⊓ A.B.placeImage ℓ U'

def JoinDefectSummable : Prop :=
  ∀ (A : LocalExpansionData) (U U' : A.M.Sub Unit), A.Generated U → A.Generated U' →
    (∀ ℓ : Nat.Primes, (A.bracket2 ℓ).T.rel (A.B.placeImage ℓ (U ⊔ U')) (A.B.placeImage ℓ U ⊔ A.B.placeImage ℓ U') ≠ ∞) ∧
    Summable fun ℓ : Nat.Primes => Real.log ℓ * A.B.localJoinDefect ℓ U U'

def JoinDefectAwayBound : Prop :=
  ∀ (A : LocalExpansionData) (q : Nat.Primes) (U U' : A.M.Sub Unit) (s : Finset Nat.Primes), A.Generated U →
      A.Generated U' → q ∉ s →
    ∑ ℓ ∈ s, Real.log ℓ * A.B.localJoinDefect ℓ U U' ≤ A.B.joinDefectAwayFrom q U U'

def RelHeightUpper : Prop :=
  ∀ (A : LocalExpansionData) (ℓ : Nat.Primes) (a : A.CoordPolynomial) (U U' : A.M.Sub Unit), a ≠ 0 →
    A.B.frobeniusRelativeValue ℓ a U U' ≤ (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F *
        ValuedLattice.rel U U'

def RelHeightSup : Prop :=
  ∀ (A : LocalExpansionData) (ℓ : Nat.Primes) (a : A.CoordPolynomial) (U U' V : A.M.Sub Unit), a ≠ 0 → A.Generated U → A.Generated U' →
    A.B.frobeniusRelativeValue ℓ a (U ⊔ U') V ≤ A.B.frobeniusRelativeValue ℓ a U V + A.B.frobeniusRelativeValue ℓ a U' V + A.B.localJoinDefect ℓ U U'

def RelHeightInf : Prop :=
  ∀ (A : LocalExpansionData) (ℓ : Nat.Primes) (a : A.CoordPolynomial) (U U' V : A.M.Sub Unit), a ≠ 0 → A.Generated U → A.Generated U' →
    A.B.frobeniusRelativeValue ℓ a V (U ⊓ U') ≤ A.B.frobeniusRelativeValue ℓ a V U + A.B.frobeniusRelativeValue ℓ a V U' + A.B.localJoinDefect ℓ U U'

def RelHeightLower : Prop :=
  ∀ (A : LocalExpansionData) (ℓ : Nat.Primes) (a : A.CoordPolynomial) (U U' : A.M.Sub Unit), a ≠ 0 → A.Generated U → A.Generated U' →
    (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F * ValuedLattice.rel U U' ≤
      A.B.frobeniusRelativeValue ℓ a U U' + A.B.localJoinDefect ℓ U U'

def LogNormFormula : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q : Nat.Primes) (a : 𝓞 F), a ≠ 0 →
    logNorm2 a = ∑ ℓ ∈ EffectiveMixedShimuraModelForm.FinitePlace2.supportFunction (Algebra.norm ℤ a).natAbs,
      Real.log ℓ * ((padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ F) ∧
    logNormAwayFrom q a = ∑ ℓ ∈ (EffectiveMixedShimuraModelForm.FinitePlace2.supportFunction (Algebra.norm ℤ a).natAbs).erase q,
      Real.log ℓ * ((padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ F)

def PoweredBoundAssembly : Prop := RelHeightUpper → LogNormFormula → RelativeHeightAwayBounds

def TriangleAssembly : Prop := RelHeightSup → RelHeightInf → RelHeightLower → LogNormFormula → JoinDefectAwayBound →
    RelativeHeightAwayJoinMeetBounds

end ArithmeticCore.NumberFields.BoxEstimates.StrictMeasuredSystem

end

end

namespace ArithmeticCore.NumberFields.BoxEstimates.StrictMeasuredSystem
open ArithmeticCore.NumberFields.BoxEstimates

theorem powered_bound_of_assembly (assemble : PoweredBoundAssembly) (le : RelHeightUpper) (hAssemblyAux : LogNormFormula) :
    RelativeHeightAwayBounds :=
  assemble le hAssemblyAux

theorem triangle_of_assembly (assemble : TriangleAssembly) (lift_inf_compat : LiftInfCompat) (summable : JoinDefectSummable)
    (index_formula_away_from : JoinDefectSummable → JoinDefectAwayBound) (sup : JoinDefectSummable → RelHeightSup)
    (inf : LiftInfCompat → JoinDefectSummable → RelHeightInf) (lower : JoinDefectSummable → RelHeightLower)
    (hAssemblyAux : LogNormFormula) :
    RelativeHeightAwayJoinMeetBounds :=
  assemble (sup summable) (inf lift_inf_compat summable) (lower summable) hAssemblyAux (index_formula_away_from summable)

end ArithmeticCore.NumberFields.BoxEstimates.StrictMeasuredSystem

noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.StrictMeasuredSystem
open AuxiliaryTheory ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

theorem lift_inf_compat : LiftInfCompat := by
  intro A ℓ U U'
  have h := A.B.frobeniusLift_comap ℓ (1 : Matrix Unit Unit ℤ) U U'
  have hc : intMatrixCast A.F (1 : Matrix Unit Unit ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  rw [hc] at h
  simpa only [SubmoduleModel.Sub.comap_one] using h

end ArithmeticCore.NumberFields.BoxEstimates.StrictMeasuredSystem

end

section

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
  intro sup inf lower hAssemblyAux index_formula_away_from A q a U U' V ha hU hU'
  classical
  set s := (EffectiveMixedShimuraModelForm.FinitePlace2.supportFunction (Algebra.norm ℤ a).natAbs).erase q with hs
  have hq : q ∉ s := Finset.notMem_erase q _
  have hidx := index_formula_away_from A q U U' s hU hU' hq
  have hlen : ∀ W W', A.B.relativeHeightAwayFrom q a W W' = ∑ ℓ ∈ s, Real.log ℓ * A.B.frobeniusRelativeValue ℓ a W W' :=
      fun W W' => by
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
  · have hRel := (hAssemblyAux A.F q a ha).2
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

end

end
