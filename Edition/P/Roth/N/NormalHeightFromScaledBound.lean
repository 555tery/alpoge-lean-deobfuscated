/- Reading edition
Introduces a statement comparing affine heights under coordinatewise scaling, then shifts
a constant by the dimension to convert a scaled height bound into a computable normal
height bound.
-/

module
public import P.Roth.U.UnitEquationAndIntegerRadicalReductions

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField

def AffineHeightScalingStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (a x : Fin (n + 1) → K), (∀ i, a i ≠ 0) →
    0 ≤ absoluteLogProjectiveHeight a ∧ absoluteLogProjectiveHeight x ≤ absoluteLogProjectiveHeight (fun i =>
        a i * x i) + n * absoluteLogProjectiveHeight a

def dimensionShiftedConstant (A : ℕ → ℕ → ℕ → ℕ) (n d t : ℕ) : ℕ := A n d t + n

theorem normal_height_bound_of_scaled_bound {A : ℕ → ℕ → ℕ → ℕ} (hN : UniformZeroSumRadicalBound A) (hC :
    AffineHeightScalingStatement) (hB : FormHeightAndSupNormLowerBounds) :
    WeightedZeroSumHeightBounds (dimensionShiftedConstant A) := by
  intro n d t hn K _ _ hd a x ha hsum hNormV
  obtain ⟨ha0, hx⟩ := hC K n a x ha
  have key := hN n d t hn K hd (fun i => a i * x i) hsum hNormV
  obtain ⟨_, hAD⟩ := hB.1 K 0 (fun _ => 0)
  have hD0 : 0 ≤ Real.log |(discr K : ℝ)| := by simp only [formHeightWithDiscriminant] at hAD; linarith
  have hcast : (dimensionShiftedConstant A n d t : ℝ) = (A n d t : ℝ) + n := by simp only [dimensionShiftedConstant]; push_cast; ring
  rw [hcast]
  have hNonneg : (0 : ℝ) ≤ A n d t := Nat.cast_nonneg _
  have hnNonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : (A n d t : ℝ) * (1 + Real.log |(discr K : ℝ)|) ≤
      (A n d t : ℝ) * (1 + Real.log |(discr K : ℝ)| + absoluteLogProjectiveHeight a) := mul_le_mul_of_nonneg_left (by linarith) hNonneg
  have h2 : (n : ℝ) * absoluteLogProjectiveHeight a ≤ (n : ℝ) * (1 + Real.log |(discr K : ℝ)| + absoluteLogProjectiveHeight a) :=
    mul_le_mul_of_nonneg_left (by linarith) hnNonneg
  have e1 : ((A n d t : ℝ) + n) * (1 + Real.log |(discr K : ℝ)| + absoluteLogProjectiveHeight a) =
      (A n d t : ℝ) * (1 + Real.log |(discr K : ℝ)| + absoluteLogProjectiveHeight a) + (n : ℝ) * (1 +
          Real.log |(discr K : ℝ)| + absoluteLogProjectiveHeight a) := by
    ring
  rw [e1]
  linarith

theorem computable_bound_of_zero_sum_radical (h : ComputableZeroSumRadicalBound) (hC : AffineHeightScalingStatement)
    (hB : FormHeightAndSupNormLowerBounds) : ComputableWeightedZeroSumBounds := by
  obtain ⟨A, hA, hW⟩ := h
  exact ⟨fun p => A p + p.1, Primrec.nat_add.to_comp.comp hA Computable.fst,
    normal_height_bound_of_scaled_bound hW hC hB⟩

end ArithmeticCore.Roth2.Subspace2
