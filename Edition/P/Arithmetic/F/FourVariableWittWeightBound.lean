/- Reading edition
Combines separate indicator weight bounds for two product variables and two unit variables
with a zero bound on their complement to control arbitrary nonnegative weights.
-/

import P.Arithmetic.A.AuxiliaryVariableDepth
import P.CoordinateModels.R.ReindexingAndWeightFiltrations

noncomputable section
namespace ArithmeticCore.A
open AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.HeightElimination

namespace IndicatorWeightBounds

section gen
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

theorem index_weight_eq_sum_support3 (ω : ι → ℝ) (a : WittMultiIndex dep) :
    indexWeight p ω a = ∑ v ∈ a.support, (a v : ℝ) * (ω v.1.1 * coordWeight p v) := by
  simp only [indexWeight, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]

end gen

section weight_bound_of_four_indicators
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

theorem weight_bound_of_four_indicators {Q : CoordPolynomial K (auxVarDepth r m)} (ω : AuxVar2 r → ℝ) (hω : ∀ x, 0 ≤ ω x) {A B : ℝ}
    (h1 : Q ∈ weightAtMost p (auxVarDepth r m) K (indicatorWeight2 {AuxVar2.initialWeight2}) A)
    (h2 : Q ∈ weightAtMost p (auxVarDepth r m) K (indicatorWeight2 {AuxVar2.prodB}) A)
    (h3 : Q ∈ weightAtMost p (auxVarDepth r m) K (indicatorWeight2 {AuxVar2.unitA}) B)
    (h4 : Q ∈ weightAtMost p (auxVarDepth r m) K (indicatorWeight2 {AuxVar2.unitB}) B)
    (h5 : Q ∈ weightAtMost p (auxVarDepth r m) K (indicatorWeight2 ({AuxVar2.initialWeight2, AuxVar2.prodB, AuxVar2.unitA, AuxVar2.unitB}ᶜ)) 0) :
    Q ∈ weightAtMost p (auxVarDepth r m) K ω (ω AuxVar2.initialWeight2 * A + ω AuxVar2.prodB * A + ω AuxVar2.unitA * B + ω AuxVar2.unitB * B) := by
  classical
  have hS : 0 ≤ ∑ y, ω y := Finset.sum_nonneg fun y _ => hω y
  have hle : ∀ x, ω x ≤ ω AuxVar2.initialWeight2 * indicatorWeight2 {AuxVar2.initialWeight2} x + ω AuxVar2.prodB * indicatorWeight2 {AuxVar2.prodB} x + ω AuxVar2.unitA * indicatorWeight2
      {AuxVar2.unitA} x +
      ω AuxVar2.unitB * indicatorWeight2 {AuxVar2.unitB} x + (∑ y, ω y) * indicatorWeight2 ({AuxVar2.initialWeight2, AuxVar2.prodB, AuxVar2.unitA, AuxVar2.unitB}ᶜ) x := by
    intro x
    have n1 := mul_nonneg (hω AuxVar2.initialWeight2) (SevenSlotEmbedding.indicatorWeight_nonneg {AuxVar2.initialWeight2} x)
    have hProdBWeightNonneg := mul_nonneg (hω AuxVar2.prodB) (SevenSlotEmbedding.indicatorWeight_nonneg {AuxVar2.prodB} x)
    have hUnitAWeightNonneg := mul_nonneg (hω AuxVar2.unitA) (SevenSlotEmbedding.indicatorWeight_nonneg {AuxVar2.unitA} x)
    have hUnitBWeightNonneg := mul_nonneg (hω AuxVar2.unitB) (SevenSlotEmbedding.indicatorWeight_nonneg {AuxVar2.unitB} x)
    have hComplWeightNonneg := mul_nonneg hS (SevenSlotEmbedding.indicatorWeight_nonneg ({AuxVar2.initialWeight2, AuxVar2.prodB, AuxVar2.unitA, AuxVar2.unitB}ᶜ) x)
    by_cases hx : x ∈ ({AuxVar2.initialWeight2, AuxVar2.prodB, AuxVar2.unitA, AuxVar2.unitB} : Finset (AuxVar2 r))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · have : indicatorWeight2 {AuxVar2.initialWeight2} (AuxVar2.initialWeight2 : AuxVar2 r) = 1 := by simp [indicatorWeight2]
        rw [this] at n1 ⊢; linarith
      · have : indicatorWeight2 {AuxVar2.prodB} (AuxVar2.prodB : AuxVar2 r) = 1 := by simp [indicatorWeight2]
        rw [this] at hProdBWeightNonneg ⊢; linarith
      · have : indicatorWeight2 {AuxVar2.unitA} (AuxVar2.unitA : AuxVar2 r) = 1 := by simp [indicatorWeight2]
        rw [this] at hUnitAWeightNonneg ⊢; linarith
      · have : indicatorWeight2 {AuxVar2.unitB} (AuxVar2.unitB : AuxVar2 r) = 1 := by simp [indicatorWeight2]
        rw [this] at hUnitBWeightNonneg ⊢; linarith
    · have : indicatorWeight2 ({AuxVar2.initialWeight2, AuxVar2.prodB, AuxVar2.unitA, AuxVar2.unitB}ᶜ) x = 1 := by
        show (if x ∈ ({AuxVar2.initialWeight2, AuxVar2.prodB, AuxVar2.unitA, AuxVar2.unitB}ᶜ : Finset (AuxVar2 r)) then (1 : ℝ) else 0) = 1
        exact if_pos (Finset.mem_compl.2 hx)
      rw [this] at hComplWeightNonneg ⊢
      have := Finset.single_le_sum (fun y _ => hω y) (Finset.mem_univ x)
      linarith
  refine mem_weightAtMost_iff.2 fun a ha => ?_
  have e : indexWeight p (fun x => ω AuxVar2.initialWeight2 * indicatorWeight2 {AuxVar2.initialWeight2} x + ω AuxVar2.prodB * indicatorWeight2 {AuxVar2.prodB} x + ω AuxVar2.unitA * indicatorWeight2
      {AuxVar2.unitA} x +
      ω AuxVar2.unitB * indicatorWeight2 {AuxVar2.unitB} x + (∑ y, ω y) * indicatorWeight2 ({AuxVar2.initialWeight2, AuxVar2.prodB, AuxVar2.unitA, AuxVar2.unitB}ᶜ) x) a =
      ω AuxVar2.initialWeight2 * indexWeight p (indicatorWeight2 {AuxVar2.initialWeight2}) a + ω AuxVar2.prodB * indexWeight p (indicatorWeight2 {AuxVar2.prodB}) a + ω AuxVar2.unitA * indexWeight p
          (indicatorWeight2 {AuxVar2.unitA}) a +
      ω AuxVar2.unitB * indexWeight p (indicatorWeight2 {AuxVar2.unitB}) a + (∑ y, ω y) * indexWeight p
          (indicatorWeight2 ({AuxVar2.initialWeight2, AuxVar2.prodB, AuxVar2.unitA, AuxVar2.unitB}ᶜ)) a := by
    simp only [index_weight_eq_sum_support3, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have hAuxWeightLe := mul_le_mul_of_nonneg_left (mem_weightAtMost_iff.1 h1 a ha) (hω AuxVar2.initialWeight2)
  have hProdBWeightLe := mul_le_mul_of_nonneg_left (mem_weightAtMost_iff.1 h2 a ha) (hω AuxVar2.prodB)
  have hUnitAWeightLe := mul_le_mul_of_nonneg_left (mem_weightAtMost_iff.1 h3 a ha) (hω AuxVar2.unitA)
  have hUnitBWeightLe := mul_le_mul_of_nonneg_left (mem_weightAtMost_iff.1 h4 a ha) (hω AuxVar2.unitB)
  have hSWeightLe := mul_le_mul_of_nonneg_left (mem_weightAtMost_iff.1 h5 a ha) hS
  have := indexWeight_mono (p := p) hle a
  rw [e] at this
  linarith

end weight_bound_of_four_indicators

end IndicatorWeightBounds

end ArithmeticCore.A
