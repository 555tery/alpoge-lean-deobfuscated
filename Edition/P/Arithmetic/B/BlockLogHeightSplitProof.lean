/- Reading edition
Proves that block log heights of a concatenated vector Sum.elim c z equal the heights of c
and z separately, via explicit equivalences between left or right subtypes of a sum type.
-/

import P.Arithmetic.Q.QuantitativeDescentStatementsPart2

noncomputable section
namespace ArithmeticCore.WeightedCopyFamily.QuantitativeMatrixDescent
open NumberField Height HeightFunctions

namespace BlockLogHeightSplit

def isLeftSubtypeEquiv (κ τ : Type) : {l : κ ⊕ τ // l.isLeft = true} ≃ κ where
  toFun l := l.1.getLeft l.2
  invFun k := ⟨.inl k, rfl⟩
  left_inv := by rintro ⟨(k | t), h⟩ <;> simp_all
  right_inv k := rfl

def isRightSubtypeEquiv (κ τ : Type) : {l : κ ⊕ τ // l.isLeft = false} ≃ τ where
  toFun l := l.1.getRight (by simpa using l.2)
  invFun t := ⟨.inr t, rfl⟩
  left_inv := by rintro ⟨(k | t), h⟩ <;> simp_all
  right_inv t := rfl

end BlockLogHeightSplit

open BlockLogHeightSplit in
theorem block_log_height_split : BlockLogHeightSplit := by
  intro κ τ F _ _ _ _ c z Λ
  refine ⟨?_, ?_, ?_⟩
  · rw [blockLogHeight, ← logHeight_comp_equiv (isLeftSubtypeEquiv κ τ) c]
    congr 1
    funext ⟨l, h⟩
    cases l with
    | inl k => rfl
    | inr t => simp at h
  · rw [blockLogHeight, ← logHeight_comp_equiv (isRightSubtypeEquiv κ τ) z]
    congr 1
    funext ⟨l, h⟩
    cases l with
    | inl k => simp at h
    | inr t => rfl
  · unfold ArithmeticCore.WeightedCopyFamily.blockRadical
    refine finsum_congr fun w => ?_
    congr 1
    apply propext
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, l', hl', hw⟩
      cases l' with
      | inl k => simp at hl'
      | inr t' => exact ⟨t, ht, t', rfl, hw⟩
    · rintro ⟨t, ht, t', -, hw⟩
      exact ⟨.inr t, ⟨t, ht, rfl⟩, .inr t', rfl, hw⟩
