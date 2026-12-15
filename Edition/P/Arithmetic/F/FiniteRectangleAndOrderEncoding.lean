/- Reading edition
Constructs a finite family encoding every admissible rectangle and sequence of index
equivalences, with cardinality at most (W + 2)^(4K).
-/

import P.Arithmetic.T.TangentBasesAndStageConstruction
import P.Arithmetic.R.RectangleShapeEncoding

namespace ArithmeticCore.FixedDegree2
open Fintype (card)

namespace RectangleOrderEnumeration

private def exists_sum_bound {s r W : ℕ} (c : Packing.RectangleCode s r W) :
    Fin (s + 1) → (Fin (s + r) ≃ Fin s ⊕ Fin r) :=
  fun j => (c.2.2.2.2 j).trans finSumFinEquiv.symm

private theorem exists_sign_vectors_with_rep_and_schedule {s r W : ℕ} (κ : RectangleRepresentation (Fin s ⊕ Fin r)) (hκ : κ.IsAdmissible12 W)
    (τ : Fin (s + 1) → (Fin (s + r) ≃ Fin s ⊕ Fin r)) :
    ∃ c : Packing.RectangleCode s r W, c.rectangleParameter = κ ∧ exists_sum_bound c = τ := by
  obtain ⟨hb, h0, h1⟩ := hκ
  have hlt : ∀ l, (κ.e l + W).toNat < 2 * W + 1 := fun l => by
    have := hb l
    omega
  refine ⟨(κ.kind, κ.real, fun l => ⟨(κ.e l + W).toNat, hlt l⟩, κ.i₀,
    fun j => (τ j).trans finSumFinEquiv), ?_, ?_⟩
  · have hExp : Packing.RectangleCode.weight13
        ((κ.kind, κ.real, fun l => ⟨(κ.e l + W).toNat, hlt l⟩, κ.i₀,
          fun j => (τ j).trans finSumFinEquiv) : Packing.RectangleCode s r W) = κ.e := by
      funext l
      simp only [Packing.RectangleCode.weight13]
      split_ifs with hk
      · rw [h0 hk]
        rfl
      · have := hb l
        show (((κ.e l + W).toNat : ℕ) : ℤ) - W = κ.e l
        omega
    obtain ⟨k, b, e, i⟩ := κ
    simp only [Packing.RectangleCode.rectangleParameter, Packing.RectangleCode.kind, hExp]
    congr 1
    simp only at h1 ⊢
    split_ifs with h
    · exact absurd h.2 (h1 h.1)
    · rfl
  · funext j
    ext x
    simp [exists_sum_bound]

end RectangleOrderEnumeration

theorem finite_rectangle_order_encoding : RectangleOrderEnumeration := by
  intro s r K W hs hK hW
  refine ⟨Packing.RectangleCode s r W, inferInstance, Packing.RectangleCode.rectangleParameter,
    RectangleOrderEnumeration.exists_sum_bound, Packing.card_codeSpace_le hs hK hW,
    Packing.RectangleCode.toRepresentation_isAdmissible, fun κ hκ τ => ?_⟩
  obtain ⟨c, hc, hτ⟩ := RectangleOrderEnumeration.exists_sign_vectors_with_rep_and_schedule κ hκ τ
  exact ⟨c, hc, hτ⟩

end ArithmeticCore.FixedDegree2
