/- Reading edition
Shows the exceptional property descends from an extension field, that common zeros are
unchanged by renaming left variables, and combines these into an exceptional transfer
statement.
-/

import P.Arithmetic.S.ScaledLevelEstimateComponents

noncomputable section
namespace ArithmeticCore.ExtendedVars.PointBounds2.ScaledPointBound
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.FourPointHypotheses
open Fintype (card)

namespace ExceptionalTransfer

theorem exceptional_of_algebraMap {F Ω ι : Type} [Field F] [Field Ω] [Algebra F Ω] {e : ℕ} {t : ι → F}
    (h : Exceptional2 e (algebraMap F Ω ∘ t)) : Exceptional2 e t := by
  obtain ⟨H, hH, hb, hz⟩ := h
  refine ⟨H, hH, hb, (algebraMap F Ω).injective ?_⟩
  rw [map_zero, ← aeval_algebraMap_apply]
  exact hz

theorem hasCommonZero_rename_inl {γ β ι κ Ω : Type} [Field Ω] (Y : κ → MvPolynomial (γ ⊕ ι) ℤ) (c : γ ⊕ β → Ω) :
    HeightGrowth.HasCommonZeroAt (fun i => rename (Sum.map Sum.inl id) (Y i)) c ↔ HeightGrowth.HasCommonZeroAt Y (c ∘ Sum.inl) := by
  unfold HeightGrowth.HasCommonZeroAt
  simp only [aeval_rename, Sum.elim_comp_map, Function.comp_id]

end ExceptionalTransfer

open ExceptionalTransfer in
theorem exceptional_transfer : ExceptionalTransfer := by
  intro hT a G G' hOcticSplit hGinW hSumAux F γ σ ι κ _ _ _ _ _ _ _ s r g e 𝒮 ρ c ϑ x Y ha hSizeAux signBit hreg hCoord hι hTotalBound hW
  have hG : ∀ b, b + 2 ≤ G b := ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.AuxiliaryOrTangentAlternative.add_two_le_growth hOcticSplit.1
  have h2 : G (G g) ≤ G (G (G g)) := (Nat.le_add_right _ 2).trans (hG _)
  obtain ⟨κ', _, V', hVSpec, hV'⟩ := hSumAux γ σ s r (G g) 𝒮 ρ e ha hSizeAux
  have hCardLe : card (γ ⊕ Bool) ≤ G (G (G g)) := by
    have := hSizeAux.1
    simp only [Fintype.card_sum, Fintype.card_bool]
    have := hG (G g)
    omega
  have hT' := hT σ (γ ⊕ Bool) ι κ κ' (G (G (G g))) (G (G (G g))) V'
    (fun i => rename (Sum.map Sum.inl id) (Y i)) hCardLe hι
    (fun i => PolynomialBoundProperties.polynomial_bound_mono h2 (hVSpec i))
    (fun i => PolynomialBoundProperties.bounded_rename25 (hTotalBound i) _) (by
      intro Ω _ _ _ t' c' hind hV
      have hc' : (Sum.elim (c' ∘ Sum.inl) fun b => cond b (c' (.inr true)) (c' (.inr false))) = c' := by
        funext k
        rcases k with k | b
        · rfl
        · cases b <;> rfl
      obtain ⟨hvalid, hSpecLeft, hSpecRight⟩ := (hV' Ω t' (c' ∘ Sum.inl) (c' (.inr true))).1
        ⟨c' (.inr false), by rw [hc']; exact hV⟩
      obtain ⟨z, q, t₀, hT0Spec, hw⟩ := hGinW γ σ Ω s r (G g) 𝒮 ρ e (c' ∘ Sum.inl) (t' ∘ e) (c' (.inr true))
        ha hSizeAux hvalid hSpecLeft (by rw [hSpecRight]; exact hind)
      exact (hasCommonZero_rename_inl Y c').2 (hW Ω (c' ∘ Sum.inl) z q t₀ hT0Spec hw))
  obtain ⟨y₀, hy₀⟩ := (hV' F (x ∘ Sum.inl) c ϑ).2 ⟨signBit, hreg, by
    show 𝒮.coord2 c (fun i => x (.inl (e i))) ϑ ∘ Sum.inl = x ∘ Sum.inl
    rw [hCoord]⟩
  suffices h : ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra F Ω],
      Exceptional2 (2 ^ G' g) (x ∘ Sum.inl) ∨ HeightGrowth.HasCommonZeroAt Y (algebraMap F Ω ∘ c) from
    h (AlgebraicClosure F)
  intro Ω _ _ _ _
  have hAevalZero : ∀ i, aeval (Sum.elim (algebraMap F Ω ∘ (x ∘ Sum.inl))
      (algebraMap F Ω ∘ Sum.elim c fun b => cond b ϑ y₀)) (V' i) = 0 := by
    intro i
    rw [← Sum.comp_elim, aeval_algebraMap_apply, hy₀ i, map_zero]
  rcases hT' Ω _ _ hAevalZero with hLeftCase | hSolution
  · have hF := exceptional_of_algebraMap hLeftCase
    have hle := ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.AuxiliaryOrTangentAlternative.exceptional_bound_le_two_pow_forward hOcticSplit g
    exact Or.inl (ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.AuxiliaryOrTangentAlternative.exceptional_mono hle hF)
  · have hY := (hasCommonZero_rename_inl Y _).1 hSolution
    rw [Function.comp_assoc, Sum.elim_comp_inl] at hY
    exact Or.inr hY

end ArithmeticCore.ExtendedVars.PointBounds2.ScaledPointBound
