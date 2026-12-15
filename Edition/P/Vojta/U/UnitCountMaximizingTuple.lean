/- Reading edition
Selects a tuple where a nonzero function attains maximal absolute value and, among such
tuples, the most unit-valued entries, so that any update strictly decreases the value when
it adds a unit.
-/

module
public import P.Vojta.H.HeightTransferAndDerivationBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Main7.HeightTransfer2

open Finset

private def unitCount {F Ξ : Type} [Field F] (w : AbsoluteValue F ℝ) {t : ℕ} (x : Ξ → F)
    (τ : Fin t → Ξ) : ℕ := by
  classical
  exact (univ.filter fun a => w (x (τ a)) = 1).card

private theorem unitCount_update {F Ξ : Type} [Field F] (w : AbsoluteValue F ℝ) {t : ℕ}
    (x : Ξ → F) (τ : Fin t → Ξ) (a : Fin t) (f : Ξ) (h1 : w (x f) = 1)
    (h2 : w (x (τ a)) ≠ 1) : unitCount w x (Function.update τ a f) = unitCount w x τ + 1 := by
  classical
  have hLevelSet : (univ.filter fun b => w (x (Function.update τ a f b)) = 1) =
      insert a (univ.filter fun b => w (x (τ b)) = 1) := by
    ext b
    by_cases hb : b = a
    · subst hb; simp [h1]
    · simp [hb]
  unfold unitCount
  convert (congrArg Finset.card hLevelSet).trans
    (Finset.card_insert_of_notMem (by simp [h2])) using 2

theorem exists_maximizing_tuple : UnitPreferredMaximizer := by
  intro F Ξ _ _ w t x j hj
  classical
  obtain ⟨σ, hσ⟩ : ∃ σ, j σ ≠ 0 := Function.ne_iff.1 hj
  obtain ⟨μ, -, hμ⟩ := exists_max_image univ (fun τ => w (j τ)) ⟨σ, mem_univ _⟩
  obtain ⟨τ, hScaledLe2, hτ⟩ := exists_max_image (univ.filter fun τ => w (j τ) = w (j μ))
    (unitCount w x) ⟨μ, by simp⟩
  have hOrderNorm : w (j τ) = w (j μ) := (mem_filter.1 hScaledLe2).2
  refine ⟨τ, ?_, fun a f => ⟨?_, fun h1 h2 => ?_⟩⟩
  · intro h0
    have hle := hμ σ (mem_univ _)
    rw [← hOrderNorm, h0, map_zero] at hle
    exact absurd hle (not_le.2 (w.pos hσ))
  · rw [hOrderNorm]
    exact hμ _ (mem_univ _)
  · by_contra hlt
    replace hlt := not_lt.1 hlt
    have heq : w (j (Function.update τ a f)) = w (j μ) :=
      le_antisymm (hμ _ (mem_univ _)) (hOrderNorm ▸ hlt)
    have hc := hτ (Function.update τ a f) (mem_filter.2 ⟨mem_univ _, heq⟩)
    rw [unitCount_update w x τ a f h1 h2] at hc
    omega

end ArithmeticCore.V.Main7.HeightTransfer2
