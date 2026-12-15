/- Reading edition
Collects inequalities controlling successive growth iterates and their products by a
lifted growth function evaluated at the size or the size plus degree.
-/

module
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.AssembleEffectiveHeightBounds
open ArithmeticCore.V.Vojta

theorem bounds2 {G G' : ℕ → ℕ} (hIndexJ : IteratedLift 1 G G') (g d : ℕ) :
    g ≤ G g ∧ G g ≤ G^[3] g ∧ G^[3] g ≤ G^[4] g ∧ G (G^[3] g) ≤ G^[4] g ∧ g + 1 ≤ G^[4] g ∧
      (g + 1) * (g + 1) ≤ G^[3] g + 1 ∧ 1 + 2 * G^[5] g ≤ G^[6] g ∧ g + 1 ≤ G^[6] g ∧
      (g + 2) * G^[4] g ≤ G' g ∧ g * G^[7] g ≤ G' g ∧
      (g + 1) * (G^[4] g * G g * d + G (G^[3] g + d)) ≤ G' (g + d) ∧ g * G (G^[6] g + d) ≤ G' (g + d) := by
  have h : Good G := hIndexJ.1
  have hL : Lift G G' := IteratedLift.lift (i := 0) hIndexJ
  have hmono : ∀ i, G^[i] g ≤ G^[i] (g + d) := fun i => h.iterate_growth_le_tower le_rfl (by omega)
  have hThreeLtFour : G^[3] g ≤ G^[4] g := h.iterate_growth_le_tower (by norm_num) le_rfl
  refine ⟨(h.lowerTail g).le, h.iterate_growth_le_tower (i := 1) (by norm_num) le_rfl, hThreeLtFour,
      h.growth_le_step le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := h.add_le_iterate 4 g; omega
  · have h1 : g + 1 ≤ G^[1] g := by have := h.add_le_iterate 1 g; omega
    have := h.up (h.val_prod_le_add h1 h1) (show 2 ≤ 3 by norm_num); omega
  · have h6 : (G^[5] g + 1) ^ 2 ≤ G^[5 + 1] g := h.mul_le_next_iterate2 (by omega) (by omega)
    have : 1 + 2 * G^[5] g ≤ (G^[5] g + 1) ^ 2 := by nlinarith
    exact this.trans h6
  · have := h.add_le_iterate 6 g; omega
  · have h2 : g + 2 ≤ G^[4] g := by have := h.add_le_iterate 4 g; omega
    exact hL.le (h.val_prod_le_add h2 le_rfl) (by norm_num)
  · exact hL.le (h.val_prod_le_add (h.le_growth_iterate 7 g) le_rfl) (by norm_num)
  · have hA : G^[4] g ≤ G^[4] (g + d) := hmono 4
    have hB : G g ≤ G^[4] (g + d) := (hmono 1).trans (h.iterate_growth_le_tower (by norm_num) le_rfl)
    have hd : ∀ i, d ≤ G^[i] (g + d) := fun i => le_trans (by omega) (h.le_growth_iterate i (g + d))
    have hAB : G^[4] g * G g ≤ G^[5] (g + d) := h.val_prod_le_add hA hB
    have hABAux2 : G^[4] g * G g * d ≤ G^[6] (g + d) := h.val_prod_le_add hAB (hd 5)
    have hS : G^[3] g + d ≤ G^[4] (g + d) := h.val_add_le (hmono 3) (hd 3)
    have hGAux3 : G (G^[3] g + d) ≤ G^[6] (g + d) := h.up (h.growth_le_step hS) (by norm_num)
    have hsum : G^[4] g * G g * d + G (G^[3] g + d) ≤ G^[7] (g + d) := h.val_add_le hABAux2 hGAux3
    have hg : g + 1 ≤ G^[7] (g + d) := by have := h.add_le_iterate 7 (g + d); omega
    exact hL.le (h.val_prod_le_add hg hsum) (by norm_num)
  · have hd : d ≤ G^[6] (g + d) := le_trans (by omega) (h.le_growth_iterate 6 (g + d))
    have hS : G^[6] g + d ≤ G^[7] (g + d) := h.val_add_le (hmono 6) hd
    have hGAux3 : G (G^[6] g + d) ≤ G^[8] (g + d) := h.growth_le_step hS
    have hg : g ≤ G^[8] (g + d) := le_trans (by omega) (h.le_growth_iterate 8 (g + d))
    exact hL.le (h.val_prod_le_add hg hGAux3) (by norm_num)

end ArithmeticResults.LogCotangent2.AssembleEffectiveHeightBounds
