/- Reading edition
Bounds the recursively defined imported degree bound by iterates of a growth function,
using a cubic estimate, and deduces the corresponding degree bound statement.
-/

module
public import P.Arithmetic.Q.QuantitativeSyzygyAndIdealMembershipStatements
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

namespace ArithmeticCore.Specialization12
open ArithmeticCore.V.Vojta

variable {G : ℕ → ℕ}

theorem ten_mul_cube_le_four_iterates (h : Good G) (b : ℕ) : 10 * (b + 1) ^ 3 ≤ G^[4] b := by
  have h₁ : b + 1 ≤ G^[2] b := h.up (i := 1) (by simpa using h.lowerTail b) (by norm_num)
  have h₂ : 3 ≤ G^[2] b := le_trans (by norm_num) (h.thousand_le_iterate b)
  have h₃ : 10 ≤ G^[3] b := h.up (le_trans (by norm_num) (h.thousand_le_iterate b)) (by norm_num)
  exact h.val_prod_le_add h₃ (h.twice_pow_le h₁ h₂)

theorem importedDegreeBound_le_iterate (h : Good G) (n g : ℕ) : recursiveDegreeBound n g ≤ G^[5 * n] g := by
  induction n generalizing g with
  | zero => simp [recursiveDegreeBound]
  | succ n ih =>
    have hs : recursiveDegreeBound n (10 * (g + 1) ^ 3) + 10 * (g + 1) ^ 3 ≤ G^[5 * n + 1] (10 * (g + 1) ^ 3) :=
      h.val_add_le (ih _) (h.le_growth_iterate _ _)
    exact h.up (hs.trans (h.iterate_mono_step (5 * n + 1) (ten_mul_cube_le_four_iterates h g))) (by omega)

theorem degree_bound_of_growth : LiftDominatesImportedBound := by
  intro G G' hIndexJ n g hn
  have h := hIndexJ.1
  have h₅ : 5 * g ≤ G^[99] g :=
    h.up (h.val_prod_le_add (i := 2) (le_trans (by norm_num) (h.thousand_le_iterate g)) (h.le_growth_iterate 2 g)) (by norm_num)
  calc recursiveDegreeBound n g ≤ G^[5 * n] g := importedDegreeBound_le_iterate h n g
    _ ≤ G^[5 * g] g := h.iterate_growth_le_tower (by omega) le_rfl
    _ ≤ jump2 G g := h.iterate_le_jump h₅
    _ ≤ G' g := by simpa using hIndexJ.2 g

end ArithmeticCore.Specialization12
