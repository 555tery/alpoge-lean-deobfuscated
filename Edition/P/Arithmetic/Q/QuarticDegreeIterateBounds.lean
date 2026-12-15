/- Reading edition
Shows that for a growth function the sixth iterate dominates 16(g+4)⁴, which bounds the
explicit parameters and yields the quartic degree bound statement.
-/

import P.Arithmetic.E.ExplicitEstimateTransfers
import P.Vojta.G.GrowthIterationAndJumpClosure

noncomputable section
namespace ArithmeticCore.ExtendedVars.Arithmetic7
open ArithmeticCore.NumberFields.Constants2

namespace ProductChainReduction

theorem quartic_le_sixth_iterate {G : ℕ → ℕ} (hG : ArithmeticCore.V.Vojta.Good G) (g : ℕ) : 16 * (g + 4) ^ 4 ≤ G^[6] g := by
  have hb : g + 4 ≤ G^[4] g := hG.add_le_iterate 4 g
  have hp : (g + 4) ^ 4 ≤ G^[5] g := hG.twice_pow_le hb (by omega)
  have hc : 16 ≤ G^[5] g := hG.up (i := 2) ((by norm_num : 16 ≤ 1000).trans (hG.thousand_le_iterate g)) (by norm_num)
  exact hG.val_prod_le_add hc hp

theorem product_bound_le_fourth_power (N k a a' κ E g : ℕ) (h : N + k + a + a' + κ + E ≤ g) :
    (E + 1) * (N + 1) * (κ + 1) * (a' + 1) + a + k ≤ 16 * (g + 4) ^ 4 := by
  have h1 : (E + 1) * (N + 1) * (κ + 1) * (a' + 1) ≤ (g + 4) * (g + 4) * (g + 4) * (g + 4) := by
    gcongr <;> omega
  have h2 : g + 4 ≤ (g + 4) ^ 4 := Nat.le_self_pow (by norm_num) _
  have h3 : (g + 4) * (g + 4) * (g + 4) * (g + 4) = (g + 4) ^ 4 := by ring
  omega

theorem cube_bound_le_fourth_power (N k a a' κ E Γ g : ℕ) (h : N + k + a + a' + κ + E + Γ ≤ g) :
    16 * (a + a' + κ + E + k + N + Γ + 4) ^ 3 ≤ 16 * (g + 4) ^ 4 := by
  have h1 : (a + a' + κ + E + k + N + Γ + 4) ^ 3 ≤ (g + 4) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h2 : (g + 4) ^ 3 ≤ (g + 4) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  omega

end ProductChainReduction

open ProductChainReduction in
theorem quartic_degree_bounds_holds : ProductChainReduction := by
  intro h hI G G' hL N n k a a' κ E hn
  refine ⟨(E + 1) * (N + 1) * (κ + 1) * (a' + 1) + a + k,
    hL.le ((product_bound_le_fourth_power N k a a' κ E _ (by omega)).trans (quartic_le_sixth_iterate hL.1 _)) (by norm_num),
    fun Γ k' hk' => h hI N n k a a' κ E hn Γ k' ?_⟩
  exact (cube_bound_le_fourth_power N k a a' κ E Γ _ (by omega)).trans
    ((hL.le (quartic_le_sixth_iterate hL.1 _) (by norm_num)).trans hk')

end ArithmeticCore.ExtendedVars.Arithmetic7
