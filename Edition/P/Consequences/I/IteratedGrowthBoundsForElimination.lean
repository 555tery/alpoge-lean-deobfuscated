/- Reading edition
Bounds intermediate arithmetic expressions and repeated elimination steps by growth
function iterates, then controls two degree-dependent estimates using a lifted growth
function.
-/

module
public import P.Consequences.E.ExplicitBoxEstimateGrowthBounds
public import P.Consequences.C.CoordinateEliminationBounds
public import P.Vojta.E.EffectiveHeightBoundsFromPrimeSelection
import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section
namespace ArithmeticResults.GeneratedCotangent2

section OrderedLevels
variable {G : ℕ → ℕ}

private theorem le_zero_iterate {x b : ℕ} (h : x ≤ b) : x ≤ G^[0] b := h

private theorem small_constant_le_third_iterate (hG : ArithmeticCore.V.Vojta.Good G) {c : ℕ} (hc : c ≤ 10 ^ 9) (b : ℕ) :
    c ≤ G^[3] b :=
  hc.trans (hG.billion_le_growth_iterate_three b)

private theorem add_le_growth_iterate5 (hG : ArithmeticCore.V.Vojta.Good G) {x y b i j : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) : x + y ≤ G^[max i j + 1] b :=
  hG.val_add_le (hG.up hx (le_max_left _ _)) (hG.up hy (le_max_right _ _))

private theorem mul_le_growth_iterate4 (hG : ArithmeticCore.V.Vojta.Good G) {x y b i j : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) : x * y ≤ G^[max i j + 1] b :=
  hG.val_prod_le_add (hG.up hx (le_max_left _ _)) (hG.up hy (le_max_right _ _))

private theorem pow_le_growth_iterate3 (hG : ArithmeticCore.V.Vojta.Good G) {x y b i j : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) : x ^ y ≤ G^[max i j + 1] b :=
  hG.twice_pow_le (hG.up hx (le_max_left _ _)) (hG.up hy (le_max_right _ _))

private theorem max_le_growth_iterate2 (hG : ArithmeticCore.V.Vojta.Good G) {x y b i j : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) : max x y ≤ G^[max i j] b :=
  max_le (hG.up hx (le_max_left _ _)) (hG.up hy (le_max_right _ _))

variable (hG : ArithmeticCore.V.Vojta.Good G) {m S : ℕ} (hm : m ≤ S)
include hG hm

private theorem add_two_le_fourth_iterate : m + 2 ≤ G^[4] S :=
  hG.up (add_le_growth_iterate5 hG (le_zero_iterate hm)
    (small_constant_le_third_iterate hG (by norm_num) S)) (by norm_num)

private theorem power_tower_le_growth_iterate : Vojta.shiftedPowerTower m ≤ G^[6] S :=
  have h := add_two_le_fourth_iterate hG hm
  hG.up (pow_le_growth_iterate3 hG h (pow_le_growth_iterate3 hG h h)) (by norm_num)

private theorem triple_growth_le_iterate : Vojta.tripleGrowthOfTower G m ≤ G^[9] S :=
  hG.growth_le_step (hG.growth_le_step (hG.growth_le_step (power_tower_le_growth_iterate hG hm)))

private theorem triple_growth_add_one_le_iterate : Vojta.tripleGrowthOfTower G m + 1 ≤ G^[10] S :=
  hG.up (add_le_growth_iterate5 hG (triple_growth_le_iterate hG hm) (small_constant_le_third_iterate hG (by norm_num) S))
    (by norm_num)

private theorem scaled_cubic_product_le_iterate {c : ℕ} (hc : c ≤ 10 ^ 9) :
    c * (m + 1) ^ 3 * (Vojta.tripleGrowthOfTower G m + 1) ≤ G^[11] S :=
  hG.up (mul_le_growth_iterate4 hG (mul_le_growth_iterate4 hG (small_constant_le_third_iterate hG hc S)
    (pow_le_growth_iterate3 hG ((add_two_le_fourth_iterate hG hm).trans' (by omega))
      (small_constant_le_third_iterate hG (by norm_num) S))) (triple_growth_add_one_le_iterate hG hm)) (by norm_num)

private theorem cubic_growth_bound_le_iterate : Vojta.boxParameterBound G m ≤ G^[11] S :=
  scaled_cubic_product_le_iterate hG hm (by norm_num)

private theorem elimination_growth_le_iterate : Vojta.combinedBoxGrowthBound G m ≤ G^[13] S :=
  hG.up (add_le_growth_iterate5 hG (hG.growth_le_step (cubic_growth_bound_le_iterate hG hm))
    (hG.growth_le_step (max_le_growth_iterate2 hG (power_tower_le_growth_iterate hG hm) (hG.growth_le_step
        (power_tower_le_growth_iterate hG hm)))))
    (by norm_num)

private theorem elimination_step_le_iterate : Vojta.eliminationStep (Vojta.combinedBoxGrowthBound G) m ≤ G^[15] S := by
  have h : Vojta.combinedBoxGrowthBound G m + 1 ≤ G^[14] S :=
    hG.up (add_le_growth_iterate5 hG (elimination_growth_le_iterate hG hm) (small_constant_le_third_iterate hG (by norm_num) S))
      (by norm_num)
  exact hG.up (max_le_growth_iterate2 hG (le_zero_iterate hm) (pow_le_growth_iterate3 hG h h))
    (by norm_num)

private theorem degree_bound_le_growth_iterate {d : ℕ} (hd : d ≤ S) :
    Vojta.boxEstimateBound G (ArithmeticCore.V.Vojta.growthValue G) m d ≤ G^[99] S := by
  have hc : ArithmeticCore.V.Vojta.growthValue G (Vojta.boxParameterBound G m) d ≤ G^[13] S :=
    hG.up (hG.growth_le_step (add_le_growth_iterate5 hG (cubic_growth_bound_le_iterate hG hm) (le_zero_iterate hd)))
      (by norm_num)
  have hq : (Vojta.tripleGrowthOfTower G m + m + 2) ^ 2 ≤ G^[12] S :=
    hG.up (pow_le_growth_iterate3 hG (add_le_growth_iterate5 hG
      (add_le_growth_iterate5 hG (triple_growth_le_iterate hG hm) (le_zero_iterate hm))
      (small_constant_le_third_iterate hG (by norm_num) S)) (small_constant_le_third_iterate hG (by norm_num) S))
      (by norm_num)
  have he : (Vojta.tripleGrowthOfTower G m + m + 2) ^ 2 * (d + 1) ≤ G^[13] S :=
    hG.up (mul_le_growth_iterate4 hG hq (add_le_growth_iterate5 hG (le_zero_iterate hd)
      (small_constant_le_third_iterate hG (by norm_num) S))) (by norm_num)
  exact hG.up (mul_le_growth_iterate4 hG (scaled_cubic_product_le_iterate hG hm (by norm_num))
    (add_le_growth_iterate5 hG hc he)) (by norm_num)

private theorem degree_product_le_growth_iterate {g d : ℕ} (hg : g ≤ S) (hd : d ≤ S) :
    (g + 2) * G m * d ≤ G^[99] S :=
  hG.up (mul_le_growth_iterate4 hG (mul_le_growth_iterate4 hG (add_le_growth_iterate5 hG
    (le_zero_iterate hg) (small_constant_le_third_iterate hG (by norm_num) S))
    (hG.growth_le_step (le_zero_iterate hm))) (le_zero_iterate hd)) (by norm_num)

end OrderedLevels

private theorem elimination_step_add_le_iterate {G : ℕ → ℕ} (hG : ArithmeticCore.V.Vojta.Good G) (m B : ℕ) :
    Vojta.eliminationStep (Vojta.combinedBoxGrowthBound G) m + B ≤ G^[99] (m + B) :=
  hG.up (add_le_growth_iterate5 hG (elimination_step_le_iterate hG (Nat.le_add_right m B))
    (le_zero_iterate (Nat.le_add_left B m))) (by norm_num)

theorem iterated_elimination_le_lifted_growth {G G' : ℕ → ℕ} (hIndexJ : ArithmeticCore.V.Vojta.IteratedLift 4 G G')
    (g d j : ℕ) (hj : j ≤ g + 1) :
    Vojta.boxEstimateBound G (ArithmeticCore.V.Vojta.growthValue G) ((Vojta.eliminationStep
        (Vojta.combinedBoxGrowthBound G))^[j] (Vojta.squareOfSizeAddTwo g))
        d ≤ ArithmeticCore.V.Vojta.growthValue G' g d ∧
      (g + 2) * G ((Vojta.eliminationStep (Vojta.combinedBoxGrowthBound G))^[j] (Vojta.squareOfSizeAddTwo g)) * d ≤
        ArithmeticCore.V.Vojta.growthValue G' g d := by
  have hG := hIndexJ.1
  set m := (Vojta.eliminationStep (Vojta.combinedBoxGrowthBound G))^[j] (Vojta.squareOfSizeAddTwo g)
  have key : G^[99] (m + (g + d)) ≤ ArithmeticCore.V.Vojta.growthValue G' g d := by
    refine (hG.iterate_growth_bound2 (n := j)
      (x := fun i => (Vojta.eliminationStep (Vojta.combinedBoxGrowthBound G))^[i] (Vojta.squareOfSizeAddTwo g) + (g + d)) ?_ ?_ ?_
      ).trans ((hG.jump_iterate_mono 1 3 (g + d)).trans (hIndexJ.2 (g + d)))
    · exact (by omega : j ≤ g + d + 97).trans (hG.add_le_iterate 97 (g + d))
    · change (g + 2) ^ 2 + (g + d) ≤ G^[99] (g + d)
      exact hG.up (add_le_growth_iterate5 hG (pow_le_growth_iterate3 hG (add_le_growth_iterate5 hG
        (le_zero_iterate (Nat.le_add_right g d)) (small_constant_le_third_iterate hG (by norm_num) _))
        (small_constant_le_third_iterate hG (by norm_num) _)) (le_zero_iterate le_rfl)) (by norm_num)
    · intro i _
      simp only [Function.iterate_succ_apply']
      exact elimination_step_add_le_iterate hG _ _
  have hS : ∀ x ≤ g + d, x ≤ m + (g + d) := fun x hx => by omega
  exact ⟨(degree_bound_le_growth_iterate hG (Nat.le_add_right _ _) (hS d (Nat.le_add_left d g))).trans key,
    (degree_product_le_growth_iterate hG (Nat.le_add_right _ _) (hS g (Nat.le_add_right g d))
      (hS d (Nat.le_add_left d g))).trans key⟩

end ArithmeticResults.GeneratedCotangent2
