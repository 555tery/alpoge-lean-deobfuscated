/- Reading edition
Defines an explicit complexity bound built from a growth function and proves that degree
times this bound is dominated by the lifted growth function evaluated at d+H.
-/

module
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

namespace ArithmeticResults.Integral
open ArithmeticCore.V.Vojta

def auxComplexityBound (G : ℕ → ℕ) (d H : ℕ) : ℕ :=
  let g := 10 ^ 4 * (40400 * (G d + 1) + 1)
  let B := 25 + 6 * H + 4 * G g
  let D := G d * (1 + 10100 * (1 + B) + H)
  2 * G g + 20 + G (d + 100 * (1 + 10100 * (1 + B) + (10100 * (1 + B) + H + 2 * D + 2 * G g + 10))) ^ 2

private lemma le_iterate_of_le_iterate_of_le2 {G : ℕ → ℕ} (hG : Good G) {b x i : ℕ} (j : ℕ) (hx : x ≤ G^[i] b)
    (hij : i ≤ j := by norm_num) : x ≤ G^[j] b :=
  hx.trans ((growth_closure_properties_hold G hG).2.2.2.1 i j b b hij le_rfl)

private lemma const_le_growth_iterate_three {G : ℕ → ℕ} (hG : Good G) (b c : ℕ) (hc : c ≤ 10 ^ 9 := by norm_num) :
    c ≤ G^[3] b :=
  hc.trans ((growth_closure_properties_hold G hG).2.2.2.2.2.1 b)

private lemma pow_le_growth_iterate2 {G : ℕ → ℕ} (hG : Good G) {b x y i j : ℕ} (k : ℕ) (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) (hi : i ≤ k := by norm_num) (hj : j ≤ k := by norm_num) : x + y ≤ G^[k + 1] b :=
  ((growth_closure_properties_hold G hG).2.2.2.2.1 k b x y (le_iterate_of_le_iterate_of_le2 hG k hx hi) (le_iterate_of_le_iterate_of_le2 hG k hy hj)).1

private lemma mul_le_growth_iterate3 {G : ℕ → ℕ} (hG : Good G) {b x y i j : ℕ} (k : ℕ) (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) (hi : i ≤ k := by norm_num) (hj : j ≤ k := by norm_num) : x * y ≤ G^[k + 1] b :=
  ((growth_closure_properties_hold G hG).2.2.2.2.1 k b x y (le_iterate_of_le_iterate_of_le2 hG k hx hi) (le_iterate_of_le_iterate_of_le2 hG k hy hj)).2.1

private lemma add_le_growth_iterate3 {G : ℕ → ℕ} (hG : Good G) {b x y i j : ℕ} (k : ℕ) (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) (hi : i ≤ k := by norm_num) (hj : j ≤ k := by norm_num) : x ^ y ≤ G^[k + 1] b :=
  ((growth_closure_properties_hold G hG).2.2.2.2.1 k b x y (le_iterate_of_le_iterate_of_le2 hG k hx hi) (le_iterate_of_le_iterate_of_le2 hG k hy hj)).2.2.1

private lemma growth_iterate_bound_of_le {G : ℕ → ℕ} (hG : Good G) {b x i : ℕ} (k : ℕ) (hx : x ≤ G^[i] b)
    (hi : i ≤ k := by norm_num) : G x ≤ G^[k + 1] b :=
  ((growth_closure_properties_hold G hG).2.2.2.2.1 k b x x (le_iterate_of_le_iterate_of_le2 hG k hx hi)
    (le_iterate_of_le_iterate_of_le2 hG k hx hi)).2.2.2.2.2

theorem auxComplexityBound_le_lift {G G' : ℕ → ℕ} (h : Lift G G') (d H : ℕ) :
    d * (auxComplexityBound G d H + 1) + 5 ≤ G' (d + H) := by
  obtain ⟨hG, hG'⟩ := h
  have hd : d ≤ G^[0] (d + H) := Nat.le_add_right d H
  have hH : H ≤ G^[0] (d + H) := Nat.le_add_left H d
  have hG2 : G d ≤ G^[0 + 1] (d + H) := growth_iterate_bound_of_le hG 0 hd
  have hg : 10 ^ 4 * (40400 * (G d + 1) + 1) ≤ G^[6 + 1] (d + H) :=
    mul_le_growth_iterate3 hG 6 (const_le_growth_iterate_three hG _ (10 ^ 4)) (pow_le_growth_iterate2 hG 5
      (mul_le_growth_iterate3 hG 4 (const_le_growth_iterate_three hG _ 40400) (pow_le_growth_iterate2 hG 3 hG2 (const_le_growth_iterate_three hG _ 1)))
      (const_le_growth_iterate_three hG _ 1))
  have hgGrowth : G (10 ^ 4 * (40400 * (G d + 1) + 1)) ≤ G^[7 + 1] (d + H) := growth_iterate_bound_of_le hG 7 hg
  have hB : 25 + 6 * H + 4 * G (10 ^ 4 * (40400 * (G d + 1) + 1)) ≤ G^[9 + 1] (d + H) :=
    pow_le_growth_iterate2 hG 9 (pow_le_growth_iterate2 hG 4 (const_le_growth_iterate_three hG _ 25)
      (mul_le_growth_iterate3 hG 3 (const_le_growth_iterate_three hG _ 6) hH)) (mul_le_growth_iterate3 hG 8 (const_le_growth_iterate_three hG _ 4) hgGrowth)
  simp only [auxComplexityBound]
  generalize 10 ^ 4 * (40400 * (G d + 1) + 1) = g at hgGrowth hB ⊢
  generalize 25 + 6 * H + 4 * G g = B at hB ⊢
  have hB' : 10100 * (1 + B) ≤ G^[11 + 1] (d + H) :=
    mul_le_growth_iterate3 hG 11 (const_le_growth_iterate_three hG _ 10100) (pow_le_growth_iterate2 hG 10 (const_le_growth_iterate_three hG _ 1) hB)
  have hA : 1 + 10100 * (1 + B) ≤ G^[12 + 1] (d + H) := pow_le_growth_iterate2 hG 12 (const_le_growth_iterate_three hG _ 1) hB'
  have hD : G d * (1 + 10100 * (1 + B) + H) ≤ G^[14 + 1] (d + H) :=
    mul_le_growth_iterate3 hG 14 hG2 (pow_le_growth_iterate2 hG 13 hA hH)
  generalize G d * (1 + 10100 * (1 + B) + H) = D at hD ⊢
  have h2g : 2 * G g ≤ G^[8 + 1] (d + H) := mul_le_growth_iterate3 hG 8 (const_le_growth_iterate_three hG _ 2) hgGrowth
  have hE : 10100 * (1 + B) + H + 2 * D + 2 * G g + 10 ≤ G^[18 + 1] (d + H) :=
    pow_le_growth_iterate2 hG 18 (pow_le_growth_iterate2 hG 17 (pow_le_growth_iterate2 hG 16 (pow_le_growth_iterate2 hG 12 hB' hH)
      (mul_le_growth_iterate3 hG 15 (const_le_growth_iterate_three hG _ 2) hD)) h2g) (const_le_growth_iterate_three hG _ 10)
  have hsq : G (d + 100 * (1 + 10100 * (1 + B) + (10100 * (1 + B) + H + 2 * D + 2 * G g + 10))) ^ 2 ≤
      G^[23 + 1] (d + H) :=
    add_le_growth_iterate3 hG 23 (growth_iterate_bound_of_le hG 22 (pow_le_growth_iterate2 hG 21 hd (mul_le_growth_iterate3 hG 20
      (const_le_growth_iterate_three hG _ 100) (pow_le_growth_iterate2 hG 19 hA hE)))) (const_le_growth_iterate_three hG _ 2)
  have hS := pow_le_growth_iterate2 hG 24 (pow_le_growth_iterate2 hG 9 h2g (const_le_growth_iterate_three hG _ 20)) hsq
  have hT := pow_le_growth_iterate2 hG 27 (mul_le_growth_iterate3 hG 26 hd (pow_le_growth_iterate2 hG 25 hS
    (const_le_growth_iterate_three hG _ 1))) (const_le_growth_iterate_three hG (d + H) 5)
  exact (le_iterate_of_le_iterate_of_le2 hG 99 hT).trans (hG' _)

end ArithmeticResults.Integral
