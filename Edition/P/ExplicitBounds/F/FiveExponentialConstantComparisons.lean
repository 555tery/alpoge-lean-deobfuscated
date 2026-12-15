/- Reading edition
Bounds a height-based counting constant by an explicit five-level tower and controls its
aggregation by increasing the degree parameter.
-/

import P.ExplicitBounds.E.ExplicitTowerConstants

section

namespace ArithBounds.CountingFieldsBounds2.TowerConstants2
open ArithmeticCore _root_.StatementData ArithmeticCore.Variants2.ExplicitConstants2.Torsion2 CountingFieldsBounds2.FieldCountReductions

namespace FiveExponentialComparisons

theorem tower_mono (h : ℕ) {y y' : ℕ} (hy : y ≤ y') : expTower h y ≤ expTower h y' := by
  induction h with
  | zero => exact hy
  | succ h ih => exact Nat.pow_le_pow_right two_pos ih

theorem add_le_two_pow_mul {y : ℕ} (hy : 0 < y) (c : ℕ) : y + c ≤ 2 ^ c * y := by
  have h : c + 1 ≤ 2 ^ c := Nat.lt_two_pow_self
  nlinarith

theorem tower_add_le_tower_add (h y c : ℕ) : expTower h y + c ≤ expTower h (y + c) := by
  induction h with
  | zero => exact le_rfl
  | succ h ih =>
    refine (add_le_two_pow_mul (Nat.two_pow_pos _) c).trans ?_
    rw [← pow_add, Nat.add_comm]
    exact Nat.pow_le_pow_right two_pos ih

theorem two_pow_mul_tower_le_shift (h y c : ℕ) : 2 ^ c * expTower (h + 1) y ≤ expTower (h + 1) (y + c) := by
  rw [expTower, expTower, ← pow_add, Nat.add_comm]
  exact Nat.pow_le_pow_right two_pos (tower_add_le_tower_add h y c)

theorem two_pow_mul_three_pow_le_tower (N x : ℕ) : 2 ^ N * 3 ^ (expTower 4 x + 1) ≤ expTower 5 (x + 1 + (N + 2)) := by
  have h₁ := two_pow_mul_tower_le_shift 3 x 1
  have h₂ := tower_add_le_tower_add 4 (x + 1) (N + 2)
  calc 2 ^ N * 3 ^ (expTower 4 x + 1) ≤ 2 ^ N * (2 ^ 2) ^ (expTower 4 x + 1) := by gcongr; norm_num
    _ = 2 ^ (2 ^ 1 * expTower 4 x + (N + 2)) := by rw [← pow_mul, ← pow_add]; congr 1; ring
    _ ≤ 2 ^ expTower 4 (x + 1 + (N + 2)) :=
        Nat.pow_le_pow_right two_pos ((Nat.add_le_add_right h₁ _).trans h₂)

theorem degree_bound_add_self_pow_le_two_pow_sq (d : ℕ) : FieldCountReductions.generatorHeightExponent (d - 1) + d ^ d * (d ^ 2 + 1) + 3 ≤
    2 ^ (2 * (d + 4) ^ 2) := by
  have h₁ : FieldCountReductions.generatorHeightExponent (d - 1) + 3 ≤ (d + 4) ^ (d + 6) := by
    have h : d - 1 + 1 + 1 ≤ d + 4 := by omega
    have h₃ : 4 ^ 3 ≤ (d + 4) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h₄ : d + 4 ≤ (d + 4) ^ 3 := Nat.le_self_pow (by norm_num) _
    have h₅ := Nat.pow_le_pow_left h 3
    calc FieldCountReductions.generatorHeightExponent (d - 1) + 3 ≤ 4 ^ 3 * (d + 4) ^ 3 :=
        by rw [FieldCountReductions.generatorHeightExponent, IntegralCoordinateTransfer.coordinateHeightFactor]; omega
      _ ≤ (d + 4) ^ 3 * (d + 4) ^ 3 := Nat.mul_le_mul_right _ h₃
      _ ≤ (d + 4) ^ (d + 6) := by rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have h₂ : d ^ d * (d ^ 2 + 1) ≤ (d + 4) ^ (d + 6) :=
    calc d ^ d * (d ^ 2 + 1) ≤ (d + 4) ^ d * (d + 4) ^ 2 :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) d)
            (by rw [show (d + 4) ^ 2 = d ^ 2 + 8 * d + 16 by ring]; omega)
      _ ≤ (d + 4) ^ (d + 6) := by rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
  calc _ ≤ (d + 4) ^ (d + 6) * 2 := by omega
    _ ≤ (d + 4) ^ (d + 6) * (d + 4) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ (d + 4) ^ (2 * (d + 4)) := by rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega)
                                        (by omega)
    _ ≤ (2 ^ (d + 4)) ^ (2 * (d + 4)) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ = 2 ^ (2 * (d + 4) ^ 2) := by rw [← pow_mul]; congr 1; ring

theorem scaled_sixth_pow_add_le_two_pow_mul {E F a N t : ℕ} (hE : 25 + 6 * F ≤ E) (ht : 0 < t) (ha : a ≤ 2 ^ E * (2 ^ F * t))
    (hN : N ≤ 2 ^ F) :
    10 ^ 7 * a ^ 6 + N ≤ 2 ^ (7 * E) * t ^ 6 := by
  have h₁ : 10 ^ 7 * a ^ 6 ≤ 2 ^ (24 + 6 * E + 6 * F) * t ^ 6 :=
    calc 10 ^ 7 * a ^ 6 ≤ 2 ^ 24 * (2 ^ E * (2 ^ F * t)) ^ 6 :=
          Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left ha 6)
      _ = 2 ^ (24 + 6 * E + 6 * F) * t ^ 6 := by ring
  have h₂ : N ≤ 2 ^ (24 + 6 * E + 6 * F) * t ^ 6 :=
    (hN.trans (Nat.pow_le_pow_right two_pos (by omega))).trans
        (Nat.le_mul_of_pos_right _ (pow_pos ht 6))
  calc _ ≤ 2 * (2 ^ (24 + 6 * E + 6 * F) * t ^ 6) := by omega
    _ = 2 ^ (24 + 6 * E + 6 * F + 1) * t ^ 6 := by rw [pow_succ 2]; ring
    _ ≤ 2 ^ (7 * E) * t ^ 6 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos (by omega))

theorem height_count_le_five_exponentials (d g : ℕ) : supportCountConstant
    (FieldCountReductions.recursiveCountingConstant FieldCountReductions.generatorHeightExponent
    generatorCountThreshold) d g ≤
    fiveLevelFieldCountConstant d g := by
  have hd := degree_bound_add_self_pow_le_two_pow_sq d
  have h₀ : (d ^ 2 + 1) * (g + 1) - 1 + 1 = (d ^ 2 + 1) * (g + 1) :=
    Nat.sub_add_cancel (Nat.mul_pos (d ^ 2).succ_pos g.succ_pos)
  have h₁ : d ^ d ≤ d ^ d * (d ^ 2 + 1) := Nat.le_mul_of_pos_right _ (by positivity)
  rw [supportCountConstant, FieldCountReductions.recursiveCountingConstant, generatorCountThreshold, fiveLevelFieldCountConstant, h₀]
  refine (two_pow_mul_three_pow_le_tower _ _).trans (tower_mono 5 ?_)
  rw [Nat.add_assoc]
  refine scaled_sixth_pow_add_le_two_pow_mul (F := 2 * (d + 4) ^ 2) ?_ g.succ_pos (Nat.mul_le_mul ?_ ?_) (by omega)
  · have h : 4 ^ 2 ≤ (d + 4) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    rw [show (d + 4) ^ 4 = (d + 4) ^ 2 * (d + 4) ^ 2 by ring]
    nlinarith
  · exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_left (by omega) 4)
  · refine le_trans ?_ (Nat.mul_le_mul_right (g + 1) hd)
    rw [← Nat.mul_assoc]
    generalize d ^ d * (d ^ 2 + 1) = A
    generalize FieldCountReductions.generatorHeightExponent (d - 1) = c
    have h : A * (g + 1) - 1 ≤ A * (g + 1) := Nat.sub_le _ _
    nlinarith [Nat.zero_le (c * g)]

theorem aggregate_le_five_exponentials (d l g : ℕ) : powerClassCountConstant fiveLevelFieldCountConstant d l g ≤
    fiveLevelFieldCountConstant ((d + 1) * l) g := by
  have mono : ∀ j ∈ Finset.range (l + 1), fiveLevelFieldCountConstant (d * j) g ≤ fiveLevelFieldCountConstant (d * l) g :=
      fun j hj => by
    have hj := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    exact tower_mono 5 (by gcongr)
  have hl : l + 1 ≤ 2 ^ l := Nat.lt_two_pow_self
  have h₁ : l ^ l * l * (l + 1) ≤ 2 ^ (l * (l + 2)) := by
    rw [pow_mul, pow_succ, pow_succ]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) l) (by omega)) hl
  have h₂ : l * (l + 2) + 7 * (d * l + 4) ^ 4 ≤ 7 * ((d + 1) * l + 4) ^ 4 := by
    have h : (d * l + 4) ^ 2 + l * (l + 2) ≤ ((d + 1) * l + 4) ^ 2 := by
      nlinarith [Nat.zero_le (d * l * l)]
    have h' := Nat.pow_le_pow_left h 2
    have h₀ : 1 ≤ (d * l + 4) ^ 2 := Nat.one_le_pow _ _ (by omega)
    rw [← pow_mul] at h'
    rw [show (d * l + 4) ^ 4 = ((d * l + 4) ^ 2) ^ 2 by ring]
    generalize (d * l + 4) ^ 2 = u at h' h₀
    generalize l * (l + 2) = t at h'
    have h₃ : t ≤ u * t := Nat.le_mul_of_pos_left t h₀
    rw [show (u + t) ^ 2 = u ^ 2 + 2 * (u * t) + t ^ 2 by ring, show 2 * 2 = 4 from rfl] at h'
    omega
  calc powerClassCountConstant fiveLevelFieldCountConstant d l g ≤ l ^ l * l * ((l + 1) * fiveLevelFieldCountConstant (d * l) g) :=
        Nat.mul_le_mul_left _ ((Finset.sum_le_card_nsmul _ _ _ mono).trans (by simp))
    _ ≤ 2 ^ (l * (l + 2)) * fiveLevelFieldCountConstant (d * l) g := by
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ h₁
    _ ≤ fiveLevelFieldCountConstant ((d + 1) * l) g := by
        refine (two_pow_mul_tower_le_shift 4 _ _).trans
            (tower_mono 5 ((add_le_two_pow_mul (by positivity) _).trans ?_))
        rw [← Nat.mul_assoc, ← pow_add]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos h₂)

end FiveExponentialComparisons

theorem five_exponential_comparisons : FiveExponentialComparisons :=
    ⟨FiveExponentialComparisons.height_count_le_five_exponentials,
    FiveExponentialComparisons.aggregate_le_five_exponentials⟩

end ArithBounds.CountingFieldsBounds2.TowerConstants2
