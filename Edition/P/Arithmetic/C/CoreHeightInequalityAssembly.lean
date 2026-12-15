/- Reading edition
Combines a sum bound, a form estimate, and a degree comparison to bound normalized
heights, and lists the growth inequalities a lifted growth function satisfies for these
steps.
-/

module
public import P.Arithmetic.P.PairHeightTransferPreliminaries

@[expose] public section

noncomputable section
namespace ArithmeticCore.EffectiveHeights.LiftedPairHeightBounds
open ArithmeticCore.V.Vojta

theorem normalized_height_le_of_sum_bound3 {m k g g₁ R : ℕ} {hp hf H S FS d L E C : ℝ} (hd : 1 ≤ d) (hH : 0 ≤ H)
    (hL : 0 ≤ L) (hR : 0 < R) (hE : 0 ≤ E) (hpf : hp ≤ hf)
    (hsum : hf ≤ k * H + FS + m * S + (m + 2) * d * Real.log R)
    (hSumBound39 : FS ≤ m * ((1 / (g₁ + 1) : ℝ) * H + E * (1 + L))) (hm : m * (g + 1) ≤ g₁ + 1)
    (hC : m * E + (m + 2) * R ≤ C) :
    hp / d ≤ m * (S / d) + (k + 1 / (g + 1) : ℝ) * (H / d) + C * (1 + L) := by
  have hdPos6 : 0 < d := by linarith
  have hm' : (m : ℝ) * (g + 1) ≤ g₁ + 1 := by exact_mod_cast hm
  have hg : (0 : ℝ) < g + 1 := by positivity
  have hg₁ : (0 : ℝ) < g₁ + 1 := by positivity
  have h1 : (m : ℝ) * ((1 / (g₁ + 1) : ℝ) * H) ≤ (1 / (g + 1) : ℝ) * H := by
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hH
    rw [mul_one_div, div_le_div_iff₀ hg₁ hg, one_mul]
    exact hm'
  have hLogBound28 : Real.log R ≤ R :=
    (Real.log_le_sub_one_of_pos (by exact_mod_cast hR)).trans (by linarith)
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have h2 : (m : ℝ) * (E * (1 + L)) + (m + 2) * d * Real.log R ≤ C * (1 + L) * d := by
    have hA : (m : ℝ) * (E * (1 + L)) ≤ m * E * (1 + L) * d := by
      have : 0 ≤ (m : ℝ) * E * (1 + L) := by positivity
      nlinarith
    have hB : (m + 2 : ℝ) * d * Real.log R ≤ (m + 2) * R * (1 + L) * d := by
      have hRNonneg : (0 : ℝ) ≤ R := by positivity
      have : (m + 2 : ℝ) * d * Real.log R ≤ (m + 2) * d * R :=
        mul_le_mul_of_nonneg_left hLogBound28 (by positivity)
      nlinarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ m + 2) hRNonneg)
        (mul_nonneg hL hdPos6.le)]
    have hC' : ((m : ℝ) * E + (m + 2) * R) * (1 + L) * d ≤ C * (1 + L) * d := by
      apply mul_le_mul_of_nonneg_right _ hdPos6.le
      exact mul_le_mul_of_nonneg_right hC (by linarith)
    nlinarith
  rw [div_le_iff₀ hdPos6]
  have e1 : (m * (S / d) + (k + 1 / (g + 1) : ℝ) * (H / d) + C * (1 + L)) * d =
      m * S + k * H + (1 / (g + 1) : ℝ) * H + C * (1 + L) * d := by
    field_simp
    ring
  rw [e1]
  nlinarith

theorem log_power_height_split_bound {m k g g₁ R : ℕ} {hp hf H S FS d L E C : ℝ} (hd : 1 ≤ d) (hH : 0 ≤ H)
    (hR : 0 < R) (hE : 0 ≤ E) (hpf : hp ≤ hf)
    (hsum : hf ≤ k * H + FS + m * S + (m + 2) * d * Real.log R)
    (hSumBound39 : FS ≤ m * ((1 / (g₁ + 1) : ℝ) * H + L + E)) (hm : m * (g + 1) ≤ g₁ + 1)
    (hC : m * E + (m + 2) * R ≤ C) :
    hp / d ≤ m * (S / d) + (k + 1 / (g + 1) : ℝ) * (H / d) + (m * (L / d) + C) := by
  have hdPos6 : 0 < d := by linarith
  have hm' : (m : ℝ) * (g + 1) ≤ g₁ + 1 := by exact_mod_cast hm
  have hg : (0 : ℝ) < g + 1 := by positivity
  have hg₁ : (0 : ℝ) < g₁ + 1 := by positivity
  have h1 : (m : ℝ) * ((1 / (g₁ + 1) : ℝ) * H) ≤ (1 / (g + 1) : ℝ) * H := by
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hH
    rw [mul_one_div, div_le_div_iff₀ hg₁ hg, one_mul]
    exact hm'
  have hLogBound28 : Real.log R ≤ R :=
    (Real.log_le_sub_one_of_pos (by exact_mod_cast hR)).trans (by linarith)
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have h2 : (m : ℝ) * E + (m + 2) * d * Real.log R ≤ C * d := by
    have hA : (m : ℝ) * E ≤ m * E * d := by
      have : 0 ≤ (m : ℝ) * E := mul_nonneg hm0 hE
      nlinarith
    have hB : (m + 2 : ℝ) * d * Real.log R ≤ (m + 2) * R * d := by
      have : (m + 2 : ℝ) * d * Real.log R ≤ (m + 2) * d * R :=
        mul_le_mul_of_nonneg_left hLogBound28 (by positivity)
      linarith
    have hC' : ((m : ℝ) * E + (m + 2) * R) * d ≤ C * d := mul_le_mul_of_nonneg_right hC hdPos6.le
    nlinarith
  rw [div_le_iff₀ hdPos6]
  have e1 : (m * (S / d) + (k + 1 / (g + 1) : ℝ) * (H / d) + (m * (L / d) + C)) * d =
      m * S + k * H + (1 / (g + 1) : ℝ) * H + m * L + C * d := by
    field_simp
    ring
  rw [e1]
  have h3 : (m : ℝ) * ((1 / (g₁ + 1) : ℝ) * H + L + E) =
      m * ((1 / (g₁ + 1) : ℝ) * H) + m * L + m * E := by ring
  linarith

section Bounds
variable {G G' : ℕ → ℕ}

theorem lift_iterate_and_product_bounds (hL : Lift G G') (g : ℕ) :
    G (G g) ≤ G' g ∧ G (G (G g + G (G g))) ≤ G' g ∧
      (∀ m R gap2, m ≤ g → R ≤ G g → m * G (G g + gap2) + (m + 2) * R ≤ G' (g + gap2)) ∧
      ∀ m, m ≤ g → m * (g + 1) ≤ G g + 1 := by
  have hG := hL.1
  have top : ∀ i b, i ≤ 99 → G^[i] b ≤ G' b := fun i b hi =>
    (iterate_mono_in_count hG hi b).trans (hL.2 b)
  refine ⟨top 2 g (by norm_num), ?_, ?_, ?_⟩
  · have h1 : G g ≤ G^[2] g := iterate_mono_in_count hG (i := 1) (j := 2) (by norm_num) g
    have h2 : G g + G (G g) ≤ G^[3] g := (arithmetic_bounds_le_next_iterate hG h1 le_rfl).1
    exact (growth_le_step hG (growth_le_step hG h2)).trans (top 5 g (by norm_num))
  · intro m R gap2 hm hR
    set b := g + gap2
    have hg : g ≤ G^[0] b := Nat.le_add_right g gap2
    have hdn : gap2 ≤ G^[1] b :=
      (Nat.le_add_left gap2 g).trans (iterate_mono_in_count hG (Nat.zero_le 1) b)
    have hFirst19 : G g ≤ G^[1] b := growth_le_step hG hg
    have h2 : G g + gap2 ≤ G^[2] b := (arithmetic_bounds_le_next_iterate hG hFirst19 hdn).1
    have h3 : G (G g + gap2) ≤ G^[3] b := growth_le_step hG h2
    have hmLeIter : m ≤ G^[3] b := (hm.trans hg).trans (iterate_mono_in_count hG (Nat.zero_le 3) b)
    have h4 : m * G (G g + gap2) ≤ G^[4] b := (arithmetic_bounds_le_next_iterate hG hmLeIter h3).2
    have hmAddTwoLe : m + 2 ≤ G^[1] b := (Nat.add_le_add_right (hm.trans hg) 2).trans (add_two_le_growth hG b)
    have h5 : (m + 2) * R ≤ G^[4] b :=
      (arithmetic_bounds_le_next_iterate hG hmAddTwoLe (hR.trans hFirst19)).2.trans (iterate_mono_in_count hG (by norm_num) b)
    exact (arithmetic_bounds_le_next_iterate hG h4 h5).1.trans (top 5 b (by norm_num))
  · intro m hm
    have h2 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have := hG.2 g
    nlinarith

theorem growth_lift_shifted_bounds (hL : Lift G G') (g d : ℕ) :
    G (G g + d) ≤ G' (g + d) ∧ G (G (G g + G (G g + d))) ≤ G' (g + d) ∧
      (∀ m R, m ≤ g → R ≤ G g → m * G (G g + d) + (m + 2) * R ≤ G' (g + d)) ∧
      ∀ m, m ≤ g → m * (g + 1) ≤ G g + d + 1 := by
  have hG := hL.1
  have top : ∀ i b, i ≤ 99 → G^[i] b ≤ G' b := fun i b hi =>
    (iterate_mono_in_count hG hi b).trans (hL.2 b)
  have hw := lift_iterate_and_product_bounds hL g
  set b := g + d
  have hg : g ≤ G^[0] b := Nat.le_add_right g d
  have hd : d ≤ G^[1] b := (Nat.le_add_left d g).trans (iterate_mono_in_count hG (Nat.zero_le 1) b)
  have hFirst19 : G g ≤ G^[1] b := growth_le_step hG hg
  have h2 : G g + d ≤ G^[2] b := (arithmetic_bounds_le_next_iterate hG hFirst19 hd).1
  have h3 : G (G g + d) ≤ G^[3] b := growth_le_step hG h2
  refine ⟨h3.trans (top 3 b (by norm_num)), ?_, fun m R hm hR => hw.2.2.1 m R d hm hR, ?_⟩
  · have hGIterateBound : G g ≤ G^[3] b := hFirst19.trans (iterate_mono_in_count hG (by norm_num) b)
    have h4 : G g + G (G g + d) ≤ G^[4] b := (arithmetic_bounds_le_next_iterate hG hGIterateBound h3).1
    exact (growth_le_step hG (growth_le_step hG h4)).trans (top 6 b (by norm_num))
  · intro m hm
    have := hw.2.2.2 m hm
    omega

end Bounds

end ArithmeticCore.EffectiveHeights.LiftedPairHeightBounds
