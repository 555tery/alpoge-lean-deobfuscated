/- Reading edition
Combines bounds on stage vanishing orders and explicit parameter inequalities to show that
the required instance size dominates the relevant degrees and counts.
-/

module
public import P.Arithmetic.S.SquarefreeFormHeightAssemblyInputs

@[expose] public section

namespace ArithmeticCore.Gadget

namespace InstanceSizeBounds

theorem add_le_mul_add_one {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : a + b ≤ a * b + 1 := by
  nlinarith

theorem stage_order_le_initial_degree_add_last {d q s l m κ j : ℕ} (hq : 1 ≤ q) (hd : 1 ≤ d) (hj : j ≤ d + 1) :
    stageVanishingOrder d q s l m κ j ≤ initialNumeratorDegree q s l m + stageVanishingOrder d q s l m κ (d + 1) := by
  cases j with
  | zero =>
    have h : initialVanishingOrder s l m ≤ numeratorPower q m * initialVanishingOrder s l m :=
      Nat.le_mul_of_pos_left _ (by unfold numeratorPower; positivity)
    simp only [stageVanishingOrder, initialNumeratorDegree]
    omega
  | succ i =>
    have h : (8 * d) ^ (i + 1) ≤ (8 * d) ^ (d + 1) := Nat.pow_le_pow_right (by omega) hj
    simp only [stageVanishingOrder]
    exact le_add_left (Nat.mul_le_mul_right _ h)

theorem eight_mul_le_last_stage_order {d q s l m κ : ℕ} (hd : 1 ≤ d) : 8 * d ≤ stageVanishingOrder d q s l m κ (d + 1) := by
  have h₁ : 8 * d ≤ (8 * d) ^ (d + 1) := Nat.le_self_pow (by omega) _
  have h₂ : 1 ≤ successorOrderBase q s l m κ := by unfold successorOrderBase; omega
  simp only [stageVanishingOrder]
  calc 8 * d ≤ (8 * d) ^ (d + 1) := h₁
    _ ≤ (8 * d) ^ (d + 1) * successorOrderBase q s l m κ := Nat.le_mul_of_pos_right _ h₂

end InstanceSizeBounds

open InstanceSizeBounds in
theorem instance_size_bounds : InstanceSizeBounds := by
  intro s m κ d q t hd hq
  have hr : 18 ≤ exponentR2 q t := by unfold exponentR2; nlinarith
  have hl : 5 * s + 2 ≤ auxiliaryLength s q t := by
    have h : 5 ≤ 6 * (t + 1) * (q + 1) := by nlinarith
    have h' := Nat.mul_le_mul_right (s + 1) h
    unfold auxiliaryLength
    omega
  have hK : 12 ≤ numeratorPower q m := by unfold numeratorPower; nlinarith
  have hlast := eight_mul_le_last_stage_order (q := q) (s := s) (l := auxiliaryLength s q t) (m := m) (κ := κ) hd
  have hC : requiredInstanceSize s m κ d q t = 100 * d * q * exponentR2 q t ^ 4 *
      (numeratorPower q m + depthScaledWeightBound s (auxiliaryLength s q t) m + initialNumeratorDegree q s (auxiliaryLength s q t) m +
        stageVanishingOrder d q s (auxiliaryLength s q t) m κ (d + 1)) := rfl
  generalize exponentR2 q t = r at hr hC ⊢
  generalize auxiliaryLength s q t = l at hl hC hlast ⊢
  generalize hS : numeratorPower q m + depthScaledWeightBound s l m + initialNumeratorDegree q s l m + stageVanishingOrder d q s l m κ (d + 1) = S at hC
  have hSK : numeratorPower q m + stageVanishingOrder d q s l m κ (d + 1) ≤ S := by omega
  have hLeS : ∀ j ≤ d, stageVanishingOrder d q s l m κ j ≤ S := fun j hj => by
    have := stage_order_le_initial_degree_add_last (s := s) (l := l) (m := m) (κ := κ) (by omega : 1 ≤ q) hd (by omega : j ≤ d + 1)
    omega
  have hRSqLe : r ^ 2 + 10 ≤ r ^ 4 := by nlinarith [pow_le_pow_left₀ (by omega : 0 ≤ 18) hr 2]
  generalize hR : r ^ 4 = R at hC hRSqLe ⊢
  have hS1 : 1 ≤ S := by omega
  have hR1 : 1 ≤ R := by omega
  have hDQ : 1 ≤ d * q := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hQR : 1 ≤ q * R := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hP : 100 * R ≤ 100 * d * q * R := by
    rw [show 100 * d * q * R = 100 * R * (d * q) by ring]; exact Nat.le_mul_of_pos_right _ hDQ
  have hDLe : 100 * d ≤ 100 * d * q * R := by
    rw [show 100 * d * q * R = 100 * d * (q * R) by ring]; exact Nat.le_mul_of_pos_right _ hQR
  have hDQLe : 100 * d * q ≤ 100 * d * q * R := Nat.le_mul_of_pos_right _ hR1
  have hCLe : 100 * d * q * R ≤ requiredInstanceSize s m κ d q t := by rw [hC]; exact Nat.le_mul_of_pos_right _ hS1
  have hSC : S ≤ requiredInstanceSize s m κ d q t := by rw [hC]; exact Nat.le_mul_of_pos_left _ (by nlinarith)
  refine ⟨fun j hj => (hLeS j hj).trans hSC, ?_, by omega, by omega, ?_, ?_, by omega, hl, ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  · have : m + 1 ≤ numeratorPower q m := by unfold numeratorPower; nlinarith
    omega
  · have h := add_le_mul_add_one (a := 100 * d * q * R) (b := S) (by nlinarith) hS1
    rw [← hC] at h
    nlinarith
  · have h : 100 * d * q * R * (numeratorPower q m + 8 * d) ≤ requiredInstanceSize s m κ d q t := by
      rw [hC]; exact Nat.mul_le_mul_left _ (by omega)
    nlinarith
