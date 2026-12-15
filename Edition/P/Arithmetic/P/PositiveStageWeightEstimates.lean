/- Reading edition
Combines geometric sum estimates, normalized constraint weight bounds and instance size
inequalities to control stage weights at every positive stage through d.
-/

module
public import P.Arithmetic.S.SquarefreeFormHeightAssemblyInputs

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.Gadget
open Finset

private theorem weighted_geometric_sum_le (d : ℝ) (hd : 1 ≤ d) (n : ℕ) :
    (d - 1) * ∑ i ∈ range (n + 1), (8 * d) ^ (i + 1) ≤ (d - 7 / 8) * (8 * d) ^ (n + 1) := by
  induction n with
  | zero => simp; nlinarith
  | succ n ih =>
    rw [sum_range_succ, mul_add]
    have hx : 0 ≤ (8 * d) ^ (n + 1) := by positivity
    have hEightDPowSucc : (8 * d) ^ (n + 1 + 1) = (8 * d) ^ (n + 1) * (8 * d) := pow_succ _ _
    rw [hEightDPowSucc]
    nlinarith

private theorem weighted_geometric_sum_le2 (d K κ : ℝ) (hd : 1 ≤ d) (hK : 0 ≤ K) (hκ : 0 ≤ κ) (n : ℕ) :
    d * (K + κ) + (d - 1) * ∑ i ∈ range (n + 1), (8 * d) ^ (i + 1) * (K + κ + 1) ≤
      (8 * d) ^ (n + 1) * (K + κ + 1) * (d - 3 / 4) := by
  rw [← sum_mul]
  have hg := weighted_geometric_sum_le d hd n
  have hE : 0 ≤ K + κ + 1 := by linarith
  have hx : 8 * d ≤ (8 * d) ^ (n + 1) := le_self_pow₀ (by linarith) (by omega)
  nlinarith [mul_le_mul_of_nonneg_right hg hE, mul_le_mul_of_nonneg_right hx hE]

private theorem height_scale_factor_le_instance_size (s m κ d q t : ℕ) (hd : 1 ≤ d) (hq : 3 ≤ q) :
    10 * d * (2 * numeratorPower q m + 9 * d * q) ≤ requiredInstanceSize s m κ d q t := by
  have hr : 1 ≤ exponentR2 q t ^ 4 := Nat.one_le_pow _ _ (by unfold exponentR2; positivity)
  have hE : 1 ≤ successorOrderBase q s (auxiliaryLength s q t) m κ := by unfold successorOrderBase; omega
  have hx : 8 * d ≤ (8 * d) ^ (d + 1) := Nat.le_self_pow (by omega) _
  have hG : d ≤ stageVanishingOrder d q s (auxiliaryLength s q t) m κ (d + 1) := by
    simp only [stageVanishingOrder]; nlinarith
  unfold requiredInstanceSize annihilatingPolynomialDegreeBound
  set X := depthScaledWeightBound s (auxiliaryLength s q t) m + initialNumeratorDegree q s (auxiliaryLength s q t) m
  set K' := numeratorPower q m
  set G := stageVanishingOrder d q s (auxiliaryLength s q t) m κ (d + 1)
  set R := exponentR2 q t ^ 4
  have h1 : 2 * K' + 9 * d * q ≤ 10 * q * (K' + X + G) := by nlinarith
  calc 10 * d * (2 * K' + 9 * d * q) ≤ 10 * d * (10 * q * (K' + X + G)) := by gcongr
    _ = 100 * d * q * 1 * (K' + X + G) := by ring
    _ ≤ 100 * d * q * R * (K' + X + G) := by gcongr
    _ = _ := by simp only [X]; ring

private theorem normalized_max_weight_bounds (q t : ℕ) (hq : 3 ≤ q) (h o A J : ℝ) (w : Constraint (exponentR2 q t) → ℝ)
    (hIndexJ : 0 < J) (hh : 0 < h) (ho : 0 ≤ o) :
    0 ≤ binaryWeightBound q (exponentR2 q t) (normalizedConstraintWeight q (exponentR2 q t) h o A J w) ∧
      binaryWeightBound q (exponentR2 q t) (normalizedConstraintWeight q (exponentR2 q t) h o A J w) ≤ (h + o) / J := by
  have hr : (0 : ℝ) < exponentR2 q t := by unfold exponentR2; push_cast; positivity
  have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
  simp only [binaryWeightBound, normalizedConstraintWeight]
  simp
  refine ⟨?_, ?_⟩
  · exact Or.inl (by positivity)
  have hβ : (exponentR2 q t : ℝ) * ((q * h - A + o) / (exponentR2 q t * J)) = (q * h - A + o) / J := by
    field_simp
  rw [hβ, ← add_div, div_div, div_le_div_iff₀ (by positivity) hIndexJ]
  nlinarith [mul_nonneg (mul_nonneg ho hIndexJ.le) (by linarith : (0 : ℝ) ≤ q - 2)]

theorem positive_stage_weight_bound : PositiveStageWeightBound := by
  intro d q t s m κ h o A w hd hq hh ho hw _ _ j hj1 hJCond
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hIndexJ : 0 < heightScale2 d q m h := by unfold heightScale2; positivity
  obtain ⟨auxVal, hAuxSpec⟩ := normalized_max_weight_bounds q t hq h o A (heightScale2 d q m h) w hIndexJ hh ho
  have hk : 10 * (d : ℝ) * (2 * (numeratorPower q m : ℝ) + 9 * d * q) ≤ (requiredInstanceSize s m κ d q t : ℝ) := by
    exact_mod_cast height_scale_factor_le_instance_size s m κ d q t hd hq
  simp only [stageThreshold, stageVanishingOrder, successorOrderBase]
  push_cast
  set J := heightScale2 d q m h with hJDef2
  set χ := binaryWeightBound q (exponentR2 q t) (normalizedConstraintWeight q (exponentR2 q t) h o A J w)
  set K := (initialNumeratorDegree q s (auxiliaryLength s q t) m : ℝ)
  set k := (requiredInstanceSize s m κ d q t : ℝ)
  have hK : 0 ≤ K := Nat.cast_nonneg _
  have hκ : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
  set G := (8 * (d : ℝ)) ^ (i + 1) * (K + κ + 1)
  have hC := weighted_geometric_sum_le2 d K κ hd' hK hκ i
  have hSumTermNonneg : 0 ≤ d * (K + κ) + (d - 1) * ∑ x ∈ range (i + 1), (8 * (d : ℝ)) ^ (x + 1) * (K + κ + 1) := by
    have : 0 ≤ ∑ x ∈ range (i + 1), (8 * (d : ℝ)) ^ (x + 1) * (K + κ + 1) :=
      sum_nonneg fun x _ => by positivity
    have : (0 : ℝ) ≤ d - 1 := by linarith
    positivity
  refine ⟨mul_nonneg hSumTermNonneg auxVal, ?_⟩
  have hG : 8 ≤ G := by
    have hEightDLePow : 8 * (d : ℝ) ≤ (8 * d) ^ (i + 1) := le_self_pow₀ (by linarith) (by omega)
    have : 1 ≤ K + κ + 1 := by linarith
    nlinarith
  have hJLeHMulK : J ≤ h * k := by
    rw [hJDef2, heightScale2]
    nlinarith [mul_le_mul_of_nonneg_right hk hh.le]
  have hkPos : 0 < k := by
    have : 0 < 10 * (d : ℝ) * (2 * (numeratorPower q m : ℝ) + 9 * d * q) := by
      have : (3 : ℝ) ≤ q := by exact_mod_cast hq
      positivity
    linarith
  have hInvKLeHDivJ : 1 / k ≤ h / J := by
    rw [div_le_div_iff₀ hkPos hIndexJ]
    linarith
  have hsize : (d * (K + κ) + (d - 1) * ∑ x ∈ range (i + 1), (8 * (d : ℝ)) ^ (x + 1) * (K + κ + 1)) * χ ≤
      G * (d - 3 / 4) * ((h + o) / J) :=
    mul_le_mul hC hAuxSpec auxVal (by nlinarith)
  have key : G * (d - 3 / 4) * (h + o) + h ≤ G * (d * (h - o)) := by
    nlinarith [mul_le_mul_of_nonneg_left hw (by linarith : (0 : ℝ) ≤ G), mul_nonneg (by linarith : (0 : ℝ) ≤ G) ho,
      mul_nonneg (by linarith : (0 : ℝ) ≤ G - 2) hh.le]
  calc _ ≤ G * (d - 3 / 4) * ((h + o) / J) + h / J := add_le_add hsize hInvKLeHDivJ
    _ = (G * (d - 3 / 4) * (h + o) + h) / J := by ring
    _ ≤ G * (d * (h - o)) / J := div_le_div_of_nonneg_right key hIndexJ.le
    _ = G * (d * (h - o) / J) := by ring

end ArithmeticCore.Gadget
