/- Reading edition
Combines common denominator and quotient height estimates with growth bounds to show that
failure of the stated condition forces some coordinate to have sufficiently large height.
-/

import P.Arithmetic.S.SmallTangentAndLogSumStatements

noncomputable section
namespace ArithmeticCore.FixedDegree2
open NumberField Module ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta
    ArithmeticCore.NumberFields ArithmeticCore.UniformExplicitBoundsForm
open StatementData (ht)

namespace LargeCoordinateOfNoSmallTangent

theorem base_growth_zero_mono : Monotone (baseGrowth 0) := fun a b h => by
  unfold baseGrowth
  exact Nat.pow_le_pow_left (by omega) _

theorem le_base_growth_zero (b : ℕ) : b ≤ baseGrowth 0 b := by
  unfold baseGrowth
  exact le_trans (by omega) (Nat.le_self_pow (by norm_num) (0 + b + 2))

theorem base_growth_iterate_mono {i j : ℕ} (b : ℕ) (h : i ≤ j) : (baseGrowth 0)^[i] b ≤ (baseGrowth 0)^[j] b :=
  Monotone.monotone_iterate_of_le_map base_growth_zero_mono (le_base_growth_zero b) h

theorem succ_cube_le_base_growth_zero (g : ℕ) : (g + 1) ^ 3 ≤ baseGrowth 0 g := by
  unfold baseGrowth
  calc (g + 1) ^ 3 ≤ (0 + g + 2) ^ 3 := Nat.pow_le_pow_left (by omega) _
    _ ≤ (0 + g + 2) ^ (0 + 10) ^ 2 := Nat.pow_le_pow_right (by omega) (by norm_num)

theorem level_one_cube_le_ten_iterates (g : ℕ) : importedProjectiveLevelBound 0 1 ((g + 1) ^ 3) ≤ (baseGrowth 0)^[10] g := by
  unfold importedProjectiveLevelBound
  rw [show (9 : ℕ) ^ 1 = 9 by norm_num, Function.iterate_succ_apply]
  exact base_growth_zero_mono.iterate 9 (succ_cube_le_base_growth_zero g)

theorem nested_quartic_le_base_growth_zero (X : ℕ) : X * (X * (X * (X + 1) + 1) + 2) ≤ baseGrowth 0 X := by
  unfold baseGrowth
  calc X * (X * (X * (X + 1) + 1) + 2) ≤ (0 + X + 2) ^ 4 := by ring_nf; nlinarith [Nat.zero_le X]
    _ ≤ (0 + X + 2) ^ (0 + 10) ^ 2 := Nat.pow_le_pow_right (by omega) (by norm_num)

theorem scaled_level_one_le_level_two {k N g : ℕ} (hk : k ≤ g) (hN : N ≤ g) :
    k * (N * (importedProjectiveLevelBound 0 1 ((g + 1) ^ 3) * (N + 1) + 1) + 2) ≤ importedProjectiveLevelBound 0 2 g := by
  set X := (baseGrowth 0)^[10] g with hX
  have hXAction : g ≤ X := base_growth_iterate_mono (i := 0) g (Nat.zero_le 10)
  have h₁ : importedProjectiveLevelBound 0 1 ((g + 1) ^ 3) ≤ X := level_one_cube_le_ten_iterates g
  calc k * (N * (importedProjectiveLevelBound 0 1 ((g + 1) ^ 3) * (N + 1) + 1) + 2)
      ≤ X * (X * (X * (X + 1) + 1) + 2) := by gcongr <;> omega
    _ ≤ baseGrowth 0 X := nested_quartic_le_base_growth_zero X
    _ = (baseGrowth 0)^[11] g := (Function.iterate_succ_apply' _ _ _).symm
    _ ≤ importedProjectiveLevelBound 0 2 g := base_growth_iterate_mono g (by norm_num)

theorem finite_place_integer_le_one {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (t : 𝓞 F) :
    w (t : F) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one F (FinitePlace.maximalIdeal w) t

theorem infinite_place_le_exp_log_house6 {F : Type} [Field F] [NumberField F] (w : InfinitePlace F)
    (t : 𝓞 F) : w (t : F) ≤ Real.exp (HeightElimination.logHouse t) := by
  unfold HeightElimination.logHouse
  rw [Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _)), ← InfinitePlace.norm_embedding_eq]
  exact le_trans (norm_embedding_le_house _ _) (le_max_right _ _)

theorem ht_div_le {F : Type} [Field F] [NumberField F] (a b : F) : ht (a / b) ≤ ht a + ht b := by
  unfold StatementData.ht
  rw [← add_div, div_eq_mul_inv a b]
  gcongr
  exact le_trans (Height.logHeight₁_mul_le _ _) (by rw [Height.logHeight₁_inv])

theorem number_field_constant_nonneg2 (F : Type) [Field F] [NumberField F] : 0 ≤ fieldConstant2 F := by
  unfold fieldConstant2
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hR : 0 ≤ logRootDiscriminant F := by
    unfold logRootDiscriminant
    exact div_nonneg (Real.log_nonneg hD) (by positivity)
  linarith [Real.log_nonneg hd]

theorem ht_nonneg {F : Type} [Field F] [NumberField F] (a : F) : 0 ≤ ht a := by
  unfold StatementData.ht
  exact div_nonneg (Height.zero_le_logHeight₁ a) (Nat.cast_nonneg _)

end LargeCoordinateOfNoSmallTangent

open LargeCoordinateOfNoSmallTangent in
theorem exists_coordinate_height_lower_bound : LargeCoordinateOfNoSmallTangent := by
  intro _ exists_common_denominator3 hQuot F _ _ k s r g 𝓛 c x V A J hk hs hkLeG2 hsr _ hV hIndexJ hUpper
  by_contra hcon
  simp only [not_exists, not_le] at hcon
  apply hUpper
  have hkLe4 : (k : ℝ) * (((s + r : ℕ) : ℝ) * ((importedProjectiveLevelBound 0 1 ((g + 1) ^ 3) : ℕ) * ((s + r : ℕ) + 1) + 1)
      + 2) ≤ (importedProjectiveLevelBound 0 2 g : ℕ) := by exact_mod_cast scaled_level_one_le_level_two hkLeG2 hsr
  have hGPos : 0 < ((importedProjectiveLevelBound 0 2 g : ℕ) : ℝ) := by
    have h₁ : 0 < baseGrowth 0 g := by unfold baseGrowth; positivity
    exact_mod_cast lt_of_lt_of_le h₁ (base_growth_iterate_mono (i := 1) g (by norm_num : 1 ≤ 9 ^ 2))
  set G : ℝ := ((importedProjectiveLevelBound 0 2 g : ℕ) : ℝ) with hGEq2
  set G₁ : ℝ := ((importedProjectiveLevelBound 0 1 ((g + 1) ^ 3) : ℕ) : ℝ) with hRewrite14
  set N : ℝ := ((s + r : ℕ) : ℝ) with hNDef4
  have hG₁ : 0 ≤ G₁ := Nat.cast_nonneg _
  have hN : 0 ≤ N := Nat.cast_nonneg _
  clear_value G G₁ N
  have hfe := number_field_constant_nonneg2 F
  have hFunAux : 1 ≤ height2 c := by
    unfold height2
    linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => ht_nonneg (c k)]
  rw [mul_add] at hIndexJ
  have hHeightLeJ : G * height2 c ≤ J := by nlinarith
  have hProductLeJ : G * fieldConstant2 F ≤ J := by nlinarith
  have hJNonneg : 0 ≤ J := by nlinarith
  have hS : G * ∑ l, ht (x l) ≤ N * J := by
    rw [Finset.mul_sum]
    calc ∑ l, G * ht (x l) ≤ ∑ _l : Fin s ⊕ Fin r, J := Finset.sum_le_sum fun l _ => (hcon l).le
      _ = N * J := by simp [hNDef4]
  let i₀ : Fin s := ⟨0, hs⟩
  have hVl : ∀ l, ht (V i₀ l) ≤ G₁ * (height2 c + ∑ l, ht (x l)) := by
    intro l
    have h := hQuot ((g + 1) ^ 3) F (𝓛.γ ⊕ (Fin s ⊕ Fin r)) (Sum.elim c x) (V i₀ l) (hV i₀ l)
    rw [Fintype.sum_sum_type] at h
    simp only [Sum.elim_inl, Sum.elim_inr] at h
    rw [← hRewrite14] at h
    calc ht (V i₀ l) ≤ _ := h
      _ = G₁ * (height2 c + ∑ l, ht (x l)) := by unfold height2; ring
  have general_type_specialization_of_inputs : ∀ l, G * ht (V i₀ l / x l) ≤ (G₁ * (N + 1) + 1) * J := by
    intro l
    have h₁ := ht_div_le (V i₀ l) (x l)
    have h₂ := hVl l
    have h₃ := (hcon l).le
    calc G * ht (V i₀ l / x l) ≤ G * (G₁ * (height2 c + ∑ l, ht (x l)) + ht (x l)) := by
          gcongr; linarith
      _ = G₁ * (G * height2 c + G * ∑ l, ht (x l)) + G * ht (x l) := by ring
      _ ≤ G₁ * (J + N * J) + J := by gcongr
      _ = (G₁ * (N + 1) + 1) * J := by ring
  have hsum : G * ∑ l, ht (V i₀ l / x l) ≤ N * ((G₁ * (N + 1) + 1) * J) := by
    rw [Finset.mul_sum]
    calc ∑ l, G * ht (V i₀ l / x l) ≤ ∑ _l : Fin s ⊕ Fin r, (G₁ * (N + 1) + 1) * J :=
          Finset.sum_le_sum fun l _ => general_type_specialization_of_inputs l
      _ = N * ((G₁ * (N + 1) + 1) * J) := by simp [hNDef4]
  have hB : (k : ℝ) * (∑ l, ht (V i₀ l / x l) + 2 * fieldConstant2 F) ≤ J := by
    have hGEstimate3 : G * (∑ l, ht (V i₀ l / x l) + 2 * fieldConstant2 F) ≤
        (N * (G₁ * (N + 1) + 1) + 2) * J := by
      calc G * (∑ l, ht (V i₀ l / x l) + 2 * fieldConstant2 F)
          = G * ∑ l, ht (V i₀ l / x l) + 2 * (G * fieldConstant2 F) := by ring
        _ ≤ N * ((G₁ * (N + 1) + 1) * J) + 2 * J := by gcongr
        _ = (N * (G₁ * (N + 1) + 1) + 2) * J := by ring
    have hkReal : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    refine le_of_mul_le_mul_left ?_ hGPos
    calc G * ((k : ℝ) * (∑ l, ht (V i₀ l / x l) + 2 * fieldConstant2 F))
        = k * (G * (∑ l, ht (V i₀ l / x l) + 2 * fieldConstant2 F)) := by ring
      _ ≤ k * ((N * (G₁ * (N + 1) + 1) + 2) * J) := by gcongr
      _ = (k * (N * (G₁ * (N + 1) + 1) + 2)) * J := by ring
      _ ≤ G * J := by gcongr
  have hkMul : ∑ l, ht (V i₀ l / x l) + 2 * fieldConstant2 F ≤ J / k := by
    rw [le_div_iff₀ (by exact_mod_cast hk), mul_comm]
    exact hB
  obtain ⟨m, y, hm0, -, hy⟩ := exists_common_denominator3 F (Fin s ⊕ Fin r) Finset.univ fun l => V i₀ l / x l
  have hCoord : ∀ l, Matrix.vecMul (Pi.single i₀ (m : F)) V l / x l = (y l : F) := by
    intro l
    rw [Matrix.single_vecMul, (hy l (Finset.mem_univ _)).1]
    simp [Matrix.row, mul_div_assoc]
  refine ⟨Pi.single i₀ (m : F), ?_, ?_, ?_⟩
  · intro h
    apply hm0
    have h' := congr_fun h i₀
    simpa using h'
  · intro w
    refine ⟨0, by simp, fun l => ?_⟩
    rw [hCoord, zero_mul, sub_zero]
    exact finite_place_integer_le_one w _
  · intro w l
    rw [hCoord]
    exact le_trans (infinite_place_le_exp_log_house6 w _)
      (Real.exp_le_exp.mpr (le_trans (hy l (Finset.mem_univ _)).2 hkMul))

end ArithmeticCore.FixedDegree2
