/- Reading edition
Derives lower bounds for admissible growth functions and their forward steps, including
exponential comparisons, and uses them to prove that a forward step preserves the required
growth property.
-/

import P.Arithmetic.P.ProjectiveHeightEstimateAssembly

noncomputable section
namespace ArithmeticCore.UniformExplicitBoundsForm
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField Module ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses HeightElimination
open ArithmeticCore.NumberFields ArithmeticCore.NumberFields.Constants2
open Fintype (card)

private theorem add_two_le_growth {a : ℕ} {G : ℕ → ℕ} (hG : IsGrowthFunction a G) (b : ℕ) : b + 2 ≤ G b := by
  have h : a + b + 2 ≤ (a + b + 2) ^ (a + 10) ^ 2 :=
    Nat.le_self_pow (pow_pos (by omega : 0 < a + 10) 2).ne' _
  exact (by omega : b + 2 ≤ a + b + 2).trans (h.trans (hG.2 b))

private theorem cube_add_two_le_growth {a : ℕ} {G : ℕ → ℕ} (hG : IsGrowthFunction a G) (m : ℕ) : (m + 2) ^ 3 ≤ G m := by
  have h3 : (m + 2) ^ 3 ≤ (a + m + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h4 : (a + m + 2) ^ 3 ≤ (a + m + 2) ^ (a + 10) ^ 2 :=
    Nat.pow_le_pow_right (by omega)
      ((by norm_num : 3 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2))
  exact h3.trans (h4.trans (hG.2 m))

private theorem scaled_growth_add_one_le_next {a : ℕ} {G G' : ℕ → ℕ} (hS : ForwardStep a G G') (y : ℕ) :
    (2 * y + 3) * G y + 1 ≤ G' y := by
  have hm := add_two_le_growth hS.1 y
  have hIdLe : id ≤ G := fun x => (by omega : x ≤ x + 2).trans (add_two_le_growth hS.1 x)
  have e : (G y + 2) ^ 3 = G y ^ 3 + 6 * (G y * G y) + 12 * G y + 8 := by ring
  have h1 : (2 * y + 3) * G y + 1 ≤ (G y + 2) ^ 3 := by rw [e]; nlinarith [Nat.zero_le (G y ^ 3)]
  calc (2 * y + 3) * G y + 1 ≤ G (G y) := h1.trans (cube_add_two_le_growth hS.1 _)
    _ = G^[2] y := rfl
    _ ≤ G^[7] (G^[2] y) := Function.id_le_iterate_of_id_le hIdLe 7 _
    _ = G^[9] y := (Function.iterate_add_apply G 7 2 y).symm
    _ ≤ G' y := hS.2 y

private theorem growth_le_next {a : ℕ} {G G' : ℕ → ℕ} (hS : ForwardStep a G G') (y : ℕ) : G y ≤ G' y := by
  have h := scaled_growth_add_one_le_next hS y
  nlinarith

private theorem quadratic_base_le_power {k y : ℕ} (hk : 0 < k) : 4 * k * (y + k) + 2 ≤ (k + 2) ^ (2 * y + 3) := by
  have hA : y + 1 ≤ (k + 2) ^ y :=
    (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left (by omega) y)
  have e : (k + 2) ^ (2 * y + 3) = (k + 2) ^ 3 * ((k + 2) ^ y) ^ 2 := by
    rw [← pow_mul, ← pow_add]
    congr 1
    ring
  have hyk : y + k ≤ (y + 1) * (k + 1) := by nlinarith
  have hsq : 1 ≤ (y + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hCubeBound : 4 * k * (k + 1) + 2 ≤ (k + 2) ^ 3 := by
    have hCubeExpand : (k + 2) ^ 3 = k ^ 3 + 6 * (k * k) + 12 * k + 8 := by ring
    rw [hCubeExpand]
    nlinarith [Nat.zero_le (k ^ 3)]
  calc 4 * k * (y + k) + 2 ≤ 4 * k * ((y + 1) * (k + 1)) + 2 := by gcongr
    _ ≤ (4 * k * (k + 1) + 2) * (y + 1) ^ 2 := by
        have hy2 : y + 1 ≤ (y + 1) ^ 2 := by nlinarith
        have h4 := Nat.mul_le_mul_left (4 * k * (k + 1)) hy2
        have hFactorRearrange : 4 * k * ((y + 1) * (k + 1)) = 4 * k * (k + 1) * (y + 1) := by ring
        rw [hFactorRearrange, add_mul]
        omega
    _ ≤ (k + 2) ^ 3 * ((k + 2) ^ y) ^ 2 := by gcongr
    _ = (k + 2) ^ (2 * y + 3) := e.symm

private theorem scaled_power_add_one_le_next_power {a : ℕ} {G G' : ℕ → ℕ} (hS : ForwardStep a G G') {k y : ℕ} (hk : 0 < k) :
    (4 * k * (y + k) + 2) ^ G y + 1 ≤ (k + 2) ^ G' y := by
  have h1 : (4 * k * (y + k) + 2) ^ G y ≤ (k + 2) ^ ((2 * y + 3) * G y) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (quadratic_base_le_power hk) _
  have h2 : (k + 2) ^ ((2 * y + 3) * G y) + 1 ≤ (k + 2) ^ ((2 * y + 3) * G y + 1) := by
    rw [pow_succ]
    have := Nat.one_le_pow ((2 * y + 3) * G y) (k + 2) (by omega)
    nlinarith
  exact (Nat.add_le_add_right h1 1).trans
    (h2.trans (Nat.pow_le_pow_right (by omega) (scaled_growth_add_one_le_next hS y)))

private theorem log_norm_zero (F : Type) [Field F] [NumberField F] : logNorm2 (0 : 𝓞 F) = 0 := by
  simp [logNorm2, ArithmeticCore.integerLogHeight]

theorem growth_step_norm_estimate : UniformAuxiliaryVanishingReduction := by
  intro hGrowthAux a G G' hS hGAux ι κ _ _ n s k hn hk
  set y := card ι + card κ + n + s with hyDef
  set b := y + k with hBEq4
  set c := 4 * k with hcEq8
  have hc : 0 < c := by omega
  have hKLeB2 : k ≤ b := by omega
  have hKLeCB : k ≤ c * b := hKLeB2.trans (Nat.le_mul_of_pos_left b hc)
  have hYLeCB : y ≤ c * b := (by omega : y ≤ b).trans (Nat.le_mul_of_pos_left b hc)
  have hT : (c * b + 2) ^ G y + 1 ≤ (k + 2) ^ G' y := scaled_power_add_one_le_next_power hS hk
  set Q : ℕ := (c * b + 2) ^ G y with hQDef3
  have hQNonneg : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hQ : (0 : ℝ) < Q + 1 := by positivity
  refine ⟨1 / ((Q : ℝ) + 1), ?_, ?_⟩
  · rw [mul_one_div, le_div_iff₀ hQ, one_mul]
    exact_mod_cast hT
  intro F _ _ J z r u g τ γ M hSmallBound hz hr hg hM hJBound2
  have scale : ∀ x : ℝ, x ≤ 1 / ((Q : ℝ) + 1) * J → ((Q : ℝ) + 1) * x ≤ J := fun x hx => by
    rwa [one_div_mul_eq_div, le_div_iff₀' hQ] at hx
  obtain ⟨-, hLogDegreeSpec⟩ := hGrowthAux F
  have hOneLeLogDeg : 1 ≤ logDegreeDiscScale (G y) F := (hLogDegreeSpec (G y)).1
  have hmono : logDegreeDiscScale (G y) F ≤ logDegreeDiscScale (G' y) F := (hLogDegreeSpec (G y)).2.2 _ (growth_le_next hS y)
  have hScaledLeJ := scale _ hSmallBound
  have hJ1 : (Q : ℝ) + 1 ≤ J := by nlinarith
  have hJPos : 0 < J := by linarith
  have hOneLeK : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have hcR : (c : ℝ) = 4 * k := by rw [hcEq8]; push_cast; ring
  have hc1 : (1 : ℝ) ≤ c := Nat.one_le_cast.2 hc
  have hcpos : (0 : ℝ) < c := by linarith
  have hJLeCJ : J ≤ c * J := by nlinarith
  have hKLeB : (k : ℝ) ≤ b := by exact_mod_cast hKLeB2
  have hCastMul : ((c * b : ℕ) : ℝ) = c * b := by push_cast; ring
  have hPowMulLeCJ : ((c * b + 2 : ℕ) : ℝ) ^ G y * logDegreeDiscScale (G y) F ≤ c * J := by
    have e : ((c * b + 2 : ℕ) : ℝ) ^ G y = Q := by rw [hQDef3]; push_cast; ring
    rw [e]
    nlinarith
  have hC := hGAux F ι κ n s y (c * b) (c * J) le_rfl hYLeCB hn (by exact_mod_cast hPowMulLeCJ)
  obtain ⟨p, hp, σ, hSigmaSpec, hkp, hFinalBound⟩ :=
    hC z r u g (fun l => τ l / c) (fun j => γ j / c) M
    (fun l => by
      refine ⟨?_, ?_⟩
      · have e : τ l / c * (c * J) = τ l * J := by field_simp
        rw [e]
        exact (hz l).1
      · rw [div_le_iff₀ hcpos, hcR]
        nlinarith [(hz l).2])
    (fun i => by
      refine ⟨⟨((hr i).1).trans hKLeCB, fun a => ?_⟩, (hr i).2.2⟩
      have h1 := scale _ ((hr i).2.1 a)
      have h0 : 0 ≤ logHouse ((r i).coeff a) := ArithmeticCore.HeightElimination.logHouse_nonneg2 _
      have h2 : (Q : ℝ) * logHouse ((r i).coeff a) ≤ J := by nlinarith
      exact_mod_cast h2.trans hJLeCJ)
    (fun j hj => by
      obtain ⟨hg1, hgNonneg, hγ⟩ := hg j hj
      refine ⟨hg1.trans hKLeCB, fun h0 => ?_, div_nonneg hgNonneg hcpos.le, ?_⟩
      · rw [h0, log_norm_zero, zero_div, mul_zero] at hγ
        have : (0 : ℝ) < 1 / k := by positivity
        linarith
      · have e₁ : (γ j + 1 / k) / c = γ j / c + 1 / (c * k) := by field_simp
        have e₂ : (g j : ℝ) * (logNorm2 (z (u j)) / (c * J)) = (g j * (logNorm2 (z (u j)) / J)) / c := by
          field_simp
        have h3 : 1 / ((c * b : ℕ) : ℝ) ≤ 1 / (c * k) := by
          rw [hCastMul]
          exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hKLeB hcpos.le)
        rw [e₂]
        calc γ j / c + 1 / ((c * b : ℕ) : ℝ) ≤ (γ j + 1 / k) / c := by rw [e₁]; linarith
          _ ≤ _ := div_le_div_of_nonneg_right hγ hcpos.le)
    hM
    (by
      rw [hCastMul]
      have : (k : ℝ) * J ≤ (c * b) * (c * J) := mul_le_mul (by nlinarith) hJLeCJ hJPos.le (by positivity)
      linarith)
  exact ⟨p, hp, σ, hSigmaSpec, lt_of_le_of_lt hKLeCB hkp, fun P hP =>
    hFinalBound P (ArithmeticCore.UniformSelection.Core.null_mono_of_rescale p _ n hKLeCB hcpos _ _ γ _ s hP)⟩

end ArithmeticCore.UniformExplicitBoundsForm
