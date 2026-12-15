/- Reading edition
Duplicate statement of the parameter assembly step derived from a polynomial growth
inequality bounding 100n²(6na + 1)b by Q¹⁰⁰V·ab.
-/

import P.NumberFields.B.BoundedSlopeProofDependencies

open NumberField

namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

private theorem count_factor_le_pow_mul {n Q V a b : ℕ} (hn : 0 < n) (hnLeQ2 : n ≤ Q) (hQ : 100 ≤ Q) (hV : 1 ≤ V)
    (ha : 1 ≤ a) : 100 * n ^ 2 * (6 * n * a + 1) * b ≤ Q ^ 100 * V * (a * b) := by
  have h1 : n ^ 2 ≤ n ^ 3 * a := by
    calc n ^ 2 = n ^ 2 * 1 * 1 := by ring
      _ ≤ n ^ 2 * n * a := Nat.mul_le_mul (Nat.mul_le_mul_left _ hn) ha
      _ = n ^ 3 * a := by ring
  have h2 : 700 * n ^ 3 ≤ Q ^ 100 * V := by
    calc 700 * n ^ 3 ≤ Q ^ 2 * Q ^ 3 := Nat.mul_le_mul (by nlinarith) (Nat.pow_le_pow_left hnLeQ2 3)
      _ = Q ^ 5 := by ring
      _ ≤ Q ^ 100 := Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ Q ^ 100 * V := Nat.le_mul_of_pos_right _ hV
  calc 100 * n ^ 2 * (6 * n * a + 1) * b ≤ 700 * n ^ 3 * a * b := by
        apply Nat.mul_le_mul_right
        nlinarith
    _ ≤ Q ^ 100 * V * a * b := by
        apply Nat.mul_le_mul_right
        exact Nat.mul_le_mul_right _ h2
    _ = Q ^ 100 * V * (a * b) := by ring

theorem parameter_assembly_step : parameterAssemblyStep := by
  intro hExtendedSetup hSetupAux hSetupInt hInt A n S₀ S b C Q V U p j₀ J t G Ω h
  obtain ⟨-, -, -, ⟨hSetupFst, hSetupSnd, -⟩, -⟩ := hExtendedSetup h
  obtain ⟨⟨hQ, hn, hnLeQ2, hV, htU⟩, ⟨-, hpU, -⟩, hCount, -, ⟨hH, -, -, -, hJX⟩, ⟨-, htJ, -⟩⟩ := h.par
  have hc := hCount G.r G.r_le
  have hUBound : 100 * n ^ 2 * (6 * n * (p + 1) ^ n + 1) * (G.r + 1) ^ n ≤ U :=
    (count_factor_le_pow_mul hn hnLeQ2 hQ (by omega) (Nat.one_le_pow _ _ (Nat.succ_pos p))).trans hc
  have hc₀ : 6 * n * (p + 1) ^ n ≤ U := by
    refine le_trans ?_ hUBound
    calc 6 * n * (p + 1) ^ n ≤ 6 * n * (p + 1) ^ n + 1 := Nat.le_succ _
      _ ≤ 100 * n ^ 2 * (6 * n * (p + 1) ^ n + 1) := Nat.le_mul_of_pos_left _ (by positivity)
      _ ≤ 100 * n ^ 2 * (6 * n * (p + 1) ^ n + 1) * (G.r + 1) ^ n :=
        Nat.le_mul_of_pos_right _ (by positivity)
  have hOneLeU : (1 : ℝ) ≤ U := by
    have : 1 ≤ Q ^ 100 * V := Nat.one_le_iff_ne_zero.2 (by positivity)
    exact_mod_cast this.trans hSetupFst
  have hHundredLeU : (100 : ℝ) ≤ U := by
    have : 100 ≤ Q ^ 100 * V :=
      calc 100 ≤ Q := hQ
        _ ≤ Q ^ 100 := Nat.le_self_pow (by norm_num) _
        _ ≤ Q ^ 100 * V := Nat.le_mul_of_pos_right _ (by omega)
    exact_mod_cast this.trans hSetupFst
  have hU4LeT : (U : ℝ) ^ 4 ≤ t := (pow_le_pow_right₀ hOneLeU (by norm_num)).trans htU
  have hUt : (U : ℝ) ≤ t := (le_self_pow₀ hOneLeU (by norm_num)).trans hU4LeT
  have ht : (100 : ℝ) ≤ t := hHundredLeU.trans hUt
  have hK : 4 ≤ E.PrimeLifting.levelParameter2 n * 530 := by
    unfold E.PrimeLifting.levelParameter2
    omega
  have hT4LeJ : t ^ 4 ≤ J := (pow_le_pow_right₀ (by linarith) hK).trans htJ
  have hFieldTermNonneg : 0 ≤ presentationLiftBound A.F n := by unfold presentationLiftBound; positivity
  have hOneLeQ : (1 : ℝ) ≤ Q := by exact_mod_cast (show 1 ≤ Q by omega)
  have hEightLeV : (8 : ℝ) ≤ V := by exact_mod_cast hV
  have hJNonneg : 0 ≤ J := (by positivity : (0 : ℝ) ≤ t ^ 4).trans hT4LeJ
  have hVJNonneg : 0 ≤ (V : ℝ) * J := by positivity
  refine ⟨⟨hH, hFieldTermNonneg, ?_⟩, ⟨?_, hUBound⟩, hSetupInt h _ ?_, fun i hi => ?_⟩
  ·
    exact mul_le_mul hEightLeV ((le_mul_of_one_le_left hFieldTermNonneg (one_le_pow₀ hOneLeQ)).trans hJX) hFieldTermNonneg (by linarith)
  ·
    change 2 * 2 ^ G.r + 2 ≤ 2 ^ (U + 2)
    have h1 : 2 ^ (G.r + 1) ≤ 2 ^ U := Nat.pow_le_pow_right (by norm_num) hSetupSnd
    have h2 : 1 ≤ 2 ^ U := Nat.one_le_two_pow
    rw [pow_succ] at h1
    rw [pow_add]
    omega
  ·
    unfold levelGrid
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  ·
    have hℓ := G.weight
    have hir : (i : ℝ) ≤ G.r := by exact_mod_cast hi
    have hRAddOneLeUReal : (G.r : ℝ) + 1 ≤ U := by exact_mod_cast hSetupSnd
    have hp : (2 : ℝ) ^ p ≤ 8 * (U : ℝ) ^ 4 := by exact_mod_cast hpU
    have hINonneg : (0 : ℝ) ≤ i := Nat.cast_nonneg _
    have hEllILeEllR : G.ℓ * i ≤ G.ℓ * G.r := mul_le_mul_of_nonneg_left hir hℓ.1
    have hT2Nonneg : 0 ≤ t ^ 2 := by positivity
    have hti : t ^ 2 * i ≤ t ^ 2 * t := mul_le_mul_of_nonneg_left (by linarith) hT2Nonneg
    have hPowTwoBound : (2 : ℝ) ^ p * (10 * t ^ 2) ≤ 80 * t ^ 3 := by
      nlinarith [mul_le_mul_of_nonneg_right (hp.trans (by linarith : 8 * (U : ℝ) ^ 4 ≤ 8 * t)) hT2Nonneg]
    have hT3LeT4 : 100 * t ^ 3 ≤ t ^ 4 := by nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ t) 3]
    have hEightJLeVJ : 8 * J ≤ (V : ℝ) * J := mul_le_mul_of_nonneg_right hEightLeV hJNonneg
    have hWeightedNonneg : 0 ≤ (G.ℓ + 4 * t ^ 2) * i :=
      mul_nonneg (by linarith [hℓ.1]) hINonneg
    refine hInt (liftContext S V U J t) (hSetupAux h) p _ ?_ hc₀ ?_ ?_ fun z' hz' => hSetupInt h z' ?_
    · change 2 ≤ 2 ^ (U + 2)
      have : 1 ≤ 2 ^ U := Nat.one_le_two_pow
      rw [pow_add]
      omega
    · change (2 : ℝ) ^ p * (10 * t ^ 2) ≤ (V : ℝ) * J - (G.ℓ + 4 * t ^ 2) * i
      nlinarith
    · change (V : ℝ) * J - (G.ℓ + 4 * t ^ 2) * i ≤ 2 * ((V : ℝ) * J)
      linarith
    · unfold levelGrid
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 (Nat.lt_succ_of_le hi), hz'⟩))

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
