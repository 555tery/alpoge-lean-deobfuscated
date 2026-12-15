/- Reading edition
Combines logarithmic transfer cost estimates, endpoint weight comparisons and counting
bounds to construct cut parameters satisfying explicit exponential and tower bounds.
-/

import P.Vojta.G.GermFromAtlasAndCutParametersPart2

namespace ArithmeticCore.V.AtlasAssembly.AtlasFrameTransferAssembly
open StatementData (expTower)

private theorem le_two_pow_self3 (n : ℕ) : n ≤ 2 ^ n := Nat.lt_two_pow_self.le

private theorem transfer_cost_le_two_pow {N : ℕ+} {n S W : ℕ} (hN : (N : ℕ) ≤ 2 ^ n) (hS : S ≤ W) :
    (transferCost N S : ℕ) ≤ 2 ^ (W * (n + W * 2 ^ W)) := by
  have h1 : (2 ^ S).factorial ≤ 2 ^ (W * 2 ^ W) :=
    calc (2 ^ S).factorial ≤ (2 ^ S) ^ 2 ^ S := Nat.factorial_le_pow _
      _ = 2 ^ (S * 2 ^ S) := (pow_mul _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right two_pos (Nat.mul_le_mul hS (Nat.pow_le_pow_right two_pos hS))
  have h2 : (transferCost N S : ℕ) = (N * (2 ^ S).factorial) ^ S := by
    rw [transferCost, PNat.pow_coe, PNat.mul_coe]
    rfl
  rw [h2, mul_comm W, pow_mul, pow_add]
  exact (Nat.pow_le_pow_left (Nat.mul_le_mul hN h1) _).trans (Nat.pow_le_pow_right (by positivity) hS)

private theorem log_le_of_le_two_pow {x n : ℕ} (hx : 0 < x) (h : x ≤ 2 ^ n) : Real.log x ≤ n := by
  have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (two_pos (α := ℝ))]
  calc Real.log x ≤ Real.log (2 ^ n) := Real.log_le_log (by exact_mod_cast hx) (by exact_mod_cast h)
    _ = n * Real.log 2 := Real.log_pow _ _
    _ ≤ n := mul_le_of_le_one_right (Nat.cast_nonneg _) h2

private theorem log_transfer_cost_sum_le_two_pow {n S S' W y : ℕ} (hn : n ≤ W) (hS : S ≤ W) (hS' : S' ≤ W) (hW : 1 ≤ W) (hy : 4 * W + 4 ≤ y) :
    2 * Real.log ((transferCost 1 S ^ n * transferCost (transferCost 1 S) S' : ℕ+) : ℕ) + (1 + 2 * Real.log (transferCost (transferCost 1 S) S : ℕ)) ≤
      (2 ^ y : ℕ) := by
  have h1 := transfer_cost_le_two_pow (N := 1) (n := 0) le_rfl hS
  have h2 := transfer_cost_le_two_pow h1 hS
  have h3 := transfer_cost_le_two_pow h1 hS'
  generalize transferCost (transferCost 1 S) S' = N₃ at h3
  generalize transferCost (transferCost 1 S) S = N₂ at h2
  generalize transferCost 1 S = N₁ at h1
  have hWitness := le_two_pow_self3 W
  have hy' : (2 ^ W) ^ 4 * 16 ≤ 2 ^ y := by
    rw [← pow_mul, show 16 = 2 ^ 4 by norm_num, ← pow_add]
    exact Nat.pow_le_pow_right two_pos (by omega)
  generalize 2 ^ W = v at h1 h2 h3 hWitness hy'
  have hv1 : 1 ≤ v := hW.trans hWitness
  have e1 : W * (0 + W * v) ≤ v ^ 3 := by
    calc W * (0 + W * v) ≤ v * (0 + v * v) := by gcongr
      _ = v ^ 3 := by ring
  have e2 : W * (W * (0 + W * v) + W * v) ≤ 2 * v ^ 4 := by
    calc _ ≤ v * (v ^ 3 + v * v) := by gcongr
      _ = v ^ 4 + v ^ 3 := by ring
      _ ≤ _ := by have := Nat.pow_le_pow_right hv1 (show 3 ≤ 4 by norm_num); omega
  have h4 : ((N₁ ^ n * N₃ : ℕ+) : ℕ) ≤ 2 ^ (3 * v ^ 4) := by
    rw [PNat.mul_coe, PNat.pow_coe, show 3 * v ^ 4 = v ^ 3 * v + 2 * v ^ 4 by ring, pow_add, pow_mul]
    exact Nat.mul_le_mul ((Nat.pow_le_pow_left (h1.trans (Nat.pow_le_pow_right two_pos e1)) _).trans
      (Nat.pow_le_pow_right (by positivity) (hn.trans hWitness))) (h3.trans (Nat.pow_le_pow_right two_pos e2))
  have l1 := log_le_of_le_two_pow (N₁ ^ n * N₃).pos h4
  have routing_lower_bound := log_le_of_le_two_pow N₂.pos (h2.trans (Nat.pow_le_pow_right two_pos e2))
  have routing_index_count_le_two_pow_T : 2 * (3 * v ^ 4) + (1 + 2 * (2 * v ^ 4)) ≤ 2 ^ y := by
    have := Nat.one_le_pow 4 v hv1
    omega
  generalize 3 * v ^ 4 = p at l1 routing_index_count_le_two_pow_T
  generalize 2 * v ^ 4 = p' at routing_lower_bound routing_index_count_le_two_pow_T
  generalize 2 ^ y = Y at routing_index_count_le_two_pow_T
  have routing_cost_le_q_mul_overflow : (2 * p + (1 + 2 * p') : ℝ) ≤ Y := by exact_mod_cast routing_index_count_le_two_pow_T
  linarith

private theorem four_mul_shifted_weight_le_next (g : ℕ) : 4 * endpointCutWeight (g + 1) 4 ≤ endpointCutWeight g 5 := by
  have : endpointCutWeight (g + 1) 4 ≤ (2 * (1000 * (g + 1))) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  rw [mul_pow] at this
  rw [endpointCutWeight_succ g 4, endpointCutWeight, endpointCutWeight] at *
  nlinarith [Nat.zero_le ((1000 * (g + 1)) ^ 4 * g)]

private theorem four_mul_endpoint_cut_weight_le_two_pow {g a : ℕ} (ha : a = g + 1 + ((g + 2) ^ (2 * g + 3)) ^ g) : 4 * endpointCutWeight a 5 ≤ 2 ^ endpointCutWeight g 3 := by
  have h1 : ((g + 2) ^ (2 * g + 3)) ^ g ≤ 2 ^ ((g + 2) * (2 * g + 3) * g) := by
    rw [pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_left (le_two_pow_self3 _) _) _
  have h2 : 1000 * (a + 1) ≤ 2 ^ ((g + 2) * (2 * g + 3) * g + (g + 2) + 11) := by
    have hPowBound41 := le_two_pow_self3 (g + 2)
    have hPowLe65 : 1 ≤ 2 ^ ((g + 2) * (2 * g + 3) * g) := Nat.one_le_two_pow
    rw [pow_add, pow_add, ha]
    generalize ((g + 2) ^ (2 * g + 3)) ^ g = M at h1
    generalize 2 ^ ((g + 2) * (2 * g + 3) * g) = u at h1 hPowLe65
    generalize 2 ^ (g + 2) = v at hPowBound41
    nlinarith [Nat.mul_le_mul hPowLe65 hPowBound41, Nat.mul_le_mul h1 (show 1 ≤ v by omega)]
  have h3 : 2 + ((g + 2) * (2 * g + 3) * g + (g + 2) + 11) * 5 ≤ endpointCutWeight g 3 := by
    rw [endpointCutWeight, mul_pow]
    nlinarith [Nat.zero_le (g ^ 3), Nat.zero_le (g ^ 2)]
  refine le_trans ?_ (Nat.pow_le_pow_right two_pos h3)
  rw [pow_add, pow_mul]
  exact Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left h2 5)

private theorem count_le_size_add_two {g q s c : ℕ} (h : q + s ≤ g) (hc : (g + 2) * (2 * g + 5) ≤ c) :
    (q + 1) * (s + s + size c * (g + 2) ^ (2 * g + 3)) ≤ size (c + 2) := by
  have h1 : (g + 2) ^ (2 * g + 5) ≤ size c :=
    (Nat.pow_le_pow_left (le_two_pow_self3 _) _).trans ((pow_mul _ _ _).ge.trans
      (Nat.pow_le_pow_right two_pos (hc.trans (le_two_pow_self3 c))))
  have h2 : size (c + 2) = size c ^ 4 := by rw [size, size, ← pow_mul, pow_add, show 2 ^ 2 = 4 by norm_num]
  have h3 : (g + 2) ^ (2 * g + 3) ≤ size c := (Nat.pow_le_pow_right (by omega) (by omega)).trans h1
  have h4 : (g + 2) ^ 2 ≤ size c := (Nat.pow_le_pow_right (by omega) (by omega)).trans h1
  rw [h2]
  generalize (g + 2) ^ (2 * g + 3) = M at h3
  generalize size c = S at h3 h4
  have h5 : 2 * (g + 2) ≤ S := by nlinarith
  calc (q + 1) * (s + s + S * M) ≤ S * (S + S * S) := Nat.mul_le_mul (by omega) (by gcongr; omega)
    _ = S ^ 2 * (1 + S) := by ring
    _ ≤ S ^ 2 * S ^ 2 := Nat.mul_le_mul le_rfl (by nlinarith)
    _ = S ^ 4 := by ring

theorem exists_explicit_cut_parameters {g j x : ℕ} (hx : j + 1 ≤ (g + 1) * 2 ^ x) :
    ∃ a L N, ChartTransferBounds g j (2 ^ endpointCutWeight g 5 + x) (expTower 3 (endpointCutWeight g 3)) (expTower 4 (endpointCutWeight g 4)) a L N := by
  obtain ⟨a, ha⟩ : ∃ a, a = g + 1 + ((g + 2) ^ (2 * g + 3)) ^ g := ⟨_, rfl⟩
  have hga : g + 1 ≤ a := ha ▸ Nat.le_add_right _ _
  have hl := four_mul_endpoint_cut_weight_le_two_pow ha
  have c1 := four_mul_shifted_weight_le_next g
  have c2 := lt_endpointCutWeight (a := a) (show 0 < 5 by norm_num)
  have finiteness_branch_of_auxiliary_results : endpointCutWeight (g + 1) 5 ≤ endpointCutWeight a 5 := endpointCutWeight_mono_left 5 hga
  have slotLabels : endpointCutWeight (g + 1) 4 ≤ endpointCutWeight (g + 1) 5 := endpointCutWeight_mono_right _ (by norm_num)
  have widthFactor : endpointCutWeight (g + 1) 3 ≤ endpointCutWeight (g + 1) 4 := endpointCutWeight_mono_right _ (by norm_num)
  have hPowerLower2 : endpointCutWeight (g + 1) 2 ≤ endpointCutWeight (g + 1) 3 := endpointCutWeight_mono_right _ (by norm_num)
  have hLowerBound6 := lt_endpointCutWeight (a := g + 1) (show 0 < 2 by norm_num)
  have hC8Le : endpointCutWeight a 3 ≤ endpointCutWeight a 5 := endpointCutWeight_mono_right _ (by norm_num)
  have inertia_of_inputs : endpointCutWeight g 2 ≤ endpointCutWeight (g + 1) 2 := endpointCutWeight_mono_left 2 (Nat.le_succ g)
  have hQPowBound2 : 2 * endpointCutWeight g 3 ≤ endpointCutWeight g 4 := two_mul_endpointCutWeight_le_succ g 3
  have constant_statement_holds := lt_endpointCutWeight (a := g) (show 0 < 3 by norm_num)
  have hWeightLe4 : (g + 2) * (2 * g + 5) ≤ endpointCutWeight g 2 := by
    rw [endpointCutWeight, mul_pow]
    nlinarith [Nat.zero_le (g ^ 2)]
  have hEstimate13 : ∀ c, expTower 3 c = size (2 ^ c) := fun _ => rfl
  have zilber_pink_of_orthogonal_to_both : ∀ c, expTower 4 c = 2 ^ size (2 ^ c) := fun _ => rfl
  have hβ : size (endpointCutWeight g 5) ≤ 2 ^ (2 ^ endpointCutWeight g 5 + x) := Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _)
  have hsq : ∀ c, size (c + 1) = size c * size c := fun c => by rw [size, size, ← pow_add, pow_succ, mul_two]
  have hThreeLtFour : 2 ^ endpointCutWeight g 3 + 1 ≤ 2 ^ endpointCutWeight g 4 := Nat.pow_lt_pow_right one_lt_two (show endpointCutWeight g 3 < endpointCutWeight g 4 by omega)
  rw [hEstimate13, zilber_pink_of_orthogonal_to_both]
  generalize 2 ^ endpointCutWeight g 3 = p at hl hThreeLtFour
  generalize 2 ^ endpointCutWeight g 4 = p' at hThreeLtFour
  refine ⟨a, _, _, rfl, hga, rfl, size_mono10 (by omega), fun q s h => ?_, ?_, fun s n y hs hn hy => ?_, ?_, fun n hn => ?_⟩
  · exact (count_le_size_add_two h hWeightLe4).trans ((size_mono10 (by omega)).trans hβ)
  · exact (Nat.pow_le_pow_right two_pos (by omega)).trans (Nat.le_add_right _ _)
  · have hM : g + 2 ≤ (g + 2) ^ (2 * g + 3) := Nat.le_self_pow (by omega) _
    generalize (g + 2) ^ (2 * g + 3) = M at ha hy hM
    have hPowBound41 := (Nat.pow_le_pow_left hy n).trans (Nat.pow_le_pow_right (by omega) hn)
    have hPowLe65 := (Nat.pow_le_pow_left (show s ≤ M by omega) n).trans (Nat.pow_le_pow_right (by omega) hn)
    omega
  · have hPowBound41 : g + 1 ≤ size (g + 1 + endpointCutWeight (g + 1) 3) := (Nat.le_add_right _ _).trans (le_size _)
    have hPowLe65 : size (g + 1 + endpointCutWeight (g + 1) 3 + 1) ≤ size (endpointCutWeight g 5) := size_mono10 (by omega)
    rw [hsq] at hPowLe65
    rw [pow_add]
    change _ ≤ size (endpointCutWeight g 5) * 2 ^ x
    generalize size (g + 1 + endpointCutWeight (g + 1) 3) = S at hPowBound41 hPowLe65
    calc (j + 1) * S ≤ S * 2 ^ x * S := Nat.mul_le_mul_right _ (hx.trans (Nat.mul_le_mul_right _ hPowBound41))
      _ = S * S * 2 ^ x := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hPowLe65
  · have hPowBound41 := le_size p
    have hPowLe65 : size (p + 1) ≤ size p' := size_mono10 hThreeLtFour
    rw [hsq] at hPowLe65
    exact log_transfer_cost_sum_le_two_pow (W := size p) (by omega) (size_mono10 (by omega)) (size_mono10 (by omega)) (by omega)
      (by nlinarith [show 5 ≤ size p by omega])

end ArithmeticCore.V.AtlasAssembly.AtlasFrameTransferAssembly
