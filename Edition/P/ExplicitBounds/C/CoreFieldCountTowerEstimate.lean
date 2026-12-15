/- Reading edition
Combines discriminant, generation and counting estimates with elementary exponential
inequalities to obtain a six-level tower bound for the core field count.
-/

import P.ExplicitBounds.T.TowerCountingReductionFramework
import P.ExplicitBounds.S.SubfieldEmbeddingsAndCounting
import P.ExplicitBounds.F.FieldGeneratorHeightFactor

section

noncomputable section

namespace ArithBounds.CountingFieldsBounds2.TowerConstants2.CoreTowerCountReduction
open _root_.StatementData

theorem tower_add_le_tower_add2 (h y c : ℕ) : expTower h y + c ≤ expTower h (y + c) := by
  induction h with
  | zero => exact le_rfl
  | succ h ih =>
    show 2 ^ expTower h y + c ≤ 2 ^ expTower h (y + c)
    have key : ∀ a b : ℕ, 0 < a → c + 1 ≤ b → a + c ≤ a * b := fun a b ha hb => by nlinarith
    calc 2 ^ expTower h y + c ≤ 2 ^ expTower h y * 2 ^ c :=
          key _ _ (Nat.two_pow_pos _) Nat.lt_two_pow_self
      _ = 2 ^ (expTower h y + c) := (pow_add _ _ _).symm
      _ ≤ 2 ^ expTower h (y + c) := Nat.pow_le_pow_right two_pos ih

theorem tower_mono4 (h : ℕ) {y y' : ℕ} (hy : y ≤ y') : expTower h y ≤ expTower h y' := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hy
  exact (Nat.le_add_right _ c).trans (tower_add_le_tower_add2 h y c)

theorem self_pow_le_two_pow_sq (g : ℕ) : g ^ g ≤ 2 ^ (g * g) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le g

theorem generator_factor_lt_two_pow_sq (g : ℕ) : CountingFieldsBounds2.GeneratorHeightConstants.generatorHeightFactor g <
    2 ^ (g + 4) ^ 2 := by
  unfold CountingFieldsBounds2.GeneratorHeightConstants.generatorHeightFactor IntegralCoordinateTransfer.coordinateHeightFactor
  have hP : g + 1 ≤ 2 ^ g := Nat.lt_two_pow_self
  have hQ : g ^ g ≤ (2 ^ g) ^ g := Nat.pow_le_pow_left Nat.lt_two_pow_self.le g
  have hsq : (g + 4) ^ 2 = g * g + g * 8 + 16 := by ring
  have hPowerBound14 : 2 ^ (g + 4) ^ 2 = (2 ^ g) ^ g * (2 ^ g) ^ 8 * 2 ^ 16 := by
    rw [hsq, pow_add, pow_add, pow_mul, pow_mul]
  rw [hPowerBound14]
  generalize 2 ^ g = P at hP hQ ⊢
  have hP1 : 1 ≤ P := by omega
  have hOneLePowG : 1 ≤ P ^ g := Nat.one_le_pow _ _ hP1
  have h3 : (g + 1) ^ 3 ≤ P ^ 8 := (Nat.pow_le_pow_left hP 3).trans
      (Nat.pow_le_pow_right hP1 (by norm_num))
  have hPLePowEight : P ≤ P ^ 8 := by simpa using Nat.pow_le_pow_right hP1 (show 1 ≤ 8 by norm_num)
  have h1 : g ^ g * (g + 1) ≤ P ^ g * P ^ 8 := Nat.mul_le_mul hQ (hP.trans hPLePowEight)
  have hPowEightLeProd : P ^ 8 ≤ P ^ g * P ^ 8 := Nat.le_mul_of_pos_left _ hOneLePowG
  have hPowerEstimate11 : (2 : ℕ) ^ 16 = 65536 := by norm_num
  rw [hPowerEstimate11]
  generalize g ^ g * (g + 1) = a at h1 ⊢
  generalize (g + 1) ^ 3 = b at h3 ⊢
  generalize P ^ g * P ^ 8 = X at h1 hPowEightLeProd ⊢
  omega

theorem three_pow_add_one_pow_le_tower_six (g A : ℕ) (hA : A = expTower 5 (6 * (g + 4) ^ 4 + 24)) :
    (3 ^ A + 1) ^ (g ^ g) ≤ expTower 6 (7 * (g + 4) ^ 4) := by
  have hy : 6 * (g + 4) ^ 4 + 24 + (1 + g * g) ≤ 7 * (g + 4) ^ 4 := by
    have h4 : (g + 4) ^ 4 = (g + 4) ^ 2 * (g + 4) ^ 2 := by ring
    have h2 : g * g + 16 ≤ (g + 4) ^ 2 := by nlinarith
    have hPowerEstimate11 : 16 * (g + 4) ^ 2 ≤ (g + 4) ^ 2 * (g + 4) ^ 2 := Nat.mul_le_mul_right _ (by omega)
    rw [h4]
    generalize (g + 4) ^ 2 = Z at h2 hPowerEstimate11 ⊢
    generalize Z * Z = W at hPowerEstimate11 ⊢
    omega
  generalize 6 * (g + 4) ^ 4 + 24 = y at hy hA
  generalize 7 * (g + 4) ^ 4 = y' at hy
  have hAEqTwoPowTower : A = 2 ^ expTower 4 y := hA
  have hTowerSixEq : expTower 6 y' = 2 ^ expTower 5 y' := rfl
  have hTowerFiveEq : expTower 5 y' = 2 ^ expTower 4 y' := rfl
  have hT : expTower 4 y + (1 + g * g) ≤ expTower 4 y' := (tower_add_le_tower_add2 4 y _).trans (tower_mono4 4 hy)
  rw [hTowerSixEq, hTowerFiveEq, hAEqTwoPowTower]
  generalize expTower 4 y = B at hT
  generalize expTower 4 y' = B' at hT
  have hThreePowSuccLeFourPow : 3 ^ 2 ^ B + 1 ≤ 4 ^ 2 ^ B :=
    Nat.pow_lt_pow_left (by norm_num : 3 < 4) (Nat.two_pow_pos B).ne'
  have h4 : (4 ^ 2 ^ B) ^ (g ^ g) = 2 ^ (2 * (2 ^ B * g ^ g)) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul]
  have hgg : 2 * (2 ^ B * g ^ g) ≤ 2 ^ B' := by
    calc 2 * (2 ^ B * g ^ g) ≤ 2 ^ 1 * (2 ^ B * 2 ^ (g * g)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (self_pow_le_two_pow_sq g))
      _ = 2 ^ (B + (1 + g * g)) := by rw [← pow_add, ← pow_add]; ring_nf
      _ ≤ 2 ^ B' := Nat.pow_le_pow_right two_pos hT
  calc (3 ^ 2 ^ B + 1) ^ (g ^ g) ≤ (4 ^ 2 ^ B) ^ (g ^ g) := Nat.pow_le_pow_left hThreePowSuccLeFourPow _
    _ = 2 ^ (2 * (2 ^ B * g ^ g)) := h4
    _ ≤ 2 ^ 2 ^ B' := Nat.pow_le_pow_right two_pos hgg

end ArithBounds.CountingFieldsBounds2.TowerConstants2.CoreTowerCountReduction

namespace ArithBounds.CountingFieldsBounds2.TowerConstants2
open _root_.NumberField Module CountingFields2 _root_.StatementData
  CountingFieldsBounds2.TowerConstants2.CoreTowerCountReduction

theorem core_tower_bound_of_components : CoreTowerCountReduction := by
  intro discriminant generated count g d degreeParam m M hm hmM
  classical
  cases d with
  | zero =>
    have hS : {K : EmbeddedNumberField | finrank ℚ K.1 = 0 ∧ (discr K.1).natAbs ≤ M ∧
        ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m} = ∅ := by
      ext K
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro h
      exact absurd h (Module.finrank_pos).ne'
    rw [hS]
    refine ⟨Set.finite_empty, ?_⟩
    rw [Set.ncard_empty, Nat.cast_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  | succ n =>
    set N : ℕ := Fintype.card (Fin (n + 1) → Fin (n + 1)) with hN
    have hg0 : 0 < g := by omega
    have hn : n ≤ g := by omega
    have hNLeGPowG : N ≤ g ^ g := by
      have hN' : N = (n + 1) ^ (n + 1) := by
        simp only [hN, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hN']
      exact (Nat.pow_le_pow_left degreeParam _).trans (Nat.pow_le_pow_right hg0 degreeParam)
    have hcs : CountingFieldsBounds2.GeneratorHeightConstants.generatorHeightFactor g < 2 ^ (g + 4) ^ 2 :=
        CoreTowerCountReduction.generator_factor_lt_two_pow_sq g
    have hNMulSuccLtPow : N * (g + 1) < 2 ^ (g + 4) ^ 2 := by
      have : N * (g + 1) ≤ CountingFieldsBounds2.GeneratorHeightConstants.generatorHeightFactor g := by
        unfold CountingFieldsBounds2.GeneratorHeightConstants.generatorHeightFactor
        exact (Nat.mul_le_mul_right _ hNLeGPowG).trans
            ((Nat.le_add_right _ (2 * g)).trans (Nat.le_add_right _ _))
      omega
    have hCodingMono : IntegralCoordinateTransfer.coordinateHeightFactor (n + 1) ≤
        IntegralCoordinateTransfer.coordinateHeightFactor g := by
      unfold IntegralCoordinateTransfer.coordinateHeightFactor
      exact Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (by omega) 3)
    have hCodingSumLtPow : 2 * (n + 1) + IntegralCoordinateTransfer.coordinateHeightFactor (n + 1) < 2 ^ (g + 4) ^ 2 :=
        by
      have : 2 * (n + 1) + IntegralCoordinateTransfer.coordinateHeightFactor (n + 1) ≤
          CountingFieldsBounds2.GeneratorHeightConstants.generatorHeightFactor g := by
        unfold CountingFieldsBounds2.GeneratorHeightConstants.generatorHeightFactor
        omega
      omega
    have hCastTwoPow : ((2 ^ (g + 4) ^ 2 : ℕ) : ℝ) = (2 : ℝ) ^ (g + 4) ^ 2 := by push_cast; rfl
    have hS1 : (1 : ℝ) ≤ (2 : ℝ) ^ (g + 4) ^ 2 := one_le_pow₀ (by norm_num)
    obtain ⟨A, hA⟩ : ∃ A, A = expTower 5 (6 * (g + 4) ^ 4 + 24) := ⟨_, rfl⟩
    have hOneLeA : 1 ≤ A := by
      rw [hA, show expTower 5 (6 * (g + 4) ^ 4 + 24) = 2 ^ expTower 4 (6 * (g + 4) ^ 4 + 24) from rfl]
      exact Nat.one_le_two_pow
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (le_trans hm hmM)
    have hMPos : (0 : ℝ) < M := by linarith
    have hLogMNonneg : 0 ≤ Real.log M := Real.log_nonneg hM1
    set J : ℝ := (A : ℝ) + Real.log M with hIndexJ
    have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast hOneLeA
    have hOneAddLogMLeJ : 1 + Real.log M ≤ J := by rw [hIndexJ]; linarith
    have hTowerFiveLeJ : ((expTower 5 (6 * (g + 4) ^ 4 + 24) : ℕ) : ℝ) ≤ J := by
      rw [← hA, hIndexJ]; linarith
    have hMNatLeExpJ : (m : ℝ) ≤ Real.exp J := by
      have h1 : (m : ℝ) ≤ M := by exact_mod_cast hmM
      have h2 : Real.exp (Real.log M) = M := Real.exp_log hMPos
      have h3 : Real.exp (Real.log M) ≤ Real.exp J := Real.exp_le_exp.mpr (by linarith)
      linarith
    set P : EmbeddedNumberField → Prop := fun K => finrank ℚ K.1 = n + 1 ∧ (discr K.1).natAbs ≤ M ∧
      ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m with hP
    have hgen : ∀ K : EmbeddedNumberField, P K → ∃ α : (Fin (n + 1) → Fin (n + 1)) → K.1,
        IntermediateField.adjoin ℚ (Set.range α) = ⊤ ∧ ∀ π, α π = 0 ∨
          ∃ z, FieldCounting.MinimalConjugateVector m π z ∧ ‖z‖ ≤ Real.exp ((2 : ℝ) ^ (g + 4) ^ 2 * J) ∧
            z 0 = FieldCounting.FieldEmbeddings.restrict2 K (α π) := by
      intro K hK
      obtain ⟨hd, hD, hp⟩ := hK
      obtain ⟨α, hα, hGeneratorBound⟩ := generated n K.1 (FieldCounting.FieldEmbeddings.restrict2 K) m hd
        (fun x => discriminant K.1 (FieldCounting.FieldEmbeddings.restrict2 K) m x hp)
      refine ⟨α, hα, fun π => ?_⟩
      rcases hGeneratorBound π with h0 | ⟨z, hz, hzNe2, hZNonneg3⟩
      · exact Or.inl h0
      · refine Or.inr ⟨z, hz, le_trans hzNe2 (Real.exp_le_exp.mpr ?_), hZNonneg3⟩
        have hD1 := FieldCounting.FieldEmbeddings.one_le_abs_discr K.1
        have hAbsDiscrLeM : |(discr K.1 : ℝ)| ≤ M := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs]
          exact_mod_cast hD
        have hLogDiscrLeLogM : Real.log |(discr K.1 : ℝ)| ≤ Real.log M := Real.log_le_log (by linarith) hAbsDiscrLeM
        have hLogAbsDiscrNonneg : 0 ≤ Real.log |(discr K.1 : ℝ)| := Real.log_nonneg hD1
        have hCastCodingSumLe : ((2 * (n + 1) + IntegralCoordinateTransfer.coordinateHeightFactor (n + 1) : ℕ) : ℝ) ≤ (2
            : ℝ) ^ (g + 4) ^ 2 := by
          rw [← hCastTwoPow]; exact_mod_cast hCodingSumLtPow.le
        calc ((2 * (n + 1) + IntegralCoordinateTransfer.coordinateHeightFactor (n + 1) : ℕ) : ℝ) * (1 +
            Real.log |(discr K.1 : ℝ)|)
            ≤ (2 : ℝ) ^ (g + 4) ^ 2 * (1 + Real.log |(discr K.1 : ℝ)|) :=
              mul_le_mul_of_nonneg_right hCastCodingSumLe (by linarith)
          _ ≤ (2 : ℝ) ^ (g + 4) ^ 2 * J := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    choose α hAdjoinTop3 hGeneratorSpec3 using hgen
    let γ : EmbeddedNumberField → (Fin (n + 1) → Fin (n + 1)) → ℂ := fun K π =>
      if h : P K then FieldCounting.FieldEmbeddings.restrict2 K (α K h π) else 0
    have hinj : Set.InjOn γ {K | P K} := by
      intro K₁ h₁ K₂ h₂ hg
      have h₁' : P K₁ := h₁
      have h₂' : P K₂ := h₂
      have hAlphaFunctionsEq : (fun π => (α K₁ h₁' π : AlgebraicClosure ℚ)) = fun π =>
          (α K₂ h₂' π : AlgebraicClosure ℚ) := by
        funext π
        have := congrFun hg π
        have e₁ : γ K₁ π = FieldCounting.FieldEmbeddings.restrict2 K₁ (α K₁ h₁' π) := dite_eq_left h₁'
        have e₂ : γ K₂ π = FieldCounting.FieldEmbeddings.restrict2 K₂ (α K₂ h₂' π) := dite_eq_left h₂'
        rw [e₁, e₂] at this
        exact FieldCounting.FieldEmbeddings.closureToComplex.toRingHom.injective this
      apply Subtype.ext
      rw [FieldCounting.FieldEmbeddings.eq_adjoin_coe_range K₁ _ (hAdjoinTop3 K₁ h₁'),
          FieldCounting.FieldEmbeddings.eq_adjoin_coe_range K₂ _ (hAdjoinTop3 K₂ h₂'), hAlphaFunctionsEq]
    set E : ℝ := Real.exp (J / (2 : ℝ) ^ (g + 4) ^ 2) with hE
    have hbound : ∀ t : Finset EmbeddedNumberField, ↑t ⊆ {K | P K} → (t.card : ℝ) ≤ (E + 1) ^ N := by
      intro t ht
      let T : (Fin (n + 1) → Fin (n + 1)) → Finset ℂ := fun π => (t.image fun K => γ K π).erase 0
      have hT : ∀ π, ((T π).card : ℝ) ≤ E := by
        intro π
        refine count g n m π J (T π) hn hTowerFiveLeJ hm hMNatLeExpJ fun y hy => ?_
        simp only [T, Finset.mem_erase, Finset.mem_image] at hy
        obtain ⟨hy0, K, hK, rfl⟩ := hy
        have hPK : P K := ht hK
        simp only [γ, dite_eq_left hPK] at hy0 ⊢
        rcases hGeneratorSpec3 K hPK π with h0 | ⟨z, hz, hzNe2, hZNonneg3⟩
        · exact absurd (by rw [h0, map_zero] :
                             FieldCounting.FieldEmbeddings.restrict2 K (α K hPK π) = 0) hy0
        · exact ⟨z, hz, hzNe2, hZNonneg3⟩
      have hsub : t.image γ ⊆ Fintype.piFinset fun π => insert 0 (T π) := by
        intro y hy
        obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp hy
        rw [Fintype.mem_piFinset]
        intro π
        by_cases h0 : γ K π = 0
        · rw [h0]; exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h0, Finset.mem_image_of_mem _ hK⟩)
      have hcard : t.card = (t.image γ).card :=
        (Finset.card_image_of_injOn (fun K₁ h₁ K₂ h₂ => hinj (ht h₁) (ht h₂))).symm
      have h1 : ((t.image γ).card : ℝ) ≤ ∏ π, ((insert 0 (T π)).card : ℝ) := by
        have := Finset.card_le_card hsub
        rw [Fintype.card_piFinset] at this
        exact_mod_cast this
      have h2 : ∏ π, ((insert 0 (T π)).card : ℝ) ≤ ∏ indexMap8 : Fin (n + 1) → Fin (n + 1), (E + 1) := by
        refine Finset.prod_le_prod₀ (fun π _ => Nat.cast_nonneg _) fun π _ => ?_
        have := Finset.card_insert_le (0 : ℂ) (T π)
        have h3 : ((insert 0 (T π)).card : ℝ) ≤ (T π).card + 1 := by exact_mod_cast this
        linarith [hT π]
      rw [Finset.prod_const, Finset.card_univ, ← hN] at h2
      rw [hcard]
      linarith
    set R : ℝ := (M : ℝ) ^ (1 / (2 : ℝ) ^ (g + 4) ^ 2) with hR
    have hR1 : 1 ≤ R := Real.one_le_rpow hM1 (by positivity)
    have hExpALeThreePow : Real.exp A ≤ (3 : ℝ) ^ A := by
      rw [← mul_one (A : ℝ), Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num)) A
    have hEAddOneLe : E + 1 ≤ ((3 : ℝ) ^ A + 1) * R := by
      have hsplit : J / (2 : ℝ) ^ (g + 4) ^ 2 =
          A / (2 : ℝ) ^ (g + 4) ^ 2 + Real.log M * (1 / (2 : ℝ) ^ (g + 4) ^ 2) := by
        rw [hIndexJ, add_div, mul_one_div]
      have hExpLogMEqR : Real.exp (Real.log M * (1 / (2 : ℝ) ^ (g + 4) ^ 2)) = R := by
        rw [hR, Real.rpow_def_of_pos hMPos]
      have hAs : (A : ℝ) / (2 : ℝ) ^ (g + 4) ^ 2 ≤ A := div_le_self (by linarith) hS1
      have h1 : E ≤ (3 : ℝ) ^ A * R := by
        rw [hE, hsplit, Real.exp_add, hExpLogMEqR]
        exact mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr hAs).trans hExpALeThreePow) (by linarith)
      have h2 : ((3 : ℝ) ^ A + 1) * R = (3 : ℝ) ^ A * R + R := by ring
      rw [h2]
      exact add_le_add h1 hR1
    have hPowerBound14 : (1 / (2 : ℝ) ^ (g + 4) ^ 2) * N ≤ 1 / ((g : ℝ) + 1) := by
      have hNMulLe : (N : ℝ) * ((g : ℝ) + 1) ≤ (2 : ℝ) ^ (g + 4) ^ 2 := by
        rw [← hCastTwoPow]; exact_mod_cast hNMulSuccLtPow.le
      rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hRPowNLe : R ^ N ≤ (M : ℝ) ^ (1 / ((g : ℝ) + 1)) := by
      rw [hR, ← Real.rpow_natCast, ← Real.rpow_mul hMPos.le]
      exact Real.rpow_le_rpow_of_exponent_le hM1 hPowerBound14
    have hconst : ((3 : ℝ) ^ A + 1) ^ N ≤ (expTower 6 (7 * (g + 4) ^ 4) : ℕ) := by
      have h1 : (3 ^ A + 1) ^ N ≤ (3 ^ A + 1) ^ (g ^ g) := Nat.pow_le_pow_right (Nat.succ_pos _) hNLeGPowG
      have h2 : (3 ^ A + 1) ^ N ≤ expTower 6 (7 * (g + 4) ^ 4) := h1.trans
          (CoreTowerCountReduction.three_pow_add_one_pow_le_tower_six g A hA)
      exact_mod_cast h2
    apply FieldCounting.FieldEmbeddings.atMost_of_finset_card_le
    intro t ht
    refine le_trans (hbound t ht) ?_
    calc (E + 1) ^ N ≤ (((3 : ℝ) ^ A + 1) * R) ^ N := pow_le_pow_left₀ (by positivity) hEAddOneLe N
      _ = ((3 : ℝ) ^ A + 1) ^ N * R ^ N := mul_pow _ _ _
      _ ≤ (expTower 6 (7 * (g + 4) ^ 4) : ℕ) * (M : ℝ) ^ (1 / ((g : ℝ) + 1)) :=
          mul_le_mul hconst hRPowNLe (pow_nonneg (zero_le_one.trans hR1) N) (Nat.cast_nonneg _)

end ArithBounds.CountingFieldsBounds2.TowerConstants2
