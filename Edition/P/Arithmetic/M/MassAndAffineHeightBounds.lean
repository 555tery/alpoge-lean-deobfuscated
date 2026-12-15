/- Reading edition
Bounds nonnegative weighted mass by the dimension times κ and total weight, then derives
corresponding bounds for affine height with bounded coefficients.
-/

import P.Arithmetic.I.InfiniteDepthScalingReductionDependencies
import P.Arithmetic.V.ValueContextPowerAndErrorArithmetic

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.InfiniteDepthScaling
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.E.DegreeCompatible ArithmeticCore.E.IsAdmissibleZeta

theorem mass_le {n : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (a : Fin n → ℝ≥0) :
    EffectiveMixedShimuraModelForm.mass2 n κ a ≤ n * κ * ∑ j, (a j : ℝ) := by
  unfold EffectiveMixedShimuraModelForm.mass2
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hj : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
  have ha : (0 : ℝ) ≤ a j := (a j).2
  nlinarith [mul_nonneg (mul_nonneg ha hκ) (sub_nonneg.2 hj)]

theorem total_nonneg {n : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (a : Fin n → ℝ≥0) : 0 ≤ EffectiveMixedShimuraModelForm.mass2 n κ a :=
  Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (a j).2 (by positivity)) hκ

theorem ValueContext.affineHeight_nonneg_and_le {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (K : ValueContext d n) {σ : Type} [Fintype σ] [DecidableEq σ]
    (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) {B : ℝ} (hz : ∀ α, 0 ≤ z α ∧ z α ≤ B) :
    0 ≤ K.affineHeight2 z a ∧ K.affineHeight2 z a ≤ B * (n * K.S.κ) * ∑ x, (a x : ℝ) := by
  have hκ := K.S.kappa_nonneg3
  unfold ValueContext.affineHeight2
  refine ⟨Finset.sum_nonneg fun α _ => mul_nonneg (total_nonneg hκ _) (hz α).1, ?_⟩
  calc ∑ α, EffectiveMixedShimuraModelForm.mass2 n K.S.κ (fun j => a (α, j)) * z α
      ≤ ∑ α, (n * K.S.κ * ∑ j, (a (α, j) : ℝ)) * B :=
        Finset.sum_le_sum fun α _ => mul_le_mul (mass_le hκ _) (hz α).2 (hz α).1
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hκ) (Finset.sum_nonneg fun j _ => (a (α, j)).2))
    _ = B * (n * K.S.κ) * ∑ α, ∑ j, (a (α, j) : ℝ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun α _ => by ring
    _ = B * (n * K.S.κ) * ∑ x, (a x : ℝ) := by rw [Fintype.sum_prod_type]

theorem height_bounds_of_parameter_estimates : boundedRepresentationReduction := by
  intro hScalingLaws hBControl hNormAux A d n S b C J t Q hpre
  have hN : (frameValueContext S b J t Q).Admissible6 := hNormAux S b C J t Q hpre
  obtain ⟨hControlBound, -, hlt, hControlAux, -⟩ := hBControl S b C J t Q hpre
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hRepAux, _⟩ := hScalingLaws.rep
  obtain ⟨_, hScalingAux⟩ := hScalingLaws.degree_compatibility_conclusions
  intro σ _ _ Z z a hz hcard hsum
  have hQ : (1 : ℝ) ≤ Q := hN.one_le_q_real
  have hQPos : (0 : ℝ) < Q := hN.qpow_pos
  have hQPowPos : ∀ i : ℕ, (0 : ℝ) < (Q : ℝ) ^ i := hN.prime_pow_real_pos
  have hOneLeQPow : ∀ i : ℕ, (1 : ℝ) ≤ (Q : ℝ) ^ i := hN.one_le_lam_pow
  have hQPowMono : ∀ {i j : ℕ}, i ≤ j → (Q : ℝ) ^ i ≤ (Q : ℝ) ^ j := hN.pow_mono2
  have hQPowGap : ∀ {i j : ℕ}, i < j → 100 * (Q : ℝ) ^ i ≤ (Q : ℝ) ^ j := hN.hundred_mul_q_pow_le_of_lt_real
  have hDivQPowDecay : ∀ {x : ℝ}, 0 ≤ x → ∀ {i j : ℕ}, i < j → 100 * (x / (Q : ℝ) ^ j) ≤ x / (Q : ℝ) ^ i :=
    fun hx _ _ hij => hN.hundred_mul_div_pow_le_of_lt hx hij
  have hQPowMulDivEq : ∀ (x : ℝ) {a i j : ℕ}, j = i + a → (Q : ℝ) ^ a * (x / (Q : ℝ) ^ j) = x / (Q : ℝ) ^ i :=
    fun x _ _ _ e => hN.q_pow_mul_div_q_pow_of_eq_add x e
  have ht : (Q : ℝ) ^ 200 ≤ t := hpre.t_lower_bound
  have hOneLeT : (1 : ℝ) ≤ t := by linarith
  have hTPos : (0 : ℝ) < t := by linarith
  have hJ1 : (1 : ℝ) ≤ J := hN.eventually_one_le_J
  have hJPos : (0 : ℝ) < J := by linarith
  have hLamNonneg : (0 : ℝ) ≤ (S.lam : ℝ) := S.lam.2
  set L : ℝ := (S.lam : ℝ) with hLDef
  set s : ℝ := ∑ x, (a x : ℝ) with hsDef
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun x _ => (a x).2
  have hSLeQPow28 : s ≤ (Q : ℝ) ^ 28 := hsum
  have hQPowLeT : ∀ i ≤ 200, (Q : ℝ) ^ i ≤ t := fun i hi => (hQPowMono hi).trans ht
  have hCardLeQPow15 : (Fintype.card σ : ℝ) ≤ (Q : ℝ) ^ 15 := by exact_mod_cast hcard
  have hCardMulNLeTPow7 : (Fintype.card σ : ℝ) * n ≤ t ^ 7 := by
    calc (Fintype.card σ : ℝ) * n ≤ (Q : ℝ) ^ 15 * Q :=
          mul_le_mul hCardLeQPow15 hN.n_le_q_real2 (Nat.cast_nonneg n) (hQPowPos 15).le
      _ = (Q : ℝ) ^ 16 := by ring
      _ ≤ t := hQPowLeT 16 (by norm_num)
      _ ≤ t ^ 7 := le_self_pow₀ hOneLeT (by norm_num)
  have hst : s ≤ t ^ 3 := hSLeQPow28.trans ((hQPowLeT 28 (by norm_num)).trans (le_self_pow₀ hOneLeT (by norm_num)))
  obtain ⟨y, hYSpec, hYAux, -, hD, hYEstimate⟩ :=
    hScalingAux S b C J t Z z 0 a hpre.num hpre.hundred_le_lam hz (Real.rpow_nonneg hJPos.le _) hCardMulNLeTPow7 hst
  have hScaledErrorLeLDivQPow : L * (4 * s / t ^ 3 + (1 + s) / t ^ 4) ≤ L / (Q : ℝ) ^ 60 := by
    have h1 : 4 * s / t ^ 3 ≤ 4 * (Q : ℝ) ^ 28 / t :=
      div_le_div₀ (by positivity) (by linarith) hTPos (le_self_pow₀ hOneLeT (by norm_num))
    have h2 : (1 + s) / t ^ 4 ≤ 2 * (Q : ℝ) ^ 28 / t :=
      div_le_div₀ (by positivity) (by linarith [hOneLeQPow 28]) hTPos (le_self_pow₀ hOneLeT (by norm_num))
    have h3 : 6 * (Q : ℝ) ^ 28 / t ≤ 6 * (Q : ℝ) ^ 28 / (Q : ℝ) ^ 200 :=
      div_le_div_of_nonneg_left (by positivity) (hQPowPos 200) ht
    have h4 : 6 * (Q : ℝ) ^ 28 / (Q : ℝ) ^ 200 ≤ 1 / (Q : ℝ) ^ 60 := by
      rw [div_le_div_iff₀ (hQPowPos 200) (hQPowPos 60)]
      calc 6 * (Q : ℝ) ^ 28 * (Q : ℝ) ^ 60 = 6 * (Q : ℝ) ^ 88 := by ring
        _ ≤ 100 * (Q : ℝ) ^ 88 := by linarith [hQPowPos 88]
        _ ≤ (Q : ℝ) ^ 200 := hQPowGap (by norm_num)
        _ = 1 * (Q : ℝ) ^ 200 := (one_mul _).symm
    calc L * (4 * s / t ^ 3 + (1 + s) / t ^ 4) ≤ L * (1 / (Q : ℝ) ^ 60) := by
          refine mul_le_mul_of_nonneg_left ?_ hLamNonneg
          have : 4 * (Q : ℝ) ^ 28 / t + 2 * (Q : ℝ) ^ 28 / t = 6 * (Q : ℝ) ^ 28 / t := by ring
          linarith
      _ = L / (Q : ℝ) ^ 60 := by ring
  have hInvSqrtLeInvCubeRoot : (100 : ℝ) * J ^ (-1 / 2 : ℝ) ≤ J ^ (-1 / 3 : ℝ) := by
    have h1 : (4000 : ℝ) ≤ J ^ (1 / 10 : ℝ) :=
      hControlBound.trans ((le_self_pow₀ hOneLeT (by omega : b + 30 ≠ 0)).trans hControlAux)
    have h2 : J ^ (1 / 10 : ℝ) ≤ J ^ (1 / 6 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
    have h3 : J ^ (-1 / 3 : ℝ) = J ^ (1 / 6 : ℝ) * J ^ (-1 / 2 : ℝ) := by
      rw [← Real.rpow_add hJPos]; norm_num
    rw [h3]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hJPos.le _)
  have hZBounds : ∀ α, 0 ≤ z α ∧ z α ≤ 2 * J := fun α =>
    ⟨S.sizes_nonneg _ (hz α).1, (hpre.num.sizes _ (hz α).1).2⟩
  obtain ⟨hg0, hg⟩ := (frameValueContext S b J t Q).affineHeight_nonneg_and_le z a hZBounds
  set X : ℝ := L ^ 2 * J with hDef8
  have hXNonneg : 0 ≤ X := by positivity
  have hAffineHeightLeQPowMulX : (frameValueContext S b J t Q).affineHeight2 z a ≤ (Q : ℝ) ^ 29 * X := by
    have hnk : n * S.κ ≤ 2 / 5 * Q * L ^ 2 := hN.n_mul_kappa_le_two_fifths_mul_q_mul_lam_sq
    calc (frameValueContext S b J t Q).affineHeight2 z a ≤ 2 * J * (n * S.κ) * s := hg
      _ ≤ 2 * J * (2 / 5 * Q * L ^ 2) * (Q : ℝ) ^ 28 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hnk (by positivity)) hSLeQPow28 hs0 (by positivity)
      _ = 4 / 5 * ((Q : ℝ) ^ 29 * X) := by rw [hDef8]; ring
      _ ≤ (Q : ℝ) ^ 29 * X := by linarith [mul_nonneg (hQPowPos 29).le hXNonneg]
  have hQPow100LeSqrtT : (Q : ℝ) ^ 100 ≤ √t := Real.le_sqrt_of_sq_le (by rw [← pow_mul]; exact ht)
  have hDYLeHeightAddError : d.D y ≤ (frameValueContext S b J t Q).affineHeight2 z a + X / (Q : ℝ) ^ 60 := by
    have e1 : 3 / √t * (frameValueContext S b J t Q).affineHeight2 z a ≤ 3 * (X / (Q : ℝ) ^ 71) := by
      calc 3 / √t * (frameValueContext S b J t Q).affineHeight2 z a ≤ 3 / (Q : ℝ) ^ 100 * ((Q : ℝ) ^ 29 * X) :=
            mul_le_mul (div_le_div_of_nonneg_left (by norm_num) (hQPowPos 100) hQPow100LeSqrtT) hAffineHeightLeQPowMulX hg0 (by positivity)
        _ = 3 * ((Q : ℝ) ^ 29 * (X / (Q : ℝ) ^ 100)) := by ring
        _ = 3 * (X / (Q : ℝ) ^ 71) := by rw [hQPowMulDivEq X (by norm_num : 100 = 71 + 29)]
    have e2 : L ^ 2 * J / t ^ 13 ≤ X / (Q : ℝ) ^ 71 :=
      div_le_div_of_nonneg_left hXNonneg (hQPowPos 71) ((hQPowLeT 71 (by norm_num)).trans (le_self_pow₀ hOneLeT (by norm_num)))
    have hHundredMulDivLe : 100 * (X / (Q : ℝ) ^ 71) ≤ X / (Q : ℝ) ^ 60 := hDivQPowDecay hXNonneg (by norm_num)
    have hXDivQPowNonneg : 0 ≤ X / (Q : ℝ) ^ 71 := div_nonneg hXNonneg (hQPowPos 71).le
    have hD' : d.D y ≤ (1 + 3 / √t) * (frameValueContext S b J t Q).affineHeight2 z a + L ^ 2 * J / t ^ 13 := hD
    nlinarith
  have hD1 : d.D y ≤ J ^ (5 / 4 : ℝ) := by
    have hLMulTPowLeJTenth : L * t ^ 29 ≤ J ^ (1 / 10 : ℝ) := hlt
    have hOneLeT29 : 1 ≤ t ^ 29 := one_le_pow₀ hOneLeT
    have hLLeJTenth : L ≤ J ^ (1 / 10 : ℝ) := le_trans (le_mul_of_one_le_right hLamNonneg hOneLeT29) hLMulTPowLeJTenth
    have hTwoQPowLeTPow : 2 * (Q : ℝ) ^ 29 ≤ t ^ 29 := by
      calc 2 * (Q : ℝ) ^ 29 ≤ 100 * (Q : ℝ) ^ 29 := by linarith [hQPowPos 29]
        _ ≤ (Q : ℝ) ^ 30 := hQPowGap (by norm_num)
        _ ≤ t := hQPowLeT 30 (by norm_num)
        _ ≤ t ^ 29 := le_self_pow₀ hOneLeT (by norm_num)
    have hXDivQPowLeQPowMulX : X / (Q : ℝ) ^ 60 ≤ (Q : ℝ) ^ 29 * X := by
      calc X / (Q : ℝ) ^ 60 ≤ X := div_le_self hXNonneg (hOneLeQPow 60)
        _ ≤ (Q : ℝ) ^ 29 * X := le_mul_of_one_le_left hXNonneg (hOneLeQPow 29)
    calc d.D y ≤ (frameValueContext S b J t Q).affineHeight2 z a + X / (Q : ℝ) ^ 60 := hDYLeHeightAddError
      _ ≤ 2 * (Q : ℝ) ^ 29 * X := by linarith
      _ = (2 * (Q : ℝ) ^ 29 * L) * L * J := by rw [hDef8]; ring
      _ ≤ (L * t ^ 29) * L * J := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hLamNonneg) hJPos.le
          nlinarith
      _ ≤ J ^ (1 / 10 : ℝ) * J ^ (1 / 10 : ℝ) * J :=
          mul_le_mul_of_nonneg_right (mul_le_mul hLMulTPowLeJTenth hLLeJTenth hLamNonneg (Real.rpow_nonneg hJPos.le _)) hJPos.le
      _ = J ^ (6 / 5 : ℝ) := by
          rw [← Real.rpow_add hJPos, ← Real.rpow_add_one hJPos.ne']
          norm_num
      _ ≤ J ^ (5 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
  have hDYLeJSq : d.D y ≤ J ^ 2 := by
    calc d.D y ≤ J ^ (5 / 4 : ℝ) := hD1
      _ ≤ J ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
      _ = J ^ 2 := Real.rpow_two J
  have hρ : ⌊t ^ (b + 16)⌋₊ ≤ 1 * ⌊J ^ (1 / 10 : ℝ)⌋₊ := by
    rw [one_mul]
    exact Nat.floor_le_floor ((pow_le_pow_right₀ hOneLeT (by omega)).trans hControlAux)
  refine ⟨y, ⟨hYAux, hD1⟩, ⟨⟨hYSpec, hYAux.mono hρ, ?_⟩, ?_⟩, ?_⟩
  · show d.D y ≤ ((1 : ℕ) : ℝ) * J ^ 2
    rw [Nat.cast_one, one_mul]
    exact hDYLeJSq
  · have hScaledSumLeLDivQPow : L * (4 * ∑ x, (a x : ℝ) / t ^ 3 + (1 + s) / t ^ 4) ≤ L / (Q : ℝ) ^ 60 := by
      rw [← Finset.sum_div, ← mul_div_assoc]
      exact hScaledErrorLeLDivQPow
    refine hRepAux S Z (fun P E => S.ζ P E a) y _ _ _ _ _ _ hYEstimate hScaledSumLeLDivQPow ?_ ?_
    · show ((100 : ℕ) : ℝ) * J ^ (-1 / 2 : ℝ) ≤ J ^ (-1 / 3 : ℝ)
      exact_mod_cast hInvSqrtLeInvCubeRoot
    · show J ^ 5 ≤ ((1 : ℕ) : ℝ) * J ^ 6
      rw [Nat.cast_one, one_mul]
      exact pow_le_pow_right₀ hJ1 (by norm_num)
  · show d.D y ≤ (frameValueContext S b J t Q).affineHeight2 z a + L / (Q : ℝ) ^ 60 * L * J
    have : L / (Q : ℝ) ^ 60 * L * J = X / (Q : ℝ) ^ 60 := by rw [hDef8]; ring
    rw [this]
    exact hDYLeHeightAddError

end ArithmeticCore.E.InfiniteDepthScaling
