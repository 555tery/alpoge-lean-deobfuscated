/- Reading edition
Derives scaled value realization for period representations from constant Taylor jet
closure and the small translate multiplier hypothesis.
-/

import P.Arithmetic.W.WeightedScalingAndLogHouseBounds

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.Flat
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField HeightElimination
    ArithmeticCore.NumberFields Module IsDedekindDomain

set_option maxHeartbeats 1600000 in
open ValuesReduction in
theorem values_reduction : ValuesReduction := by
  intro _ hInvariant F _ _ ι κ Φ Ψ _ n k c H q i hk hΦ hq hi1 hDivUpper hiBound3
  classical
  set L : ℝ := Real.log q with hLDef
  have hqLower : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hL2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) hqLower
  have hLogTwoGt : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hLogThree : Real.log 3 ≤ 2 * Real.log 2 := by
    rw [← Real.log_rpow (by norm_num)]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have hL : 0 < L := by linarith
  have hi : (1 : ℝ) ≤ i := by exact_mod_cast hiBound3
  have hK : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hθ : 40 ≤ c.θ := H.small.2.1
  have hiBound : L ≤ i * L := by nlinarith
  have hGAux6 : c.θ ≤ 2 * (i * L) := by nlinarith
  obtain ⟨hfl, hE, hw⟩ := c.size
  obtain ⟨hDeg2_2, -, hM, hU, -⟩ := H.small
  obtain ⟨hDeltaMap, ⟨U', hU'⟩, ⟨M', hM'⟩, hy'⟩ := H.flat
  have hU3 : H.U ≠ 0 := H.ne.2.1
  have hLamBound : ∀ f, c.lam f ≤ k ^ 2 := fun f => (c.lead f).1.2.2.2
  have hkLeCube : k ≤ k ^ 3 := by nlinarith [Nat.one_le_pow 2 k (by omega)]
  have hSqLeCube2 : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hELocal : ∀ f, c.E + c.lam f ≤ 10 * k ^ 3 := fun f => by have := hLamBound f; omega
  have hK2 : 3 * (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have hPowerEstimate12 : 3 * (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 := by nlinarith
  have hThreeCubeLeFourth : 3 * (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 := by nlinarith
  have hThree : (27 : ℝ) ≤ (k : ℝ) ^ 3 := by nlinarith
  have hKLower : (81 : ℝ) ≤ (k : ℝ) ^ 4 := by nlinarith
  have hkLeFourth : (k : ℝ) ≤ (k : ℝ) ^ 4 := by nlinarith
  have hMulVec2 : (c.E : ℝ) ≤ k := by exact_mod_cast hE
  have hLamRealBound : ∀ f, (c.lam f : ℝ) ≤ (k : ℝ) ^ 2 := fun f => by exact_mod_cast hLamBound f
  have hPhiAux7 : (Fintype.card Φ : ℝ) ≤ k := by exact_mod_cast hΦ
  set coordValue : ℕ := ⌈logHouse H.U / L⌉₊ with hCoordDef2
  have hLogHouseLe2 : logHouse H.U ≤ coordValue * L := by
    have := Nat.le_ceil (logHouse H.U / L)
    rwa [div_le_iff₀ hL] at this
  have hCoordMulLe : (coordValue : ℝ) * L ≤ logHouse H.U + L := by
    have h := Nat.ceil_lt_add_one (div_nonneg (ValuesReduction.logHouse_nonneg2 H.U) hL.le)
    have := mul_lt_mul_of_pos_right h hL
    rw [add_mul, div_mul_cancel₀ _ hL.ne', one_mul] at this
    linarith
  set e0 : ℕ := 60 * k ^ 4 * i with heZeroDef
  have he0 : (e0 : ℝ) * L = 60 * (k : ℝ) ^ 4 * (i * L) := by rw [heZeroDef]; push_cast; ring
  have hTheta : (0 : ℝ) ≤ c.θ := by linarith
  have hOneLeF : (k : ℝ) ^ 4 * c.θ ≤ 2 * ((k : ℝ) ^ 4 * (i * L)) := by
    have := mul_le_mul_of_nonneg_left hGAux6 (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ 4); linarith
  have hNormSq : 3 * ((k : ℝ) ^ 3 * c.θ) ≤ (k : ℝ) ^ 4 * c.θ := by
    have := mul_le_mul_of_nonneg_right hThreeCubeLeFourth hTheta; linarith
  have hB9 : 3 * ((k : ℝ) ^ 2 * c.θ) ≤ (k : ℝ) ^ 3 * c.θ := by
    have := mul_le_mul_of_nonneg_right hPowerEstimate12 hTheta; linarith
  have hPartition3 : 81 * c.θ ≤ (k : ℝ) ^ 4 * c.θ := by
    have := mul_le_mul_of_nonneg_right hKLower hTheta; linarith
  obtain ⟨m', hBetaLe, hBetaLower⟩ := hInvariant F Φ H.y (H.Δ * H.U) ((q : ℤ) ^ e0) (12 * k ^ 3 * c.θ)
    (mul_ne_zero H.ne.1 hU3) H.mean
  set β : 𝓞 F := (((q : ℤ) ^ e0 : ℤ) : 𝓞 F) + m' * (H.Δ * H.U) with hBetaDef
  have hS : logHouse (H.Δ * H.U) + Fintype.card Φ * (12 * k ^ 3 * c.θ) + Real.log (3 * idealApproximationConstant F) ≤
      30 * (k : ℝ) ^ 4 * c.θ := by
    have h1 := ValuesReduction.log_house_mul_le4 H.Δ H.U
    have h2 : (Fintype.card Φ : ℝ) * (12 * k ^ 3 * c.θ) ≤ k * (12 * k ^ 3 * c.θ) :=
      mul_le_mul_of_nonneg_right hPhiAux7 (by positivity)
    have h3 : (k : ℝ) * (12 * k ^ 3 * c.θ) = 12 * ((k : ℝ) ^ 4 * c.θ) := by ring
    linarith
  have hSizeBound30 : 30 * (k : ℝ) ^ 4 * c.θ ≤ e0 * L := by rw [he0]; linarith
  have hBetaBound10 : ∀ f, logHouse (β * H.y f) ≤ e0 * L := fun f => by have := hBetaLower f; linarith
  have hCoordLeZeroExp : coordValue ≤ e0 := by
    have h : (coordValue : ℝ) * L ≤ e0 * L := by linarith
    exact_mod_cast le_of_mul_le_mul_right h hL
  obtain ⟨hEstimate14, B, hSystem4, hNonneg, hB⟩ := H.solve β
  have hDivEq2 : ∀ f ψ, ∃ a : 𝓞 F, ψ ∈ c.use f → B f * aeval c.z (c.μ f ψ) = H.Δ * H.U * a := by
    intro f ψ
    by_cases h : ψ ∈ c.use f
    · obtain ⟨a, ha⟩ := (hB f).2.2 ψ h
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose a ha using hDivEq2
  set eT : ℕ := e0 + (10 * k ^ 3 - c.E + 1) * i with heTDef
  have hEBound10 : c.E ≤ 10 * k ^ 3 := by omega
  have hG : ∀ f, ((10 * k ^ 3 - c.E - c.lam f : ℕ) : ℝ) = 10 * (k : ℝ) ^ 3 - c.E - c.lam f := fun f => by
    rw [Nat.sub_sub, Nat.cast_sub (hELocal f)]; push_cast; ring
  have hEOverT : (eT : ℝ) * L = e0 * L + (10 * (k : ℝ) ^ 3 - c.E + 1) * (i * L) := by
    rw [heTDef]; push_cast [Nat.cast_sub hEBound10]; ring
  have hLamLe : ∀ f, c.lam f * i ≤ eT := fun f => by
    have h1 : c.lam f ≤ 10 * k ^ 3 - c.E + 1 := by have := hELocal f; omega
    exact (Nat.mul_le_mul_right i h1).trans (Nat.le_add_left _ _)
  have heZeroLeSub : ∀ f, e0 ≤ eT - c.lam f * i := fun f => by
    have h1 : c.lam f ≤ 10 * k ^ 3 - c.E + 1 := by have := hELocal f; omega
    have := Nat.mul_le_mul_right i h1
    omega
  clear_value β eT e0 coordValue L
  obtain ⟨Y, hY⟩ : ∃ Y : Ext ι Φ Ψ → 𝓞 F, Y = Sum.elim c.z (Sum.elim ![H.U, H.M, m' * H.Δ, hEstimate14]
      (Sum.elim (fun p : Φ × Bool => if p.2 then B p.1 else β * H.y p.1)
        (fun t : Φ × Ψ × Bool => if t.2.1 ∈ c.use t.1 then
          (if t.2.2 then H.Δ * a t.1 t.2.1 else H.y t.1 * aeval c.z (c.μ t.1 t.2.1)) else 0))) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : Ext ι Φ Ψ → ℕ, e = Sum.elim (fun l => c.w l * i) (Sum.elim ![coordValue, i, e0 - coordValue, eT - coordValue]
      (Sum.elim (fun p : Φ × Bool => if p.2 then eT - c.lam p.1 * i else e0 + (10 * k ^ 3 - c.E - c.lam p.1) * i)
        (fun t : Φ × Ψ × Bool => if t.2.2 then eT - c.lam t.1 * i + min (c.mu t.1 t.2.1) (k ^ 2) * i - coordValue
          else (10 * k ^ 3 - c.E - c.lam t.1 + min (c.mu t.1 t.2.1) (k ^ 2)) * i))) := ⟨_, rfl⟩
  have formula_eq_zero : ∀ l, Y (.inl l) = c.z l := fun l => by rw [hY]; rfl
  have parameterSlot : Y (.inr (.inl 0)) = H.U := by rw [hY]; rfl
  have hYM : Y (.inr (.inl 1)) = H.M := by rw [hY]; rfl
  have vectorToMatrix : Y (.inr (.inl 2)) = m' * H.Δ := by rw [hY]; rfl
  have hYCoeff : Y (.inr (.inl 3)) = hEstimate14 := by rw [hY]; rfl
  have hvLe : ∀ f, Y (.inr (.inr (.inl (f, false)))) = β * H.y f := fun f => by rw [hY]; rfl
  have quadratic_mul_error_at_one : ∀ f, Y (.inr (.inr (.inl (f, true)))) = B f := fun f => by rw [hY]; rfl
  have blockInputVar : ∀ f ψ, Y (.inr (.inr (.inr (f, ψ, false)))) =
      if ψ ∈ c.use f then H.y f * aeval c.z (c.μ f ψ) else 0 := fun f ψ => by rw [hY]; rfl
  have vA : ∀ f ψ, Y (.inr (.inr (.inr (f, ψ, true)))) = if ψ ∈ c.use f then H.Δ * a f ψ else 0 :=
    fun f ψ => by rw [hY]; rfl
  have hSplit5 : ∀ l, e (.inl l) = c.w l * i := fun l => by rw [he]; rfl
  have hUEq2 : e (.inr (.inl 0)) = coordValue := by rw [he]; rfl
  have hBezout3 : e (.inr (.inl 1)) = i := by rw [he]; rfl
  have em : e (.inr (.inl 2)) = e0 - coordValue := by rw [he]; rfl
  have hExponent2 : e (.inr (.inl 3)) = eT - coordValue := by rw [he]; rfl
  have hScale8 : ∀ f, e (.inr (.inr (.inl (f, false)))) = e0 + (10 * k ^ 3 - c.E - c.lam f) * i := fun f => by
    rw [he]; rfl
  have eB : ∀ f, e (.inr (.inr (.inl (f, true)))) = eT - c.lam f * i := fun f => by rw [he]; rfl
  have secondStandardForm : ∀ f ψ, e (.inr (.inr (.inr (f, ψ, false)))) =
      (10 * k ^ 3 - c.E - c.lam f + min (c.mu f ψ) (k ^ 2)) * i := fun f ψ => by rw [he]; rfl
  have eA : ∀ f ψ, e (.inr (.inr (.inr (f, ψ, true)))) =
      eT - c.lam f * i + min (c.mu f ψ) (k ^ 2) * i - coordValue := fun f ψ => by rw [he]; rfl
  refine ⟨Y, e, fun l => ⟨formula_eq_zero l, hSplit5 l⟩, parameterSlot, hYM, hBezout3, fun f ψ =>
      ⟨secondStandardForm f ψ, fun h => by rw [blockInputVar, if_pos h]⟩, ?_, ?_⟩
  ·
    have hTheta7 : c.θ ≤ i * L + L := by linarith only [hDivUpper]
    have hCoordLeET : coordValue ≤ eT := by rw [heTDef]; exact hCoordLeZeroExp.trans (Nat.le_add_right _ _)
    have hLBound2 : (1 : ℝ) / 2 ≤ L := by linarith only [hL2, hLogTwoGt]
    have hCubeMulLower : 27 * L ≤ (k : ℝ) ^ 3 * L := mul_le_mul_of_nonneg_right hThree hL.le
    have hThreeSqMulLe : 3 * ((k : ℝ) ^ 2 * L) ≤ (k : ℝ) ^ 3 * L := by
      have := mul_le_mul_of_nonneg_right hPowerEstimate12 hL.le; linarith
    have hThreeMulLeSq : 3 * ((k : ℝ) * L) ≤ (k : ℝ) ^ 2 * L := by
      have := mul_le_mul_of_nonneg_right hK2 hL.le; linarith
    have hKL : (k : ℝ) ≤ 2 * ((k : ℝ) * L) := by
      have := mul_le_mul_of_nonneg_left hLBound2 (Nat.cast_nonneg k : (0 : ℝ) ≤ k); linarith
    have hiLNonneg : 0 ≤ (i : ℝ) * L := mul_nonneg (Nat.cast_nonneg _) hL.le
    have heZeroLNonneg : 0 ≤ (e0 : ℝ) * L := mul_nonneg (Nat.cast_nonneg _) hL.le
    have hCoordAux4 : (0 : ℝ) ≤ coordValue * L := mul_nonneg (Nat.cast_nonneg _) hL.le
    have hMulBound4 : (k : ℝ) ^ 4 * (i * L) ≤ (k : ℝ) ^ 4 * c.θ := mul_le_mul_of_nonneg_left hi1 (by positivity)
    have hMulLe14 : (k : ℝ) ^ 3 * (i * L) ≤ (k : ℝ) ^ 3 * c.θ := mul_le_mul_of_nonneg_left hi1 (by positivity)
    have hMulLeAux : (k : ℝ) ^ 2 * (i * L) ≤ (k : ℝ) ^ 2 * c.θ := mul_le_mul_of_nonneg_left hi1 (by positivity)
    have hHeightZero : logHouse (0 : 𝓞 F) = 0 := by unfold logHouse; simp [house]
    have hZero15 : HasConstantTaylorJet n (0 : 𝓞 F) := by simpa using hDeltaMap 0
    have hUHeight : logHouse H.U ≤ e0 * L := by linarith only [hU, hNormSq, hPartition3, hTheta, hSizeBound30]
    have hThetaMulBound : 0 ≤ (1 + (k : ℝ) ^ 2) * c.θ := mul_nonneg (by positivity) hTheta
    have hScaleBound17 : (eT : ℝ) * L ≤ 71 * (k : ℝ) ^ 4 * c.θ := by
      have h1 : (c.E : ℝ) * (i * L) ≥ 0 := mul_nonneg (Nat.cast_nonneg _) hiLNonneg
      rw [hEOverT, he0]; linarith only [h1, hMulBound4, hMulLe14, hi1, hNormSq, hPartition3, hTheta]
    intro l
    rcases l with l | j | ⟨f, _ | _⟩ | ⟨f, ψ, _ | _⟩
    · rw [formula_eq_zero, hSplit5]
      obtain ⟨-, hwk, hzf, hz4⟩ := hw l
      have hwr : (c.w l : ℝ) ≤ k := by exact_mod_cast hwk
      have h1 : (c.w l : ℝ) * (i * L) ≤ k * c.θ := mul_le_mul hwr hi1 hiLNonneg (by positivity)
      have h2 : (k : ℝ) * c.θ ≤ (k : ℝ) ^ 4 * c.θ := mul_le_mul_of_nonneg_right hkLeFourth hTheta
      have h3 : (c.w l : ℝ) * c.θ ≤ c.w l * (i * L) + c.w l * L := by
        rw [← mul_add]; exact mul_le_mul_of_nonneg_left hTheta7 (by positivity)
      have h4 : (c.w l : ℝ) * L ≤ k * L := mul_le_mul_of_nonneg_right hwr hL.le
      refine ⟨hzf, ?_, ?_⟩ <;> rw [Nat.cast_mul]
      · linarith only [h1, h2, hPartition3, hTheta]
      · linarith only [hz4, h3, h4, hThreeMulLeSq, hThreeSqMulLe, hCubeMulLower, hL]
    · obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> simp
      · rw [parameterSlot, hUEq2]
        refine ⟨by rw [hU']; exact hDeltaMap U', by linarith only [hCoordMulLe, hU, hiBound, hi1, hNormSq, hPartition3, hTheta],
          by linarith only [hLogHouseLe2, hCubeMulLower, hL]⟩
      · rw [hYM, hBezout3]
        refine ⟨by rw [hM']; exact hDeltaMap M', by linarith only [hi1, hPartition3, hTheta], by linarith only [hM,
            hTheta7, hCubeMulLower, hL]⟩
      · rw [vectorToMatrix, em]
        have hN : logHouse ((((q : ℤ) ^ e0 : ℤ) : 𝓞 F)) ≤ e0 * L := by
          have hc : (((((q : ℤ) ^ e0 : ℤ) : 𝓞 F) : F)) = (((q : ℤ) ^ e0 : ℤ) : F) := by simp
          have h1 : house (((((q : ℤ) ^ e0 : ℤ) : 𝓞 F) : F)) ≤ (q : ℝ) ^ e0 := by
            rw [hc, house_intCast]; push_cast; exact (abs_of_nonneg (by positivity)).le
          have h2 : (1 : ℝ) ≤ (q : ℝ) ^ e0 := one_le_pow₀ (by linarith)
          have := logHouse_le_log_of_house_le h2 h1
          rw [Real.log_pow, ← hLDef] at this
          exact this
        have hRecovery : logHouse β ≤ e0 * L := by linarith
        have hmAux3 : logHouse (m' * H.Δ * H.U) ≤ Real.log 2 + e0 * L := by
          have : m' * H.Δ * H.U = β - (((q : ℤ) ^ e0 : ℤ) : 𝓞 F) := by rw [hBetaDef]; ring
          rw [this]
          exact logHouse_sub_le heZeroLNonneg hRecovery hN
        have hm := logHouse_le_mul (x := m' * H.Δ) (Y := Real.log 2 + e0 * L      - logHouse H.U) H.place.1 hU3
            (by linarith only [hUHeight, hLogTwoGt]) (by rw [sub_add_cancel]; exact hmAux3)
        have hExpFactor : ((e0 - coordValue : ℕ) : ℝ) = e0 - coordValue := Nat.cast_sub hCoordLeZeroExp
        refine ⟨by rw [mul_comm]; exact hDeltaMap m', ?_, ?_⟩ <;> rw [hExpFactor]
        · linarith only [he0, hMulBound4, hCoordAux4, hPartition3, hTheta]
        · linarith only [hm, hCoordMulLe, hLogThree, hL2, hCubeMulLower, hL]
      · rw [hYCoeff, hExponent2]
        obtain ⟨hCoeffInput, hCoeffAux16⟩ := hNonneg
        have hsum : hEstimate14 * H.U = ∑ f, (H.M * (β * H.y f * aeval c.z (c.Λ f)) - B f * aeval c.z (c.Λ f)) := by
          rw [Finset.sum_sub_distrib]
          have h2 : ∑ f, H.M * (β * H.y f * aeval c.z (c.Λ f)) = H.M * (∑ f, H.y f * aeval c.z (c.Λ f)) * β := by
            rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun f _ => by ring
          rw [h2, hSystem4]; ring
        have hNonneg6 : 0 ≤ e0 * L + (1 + (k : ℝ) ^ 2) * c.θ := add_nonneg heZeroLNonneg (mul_nonneg (by positivity) hTheta)
        have hValLe7 : ∀ f ∈ (Finset.univ : Finset Φ),
            logHouse (H.M * (β * H.y f * aeval c.z (c.Λ f)) - B f * aeval c.z (c.Λ f)) ≤
              Real.log 2 + (e0 * L + (1 + (k : ℝ) ^ 2) * c.θ) := by
          intro f _
          have hl := (c.lead f).2.2
          have hlt : (c.lam f : ℝ) * c.θ ≤ (k : ℝ) ^ 2 * c.θ := mul_le_mul_of_nonneg_right (hLamRealBound f) hTheta
          refine logHouse_sub_le hNonneg6 ?_ ?_
          · have t1 := ValuesReduction.log_house_mul_le4 H.M (β * H.y f * aeval c.z (c.Λ f))
            have t2 := ValuesReduction.log_house_mul_le4 (β * H.y f) (aeval c.z (c.Λ f))
            have hEstimate13 := hBetaBound10 f
            linarith only [t1, t2, hEstimate13, hl, hlt, hM]
          · have t1 := ValuesReduction.log_house_mul_le4 (B f) (aeval c.z (c.Λ f))
            have t2 := (hB f).2.1
            linarith only [t1, t2, hl, hlt, hUHeight]
        have hSumBound21 := log_house_sum_le_add_card Finset.univ _ (add_nonneg (Real.log_nonneg (by norm_num)) hNonneg6) hValLe7
        rw [← hsum, Finset.card_univ] at hSumBound21
        have hLogCard : Real.log (Fintype.card Φ + 1) ≤ k := by
          have t := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < Fintype.card Φ + 1)
          linarith only [t, hPhiAux7]
        have hLogNonneg8 : 0 ≤ Real.log (Fintype.card Φ + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg _ :
            (0 : ℝ) ≤ Fintype.card Φ)])
        have hA := logHouse_le_mul (x := hEstimate14) (Y := Real.log (Fintype.card Φ + 1) + (Real.log 2 + (e0 *
            L + (1 + (k : ℝ) ^ 2) * c.θ)) - logHouse H.U)
          H.place.1 hU3 (by linarith only [hLogNonneg8, hLogTwoGt, hUHeight, hThetaMulBound]) (by linarith only [hSumBound21])
        have hP1 : (1 + (k : ℝ) ^ 2) * c.θ ≤ (1 + (k : ℝ) ^ 2) * (i * L) + (1 + (k : ℝ) ^ 2) * L := by
          rw [← mul_add]; exact mul_le_mul_of_nonneg_left hTheta7 (by positivity)
        have hP2 : 0 ≤ (10 * (k : ℝ) ^ 3 - c.E - (k : ℝ) ^ 2) * (i * L) := mul_nonneg (by linarith) hiLNonneg
        have hCLogT : ((eT - coordValue : ℕ) : ℝ) = eT - coordValue := Nat.cast_sub hCoordLeET
        refine ⟨by rw [hCoeffAux16]; exact hDeltaMap _, ?_, ?_⟩ <;> rw [hCLogT]
        · linarith only [hScaleBound17, hCoordAux4, hPartition3, hTheta]
        · linarith only [hA, hEOverT, hCoordMulLe, hP1, hP2, hLogCard, hKL, hLogThree, hL2, hThreeMulLeSq,
            hThreeSqMulLe, hCubeMulLower, hL, hLogTwoGt]
    ·
      rw [hvLe, hScale8]
      obtain ⟨y'', hTransformed⟩ := hy' f
      have hGf := hG f
      have hIntegrable : 0 ≤ ((10 * k ^ 3 - c.E - c.lam f : ℕ) : ℝ) * (i * L) := mul_nonneg (Nat.cast_nonneg _) hiLNonneg
      have hSwap3 : ((10 * k ^ 3 - c.E - c.lam f : ℕ) : ℝ) * (i * L) ≤ 10 * ((k : ℝ) ^ 3 * c.θ) := by
        have hEIndep : 0 ≤ (c.E : ℝ) * (i * L) := mul_nonneg (Nat.cast_nonneg _) hiLNonneg
        have hli : 0 ≤ (c.lam f : ℝ) * (i * L) := mul_nonneg (Nat.cast_nonneg _) hiLNonneg
        rw [hGf]; linarith only [hMulLe14, hEIndep, hli]
      refine ⟨by rw [hTransformed, show β * (H.Δ * y'') = H.Δ * (β * y'') by ring]; exact hDeltaMap _, ?_, ?_⟩
      · rw [Nat.cast_add, Nat.cast_mul]; linarith only [hSwap3, hMulBound4, he0, hNormSq, hPartition3, hTheta]
      · have hfAux3 := hBetaBound10 f; rw [Nat.cast_add, Nat.cast_mul]; linarith only [hfAux3, hIntegrable, hCubeMulLower, hL]
    ·
      rw [quadratic_mul_error_at_one, eB]
      obtain ⟨b', hb'⟩ := (hB f).1
      have hAbsLogLe := (hB f).2.1
      have h1 : (e0 : ℝ) ≤ ((eT - c.lam f * i : ℕ) : ℝ) := by exact_mod_cast heZeroLeSub f
      have h2 : ((eT - c.lam f * i : ℕ) : ℝ) ≤ eT := by exact_mod_cast Nat.sub_le _ _
      have h5 : ((eT - c.lam f * i : ℕ) : ℝ) * L ≤ eT * L := mul_le_mul_of_nonneg_right h2 hL.le
      have h6 : (e0 : ℝ) * L ≤ ((eT - c.lam f * i : ℕ) : ℝ) * L := mul_le_mul_of_nonneg_right h1 hL.le
      refine ⟨by rw [hb']; exact hDeltaMap _, ?_, ?_⟩
      · linarith only [h5, hScaleBound17, hPartition3, hTheta]
      · linarith only [hAbsLogLe, h6, hU, hSizeBound30, hNormSq, hPartition3, hTheta, hCubeMulLower, hL]
    ·
      rw [blockInputVar, secondStandardForm]
      have hBelowFind : (min (c.mu f ψ) (k ^ 2) : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast min_le_right _ _
      have hcast : (((10 * k ^ 3 - c.E - c.lam f + min (c.mu f ψ) (k ^ 2)) * i : ℕ) : ℝ) * L =
          (10 * (k : ℝ) ^ 3 - c.E - c.lam f + (min (c.mu f ψ) (k ^ 2) : ℕ)) * (i * L) := by
        push_cast [Nat.cast_sub (hELocal f), Nat.sub_sub]; ring
      have hCNonneg : 0 ≤ 10 * (k : ℝ) ^ 3 - c.E - c.lam f + (min (c.mu f ψ) (k ^ 2) : ℕ) := by
        have t1 := hLamRealBound f; have t2 : (0 : ℝ) ≤ (min (c.mu f ψ) (k ^ 2) : ℕ) := Nat.cast_nonneg _
        linarith only [t1, t2, hMulVec2, hK2, hPowerEstimate12]
      have hOneLe2 : 10 * (k : ℝ) ^ 3 - c.E - c.lam f + (min (c.mu f ψ) (k ^ 2) : ℕ) ≤ 10 * (k : ℝ) ^ 3 + (k : ℝ) ^ 2 := by
        have t1 : (0 : ℝ) ≤ c.lam f := Nat.cast_nonneg _
        have t2 : (0 : ℝ) ≤ c.E := Nat.cast_nonneg _
        push_cast at hBelowFind ⊢; linarith only [t1, t2, hBelowFind]
      have hInd2 : (10 * (k : ℝ) ^ 3 - c.E - c.lam f + (min (c.mu f ψ) (k ^ 2) : ℕ)) * (i * L) ≤
          (10 * (k : ℝ) ^ 3 + (k : ℝ) ^ 2) * c.θ :=
        mul_le_mul hOneLe2 hi1 hiLNonneg (by positivity)
      have hMulNonneg3 := mul_nonneg hCNonneg hiLNonneg
      split_ifs with h
      · have hμ := c.term f ψ h
        have hmAux : c.mu f ψ ≤ k ^ 2 := hμ.1.2.2.2
        have hValLe7 := H.term f ψ h
        obtain ⟨y'', hTransformed⟩ := hy' f
        have hSimplify3 : ((min (c.mu f ψ) (k ^ 2) : ℕ) : ℝ) = c.mu f ψ := by rw [min_eq_left hmAux]
        rw [hSimplify3] at hcast hCNonneg hOneLe2 hInd2 hMulNonneg3
        have hP : (10 * (k : ℝ) ^ 3 - c.E - c.lam f + c.mu f ψ) * c.θ ≤
            (10 * (k : ℝ) ^ 3 - c.E - c.lam f + c.mu f ψ) * (i * L) + (10 * (k : ℝ) ^ 3 + (k : ℝ) ^ 2) * L := by
          have t1 := mul_le_mul_of_nonneg_left hTheta7 hCNonneg
          have t2 := mul_le_mul_of_nonneg_right hOneLe2 hL.le
          linarith only [t1, t2]
        refine ⟨by rw [hTransformed, mul_assoc]; exact hDeltaMap _, ?_, ?_⟩ <;> rw [hcast]
        · linarith only [hInd2, hNormSq, hB9, hPartition3, hTheta]
        · linarith only [hValLe7, hP, hThreeSqMulLe, hCubeMulLower, hL]
      · refine ⟨hZero15, ?_, ?_⟩ <;> rw [hcast]
        · linarith only [hInd2, hNormSq, hB9, hPartition3, hTheta]
        · rw [hHeightZero]; linarith only [hMulNonneg3, hCubeMulLower, hL]
    ·
      rw [vA, eA]
      have hBelowFind : (min (c.mu f ψ) (k ^ 2) : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast min_le_right _ _
      have hle : coordValue ≤ eT - c.lam f * i + min (c.mu f ψ) (k ^ 2) * i :=
        (hCoordLeZeroExp.trans (heZeroLeSub f)).trans (Nat.le_add_right _ _)
      have hcast : ((eT - c.lam f * i + min (c.mu f ψ) (k ^ 2) * i - coordValue : ℕ) : ℝ) * L =
          ((eT - c.lam f * i : ℕ) : ℝ) * L + (min (c.mu f ψ) (k ^ 2) : ℕ) * (i * L) - coordValue * L := by
        rw [Nat.cast_sub hle]; push_cast; ring
      have h1 : (e0 : ℝ) ≤ ((eT - c.lam f * i : ℕ) : ℝ) := by exact_mod_cast heZeroLeSub f
      have h2 : ((eT - c.lam f * i : ℕ) : ℝ) ≤ eT := by exact_mod_cast Nat.sub_le _ _
      have h3 : ((min (c.mu f ψ) (k ^ 2) : ℕ) : ℝ) * (i * L) ≤ (k : ℝ) ^ 2 * c.θ := by
        push_cast at hBelowFind ⊢; exact mul_le_mul hBelowFind hi1 hiLNonneg (by positivity)
      have h4 : 0 ≤ ((min (c.mu f ψ) (k ^ 2) : ℕ) : ℝ) * (i * L) := mul_nonneg (Nat.cast_nonneg _) hiLNonneg
      have h5 : ((eT - c.lam f * i : ℕ) : ℝ) * L ≤ eT * L := mul_le_mul_of_nonneg_right h2 hL.le
      have h6 : (e0 : ℝ) * L ≤ ((eT - c.lam f * i : ℕ) : ℝ) * L := mul_le_mul_of_nonneg_right h1 hL.le
      split_ifs with h
      · have hμ := c.term f ψ h
        have hmAux : (c.mu f ψ : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast hμ.1.2.2.2
        have hBaseAux7 : H.Δ * a f ψ * H.U = B f * aeval c.z (c.μ f ψ) := by rw [ha f ψ h]; ring
        have hl : logHouse (H.Δ * a f ψ * H.U) ≤ (c.θ + c.mu f ψ * c.θ) + logHouse H.U := by
          rw [hBaseAux7]
          have t1 := ValuesReduction.log_house_mul_le4 (B f) (aeval c.z (c.μ f ψ))
          have t2 := (hB f).2.1
          have hEstimate13 := hμ.2
          linarith only [t1, t2, hEstimate13]
        have hmt : (c.mu f ψ : ℝ) * c.θ ≤ (k : ℝ) ^ 2 * c.θ := mul_le_mul_of_nonneg_right hmAux hTheta
        have hA := logHouse_le_mul H.place.1 hU3 (add_nonneg hTheta (mul_nonneg (Nat.cast_nonneg _) hTheta)) hl
        refine ⟨hDeltaMap _, ?_, ?_⟩ <;> rw [hcast]
        · linarith only [h5, h3, hCoordAux4, hScaleBound17, hNormSq, hB9, hPartition3, hTheta]
        · linarith only [hA, h6, h4, hCoordMulLe, hU, hSizeBound30, hmt, hNormSq, hB9, hPartition3, hTheta,
            hLogThree, hL2, hCubeMulLower, hL]
      · refine ⟨hZero15, ?_, ?_⟩ <;> rw [hcast]
        · linarith only [h5, h3, hCoordAux4, hScaleBound17, hNormSq, hB9, hPartition3, hTheta]
        · rw [hHeightZero]; linarith only [h6, h4, hCoordMulLe, hU, hSizeBound30, hNormSq, hPartition3, hTheta, hCubeMulLower, hL]
  ·
    have hqPos2 : (q : F) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    have hBoxOrth : (fun l => (Y l : F) / (q : F) ^ e l) ∘ Sum.inl = fun l => (c.z l : F) / (q : F) ^ (c.w l * i) := by
      funext l; simp only [Function.comp_apply, formula_eq_zero, hSplit5]
    have hΛ : ∀ f, aeval (fun l => (c.z l : F) / (q : F) ^ (c.w l * i)) (c.Λ f) =
        ((aeval c.z (c.Λ f) : 𝓞 F) : F) / (q : F) ^ (c.lam f * i) :=
      fun f => aeval_div_pow_of_weighted_homogeneous _ _ _ _ _ (c.lead f).1.2.2.1
    have hCoordLeET : coordValue ≤ eT := by rw [heTDef]; exact hCoordLeZeroExp.trans (Nat.le_add_right _ _)
    intro j
    rcases j with j | _ | ⟨f, ψ, _ | _⟩
    · obtain ⟨⟨D, hD⟩, hz⟩ := c.rel j
      simp only [extendedSystem2]
      rw [aeval_rename, hBoxOrth, aeval_div_pow_of_weighted_homogeneous c.w c.z (q : F) i D hD.2.2.1, hz]
      simp
    · simp only [extendedSystem2, map_sub, map_mul, map_sum, aeval_X, aeval_rename, hBoxOrth, hΛ]
      simp only [hYM, hBezout3, hvLe, hScale8, hYCoeff, hExponent2, parameterSlot, hUEq2, quadratic_mul_error_at_one, eB]
      have hx : ∀ f, i + (e0 + (10 * k ^ 3 - c.E - c.lam f) * i + c.lam f * i) = eT := fun f => by
        have h1 : 10 * k ^ 3 - c.E - c.lam f + 1 + c.lam f = 10 * k ^ 3 - c.E + 1 := by have := hELocal f; omega
        rw [heTDef, ← h1]; ring
      have t1 : ∀ f, (H.M : F) / (q : F) ^ i * (((β * H.y f : 𝓞 F) : F) / (q : F) ^ (e0 + (10 * k ^ 3 - c.E - c.lam f) * i) *
          (((aeval c.z (c.Λ f) : 𝓞 F) : F) / (q : F) ^ (c.lam f * i))) =
          ((H.M * (β * H.y f * aeval c.z (c.Λ f)) : 𝓞 F) : F) / (q : F) ^ eT := fun f => by
        rw [div_pow_mul_div_pow _ _ rfl, div_pow_mul_div_pow _ _ (hx f)]; push_cast; ring
      have t2 : ∀ f, ((B f : 𝓞 F) : F) / (q : F) ^ (eT - c.lam f * i) *
          (((aeval c.z (c.Λ f) : 𝓞 F) : F) / (q : F) ^ (c.lam f * i)) =
          ((B f * aeval c.z (c.Λ f) : 𝓞 F) : F) / (q : F) ^ eT := fun f => by
        rw [div_pow_mul_div_pow _ _ (Nat.sub_add_cancel (hLamLe f))]; push_cast; ring
      have hEstimate13 : (hEstimate14 : F) / (q : F) ^ (eT - coordValue) * ((H.U : F) / (q : F) ^ coordValue) =
          ((hEstimate14 * H.U : 𝓞 F) : F) / (q : F) ^ eT := by
        rw [div_pow_mul_div_pow _ _ (Nat.sub_add_cancel hCoordLeET)]; push_cast; ring
      rw [Finset.mul_sum]
      simp only [t1, t2, hEstimate13]
      rw [← Finset.sum_div, ← Finset.sum_div, ← sub_div, ← sub_div, div_eq_zero_iff]
      left
      have key : (∑ f, H.M * (β * H.y f * aeval c.z (c.Λ f))) - hEstimate14 * H.U - ∑ f, B f * aeval c.z (c.Λ f) = 0 := by
        have h2 : ∑ f, H.M * (β * H.y f * aeval c.z (c.Λ f)) = H.M * (∑ f, H.y f * aeval c.z (c.Λ f)) * β := by
          rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun f _ => by ring
        rw [h2, hSystem4]; ring
      have := congrArg ((↑) : 𝓞 F → F) key
      push_cast at this ⊢
      exact this
    · by_cases h : ψ ∈ c.use f
      · simp only [extendedSystem2, if_pos h]
        have hμ := (c.term f ψ h).1
        have hmAux : c.mu f ψ ≤ k ^ 2 := hμ.2.2.2
        simp only [map_sub, map_mul, map_add, map_one, aeval_X, aeval_rename, hBoxOrth,
          aeval_div_pow_of_weighted_homogeneous c.w c.z (q : F) i _ hμ.2.2.1]
        simp only [vectorToMatrix, em, parameterSlot, hUEq2, blockInputVar, secondStandardForm, hvLe, hScale8,
            if_pos h, min_eq_left hmAux]
        have hMemFilter : e0 + (10 * k ^ 3 - c.E - c.lam f) * i + c.mu f ψ * i =
            e0 + (10 * k ^ 3 - c.E - c.lam f + c.mu f ψ) * i := by ring
        rw [div_pow_mul_div_pow _ _ (Nat.sub_add_cancel hCoordLeZeroExp), div_pow_mul_div_pow _ _ hMemFilter, pow_add]
        rw [hBetaDef]
        field_simp
        push_cast
        ring
      · simp only [extendedSystem2, if_neg h, map_zero]
    · by_cases h : ψ ∈ c.use f
      · simp only [extendedSystem2, if_pos h]
        have hμ := (c.term f ψ h).1
        have hmAux : c.mu f ψ ≤ k ^ 2 := hμ.2.2.2
        simp only [map_sub, map_mul, aeval_X, aeval_rename, hBoxOrth, aeval_div_pow_of_weighted_homogeneous c.w c.z (q : F) i _ hμ.2.2.1]
        simp only [quadratic_mul_error_at_one, eB, vA, eA, if_pos h, parameterSlot, hUEq2, min_eq_left hmAux]
        have hle : coordValue ≤ eT - c.lam f * i + c.mu f ψ * i := (hCoordLeZeroExp.trans (heZeroLeSub f)).trans (Nat.le_add_right _ _)
        rw [div_pow_mul_div_pow _ _ rfl, div_pow_mul_div_pow _ _ (Nat.sub_add_cancel hle), ← sub_div,
          div_eq_zero_iff]
        left
        have := congrArg ((↑) : 𝓞 F → F) (ha f ψ h)
        push_cast at this ⊢
        rw [this]; ring
      · simp only [extendedSystem2, if_neg h, map_zero]

end ArithmeticCore.Flat
