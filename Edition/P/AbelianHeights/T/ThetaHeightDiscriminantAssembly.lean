/- Reading edition
Combines upper and lower frame height estimates with frame realizability and diagonal
theta factorization to bound theta heights in terms of number field discriminants.
-/

module
public import P.AbelianHeights.T.ThetaFramesAndRelativeHeights

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open NumberField Height Module

def thetaHeightDiscriminantBound : Prop :=
  ∀ (g : ℕ) (ε : ℝ), 0 < ε → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → ∀ d : ℕ, ∃ C : ℝ,
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : ThetaCharacteristic g M → L),
      finrank ℚ L = d → isScaledEmbedding i (thetaConstant M τ) y →
        2 * logHeight y ≤ (g + ε) * Real.log |(discr L : ℝ)| + C

def HeightLowerBound2 (g M : ℕ) (a : ℝ) (C : ℕ → ℝ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (i : L' →+* ℂ)
      (y : ThetaCharacteristic g M → L) (w : Frame g M → L'),
      isScaledEmbedding i (thetaConstant M τ) (algebraMap L L' ∘ y) →
      isScaledEmbedding i (thetaFrameDeterminant M τ) w →
        a * logHeight y ≤ relativeLogHeight3 L w + C (finrank ℚ L)

def eventualFrameHeightLowerBound : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∀ ε : ℝ, 0 < ε → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∃ C : ℕ → ℝ, HeightLowerBound2 g M ((thetaFrameExponent g : ℝ) - ε) C

def frameRealizableOverExtension (g M : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : ThetaCharacteristic g M → L),
      isScaledEmbedding i (thetaConstant M τ) y →
        ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra L L') (i' : L' →+* ℂ)
          (w : Frame g M → L'), i'.comp (algebraMap L L') = i ∧
            isScaledEmbedding i' (thetaFrameDeterminant M τ) w

def eventualFrameRealizability : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → frameRealizableOverExtension g M

def HeightUpperBound (g M : ℕ) (ε : ℝ) (C : ℕ → ℝ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (i : L' →+* ℂ)
      (y : ThetaCharacteristic g M → L) (w : Frame g M → L'),
      isScaledEmbedding i (thetaConstant M τ) (algebraMap L L' ∘ y) →
      isScaledEmbedding i (thetaFrameDeterminant M τ) w →
        g * relativeLogHeight3 L w ≤ ((g : ℝ) * thetaFrameExponent g - 2) * logHeight y +
          g * Real.log |(discr L : ℝ)| +
          ε * logHeight y + C (finrank ℚ L)

def eventualFrameHeightUpperBound : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → ∀ ε : ℝ, 0 < ε →
    ∃ C : ℕ → ℝ, HeightUpperBound g M ε C

lemma absorb_height_coefficient_error {h D K g ε η : ℝ} (hD : 0 ≤ D) (hg : 0 ≤ g) (hε : 0 < ε)
    (hEtaNonneg : 0 ≤ η) (hη : η * (g + ε) ≤ ε) (hValLe17 : (2 - η) * h ≤ g * D + K) :
    2 * h ≤ (g + ε) * D + 2 * |K| := by
  have hη₁ : η ≤ 1 := by nlinarith
  have hpos : 0 < 2 - η := by linarith
  have e2 : 2 * g ≤ (g + ε) * (2 - η) := by nlinarith
  have hMulLe : 2 * g * D ≤ (g + ε) * (2 - η) * D := mul_le_mul_of_nonneg_right e2 hD
  have hKLe : 2 * K ≤ (2 - η) * (2 * |K|) := by nlinarith [le_abs_self K, abs_nonneg K]
  have hScaledLe : (2 - η) * (2 * h) ≤ (2 - η) * ((g + ε) * D + 2 * |K|) := by nlinarith
  exact le_of_mul_le_mul_left hScaledLe hpos

lemma log_abs_discr_nonneg48 (L : Type) [Field L] [NumberField L] : 0 ≤ Real.log |(discr L : ℝ)| := by
  apply Real.log_nonneg
  have h := Int.one_le_abs (discr_ne_zero L)
  have : ((|discr L| : ℤ) : ℝ) = |(discr L : ℝ)| := Int.cast_abs
  rw [← this]
  exact_mod_cast h

def doubleDiagonalPeriod (τ : Matrix (Fin 1) (Fin 1) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun _ => τ 0 0

def splitGenusTwoCharacteristic (M : ℕ) : ThetaCharacteristic 2 M ≃ ThetaCharacteristic 1 M × ThetaCharacteristic 1 M where
  toFun c := ((fun _ => c.1 0, fun _ => c.2 0), (fun _ => c.1 1, fun _ => c.2 1))
  invFun q := (![q.1.1 0, q.2.1 0], ![q.1.2 0, q.2.2 0])
  left_inv c := by
    ext i <;> fin_cases i <;> rfl
  right_inv q := by
    ext i <;> fin_cases i <;> rfl

def diagonalThetaFactorization : Prop :=
  ∀ (M : ℕ) (τ : Matrix (Fin 1) (Fin 1) ℂ), 0 < M → sourceSiegel τ → sourceSiegel (doubleDiagonalPeriod τ) ∧
    ∀ c : ThetaCharacteristic 2 M, thetaConstant M (doubleDiagonalPeriod τ) c =
      thetaConstant M τ (splitGenusTwoCharacteristic M c).1 * thetaConstant M τ (splitGenusTwoCharacteristic M c).2

theorem theta_height_bound_of_genus_ge_two (h₁ : eventualFrameHeightLowerBound) (h₂ : eventualFrameRealizability) (h₈ : eventualFrameHeightUpperBound)
    (g : ℕ)
    (hg2 : 2 ≤ g) (ε : ℝ) (hε : 0 < ε) :
    ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → ∀ d : ℕ, ∃ C : ℝ,
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
      ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : ThetaCharacteristic g M → L),
        finrank ℚ L = d → isScaledEmbedding i (thetaConstant M τ) y →
          2 * logHeight y ≤ (g + ε) * Real.log |(discr L : ℝ)| + C := by
  set η : ℝ := ε / (g + ε) with hEtaDef
  have hGEpsPos : 0 < (g : ℝ) + ε := by positivity
  have hEtaNonneg : 0 ≤ η := by positivity
  have hη : η * (g + ε) ≤ ε := by rw [hEtaDef, div_mul_cancel₀ _ hGEpsPos.ne']
  obtain ⟨M₁, hM₁, hM1Bound⟩ := h₁ g hg2 (η / (2 * (g + 1))) (by positivity)
  obtain ⟨M₂, hM₂, halg⟩ := h₂ g hg2
  obtain ⟨modulus, hModPos, hModBound⟩ := h₈ g hg2
  refine ⟨M₁ * M₂ * modulus, by positivity, fun M hMPos hM d => ?_⟩
  have d₁ : M₁ ∣ M := Dvd.dvd.trans ⟨M₂ * modulus, by ring⟩ hM
  have d₂ : M₂ ∣ M := Dvd.dvd.trans ⟨M₁ * modulus, by ring⟩ hM
  have hModDvd : modulus ∣ M := Dvd.dvd.trans ⟨M₁ * M₂, by ring⟩ hM
  obtain ⟨C₁, hC₁⟩ := hM1Bound M hMPos d₁
  obtain ⟨C₈, hC8Bound⟩ := hModBound M hMPos hModDvd (η / 2) (by positivity)
  refine ⟨2 * |C₈ d + g * C₁ d|, fun τ hτ L _ _ i y hd hy => ?_⟩
  obtain ⟨L', _, _, _, i', w, hi', hw⟩ := halg M hMPos d₂ τ hτ L i y hy
  have hy' : isScaledEmbedding i' (thetaConstant M τ) (algebraMap L L' ∘ y) := by
    obtain ⟨κ, hκ⟩ := hy
    refine ⟨κ, ?_⟩
    rw [hκ, ← hi']
    rfl
  have a₁ := hC₁ τ hτ L L' i' y w hy' hw
  have a₈ := hC8Bound τ hτ L L' i' y w hy' hw
  rw [hd] at a₁ a₈
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have ha₁ := mul_le_mul_of_nonneg_left a₁ hg
  have hε₁ : (g : ℝ) * (η / (2 * (g + 1))) ≤ η / 2 := by
    rw [mul_div_assoc']
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hValLe17 : (2 - η) * logHeight y ≤ g * Real.log |(discr L : ℝ)| + (C₈ d + g * C₁ d) := by
    have h0 := logHeight_nonneg y
    nlinarith
  exact absorb_height_coefficient_error (log_abs_discr_nonneg48 L) hg hε hEtaNonneg hη hValLe17

theorem theta_height_bound_of_frame_bounds (h₁ : eventualFrameHeightLowerBound) (h₂ : eventualFrameRealizability) (h₈ : eventualFrameHeightUpperBound)
    (hd : diagonalThetaFactorization) : thetaHeightDiscriminantBound := by
  intro g ε hε
  rcases Nat.lt_or_ge g 2 with hg | hg
  · interval_cases g
    · refine ⟨1, one_pos, fun M _ _ d => ⟨0, fun τ _ L _ _ i y _ _ => ?_⟩⟩
      rw [logHeight_eq_zero_of_subsingleton]
      have := log_abs_discr_nonneg48 L
      push_cast
      nlinarith
    · obtain ⟨M₀, hM0Bound, h2⟩ := theta_height_bound_of_genus_ge_two h₁ h₂ h₈ 2 le_rfl (2 * ε) (by positivity)
      refine ⟨M₀, hM0Bound, fun M hM hdvd d => ?_⟩
      obtain ⟨C', hC'⟩ := h2 M hM hdvd d
      refine ⟨|C'| / 2, fun τ hτ L _ _ i y hyMem hy => ?_⟩
      have hD := log_abs_discr_nonneg48 L
      by_cases hy0 : y = 0
      · rw [hy0, logHeight_zero]
        have := abs_nonneg C'
        push_cast
        nlinarith
      obtain ⟨hs, hdBound⟩ := hd M τ hM hτ
      obtain ⟨κ, hκ⟩ := hy
      set Y : ThetaCharacteristic 2 M → L :=
        (fun q : ThetaCharacteristic 1 M × ThetaCharacteristic 1 M => y q.1 * y q.2) ∘ splitGenusTwoCharacteristic M
        with hY
      have hY' : isScaledEmbedding i (thetaConstant M (doubleDiagonalPeriod τ)) Y := by
        refine ⟨κ ^ 2, funext fun c => ?_⟩
        rw [hdBound c, hκ]
        simp only [hY, Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul]
        ring
      have hb := hC' (doubleDiagonalPeriod τ) hs L i Y hyMem hY'
      have hh : logHeight Y = 2 * logHeight y := by
        rw [hY, logHeight_comp_equiv, logHeight_fun_mul_eq hy0 hy0]
        ring
      rw [hh] at hb
      have := le_abs_self C'
      push_cast at hb ⊢
      nlinarith
  · exact theta_height_bound_of_genus_ge_two h₁ h₂ h₈ g hg ε hε

end ArithmeticCore.AbelianHeights2
