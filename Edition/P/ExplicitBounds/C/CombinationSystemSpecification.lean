/- Reading edition
Specifies when admissible cutoff families yield combination systems at window primes
approximating local reductions, and constructs such data for a scale setup under degree
estimates and spacing hypotheses.
-/

import P.ExplicitBounds.E.ExplicitLargeScaleThreshold

noncomputable section
namespace ArithBounds
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm
    AuxiliaryTheory.EffectiveMixedShimuraModelForm.ScaleAssembly MetricCone
    AuxiliaryTheory.CoordinateModels.FrameApproximation

open Classical in
def CombinationSpec {A : ArithmeticModel} (d : DegreeTheory A)
    (Q : ∀ (p : Nat.Primes) (n : ℕ) (η : ℝ) (Λ : Finset ℝ),
      PrimeCoordinates.CombinationSystem (p := p) (A.res p) n η Λ → Prop)
    (n C₀ : ℕ) (C₁ : ℝ) (b C : ℕ) (J : ℝ) : Prop :=
  ∀ Λ : Finset ℝ, (∀ l ∈ Λ, Real.log J ^ b / 2 ≤ l ∧ l ≤ Real.log J ^ b) →
    (∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' →
      PrimeCoordinates.upperWindow ((Real.log J)⁻¹ ^ 2) l ≤ PrimeCoordinates.lo ((Real.log J)⁻¹ ^ 2) l') →
    ∃ 𝒥 : ∀ p : Nat.Primes, J ^ C₀ ≤ (p : ℕ) → (p : ℕ) ≤ 2 * J ^ C₀ →
        PrimeCoordinates.CombinationSystem (p := p) (A.res p) n ((Real.log J)⁻¹ ^ 2) Λ,
      (∀ p h h', (𝒥 p h h').SatisfiesFiberIdentity ∧ Q p _ _ _ (𝒥 p h h')) ∧
      ∀ (l : Λ) (j : Fin n) (z : ℝ) (L : SampleDomain → ℤ), C * Real.log J ≤ z → z ≤ C₁ * J →
        PrimeCoordinates.BoxLaw J z L →
        ∃ (y : A.M.F) (badLocus : Finset ℕ), A.isFiniteBasic y ∧ y.mean2 = 0 ∧
          y.step (Real.log J + 2) = ⊥ ∧ y.step (-(Real.log J + 2)) = ⊤ ∧
          d.D y ≤ (1 + 3 / √(Real.log J)) * (j + 1) * PrimeCoordinates.lo ((Real.log J)⁻¹ ^ 2) l *
            PrimeCoordinates.dyadicScale ((Real.log J)⁻¹ ^ 2) * z + Real.log J ^ C ∧
          (badLocus.card : ℝ) ≤ (Real.log J)⁻¹ ^ 5 *
            ((Finset.Icc ⌈J ^ C₀⌉₊ ⌊2 * J ^ C₀⌋₊).filter Nat.Prime).card ∧
          ∀ (p : Nat.Primes) h h', p.1 ∉ badLocus → ∀ (E : SampleDomain → ZMod ((p : ℕ) ^ n)) (I : Finset CoordSlot),
            Uniform2 E → CoordIndex.On2 (Setoid.ker E) I → CoordIndex.On2 (Setoid.ker L) I →
            PrimeCoordinates.finiteProb I (fun ω => E ω ≠ L ω) ≤ J⁻¹ ^ 4 →
            dist (A.restrictValue p y)
                ((𝒥 p h h').comb (fun _ : Unit => E) fun q => if q.2 = (l, j) then 1 else 0) ≤
              2 * (Real.log J)⁻¹ ^ 5

theorem ScaleFrameData.exists_combination_spec {A : ArithmeticModel} (d : DegreeTheory A) (c₀ : ℝ) (n b C : ℕ) (J : ℝ)
    (hd : d.DegreeEstimates c₀) (hIndexJ : LargeScaleConditions n b C c₀ J (Real.log J))
    (hL : CombinationSpec d (fun p _ _ _ 𝒥 => CoordinateModels.HasFrameApproximation (p := p) 𝒥) n 10 2 b C J) :
    ∃ W : ScaleFrameData d n, W.scale = J ∧ W.exponent3 = b ∧ W.logExponent = C ∧
      W.degreeEstimateConstant = c₀ := by
  classical
  have ht : (20 : ℝ) ≤ Real.log J :=
    (le_add_of_nonneg_left (by positivity)).trans hIndexJ.htLarge.2.1
  have hb : 2 ≤ b := le_trans (by norm_num) hIndexJ.hbLarge
  obtain ⟨hη, hLogBound⟩ := eta_of_scale_bounds (by linarith : (3 : ℝ) ≤ Real.log J)
  have hθ : (1 : ℝ) / 2 < 1 := by norm_num
  have hEtaSmall : 3 * etaOfScale J < 1 - 1 / 2 := by
    have : etaOfScale J ≤ 1 / 400 := by
      rw [etaOfScale, inv_pow, inv_le_comm₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  have hpos : 0 < Real.log J ^ b := by positivity
  set Λ : Finset ℝ := geometricGrid (1 / 2) (etaOfScale J) (Real.log J ^ b)
  have mem := mem_scales_bounds le_rfl hθ hη hLogBound hpos
  have pos : ∀ l ∈ Λ, 0 < l := fun l hl => (half_pos hpos).trans_le (mem l hl).1
  obtain ⟨𝒥, hJGood, lifts⟩ := hL Λ (fun l hl => ⟨(mem l hl).1,
    (le_mul_of_one_le_right (pos l hl).le (by linarith)).trans (mem l hl).2⟩)
    (scales_separated le_rfl hη hLogBound hpos)
  have low : 27 ≤ Real.log J ^ b := by
    have : Real.log J ^ 2 ≤ Real.log J ^ b := pow_le_pow_right₀ (by linarith) hb
    nlinarith
  have high : 2 * Real.log J ^ b ≤ J ^ 10 := by
    have : Real.log J ^ b ≤ Real.log J ^ (10 * (b + 30)) :=
      pow_le_pow_right₀ (by linarith) (by omega)
    have : J ^ 2 ≤ J ^ 10 := pow_le_pow_right₀ (by linarith [hIndexJ.hJLarge]) (by norm_num)
    nlinarith [hIndexJ.hPowB, hIndexJ.hJLarge]
  choose ζ' frameApproximation using fun (P : Nat.Primes) (h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10) =>
    exists_frame_approx_of_density (hJGood P h.1 h.2).2 hη.le (scales_nonempty le_rfl hθ hη hLogBound hpos hEtaSmall)
      (scale_windows_subset_interior le_rfl hθ hη hLogBound low (high.trans h.1)) (scales_card_mul_variance_le_two le_rfl hθ hη hLogBound)
      (lam := ceilLogPow b J) fun l hl => (mem l hl).2.trans log_pow_le_ceil
  let ζ : ∀ P : Nat.Primes, PrimePowerCombination (p := P) (A.res P) n := fun P =>
    if h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10 then schemeTensor (𝒥 P h.1 h.2) else fun _ _ => 0
  let ξ : ∀ P : Nat.Primes, PrimePowerCombination (p := P) (A.res P) n := fun P =>
    if h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10 then ζ' P h else fun _ _ => 0
  have hAdmissible : ScaleHypotheses d b C J Λ ζ := by
    refine ⟨by linarith, fun l hl => ⟨pos l hl, (mem l hl).2⟩,
      (scales_card_le le_rfl hθ hη hLogBound).trans_eq ?_, 𝒥, fun P h h' => ⟨(hJGood P h h').1, ?_⟩, lifts⟩
    · rw [etaOfScale, inv_pow, div_inv_eq_mul]
    · funext σ _
      exact dite_eq_left (c := _ ∧ _) ⟨h, h'⟩
  refine ⟨⟨b, C, c₀, J, hd, hIndexJ, ζ, ξ, hAdmissible, fun P h h' => ?_⟩, rfl, rfl, rfl, rfl⟩
  exact (frameApproximation P ⟨h, h'⟩).congr (by funext σ _; exact dite_eq_left (c := _ ∧ _) ⟨h, h'⟩)
    (by funext σ _; exact dite_eq_left (c := _ ∧ _) ⟨h, h'⟩)

end ArithBounds
