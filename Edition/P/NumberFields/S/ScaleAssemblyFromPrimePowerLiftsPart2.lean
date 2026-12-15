/- Reading edition
Derives frame approximation data and auxiliary estimates from prime power approximation
under admissible window and size conditions, then assembles them across scales.
-/

import P.NumberFields.S.ScaledWittComparisonAndGradeExposurePart2

open scoped NNReal
namespace ArithmeticCore.NumberFields
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm AuxiliaryTheory.CoordinateModels AuxiliaryTheory.CoordinateModels.FrameApproximation
open ArithmeticCore.E.scaleParams (etaOfScale ceilLogPow ScaleHypotheses)
open AuxiliaryTheory.EffectiveMixedShimuraModelForm.ScaleAssembly (geometricGrid)

theorem exists_frame_data_of_prime_power {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeCoordinates.ResidueClosureModel p} {n : ℕ}
    {η : ℝ} {Λ : Finset ℝ} {𝒥 : PrimeCoordinates.CombinationSystem W n η Λ} (h : primePowerApproximationStatement 𝒥) (hη : 0 ≤ η)
    (ne : Λ.Nonempty) (sub : ∀ l ∈ Λ, PrimeCoordinates.joinShiftedUnit η l ⊆ CoordinateModels.admissibleWindow p)
    (card : Λ.card * PrimeCoordinates.dyadicScale η ≤ 2) {lam : ℝ≥0} (hl : ∀ l ∈ Λ, PrimeCoordinates.upperWindow η l ≤ lam) :
    ∃ (ζ' : PrimePowerCombination W n) (ξ : WittFrameCombination W n),
      FrameApproximationData η Λ lam ζ' (schemeTensor 𝒥) ∧ AuxiliaryEstimates ζ' ξ (intervalFirstMomentSum η Λ) lam := by
  obtain ⟨ζ', ξ, scheme_tensor_admissible, cont, hLamSpec⟩ := h ne sub lam hl
  refine ⟨ζ', ξ, ⟨scheme_tensor_admissible, cont.exact, fun E a hE =>
    le_of_sq_le_sq ((hLamSpec E a hE).trans ?_) (by positivity)⟩, cont⟩
  calc _ ≤ n * (∑ q, (a q : ℝ)) ^ 2 * ((η * lam) ^ 2 * 2) := by gcongr
    _ = _ := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      ring

private theorem AuxiliaryEstimates.congr {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeCoordinates.ResidueClosureModel p} {n : ℕ}
    {κ : ℝ} {lam : ℝ≥0} {ζ ζ' : PrimePowerCombination W n} {ξ compositeMap : WittFrameCombination W n} (h : AuxiliaryEstimates ζ ξ κ lam)
    (hζ : @ζ' = @ζ) (hξ : @compositeMap = @ξ) : AuxiliaryEstimates ζ' compositeMap κ lam := by
  subst hζ hξ
  exact h

theorem scale_assembly_of_prime_power_lifts {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {J t : ℝ} {b C : ℕ} {θ : ℝ}
    (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) (hb : 3 ≤ b) (ht : 3 ≤ t) (small : 3 * etaOfScale t < 1 - θ)
    (range : t ^ b ≤ J) (hIndexJ : 2 ≤ J)
    (spanningFamily : ArithmeticCore.Scales.hasPrimeCombinationLifts d (fun p _ _ _ 𝒥 => primePowerApproximationStatement (p := p) 𝒥) n 10 2 b C J t) :
    ∃ (ζ ζ' : ∀ P : Nat.Primes, PrimePowerCombination (p := P) (A.res P) n)
      (ξ : ∀ P : Nat.Primes, WittFrameCombination (p := P) (A.res P) n),
      ScaleHypotheses d b C J t (geometricGrid θ (etaOfScale t) (t ^ b)) ζ ∧
      ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
        FrameApproximationData (etaOfScale t) (geometricGrid θ (etaOfScale t) (t ^ b)) (ceilLogPow b t) (ζ' P) (ζ P) ∧
        AuxiliaryEstimates (ζ' P) (ξ P) (intervalFirstMomentSum (etaOfScale t) (geometricGrid θ (etaOfScale t) (t ^ b))) (ceilLogPow b t) := by
  set Λ := geometricGrid θ (etaOfScale t) (t ^ b)
  obtain ⟨hη, hTPowBound⟩ := ArithmeticCore.E.scaleParams.eta_of_scale_bounds ht
  have hL : 0 < t ^ b := by positivity
  have hmem := ScaleAssembly.mem_scales_bounds h0 h1 hη hTPowBound hL
  have hpos : ∀ l ∈ Λ, 0 < l := fun l hl => (half_pos hL).trans_le (hmem l hl).1
  obtain ⟨𝒥, hKN, lifts⟩ := spanningFamily Λ
    (fun l hl => ⟨(hmem l hl).1,
      le_trans (le_mul_of_one_le_right (hpos l hl).le (by linarith)) (hmem l hl).2⟩)
    (ScaleAssembly.scales_separated h0 hη hTPowBound hL)
  have hTwentySevenLe : 27 ≤ t ^ b :=
    le_trans (by norm_num)
      ((pow_le_pow_left₀ (by norm_num) ht 3).trans (pow_le_pow_right₀ (by linarith) hb))
  have hTwoTPowLeJPow : 2 * t ^ b ≤ J ^ 10 := by
    nlinarith [pow_le_pow_right₀ (by linarith : 1 ≤ J) (by norm_num : 2 ≤ 10)]
  let primeInWindow (P : Nat.Primes) : Prop := J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10
  choose ζ' ξ hSplitExact hcont using fun (P : Nat.Primes) (h : primeInWindow P) =>
    exists_frame_data_of_prime_power (hKN P h.1 h.2).2 hη.le (scales_nonempty h0 h1 hη hTPowBound hL small)
      (scale_windows_subset_interior h0 h1 hη hTPowBound hTwentySevenLe (hTwoTPowLeJPow.trans h.1)) (scales_card_mul_variance_le_two h0 h1 hη hTPowBound)
      (lam := ceilLogPow b t) fun l hl => (hmem l hl).2.trans ArithmeticCore.E.scaleParams.log_pow_le_ceil
  refine ⟨fun P => if h : primeInWindow P then schemeTensor (𝒥 P h.1 h.2) else fun _ _ => 0,
    fun P => if h : primeInWindow P then ζ' P h else fun _ _ => 0,
    fun P => if h : primeInWindow P then ξ P h else fun _ _ _ => 0,
    ⟨ht, fun l hl => ⟨hpos l hl, (hmem l hl).2⟩,
      (ScaleAssembly.scales_card_le h0 h1 hη hTPowBound).trans_eq ?_, 𝒥,
      fun P h h' => ⟨(hKN P h h').1, ?_⟩, lifts⟩, fun P h h' => ⟨?_, ?_⟩⟩
  · rw [etaOfScale, inv_pow, div_inv_eq_mul]
  · funext σ _
    exact dite_eq_left ⟨h, h'⟩
  · refine (hSplitExact P ⟨h, h'⟩).congr ?_ ?_ <;> funext σ _ <;> exact dite_eq_left ⟨h, h'⟩
  · refine (hcont P ⟨h, h'⟩).congr ?_ ?_
    · funext σ _
      exact dite_eq_left ⟨h, h'⟩
    · funext A σ _ _
      exact dite_eq_left ⟨h, h'⟩

end ArithmeticCore.NumberFields
