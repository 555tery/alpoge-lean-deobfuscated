/- Reading edition
Combines house bounds and an approximation hypothesis with ideal norm estimates and the
sum of infinite place multiplicities to obtain a quotient bound.
-/

module

public import P.Arithmetic.L.LatticeConvolutionArithmeticReduction

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.Constants2.LatticeConvolution
open ArithmeticCore.V.QuotientClosure NumberField Module StatementData
open ArithmeticCore.HeightElimination (logHouse onePlusLogAbsDiscriminant)

private lemma integerLogHeight_eq_log_natAbs (n : ℤ) (hn : n ≠ 0) : integerLogHeight n = Real.log (n.natAbs : ℝ) := by
  unfold integerLogHeight
  have h1 : (1 : ℝ) ≤ (n.natAbs : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hn)
  rw [Nat.cast_natAbs, Int.cast_abs] at h1 ⊢
  rw [max_eq_right h1]

private lemma one_le_absNorm_of_ne_bot {F : Type} [Field F] [NumberField F] {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) :
    (1 : ℝ) ≤ (Ideal.absNorm I : ℝ) := by
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hI)

private lemma sum_infinite_place_mult_eq_finrank2 (F : Type) [Field F] [NumberField F] :
    ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
  exact_mod_cast InfinitePlace.sum_mult_eq

theorem quotient_bound_of_approximation : IdealQuotientReduction := by
  intro additionLawsExistIff hIndependent2 d φ _
  refine ⟨2 * d ^ 2 + 2 * d + 1, ?_⟩
  intro F _ _ hd L₀ L H hLogEstimate hDProp hHeightBound24
  obtain ⟨hD1, hx⟩ := additionLawsExistIff F
  have hDPos : (0 : ℝ) < d := by rw [← hd]; exact_mod_cast Module.finrank_pos
  have hH : 1 ≤ H := hD1.trans hDProp
  set gg := Ideal.span (insert L₀ (Set.range L))
  have hle : Ideal.span {L₀} ≤ gg := Ideal.span_mono (by simp)
  obtain ⟨upperUnit, huu2⟩ := Ideal.dvd_iff_le.mpr hle
  have hSpanLNeBot : Ideal.span {L₀} ≠ ⊥ := by simpa using hLogEstimate
  have hUpperNeBot : upperUnit ≠ ⊥ := by rintro rfl; rw [Ideal.mul_bot] at huu2; exact hSpanLNeBot huu2
  have hGNeBot : gg ≠ ⊥ := by intro h; rw [h, Ideal.bot_mul] at huu2; exact hSpanLNeBot huu2
  have hnNonneg : Algebra.norm ℤ L₀ ≠ 0 := by simpa using hLogEstimate
  have hsplit : integerLogHeight (Algebra.norm ℤ L₀) = Real.log (Ideal.absNorm gg) + Real.log (Ideal.absNorm upperUnit) := by
    rw [integerLogHeight_eq_log_natAbs _ hnNonneg, ← Ideal.absNorm_span_singleton, huu2, map_mul, Nat.cast_mul,
      Real.log_mul (by linarith [one_le_absNorm_of_ne_bot hGNeBot]) (by linarith [one_le_absNorm_of_ne_bot hUpperNeBot])]
  have hgAux7 : 0 ≤ Real.log (Ideal.absNorm gg) := Real.log_nonneg (one_le_absNorm_of_ne_bot hGNeBot)
  have hAbsNorm : 0 ≤ Real.log (Ideal.absNorm upperUnit) := Real.log_nonneg (one_le_absNorm_of_ne_bot hUpperNeBot)
  have hNormHeightBound : integerLogHeight (Algebra.norm ℤ L₀) ≤ d * H := by
    have := (hx L₀ L₀).2.2.2.2.2.2.1
    rw [hd] at this
    nlinarith
  set t : InfinitePlace F → ℝ := fun _ => Real.log (Ideal.absNorm upperUnit) / d
  have hSumZero6 : ∑ w : InfinitePlace F, (w.mult : ℝ) * t w = Real.log (Ideal.absNorm upperUnit) := by
    simp only [t, ← Finset.sum_mul, sum_infinite_place_mult_eq_finrank2, hd]
    field_simp
  obtain ⟨U, hUMem, hU3, hUt⟩ := hIndependent2 F upperUnit hUpperNeBot t hSumZero6.ge
  rw [hd] at hUt
  have htBound2 : ∀ w, t w ≤ H := fun w => by
    simp only [t]
    rw [div_le_iff₀ hDPos]
    linarith
  have hUAux4 : (U : F) ≠ 0 := by exact_mod_cast hU3
  have hUHeight : logHouse U ≤ (2 * d + 1) * H := by
    rw [(hx U U).2.2.2.2.2.2.2.2.1 _ (by positivity)]
    intro w
    rw [← Real.log_le_iff_le_exp (InfinitePlace.pos_iff.mpr hUAux4)]
    have := (abs_le.mp (hUt w)).2
    nlinarith [htBound2 w]
  have hLogNorm : integerLogHeight (Algebra.norm ℤ U) = ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (U : F)) :=
    (hx U U).2.2.2.2.2.2.2.1 hU3
  have hNormUpper : integerLogHeight (Algebra.norm ℤ U) ≤ Real.log (Ideal.absNorm upperUnit) + 2 * d ^ 2 * onePlusLogAbsDiscriminant F := by
    rw [hLogNorm, ← hSumZero6]
    have : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (U : F)) ≤
        ∑ w : InfinitePlace F, (w.mult : ℝ) * (t w + 2 * d * onePlusLogAbsDiscriminant F) :=
      Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (hUt w)).2])
        (by positivity)
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_infinite_place_mult_eq_finrank2, hd] at this
    nlinarith
  have hLogNormBound3 : Real.log (Ideal.absNorm upperUnit) ≤ integerLogHeight (Algebra.norm ℤ U) + 2 * d ^ 2 * onePlusLogAbsDiscriminant F := by
    rw [hLogNorm, ← hSumZero6]
    have : ∑ w : InfinitePlace F, (w.mult : ℝ) * (t w - 2 * d * onePlusLogAbsDiscriminant F) ≤
        ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (U : F)) :=
      Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (hUt w)).1])
        (by positivity)
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_infinite_place_mult_eq_finrank2, hd] at this
    nlinarith
  have hUle : Ideal.span {U} ≤ upperUnit := (Ideal.span_singleton_le_iff_mem upperUnit).mpr hUMem
  obtain ⟨mm, hmm⟩ := Ideal.dvd_iff_le.mpr hUle
  have hSpanUNeBot : Ideal.span {U} ≠ ⊥ := by simpa using hU3
  have hMNeBot : mm ≠ ⊥ := by rintro rfl; rw [Ideal.mul_bot] at hmm; exact hSpanUNeBot hmm
  have hOpenNoetherian : Algebra.norm ℤ U ≠ 0 := by simpa using hU3
  have hLogNormM : Real.log (Ideal.absNorm mm) ≤ 2 * d ^ 2 * onePlusLogAbsDiscriminant F := by
    have hNormEq3 : integerLogHeight (Algebra.norm ℤ U) = Real.log (Ideal.absNorm upperUnit) + Real.log (Ideal.absNorm mm) := by
      rw [integerLogHeight_eq_log_natAbs _ hOpenNoetherian, ← Ideal.absNorm_span_singleton, hmm, map_mul, Nat.cast_mul,
        Real.log_mul (by linarith [one_le_absNorm_of_ne_bot hUpperNeBot]) (by linarith [one_le_absNorm_of_ne_bot hMNeBot])]
    linarith
  set M : 𝓞 F := ((Ideal.absNorm mm : ℤ) : 𝓞 F)
  have hMemM : M ∈ mm := by simp only [M, Int.cast_natCast]; exact Ideal.absNorm_mem mm
  have hMBound : M ≠ 0 := by
    simp only [M, Int.cast_natCast, ne_eq, Nat.cast_eq_zero]
    exact Ideal.absNorm_eq_zero_iff.not.mpr hMNeBot
  have hHeightM : logHouse M = Real.log (Ideal.absNorm mm) := by
    rw [(hx M M).2.2.2.2.2.2.2.2.2, integerLogHeight_eq_log_natAbs _ (by exact_mod_cast Ideal.absNorm_eq_zero_iff.not.mpr hMNeBot)]
    simp
  have hmul : M * L₀ ∈ Ideal.span {U} * gg := by
    have heq : mm * Ideal.span {L₀} = Ideal.span {U} * gg := by rw [huu2, hmm]; ring
    rw [← heq]
    exact Ideal.mul_mem_mul hMemM (Ideal.mem_span_singleton_self L₀)
  obtain ⟨x, hxMem4, hUx⟩ := Ideal.mem_span_singleton_mul.mp hmul
  have hLogDiscrNonneg2 : 0 ≤ onePlusLogAbsDiscriminant F := by linarith
  refine ⟨U, M, x, hU3, hMBound, ?_, ?_, hxMem4, hUx.symm, ?_⟩
  · nlinarith
  · rw [hHeightM]; nlinarith
  · rw [hsplit]; nlinarith

end ArithmeticCore.ExtendedVars.Constants2.LatticeConvolution
