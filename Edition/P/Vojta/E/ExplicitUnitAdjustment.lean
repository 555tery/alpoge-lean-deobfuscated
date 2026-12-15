/- Reading edition
Verifies that explicit constants built from parameters bounded by H stay below N when
1000·H⁵ ≤ N, and uses this in a unit adjustment with house and height bounds.
-/

module
public import P.Vojta.E.EffectiveHeightTransferStatements
public import P.Vojta.I.InfinitePlaceApproximationAndDominance

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.TransferCertificate
open NumberField Module StatementData Height ArithmeticCore.V.QuotientClosure
open ArithmeticCore.HeightElimination (logHouse onePlusLogAbsDiscriminant)
open Fintype (card)
open ArithmeticCore.V.QuotientClosure.PeriodEstimates ArithmeticCore.V.QuotientClosure.SectionConstruction ArithmeticCore.V.QuotientClosure.SectionBounds
  ArithmeticCore.V.QuotientClosure.IndependentSections

private theorem auxiliary_constants_le_bound {d k p c A shiftConst H N coefU constC5 coeffBound10 upperConst cg cMu cM2 cF : ℝ}
    (hdNonneg : 0 ≤ d) (hkNonneg2 : 0 ≤ k) (hp0 : 0 ≤ p) (hc0 : 0 ≤ c) (hANonneg15 : 0 ≤ A) (hOneLeH : 1 ≤ H)
    (hdLeH : d ≤ H) (hKLeH : k ≤ H) (hPLe10 : p ≤ H) (hcLe8 : c ≤ H) (hALeH : A ≤ H) (hAbsCoeffLe : |shiftConst| ≤ H)
    (hN : 1000 * H ^ 5 ≤ N) (hcTotal : coefU = d * c + d * k * c + 2 * d)
    (hcAux10 : constC5 = 6 * d + 4 * A * d + 2 * d * c + 2 * p)
    (hcHeight2 : coeffBound10 = d * p * c + p + constC5 + A * coefU + d * c) (hcU : upperConst = coeffBound10 + 2 * d)
    (hcg : cg = d * coeffBound10 + |shiftConst|) (hcMu : cMu = 2 * d ^ 2 + 2 * d + cg + (1 + p))
    (hcM : cM2 = 2 * d ^ 2) (hcF : cF = 2 * d ^ 2 * (3 + 2 * A + A * p) + d) :
    coefU ≤ N ∧ constC5 ≤ N ∧ upperConst ≤ N ∧ cg ≤ N ∧ cMu ≤ N ∧ cM2 ≤ N ∧ cF ≤ N := by
  have H0 : 0 ≤ H := by linarith
  have hdc := mul_le_mul hdLeH hcLe8 hc0 H0
  have hdk := mul_le_mul hdLeH hKLeH hkNonneg2 H0
  have hMulLeA := mul_le_mul hdk hcLe8 hc0 (mul_nonneg H0 H0)
  have hHSeriesMul := mul_le_mul hdLeH hPLe10 hp0 H0
  have hMulLeB := mul_le_mul hHSeriesMul hcLe8 hc0 (mul_nonneg H0 H0)
  have hLogHMul := mul_le_mul hALeH hdLeH hdNonneg H0
  have hLogSeriesMul := mul_le_mul hALeH hPLe10 hp0 H0
  have hHSqMul := mul_le_mul hdLeH hdLeH hdNonneg H0
  have hThetaCNonneg := mul_nonneg hdNonneg hc0
  have hNonnegA2 := mul_nonneg (mul_nonneg hdNonneg hkNonneg2) hc0
  have hNonnegB := mul_nonneg (mul_nonneg hdNonneg hp0) hc0
  have hProdNonneg := mul_nonneg hANonneg15 hdNonneg
  have hMuLe : coefU ≤ H * H + H * H * H + 2 * H := by rw [hcTotal]; linarith
  have hMuNonneg2 : 0 ≤ coefU := by rw [hcTotal]; linarith
  have hAuxNonneg6 : 0 ≤ constC5 := by rw [hcAux10]; linarith
  have hMulLeMu := mul_le_mul hALeH hMuLe hMuNonneg2 H0
  have hcHLe : coeffBound10 ≤ H * H * H + H + (8 * H + 6 * (H * H)) + H * (H * H + H * H * H + 2 * H) +
      H * H := by rw [hcHeight2, hcAux10] at *; linarith
  have hcHNonneg : 0 ≤ coeffBound10 := by rw [hcHeight2]; nlinarith
  have hMulLecH := mul_le_mul hdLeH hcHLe hcHNonneg H0
  have hF : 3 + 2 * A + A * p ≤ 3 + 2 * H + H * H := by linarith
  have hdd' : d ^ 2 ≤ H * H := by rw [sq]; exact hHSqMul
  have hDegMulLe := mul_le_mul hdd' hF (by positivity) (mul_nonneg H0 H0)
  have h1 : 1 ≤ H ^ 5 := one_le_pow₀ hOneLeH
  have h2 : H ≤ H ^ 5 := by simpa using pow_le_pow_right₀ hOneLeH (show 1 ≤ 5 by norm_num)
  have h3 : H ^ 2 ≤ H ^ 5 := pow_le_pow_right₀ hOneLeH (by norm_num)
  have h4 : H ^ 3 ≤ H ^ 5 := pow_le_pow_right₀ hOneLeH (by norm_num)
  have h5 : H ^ 4 ≤ H ^ 5 := pow_le_pow_right₀ hOneLeH (by norm_num)
  refine ⟨by linarith, by linarith, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcU]; linarith
  · rw [hcg]; linarith
  · rw [hcMu, hcg, sq]; linarith
  · rw [hcM, sq]; linarith
  · rw [hcF]; linarith

set_option maxHeartbeats 400000 in
theorem exists_bounded_norm_linear_combination (hH : HouseBoundsStatement) (hP : IdealLogApproximation) (hCD : SmallHeightExistence)
    {ζ φ : Type} [Fintype ζ] [Fintype φ] (d A N : ℕ) (C shiftConst H : ℝ)
    (hIntegralApproximation : ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (x : 𝓞 F) (m : ℤ),
      m ≠ 0 → ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧ logHouse y ≤ integerLogHeight m + shiftConst * onePlusLogAbsDiscriminant F)
    (hOneLeH : 1 ≤ H) (hdLeH : (d : ℝ) ≤ H) (hCardZetaLe : (card ζ : ℝ) ≤ H) (hCardPhiLe : (card φ : ℝ) ≤ H)
    (hALeH : (A : ℝ) ≤ H) (hCLeH : C ≤ H) (hAbsCoeffLe : |shiftConst| ≤ H) (hN : 1000 * H ^ 5 ≤ N) :
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (J : ℝ) (z : φ → ζ → F) (β : φ → F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ),
    onePlusLogAbsDiscriminant F ≤ J → (∀ f i, ht (z f i) ≤ C * J) → (∀ f, β f ≠ 0 ∧ ht (β f) ≤ C * J) →
    (∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1) → (∀ (v : InfinitePlace F) i, v (z (a v) i) ≤ 1) →
    ∃ (n : φ → Bool → 𝓞 F) (w : φ → Bool → ζ → 𝓞 F) (y g : φ → 𝓞 F) (U M μ : 𝓞 F) (ν ν' : ℝ),
      (∀ f s, n f s ≠ 0 ∧ logHouse (n f s) ≤ ν ∧
        ∀ i, (w f s i : F) = n f s * z f i ∧ logHouse (w f s i) ≤ ν) ∧
      (∀ f, logHouse (y f) ≤ ν' ∧ logHouse (g f) ≤ N * J) ∧ ν ≤ N * J ∧ ν' ≤ N * J ∧ U ≠ 0 ∧
      logHouse U ≤ N * J ∧ M ≠ 0 ∧ logHouse M ≤ N * onePlusLogAbsDiscriminant F ∧ logHouse μ ≤ N * J ∧
      ∑ f, (y f : F) * n f true ^ A / β f ≠ 0 ∧
      (M : F) * ∑ f, (y f : F) * n f true ^ A / β f =
        U * (∑ f, (g f : F) * n f false ^ A / β f + μ * ∑ f, (y f : F) * n f true ^ A / β f) ∧
      d * (ν' + A * ν) + negativeLocalLogSum β a b ≤ integerLogHeight (Algebra.norm ℤ U) + N * onePlusLogAbsDiscriminant F := by
  classical
  obtain ⟨k, hk⟩ : ∃ x : ℝ, x = Fintype.card ζ := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ x : ℝ, x = Fintype.card φ := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ x : ℝ, x = max C 0 := ⟨_, rfl⟩
  obtain ⟨coefU, hcTotal⟩ : ∃ x : ℝ, x = d * c + d * k * c + 2 * d := ⟨_, rfl⟩
  obtain ⟨constC5, hcAux10⟩ : ∃ x : ℝ, x = 6 * d + 4 * A * d + 2 * d * c + 2 * p := ⟨_, rfl⟩
  obtain ⟨coeffBound10, hcHeight2⟩ : ∃ x : ℝ, x = d * p * c + p + constC5 + A * coefU + d * c := ⟨_, rfl⟩
  obtain ⟨upperConst, hcU⟩ : ∃ x : ℝ, x = coeffBound10 + 2 * d := ⟨_, rfl⟩
  obtain ⟨cg, hcg⟩ : ∃ x : ℝ, x = d * coeffBound10 + |shiftConst| := ⟨_, rfl⟩
  obtain ⟨cMu, hcMu⟩ : ∃ x : ℝ, x = 2 * d ^ 2 + 2 * d + cg + (1 + p) := ⟨_, rfl⟩
  obtain ⟨cM2, hcM⟩ : ∃ x : ℝ, x = 2 * d ^ 2 := ⟨_, rfl⟩
  obtain ⟨cF, hcF⟩ : ∃ x : ℝ, x = 2 * d ^ 2 * (3 + 2 * A + A * p) + d := ⟨_, rfl⟩
  have hHNonneg : 0 ≤ H := by linarith
  obtain ⟨hNuLe, hParamCond, hFStep, hNLe, hMuBound2, hNM, hNF⟩ := auxiliary_constants_le_bound (Nat.cast_nonneg d)
    (by rw [hk]; positivity) (by rw [hp]; positivity) (by rw [hc]; exact le_max_right _ _)
    (Nat.cast_nonneg A) hOneLeH hdLeH (hk ▸ hCardZetaLe) (hp ▸ hCardPhiLe) (by rw [hc]; exact max_le hCLeH hHNonneg) hALeH hAbsCoeffLe
    hN hcTotal hcAux10 hcHeight2 hcU hcg hcMu hcM hcF
  clear hOneLeH hCardZetaLe hCardPhiLe hALeH hCLeH hAbsCoeffLe hN hHNonneg
  intro F _ _ hd J z β a b hBound hz hβ hzb hza
  subst hd
  have hOneLeFinrank : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hDegPos : (0 : ℝ) < finrank ℚ F := by linarith
  have hOneLeLD : 1 ≤ onePlusLogAbsDiscriminant F := (hH F).1
  have hJ1 : 1 ≤ J := hOneLeLD.trans hBound
  have hJNonneg : 0 ≤ J := by linarith
  have hc0 : 0 ≤ c := by rw [hc]; exact le_max_right _ _
  have hCLeMax : C ≤ c := by rw [hc]; exact le_max_left _ _
  have hkNonneg2 : 0 ≤ k := by rw [hk]; positivity
  obtain ⟨v₀⟩ : Nonempty (InfinitePlace F) := inferInstance
  have : Nonempty φ := ⟨a v₀⟩
  have hp1 : 1 ≤ p := by rw [hp]; exact_mod_cast Fintype.card_pos
  have hANonneg15 : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  obtain ⟨δ, hδ⟩ : ∃ x : ℝ, x = 2 * finrank ℚ F * onePlusLogAbsDiscriminant F := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ x : ℝ, x = finrank ℚ F * c * J := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ x : ℝ, x = B + finrank ℚ F * k * c * J := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ x : ℝ, x = 2 * δ + 2 * A * δ + 2 * B + Real.log (2 * Fintype.card φ) :=
    ⟨_, rfl⟩
  have hDeltaNonneg : 0 ≤ δ := by rw [hδ]; exact mul_nonneg (by positivity) (by linarith)
  have hDeltaLe : δ ≤ 2 * finrank ℚ F * J := by
    rw [hδ]; exact mul_le_mul_of_nonneg_left hBound (by positivity)
  have hB0 : 0 ≤ B := by rw [hB]; exact mul_nonneg (mul_nonneg (by positivity) hc0) hJNonneg
  have hSubBNonneg : 0 ≤ T - B := by rw [hT]; ring_nf; positivity
  have hLogTwoCardNonneg : 0 ≤ Real.log (2 * Fintype.card φ) := Real.log_nonneg (by rw [← hp]; linarith)
  have hLogTwoCardLe : Real.log (2 * Fintype.card φ) ≤ 2 * p * J := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * Fintype.card φ by rw [← hp]; linarith)
    rw [← hp] at h ⊢
    have := mul_le_mul_of_nonneg_left hJ1 (by linarith : (0 : ℝ) ≤ 2 * p)
    linarith
  have hYNonneg : 0 ≤ Y := by rw [hY]; positivity
  have hPlaceBoundsOfHeight : ∀ x : F, ht x ≤ c * J → ∀ v : InfinitePlace F, v x ≤ Real.exp B ∧ v x⁻¹ ≤ Real.exp B :=
    fun x hx v => by
      have h1 : (finrank ℚ F : ℝ) * ht x ≤ B := by
        rw [hB, mul_assoc]; exact mul_le_mul_of_nonneg_left hx (by positivity)
      exact ⟨(place_le_exp_height v x).trans (Real.exp_le_exp.mpr h1),
        (place_inv_le_exp_height v x).trans (Real.exp_le_exp.mpr h1)⟩
  have hBetaHeightLe : ∀ f, ht (β f) ≤ c * J := fun f => (hβ f).2.trans (mul_le_mul_of_nonneg_right hCLeMax hJNonneg)
  have hZHeightLe : ∀ f i, ht (z f i) ≤ c * J := fun f i =>
    (hz f i).trans (mul_le_mul_of_nonneg_right hCLeMax hJNonneg)
  have hBetaPlaceLe : ∀ (v : InfinitePlace F) f, v (β f) ≤ Real.exp B := fun v f => (hPlaceBoundsOfHeight _ (hBetaHeightLe f) v).1
  have hInvBetaPlaceLe : ∀ (v : InfinitePlace F) f, v (β f)⁻¹ ≤ Real.exp B := fun v f => (hPlaceBoundsOfHeight _ (hBetaHeightLe f) v).2
  have hZPlaceLe : ∀ (v : InfinitePlace F) f i, v (z f i) ≤ Real.exp B := fun v f i =>
    (hPlaceBoundsOfHeight _ (hZHeightLe f i) v).1
  have hSumZHeightLe : ∀ f, ∑ i, ht (z f i) ≤ k * (c * J) := fun f => by
    calc ∑ i, ht (z f i) ≤ ∑ _i : ζ, c * J := Finset.sum_le_sum fun i _ => hZHeightLe f i
      _ = k * (c * J) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hk]
  obtain ⟨E, hBetaOne, hENonneg, hLogE, hYEq⟩ := hCD F φ (fun f => (β f)⁻¹)
  have hEF : (E : F) ≠ 0 := by exact_mod_cast hENonneg.ne'
  have hHeightInv : ∀ x : F, ht x⁻¹ = ht x := fun x => by unfold ht; rw [logHeight₁_inv]
  have hLogELe : Real.log E ≤ finrank ℚ F * (p * (c * J)) := by
    refine hLogE.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    calc ∑ f, ht (β f)⁻¹ ≤ ∑ _f : φ, c * J :=
          Finset.sum_le_sum fun f _ => by rw [hHeightInv]; exact hBetaHeightLe f
      _ = p * (c * J) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hp]
  have hLogENonneg : 0 ≤ Real.log E := Real.log_nonneg (by exact_mod_cast hENonneg)
  choose I hI0 hISpec3 hIm using fun f => exists_denominator_ideal hH hCD (z f)
  have hOneLeNorm : ∀ f, (1 : ℝ) ≤ Ideal.absNorm (I f) := fun f => by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact hI0 f)
  have hLogAbsNormILe : ∀ f, Real.log (Ideal.absNorm (I f)) ≤ finrank ℚ F * (finrank ℚ F * k * c * J) :=
    fun f => by
      calc _ ≤ (finrank ℚ F : ℝ) ^ 2 * ∑ i, ht (z f i) := hISpec3 f
        _ ≤ (finrank ℚ F : ℝ) ^ 2 * (k * (c * J)) :=
            mul_le_mul_of_nonneg_left (hSumZHeightLe f) (by positivity)
        _ = _ := by ring
  have hAvgLogAbsNormILe : ∀ f, Real.log (Ideal.absNorm (I f)) / finrank ℚ F ≤ T - B := fun f => by
    rw [div_le_iff₀ hDegPos, hT]; linarith [hLogAbsNormILe f]
  choose n' hNPrimeMem2 hNPrimeNeZero hNPrimePlaceBounds using fun f => exists_small_ideal_element hP (I f) (hI0 f)
    (fun _ => Real.log (Ideal.absNorm (I f)) / finrank ℚ F)
    (le_of_eq (by rw [sum_infinite_mult_mul]; field_simp))
  choose m hm0 hm hmN using fun f => hIm f (n' f) (hNPrimeMem2 f)
  choose n hnI hnLower4 hnb using fun f => exists_small_ideal_element hP (I f) (hI0 f)
    (fun v => if a v = f then T else T - B) (by
      calc Real.log (Ideal.absNorm (I f)) ≤ finrank ℚ F * (finrank ℚ F * k * c * J) := hLogAbsNormILe f
        _ = ∑ v : InfinitePlace F, (v.mult : ℝ) * (T - B) := by rw [sum_infinite_mult_mul, hT]; ring
        _ ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * (if a v = f then T else T - B) :=
          Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (by split_ifs <;> linarith)
            (Nat.cast_nonneg _))
  choose mt hMtAux hmt hMtN using fun f => hIm f (n f) (hnI f)
  choose y hyI hy0 hyb using fun f => exists_small_ideal_element hP (⊤ : Ideal (𝓞 F)) top_ne_bot
    (fun v => if a v = f then Y else 0) (by
      rw [Ideal.absNorm_top, Nat.cast_one, Real.log_one]
      exact Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) (by split_ifs <;> linarith))
  have hNSelectedLower : ∀ v : InfinitePlace F, Real.exp (T - δ) ≤ v (n (a v) : F) := fun v => by
    have h := (hnb (a v) v).1; rw [← hδ] at h; simpa using h
  have hNUpper : ∀ (v : InfinitePlace F) f, v (n f : F) ≤ Real.exp (T + δ) := fun v f => by
    have h := (hnb f v).2; rw [← hδ] at h
    refine h.trans (Real.exp_le_exp.mpr ?_)
    split_ifs <;> linarith
  have hNOffSelectedUpper : ∀ (v : InfinitePlace F) f, a v ≠ f → v (n f : F) ≤ Real.exp (T - B + δ) :=
      fun v f hf => by
    have h := (hnb f v).2; rw [← hδ] at h; simpa [hf] using h
  have hYSelectedLower : ∀ v : InfinitePlace F, Real.exp (Y - δ) ≤ v (y (a v) : F) := fun v => by
    have h := (hyb (a v) v).1; rw [← hδ] at h; simpa using h
  have hYUpper : ∀ (v : InfinitePlace F) f, v (y f : F) ≤ Real.exp (Y + δ) := fun v f => by
    have h := (hyb f v).2; rw [← hδ] at h
    refine h.trans (Real.exp_le_exp.mpr ?_)
    split_ifs <;> linarith
  have hYOffSelectedUpper : ∀ (v : InfinitePlace F) f, f ≠ a v → v (y f : F) ≤ Real.exp δ := fun v f hf => by
    have h := (hyb f v).2; rw [← hδ] at h; simpa [Ne.symm hf] using h
  have hNPrimeUpper : ∀ (v : InfinitePlace F) f, v (n' f : F) ≤ Real.exp (T - B + δ) := fun v f => by
    have h := (hNPrimePlaceBounds f v).2; rw [← hδ] at h
    refine h.trans (Real.exp_le_exp.mpr ?_)
    linarith [hAvgLogAbsNormILe f]
  obtain ⟨Θ, hΘ⟩ : ∃ x : F, x = ∑ f, (y f : F) * (n f : F) ^ A / β f := ⟨_, rfl⟩
  have hThetaPosAndLogLower : ∀ v : InfinitePlace F, 0 < v Θ ∧
      Y - δ + A * (T - δ) - Real.log 2 ≤ Real.log (v Θ) + Real.log (v (β (a v))) := fun v => by
    rw [hΘ]
    exact place_sum_lower_bound A (fun f => (y f : F)) (fun f => (n f : F)) β v (a v) Y T δ B
      (fun f => (hβ f).1)
      (hYSelectedLower v) (hNSelectedLower v) (fun f hf => hYOffSelectedUpper v f hf) (hNUpper v) (fun f => hBetaPlaceLe v f)
      (fun f => hInvBetaPlaceLe v f) hY
  have hThetaNeZero : Θ ≠ 0 := fun h => by
    have h1 := (hThetaPosAndLogLower v₀).1; rw [h, map_zero] at h1; exact lt_irrefl _ h1
  have hp0 : (0 : ℝ) < p := by linarith
  have hThetaUpper : ∀ v : InfinitePlace F,
      v Θ ≤ Real.exp (Real.log p + (Y + δ) + A * (T + δ) + B) := fun v => by
    rw [hΘ]
    calc v (∑ f, (y f : F) * (n f : F) ^ A / β f) ≤ ∑ f, v ((y f : F) * (n f : F) ^ A / β f) :=
          v.1.sum_le _ _
      _ ≤ ∑ _f : φ, Real.exp (Y + δ) * Real.exp (T + δ) ^ A * Real.exp B :=
          Finset.sum_le_sum fun f _ => by
          rw [map_div₀, map_mul, map_pow, div_eq_mul_inv, ← map_inv₀]
          exact mul_le_mul (mul_le_mul (hYUpper v f) (pow_le_pow_left₀ (apply_nonneg _ _) (hNUpper v f) A)
            (pow_nonneg (apply_nonneg _ _) _) (Real.exp_pos _).le) (hInvBetaPlaceLe v f) (apply_nonneg _ _)
            (by positivity)
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hp]
          simp only [Real.exp_add, Real.exp_log hp0, Real.exp_nat_mul]
          ring
  have hThetaLower : ∀ v : InfinitePlace F,
      Real.exp (Y - δ + A * (T - δ) - Real.log 2 - B) ≤ v Θ := fun v => by
    have h := (hThetaPosAndLogLower v).2
    have h2 : Real.log (v (β (a v))) ≤ B := by
      rw [Real.log_le_iff_le_exp (InfinitePlace.pos_iff.mpr (hβ (a v)).1)]; exact hBetaPlaceLe v (a v)
    rw [← Real.exp_log (hThetaPosAndLogLower v).1]
    exact Real.exp_le_exp.mpr (by linarith)
  have hBetaOneCast : ∀ f, (hBetaOne f : F) = E * (β f)⁻¹ := fun f => (hYEq f).1
  obtain ⟨L₀, hLZeroDef⟩ : ∃ x : 𝓞 F, x = ∑ f, y f * n f ^ A * hBetaOne f := ⟨_, rfl⟩
  have hLZeroCast : (L₀ : F) = E * Θ := by
    rw [hLZeroDef, hΘ, Finset.mul_sum]; push_cast
    refine Finset.sum_congr rfl fun f _ => ?_
    linear_combination (y f : F) * (n f : F) ^ A * hBetaOneCast f
  obtain ⟨lFamily, hLFamilyDef⟩ : ∃ x : φ → 𝓞 F, x = fun f => n' f ^ A * hBetaOne f := ⟨_, rfl⟩
  have hLFamilyCast : ∀ f, (lFamily f : F) = E * (n' f : F) ^ A / β f := fun f => by
    rw [hLFamilyDef]; push_cast
    linear_combination (n' f : F) ^ A * hBetaOneCast f
  have hLZeroCastNeZero : (L₀ : F) ≠ 0 := by rw [hLZeroCast]; exact mul_ne_zero hEF hThetaNeZero
  have hLZeroNeZero : L₀ ≠ 0 := fun h => hLZeroCastNeZero (by rw [h]; simp)
  obtain ⟨idealU, hIdealUNeZero, hIdealUProp, hIdealURelation⟩ := exists_coprime_ideal L₀ lFamily hLZeroNeZero
  have hOneLeAbsNormU : (1 : ℝ) ≤ Ideal.absNorm idealU := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact hIdealUNeZero)
  obtain ⟨avgLogNormU, htU⟩ : ∃ x : ℝ, x = Real.log (Ideal.absNorm idealU) / finrank ℚ F := ⟨_, rfl⟩
  have hRankMulAvgLogNormU : (finrank ℚ F : ℝ) * avgLogNormU = Real.log (Ideal.absNorm idealU) := by rw [htU]; field_simp
  have hAvgLogNormUNonneg : 0 ≤ avgLogNormU := by rw [htU]; exact div_nonneg (Real.log_nonneg hOneLeAbsNormU) hDegPos.le
  obtain ⟨U, hUMem, hUNeZero, hUApprox⟩ := exists_small_ideal_element hP idealU hIdealUNeZero (fun _ => avgLogNormU)
    (le_of_eq (by rw [sum_infinite_mult_mul, hRankMulAvgLogNormU]))
  obtain ⟨M, g, μ, hMPos, hMN, hrel⟩ := hIdealURelation U hUMem hUNeZero
  have hUUpper : ∀ v : InfinitePlace F, v (U : F) ≤ Real.exp (avgLogNormU + δ) := fun v => by
    have h := (hUApprox v).2; rw [← hδ] at h; exact h
  have hULower : ∀ v : InfinitePlace F, Real.exp (avgLogNormU - δ) ≤ v (U : F) := fun v => by
    have h := (hUApprox v).1; rw [← hδ] at h; exact h
  have hUCastNeZero : (U : F) ≠ 0 := by exact_mod_cast hUNeZero
  have hUPlacePos : ∀ v : InfinitePlace F, 0 < v (U : F) := fun v => InfinitePlace.pos_iff.mpr hUCastNeZero
  have hNormBounds := log_norm_eq_sum hH hUNeZero
  have hLogNormLower : Real.log (Ideal.absNorm idealU) - finrank ℚ F * δ ≤ integerLogHeight (Algebra.norm ℤ U) := by
    rw [hNormBounds]
    calc Real.log (Ideal.absNorm idealU) - finrank ℚ F * δ =
          ∑ v : InfinitePlace F, (v.mult : ℝ) * (avgLogNormU - δ) := by
          rw [sum_infinite_mult_mul, mul_sub, hRankMulAvgLogNormU]
      _ ≤ _ := Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
          ((Real.le_log_iff_exp_le (hUPlacePos v)).mpr (hULower v)) (Nat.cast_nonneg _)
  have hLogNormUpper : integerLogHeight (Algebra.norm ℤ U) ≤ Real.log (Ideal.absNorm idealU) + finrank ℚ F * δ := by
    rw [hNormBounds]
    calc _ ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * (avgLogNormU + δ) := Finset.sum_le_sum fun v _ =>
          mul_le_mul_of_nonneg_left ((Real.log_le_iff_le_exp (hUPlacePos v)).mpr (hUUpper v))
            (Nat.cast_nonneg _)
      _ = _ := by rw [sum_infinite_mult_mul, mul_add, hRankMulAvgLogNormU]
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hMPos
  have hHeightNat : ∀ q : ℕ, 0 < q → integerLogHeight (q : ℤ) = Real.log q := fun q hq => by
    unfold integerLogHeight
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), max_eq_right (by exact_mod_cast hq)]
  have hLogMLe : Real.log M ≤ finrank ℚ F * δ := by
    have h1 : Real.log M + Real.log (Ideal.absNorm idealU) = integerLogHeight (Algebra.norm ℤ U) := by
      rw [← Real.log_mul (by linarith) (by linarith), ← log_abs_norm_span_singleton hUNeZero]
      congr 1; exact_mod_cast hMN
    linarith
  have hLogHouseM : logHouse (M : 𝓞 F) = Real.log M := by
    rw [← Int.cast_natCast, logHouse_intCast hH, hHeightNat M hMPos]
  obtain ⟨m', hm'⟩ : ∃ x : ℤ, x = (Ideal.absNorm (Ideal.span {L₀}) : ℤ) := ⟨_, rfl⟩
  have hLZeroAbsNormNeZero : Ideal.absNorm (Ideal.span {L₀}) ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]; exact hLZeroNeZero
  have hMPrimeNeZero : m' ≠ 0 := by rw [hm']; exact_mod_cast hLZeroAbsNormNeZero
  choose g' hGPrimeExists hgSpec14 using fun f => hIntegralApproximation F rfl (g f) m' hMPrimeNeZero
  choose gCoeff hKLe using hGPrimeExists
  obtain ⟨lZeroQuotient, hMPrimeFactor⟩ : L₀ ∣ (m' : 𝓞 F) := by
    rw [hm', Int.cast_natCast]; exact Ideal.mem_span_singleton.mp (Ideal.absNorm_mem _)
  obtain ⟨μ', hμ'⟩ : ∃ x : 𝓞 F, x = μ + lZeroQuotient * ∑ f, gCoeff f * lFamily f := ⟨_, rfl⟩
  have hMLZeroRelation : (M : 𝓞 F) * L₀ = U * (∑ f, g' f * lFamily f + μ' * L₀) := by
    have hsum : ∑ f, g f * lFamily f = ∑ f, g' f * lFamily f + (m' : 𝓞 F) * ∑ f, gCoeff f * lFamily f := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun f _ => ?_
      linear_combination lFamily f * hKLe f
    rw [hμ']
    linear_combination hrel + U * hsum + U * (∑ f, gCoeff f * lFamily f) * hMPrimeFactor
  have hMLZeroCastRelation : (M : F) * L₀ = U * (∑ f, (g' f : F) * lFamily f + μ' * L₀) := by exact_mod_cast hMLZeroRelation
  have hLogPLeMulJ : Real.log p ≤ p * J := by
    have h := Real.log_le_sub_one_of_pos hp0
    have := mul_le_mul_of_nonneg_left hJ1 hp0.le
    linarith
  have hTAddDeltaNonneg : 0 ≤ T + δ := by linarith
  have hYAddDeltaNonneg : 0 ≤ Y + δ := by linarith
  have hAMulDeltaLe : (A : ℝ) * δ ≤ A * (2 * finrank ℚ F * J) := mul_le_mul_of_nonneg_left hDeltaLe hANonneg15
  have hTAddDeltaLe : T + δ ≤ coefU * J := by rw [hcTotal, hT, hB]; linarith [hDeltaLe]
  have hYAddDeltaLe : Y + δ ≤ constC5 * J := by rw [hcAux10, hY, hB]; linarith [hDeltaLe, hAMulDeltaLe, hLogTwoCardLe]
  obtain ⟨lZeroHeightBound, hLZeroHeightBoundDef⟩ :
      ∃ x : ℝ, x = Real.log E + (Real.log p + (Y + δ) + A * (T + δ) + B) := ⟨_, rfl⟩
  have hLZeroHeightBoundLe : lZeroHeightBound ≤ coeffBound10 * J := by
    have h1 : (A : ℝ) * (T + δ) ≤ A * (coefU * J) := mul_le_mul_of_nonneg_left hTAddDeltaLe hANonneg15
    rw [hLZeroHeightBoundDef, hcHeight2]; linarith [hLogELe, hLogPLeMulJ, hYAddDeltaLe, h1, hB]
  have hLZeroHeightBoundNonneg : 0 ≤ lZeroHeightBound := by
    have := mul_nonneg hANonneg15 hTAddDeltaNonneg; rw [hLZeroHeightBoundDef]; linarith [Real.log_nonneg hp1]
  have hEPlaceUpper : ∀ v : InfinitePlace F, v (E : F) ≤ Real.exp (Real.log E) := fun v => by
    have h := infinite_place_le_exp_log_house4 hH v ((E : ℤ) : 𝓞 F)
    rw [logHouse_intCast hH, hHeightNat E hENonneg] at h
    simpa using h
  have hLogHouseL : logHouse L₀ ≤ lZeroHeightBound := logHouse_le_of_forall_le hH L₀ hLZeroHeightBoundNonneg fun v => by
    rw [hLZeroCast, map_mul, hLZeroHeightBoundDef, Real.exp_add]
    exact mul_le_mul (hEPlaceUpper v) (hThetaUpper v) (apply_nonneg _ _) (Real.exp_pos _).le
  have hLogLZeroAbsNormLe : Real.log (Ideal.absNorm (Ideal.span {L₀})) ≤ finrank ℚ F * lZeroHeightBound := by
    rw [log_abs_norm_span_singleton hLZeroNeZero]
    exact (integer_log_height_norm_le hH L₀).trans (mul_le_mul_of_nonneg_left hLogHouseL hDegPos.le)
  have hAvgLogNormULe : avgLogNormU ≤ lZeroHeightBound := by
    have h1 : Ideal.absNorm idealU ≤ Ideal.absNorm (Ideal.span {L₀}) :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hLZeroAbsNormNeZero)
        ⟨Ideal.absNorm (Ideal.span (Set.range fun o : Option φ => Option.elim o L₀ lFamily)),
          by rw [← hIdealUProp, mul_comm]⟩
    have h2 : Real.log (Ideal.absNorm idealU) ≤ Real.log (Ideal.absNorm (Ideal.span {L₀})) :=
      Real.log_le_log (by linarith) (by exact_mod_cast h1)
    rw [htU, div_le_iff₀ hDegPos]; linarith
  have hLogHouseU : logHouse U ≤ upperConst * J := by
    have h := logHouse_le_of_forall_le hH U (by linarith : 0 ≤ lZeroHeightBound + δ) fun v =>
      (hUUpper v).trans (Real.exp_le_exp.mpr (by linarith))
    rw [hcU]; linarith [hLZeroHeightBoundLe, hDeltaLe]
  have hHeightSpan : integerLogHeight m' = Real.log (Ideal.absNorm (Ideal.span {L₀})) := by
    rw [hm']; exact hHeightNat _ (Nat.pos_of_ne_zero hLZeroAbsNormNeZero)
  have hLogHouseG : ∀ f, logHouse (g' f) ≤ cg * J := fun f => by
    have h1 := hgSpec14 f
    have h2 : shiftConst * onePlusLogAbsDiscriminant F ≤ |shiftConst| * J :=
      (mul_le_mul_of_nonneg_right (le_abs_self shiftConst) (by linarith)).trans
      (mul_le_mul_of_nonneg_left hBound (abs_nonneg _))
    have h3 : (finrank ℚ F : ℝ) * lZeroHeightBound ≤ finrank ℚ F * (coeffBound10 * J) :=
      mul_le_mul_of_nonneg_left hLZeroHeightBoundLe hDegPos.le
    rw [hHeightSpan] at h1; rw [hcg]; linarith [hLogLZeroAbsNormLe]
  have hCgJNonneg : 0 ≤ cg * J := (log_house_nonneg hH (g' (a v₀))).trans (hLogHouseG (a v₀))
  have hLRatioLeOne : ∀ (v : InfinitePlace F) f, v ((lFamily f : F) / L₀) ≤ 1 := fun v f => by
    have hBetaAtF := (hβ f).1
    rw [hLFamilyCast, hLZeroCast]
    have e : E * (n' f : F) ^ A / β f / (E * Θ) = (n' f : F) ^ A * (β f)⁻¹ * Θ⁻¹ := by field_simp
    rw [e, map_mul, map_mul, map_pow, map_inv₀, map_inv₀]
    have h1 : v (n' f : F) ^ A ≤ Real.exp (A * (T - B + δ)) := by
      rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (apply_nonneg _ _) (hNPrimeUpper v f) A
    have h2 : (v (β f))⁻¹ ≤ Real.exp B := by rw [← map_inv₀]; exact hInvBetaPlaceLe v f
    have h3 : (v Θ)⁻¹ ≤ Real.exp (-(Y - δ + A * (T - δ) - Real.log 2 - B)) := by
      rw [Real.exp_neg]; exact inv_anti₀ (Real.exp_pos _) (hThetaLower v)
    have h4 : A * (T - B + δ) + B + -(Y - δ + A * (T - δ) - Real.log 2 - B) ≤ 0 := by
      have hLogTwoLeLogTwiceCard : Real.log 2 ≤ Real.log (2 * Fintype.card φ) :=
        Real.log_le_log two_pos (by rw [← hp]; linarith)
      have hAB : 0 ≤ (A : ℝ) * B := mul_nonneg hANonneg15 hB0
      rw [hY]; linarith
    calc v (n' f : F) ^ A * (v (β f))⁻¹ * (v Θ)⁻¹ ≤
          Real.exp (A * (T - B + δ)) * Real.exp B *
            Real.exp (-(Y - δ + A * (T - δ) - Real.log 2 - B)) := by
          gcongr
      _ = Real.exp (A * (T - B + δ) + B + -(Y - δ + A * (T - δ) - Real.log 2 - B)) := by
          rw [Real.exp_add, Real.exp_add]
      _ ≤ 1 := by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr h4
  have hMuPrimeCastEq : (μ' : F) = (M : F) / U - ∑ f, (g' f : F) * ((lFamily f : F) / L₀) := by
    have e : ∑ f, (g' f : F) * ((lFamily f : F) / L₀) = (∑ f, (g' f : F) * lFamily f) / L₀ := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun f _ => (mul_div_assoc _ _ _).symm
    rw [e]; field_simp; linear_combination -hMLZeroCastRelation
  have hMPlaceUpper : ∀ v : InfinitePlace F, v (M : F) ≤ Real.exp (finrank ℚ F * δ) := fun v => by
    have h := infinite_place_le_exp_log_house4 hH v (M : 𝓞 F)
    rw [hLogHouseM] at h
    have h' : v (M : F) ≤ Real.exp (Real.log M) := by simpa using h
    exact h'.trans (Real.exp_le_exp.mpr hLogMLe)
  have hMuBoundExpand : (2 * (finrank ℚ F : ℝ) ^ 2 + 2 * finrank ℚ F) * J + cg * J + (1 + p) * J =
      cMu * J := by
    rw [hcMu]; ring
  have hMuPrimePlaceUpper : ∀ v : InfinitePlace F, v (μ' : F) ≤ Real.exp (cMu * J) := fun v => by
    rw [hMuPrimeCastEq]
    have hsub : v ((M : F) / U - ∑ f, (g' f : F) * ((lFamily f : F) / L₀)) ≤
        v ((M : F) / U) + v (∑ f, (g' f : F) * ((lFamily f : F) / L₀)) := by
      calc v ((M : F) / U - ∑ f, (g' f : F) * ((lFamily f : F) / L₀)) =
            v.1 ((M : F) / U + -∑ f, (g' f : F) * ((lFamily f : F) / L₀)) := by
            rw [InfinitePlace.coe_apply, sub_eq_add_neg]
        _ ≤ v.1 ((M : F) / U) + v.1 (-∑ f, (g' f : F) * ((lFamily f : F) / L₀)) := v.1.add_le _ _
        _ = _ := by rw [AbsoluteValue.map_neg]; rfl
    have hMU : v ((M : F) / U) ≤ Real.exp (finrank ℚ F * δ + δ) := by
      rw [map_div₀, div_eq_mul_inv, Real.exp_add]
      have h1 : (v (U : F))⁻¹ ≤ Real.exp δ := by
        calc (v (U : F))⁻¹ ≤ (Real.exp (avgLogNormU - δ))⁻¹ := inv_anti₀ (Real.exp_pos _) (hULower v)
          _ = Real.exp (δ - avgLogNormU) := by rw [← Real.exp_neg]; congr 1; ring
          _ ≤ Real.exp δ := Real.exp_le_exp.mpr (by linarith)
      exact mul_le_mul (hMPlaceUpper v) h1 (inv_nonneg.mpr (apply_nonneg _ _)) (Real.exp_pos _).le
    have hS : v (∑ f, (g' f : F) * ((lFamily f : F) / L₀)) ≤ p * Real.exp (cg * J) := by
      calc v (∑ f, (g' f : F) * ((lFamily f : F) / L₀)) ≤ ∑ f, v ((g' f : F) * ((lFamily f : F) / L₀)) :=
            v.1.sum_le _ _
        _ ≤ ∑ _f : φ, Real.exp (cg * J) := Finset.sum_le_sum fun f _ => by
            rw [map_mul]
            calc v (g' f : F) * v ((lFamily f : F) / L₀) ≤ Real.exp (cg * J) * 1 :=
                  mul_le_mul ((infinite_place_le_exp_log_house4 hH v (g' f)).trans (Real.exp_le_exp.mpr (hLogHouseG f)))
                    (hLRatioLeOne v f) (apply_nonneg _ _) (Real.exp_pos _).le
              _ = _ := mul_one _
        _ = p * Real.exp (cg * J) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hp]
    have hCoeffNonneg : 0 ≤ (2 * (finrank ℚ F : ℝ) ^ 2 + 2 * finrank ℚ F) * J := by positivity
    have ha : (finrank ℚ F : ℝ) * δ + δ ≤ (2 * (finrank ℚ F : ℝ) ^ 2 + 2 * finrank ℚ F) * J := by
      have := mul_le_mul_of_nonneg_left hDeltaLe hDegPos.le; linarith
    have e1 : Real.exp (finrank ℚ F * δ + δ) ≤
        Real.exp ((2 * (finrank ℚ F : ℝ) ^ 2 + 2 * finrank ℚ F) * J + cg * J) :=
      Real.exp_le_exp.mpr (by linarith)
    have e2 : Real.exp (cg * J) ≤
        Real.exp ((2 * (finrank ℚ F : ℝ) ^ 2 + 2 * finrank ℚ F) * J + cg * J) :=
      Real.exp_le_exp.mpr (by linarith)
    have hMulLe := mul_le_mul_of_nonneg_left e2 hp0.le
    have hp' : 1 + p ≤ Real.exp ((1 + p) * J) :=
      (by linarith [Real.add_one_le_exp p] : 1 + p ≤ Real.exp p).trans (Real.exp_le_exp.mpr (by
        have := mul_le_mul_of_nonneg_left hJ1 (by linarith : (0 : ℝ) ≤ 1 + p); linarith))
    calc _ ≤ v ((M : F) / U) + v (∑ f, (g' f : F) * ((lFamily f : F) / L₀)) := hsub
      _ ≤ Real.exp (finrank ℚ F * δ + δ) + p * Real.exp (cg * J) := add_le_add hMU hS
      _ ≤ (1 + p) * Real.exp ((2 * (finrank ℚ F : ℝ) ^ 2 + 2 * finrank ℚ F) * J + cg * J) := by
          linarith
      _ ≤ Real.exp ((1 + p) * J) *
            Real.exp ((2 * (finrank ℚ F : ℝ) ^ 2 + 2 * finrank ℚ F) * J + cg * J) :=
          mul_le_mul_of_nonneg_right hp' (Real.exp_pos _).le
      _ = Real.exp (cMu * J) := by rw [← Real.exp_add, ← hMuBoundExpand]; congr 1; ring
  have hMuBoundMulJNonneg : 0 ≤ cMu * J := by
    rw [← hMuBoundExpand]
    have : 0 ≤ (2 * (finrank ℚ F : ℝ) ^ 2 + 2 * finrank ℚ F) * J := by positivity
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + p) hJNonneg
    linarith
  have hLogSpanRangeNormLe : ∀ f, Real.log (Ideal.absNorm (Ideal.span (Set.range (m f)))) ≤
      finrank ℚ F * δ := fun f => by
    have hNPrimeCastNeZero : (n' f : F) ≠ 0 := by exact_mod_cast hNPrimeNeZero f
    have hNPrimeAbsNormNeZero : Ideal.absNorm (Ideal.span {n' f}) ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]; exact hNPrimeNeZero f
    have hSpanRangeAbsNormNeZero : Ideal.absNorm (Ideal.span (Set.range (m f))) ≠ 0 := fun h =>
      hNPrimeAbsNormNeZero (by rw [← hmN f, h, zero_mul])
    have hAbsNormINeZero : Ideal.absNorm (I f) ≠ 0 := by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact hI0 f
    have h1 : Real.log (Ideal.absNorm (Ideal.span (Set.range (m f)))) +
        Real.log (Ideal.absNorm (I f)) =
        integerLogHeight (Algebra.norm ℤ (n' f)) := by
      rw [← Real.log_mul (by exact_mod_cast hSpanRangeAbsNormNeZero) (by exact_mod_cast hAbsNormINeZero),
        ← log_abs_norm_span_singleton (hNPrimeNeZero f)]
      congr 1; exact_mod_cast hmN f
    have h2 : integerLogHeight (Algebra.norm ℤ (n' f)) ≤ Real.log (Ideal.absNorm (I f)) + finrank ℚ F * δ := by
      rw [log_norm_eq_sum hH (hNPrimeNeZero f)]
      calc _ ≤ ∑ v : InfinitePlace F,
            (v.mult : ℝ) * (Real.log (Ideal.absNorm (I f)) / finrank ℚ F + δ) :=
            Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
              ((Real.log_le_iff_le_exp (InfinitePlace.pos_iff.mpr hNPrimeCastNeZero)).mpr
                (by have h := (hNPrimePlaceBounds f v).2; rw [← hδ] at h; exact h)) (Nat.cast_nonneg _)
        _ = _ := by rw [sum_infinite_mult_mul, mul_add]; congr 1; field_simp
    linarith
  have hfin := finite_place_sum_bound A z β a b hzb (fun f => (hβ f).1) Θ E hThetaNeZero hEF n' hNPrimeNeZero m hm0 hm
    L₀ lFamily hLZeroCast hLFamilyCast idealU hIdealUProp
  have hinf : (finrank ℚ F : ℝ) * (Y - δ + A * (T - δ) - Real.log 2) ≤
      ∑ v : InfinitePlace F, (v.mult : ℝ) * (Real.log (v Θ) + Real.log (v (β (a v)))) := by
    rw [← sum_infinite_mult_mul]
    exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hThetaPosAndLogLower v).2 (Nat.cast_nonneg _)
  have hAMulSumLogNormLe : (A : ℝ) * ∑ f, Real.log (Ideal.absNorm (Ideal.span (Set.range (m f)))) ≤
      A * (p * (finrank ℚ F * δ)) := by
    apply mul_le_mul_of_nonneg_left _ hANonneg15
    calc _ ≤ ∑ _f : φ, (finrank ℚ F : ℝ) * δ := Finset.sum_le_sum fun f _ => hLogSpanRangeNormLe f
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hp]
  have hDeltaTermsBound : 3 * (finrank ℚ F : ℝ) * δ + 2 * A * finrank ℚ F * δ + A * (p * (finrank ℚ F * δ)) +
      finrank ℚ F * Real.log 2 ≤ N * onePlusLogAbsDiscriminant F := by
    have h1 : (finrank ℚ F : ℝ) * Real.log 2 ≤ finrank ℚ F * onePlusLogAbsDiscriminant F :=
      mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos two_pos).trans (by linarith))
        hDegPos.le
    have h2 : cF * onePlusLogAbsDiscriminant F ≤ N * onePlusLogAbsDiscriminant F := mul_le_mul_of_nonneg_right hNF (by linarith)
    rw [hcF] at h2; rw [hδ]; linarith [h1, h2]
  refine ⟨fun f s => cond s (n f) (n' f), fun f s i => cond s (mt f (some i)) (m f (some i)),
    y, g', U,
    (M : 𝓞 F), μ', T + δ, Y + δ, ?_, ?_, hTAddDeltaLe.trans (mul_le_mul_of_nonneg_right hNuLe hJNonneg),
    hYAddDeltaLe.trans (mul_le_mul_of_nonneg_right hParamCond hJNonneg), hUNeZero,
    hLogHouseU.trans (mul_le_mul_of_nonneg_right hFStep hJNonneg),
    ?_, ?_, (logHouse_le_of_forall_le hH μ' hMuBoundMulJNonneg hMuPrimePlaceUpper).trans (mul_le_mul_of_nonneg_right hMuBound2 hJNonneg),
    ?_, ?_, ?_⟩
  · intro f s
    cases s <;> simp only [Bool.cond_false, Bool.cond_true]
    · refine ⟨hNPrimeNeZero f, ?_, fun i => ⟨hm f i, ?_⟩⟩
      · exact logHouse_le_of_forall_le hH _ hTAddDeltaNonneg fun v =>
          (hNPrimeUpper v f).trans (Real.exp_le_exp.mpr (by linarith))
      · exact logHouse_le_of_forall_le hH _ hTAddDeltaNonneg fun v => by
          rw [hm f i, map_mul]
          calc v (n' f : F) * v (z f i) ≤ Real.exp (T - B + δ) * Real.exp B :=
                mul_le_mul (hNPrimeUpper v f) (hZPlaceLe v f i) (apply_nonneg _ _) (Real.exp_pos _).le
            _ = Real.exp (T + δ) := by rw [← Real.exp_add]; congr 1; ring
    · refine ⟨hnLower4 f, ?_, fun i => ⟨hmt f i, ?_⟩⟩
      · exact logHouse_le_of_forall_le hH _ hTAddDeltaNonneg fun v => hNUpper v f
      · exact logHouse_le_of_forall_le hH _ hTAddDeltaNonneg fun v => by
          rw [hmt f i, map_mul]
          by_cases hav : a v = f
          · calc v (n f : F) * v (z f i) ≤ Real.exp (T + δ) * 1 :=
                  mul_le_mul (hNUpper v f) (by rw [← hav]; exact hza v i) (apply_nonneg _ _)
                    (Real.exp_pos _).le
              _ = _ := mul_one _
          · calc v (n f : F) * v (z f i) ≤ Real.exp (T - B + δ) * Real.exp B :=
                  mul_le_mul (hNOffSelectedUpper v f hav) (hZPlaceLe v f i) (apply_nonneg _ _) (Real.exp_pos _).le
              _ = Real.exp (T + δ) := by rw [← Real.exp_add]; congr 1; ring
  · intro f
    exact ⟨logHouse_le_of_forall_le hH _ hYAddDeltaNonneg fun v => hYUpper v f,
      (hLogHouseG f).trans (mul_le_mul_of_nonneg_right hNLe hJNonneg)⟩
  · intro h
    have h' : ((M : 𝓞 F) : F) = 0 := by rw [h]; simp
    have : (M : F) = 0 := by simpa using h'
    exact absurd this (by exact_mod_cast hMPos.ne')
  · rw [hLogHouseM]
    calc Real.log M ≤ finrank ℚ F * δ := hLogMLe
      _ = cM2 * onePlusLogAbsDiscriminant F := by rw [hcM, hδ]; ring
      _ ≤ N * onePlusLogAbsDiscriminant F := mul_le_mul_of_nonneg_right hNM (by linarith)
  · simp only [Bool.cond_true]; rw [← hΘ]; exact hThetaNeZero
  · simp only [Bool.cond_true, Bool.cond_false]
    rw [← hΘ]
    have h := hMLZeroCastRelation
    rw [hLZeroCast] at h
    simp only [hLFamilyCast] at h
    have hs : ∑ f, (g' f : F) * (E * (n' f : F) ^ A / β f) =
        E * ∑ f, (g' f : F) * (n' f : F) ^ A / β f := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun f _ => by ring
    rw [hs] at h
    push_cast
    apply mul_left_cancel₀ hEF
    linear_combination h
  · linarith [hfin, hinf, hAMulSumLogNormLe, hLogNormLower, hDeltaTermsBound]


end ArithmeticCore.V.Vojta.TransferCertificate
