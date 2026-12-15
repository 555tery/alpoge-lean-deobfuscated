/- Reading edition
Combines reduced representatives modulo integers, Minkowski-type unit placement, and
explicit constant estimates at infinite places to prove the unit adjustment bound with
constant N at least 1000·H⁵.
-/

import P.ExplicitBounds.E.EffectiveHeightReductionStatements
import P.Vojta.I.IdealElementsAndDominantPowerSums
import P.ExplicitBounds.A.ArithmeticEncodingAndHeightEstimates

noncomputable section
namespace ArithBounds.EffectiveChain

open ArithmeticCore ArithmeticCore.V
open NumberField Module _root_.StatementData Height ArithmeticCore.V.QuotientAndDeterminantSizeBounds
open Fintype (card)
open ArithmeticCore.V.QuotientAndDeterminantSizeBounds.PeriodEstimates
    ArithmeticCore.V.QuotientAndDeterminantSizeBounds.SectionConstruction
    ArithmeticCore.V.QuotientAndDeterminantSizeBounds.SectionBounds
  ArithmeticCore.V.QuotientAndDeterminantSizeBounds.IndependentSections
open PeriodBounds.QuotientAndDeterminantSizeBounds (IdealLogApproximationStatement BoundedDenominatorClearingStatement)

private theorem explicit_constants_le_bound {d k p c A discrCoeff H N cTotal cAux3 cHeight cU cg cMu cM2 cF : ℝ}
    (hdNonneg : 0 ≤ d) (hkNonneg2 : 0 ≤ k) (hp0 : 0 ≤ p) (hc0 : 0 ≤ c) (hANonneg : 0 ≤ A) (hOneLeH : 1 ≤ H)
    (hdLeH : d ≤ H) (hKLeH : k ≤ H) (hpLeH : p ≤ H) (hcLeH : c ≤ H) (hALeH : A ≤ H) (hAbsCoeffLe : |discrCoeff| ≤ H)
    (hN : 1000 * H ^ 5 ≤ N) (hcTotal : cTotal = d * c + d * k * c + 2 * d)
    (hcAux10 : cAux3 = 6 * d + 4 * A * d + 2 * d * c + 2 * p)
    (hcHeight2 : cHeight = d * p * c + p + cAux3 + A * cTotal + d * c) (hcU : cU = cHeight + 2 * d)
    (hcg : cg = d * cHeight + |discrCoeff|) (hcMu : cMu = 2 * d ^ 2 + 2 * d + cg + (1 + p))
    (hcM : cM2 = 2 * d ^ 2) (hcF : cF = 2 * d ^ 2 * (3 + 2 * A + A * p) + d) :
    cTotal ≤ N ∧ cAux3 ≤ N ∧ cU ≤ N ∧ cg ≤ N ∧ cMu ≤ N ∧ cM2 ≤ N ∧ cF ≤ N := by
  subst hcTotal hcAux10 hcHeight2 hcU hcg hcMu hcM hcF
  have : H ≤ H ^ 5 := le_self_pow₀ hOneLeH (by norm_num)
  have : H ^ 2 ≤ H ^ 5 := pow_le_pow_right₀ hOneLeH (by norm_num)
  have : H ^ 3 ≤ H ^ 5 := pow_le_pow_right₀ hOneLeH (by norm_num)
  have : H ^ 4 ≤ H ^ 5 := pow_le_pow_right₀ hOneLeH (by norm_num)
  have hν : d * c + d * k * c + 2 * d ≤ H * H + H * H * H + 2 * H := by gcongr
  have hν' : 6 * d + 4 * A * d + 2 * d * c + 2 * p ≤ 6 * H + 4 * H * H + 2 * H * H + 2 * H := by
    gcongr
  have hSumEstimate : d * p * c + p + (6 * d + 4 * A * d + 2 * d * c + 2 * p) +
      A * (d * c + d * k * c + 2 * d) + d * c ≤ H * H * H + H +
      (6 * H + 4 * H * H + 2 * H * H + 2 * H) + H * (H * H + H * H * H + 2 * H) + H * H := by
    gcongr
  have hHMulLe := mul_le_mul hdLeH hSumEstimate (by positivity) (by positivity)
  have hF : d ^ 2 * (3 + 2 * A + A * p) ≤ H ^ 2 * (3 + 2 * H + H * H) := by gcongr
  have hDSqLeHSq : d ^ 2 ≤ H ^ 2 := by gcongr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

private theorem infinite_place_approx_bound {F φ : Type} [Field F] [Fintype φ] (v : InfinitePlace F)
    (a b : F) (c r : φ → F) {α β γ : ℝ} (ha : v a ≤ Real.exp α) (hb : Real.exp β ≤ v b)
    (hc : ∀ f, v (c f) ≤ Real.exp γ) (hr : ∀ f, v (r f) ≤ 1) :
    v (a / b - ∑ f, c f * r f) ≤ Real.exp (α - β) + card φ * Real.exp γ := by
  have hVBPos : 0 < v b := (Real.exp_pos β).trans_le hb
  have hab : v (a / b) ≤ Real.exp (α - β) := by
    rw [map_div₀, Real.exp_sub, div_le_div_iff₀ hVBPos (Real.exp_pos β)]
    exact mul_le_mul ha hb (Real.exp_pos β).le (Real.exp_pos α).le
  have hs : ∀ f, v (c f * r f) ≤ Real.exp γ := fun f => by
    rw [map_mul]; exact (mul_le_of_le_one_right (apply_nonneg _ _) (hr f)).trans (hc f)
  calc v (a / b - ∑ f, c f * r f) ≤ v (a / b) + ∑ f, v (c f * r f) := by
        rw [sub_eq_add_neg]
        refine (v.1.add_le _ _).trans (add_le_add le_rfl ?_)
        rw [AbsoluteValue.map_neg]; exact v.1.sum_le _ _
    _ ≤ Real.exp (α - β) + card φ * Real.exp γ := by
        gcongr
        calc ∑ f, v (c f * r f) ≤ ∑ _f : φ, Real.exp γ := Finset.sum_le_sum fun f _ => hs f
          _ = card φ * Real.exp γ := by simp

set_option maxHeartbeats 400000 in
theorem unit_adjustment_explicit (hP : IdealLogApproximationStatement) (hCD : BoundedDenominatorClearingStatement)
    {ζ φ : Type} [Fintype ζ] [Fintype φ] (d A N : ℕ) (C discrCoeff H : ℝ)
    (hIntegralApproximation : ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (x : 𝓞 F) (m : ℤ),
      m ≠ 0 → ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧ HeightElimination.logHouse y ≤ ArithmeticCore.integerLogHeight m +
          discrCoeff * HeightElimination.onePlusLogAbsDiscriminant F)
    (hOneLeH : 1 ≤ H) (hdLeH : (d : ℝ) ≤ H) (hCardZetaLe : (card ζ : ℝ) ≤ H) (hCardPhiLe : (card φ : ℝ) ≤ H)
    (hALeH : (A : ℝ) ≤ H) (hCLeH : C ≤ H) (hAbsCoeffLe : |discrCoeff| ≤ H) (hN : 1000 * H ^ 5 ≤ N) :
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (J : ℝ) (z : φ → ζ → F) (β : φ → F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ),
    HeightElimination.onePlusLogAbsDiscriminant F ≤ J → (∀ f i, ht (z f i) ≤ C * J) → (∀ f, β f ≠ 0 ∧ ht (β f) ≤ C * J) →
    (∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1) →
    (∀ (v : InfinitePlace F) i, v (z (a v) i) ≤ 1) →
    ∃ (n : φ → Bool → 𝓞 F) (w : φ → Bool → ζ → 𝓞 F) (y g : φ → 𝓞 F) (U M μ : 𝓞 F) (ν ν' : ℝ),
      (∀ f s, n f s ≠ 0 ∧ HeightElimination.logHouse (n f s) ≤ ν ∧
        ∀ i, (w f s i : F) = n f s * z f i ∧ HeightElimination.logHouse (w f s i) ≤ ν) ∧
      (∀ f, HeightElimination.logHouse (y f) ≤ ν' ∧ HeightElimination.logHouse (g f) ≤ N * J) ∧ ν ≤ N * J ∧ ν' ≤ N * J ∧ U ≠ 0 ∧
      HeightElimination.logHouse U ≤ N * J ∧ M ≠ 0 ∧ HeightElimination.logHouse M ≤ N *
          HeightElimination.onePlusLogAbsDiscriminant F ∧ HeightElimination.logHouse μ ≤ N * J ∧
      ∑ f, (y f : F) * n f true ^ A / β f ≠ 0 ∧
      (M : F) * ∑ f, (y f : F) * n f true ^ A / β f =
        U * (∑ f, (g f : F) * n f false ^ A / β f + μ * ∑ f, (y f : F) * n f true ^ A / β f) ∧
      d * (ν' + A * ν) + negativeLocalLogSum β a b ≤ ArithmeticCore.integerLogHeight (Algebra.norm ℤ U) + N *
          HeightElimination.onePlusLogAbsDiscriminant F := by
  classical
  obtain ⟨k, hk⟩ : ∃ x : ℝ, x = Fintype.card ζ := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ x : ℝ, x = Fintype.card φ := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ x : ℝ, x = max C 0 := ⟨_, rfl⟩
  obtain ⟨cTotal, hcTotal⟩ : ∃ x : ℝ, x = d * c + d * k * c + 2 * d := ⟨_, rfl⟩
  obtain ⟨cAux3, hcAux10⟩ : ∃ x : ℝ, x = 6 * d + 4 * A * d + 2 * d * c + 2 * p := ⟨_, rfl⟩
  obtain ⟨cHeight, hcHeight2⟩ : ∃ x : ℝ, x = d * p * c + p + cAux3 + A * cTotal + d * c := ⟨_, rfl⟩
  obtain ⟨cU, hcU⟩ : ∃ x : ℝ, x = cHeight + 2 * d := ⟨_, rfl⟩
  obtain ⟨cg, hcg⟩ : ∃ x : ℝ, x = d * cHeight + |discrCoeff| := ⟨_, rfl⟩
  obtain ⟨cMu, hcMu⟩ : ∃ x : ℝ, x = 2 * d ^ 2 + 2 * d + cg + (1 + p) := ⟨_, rfl⟩
  obtain ⟨cM2, hcM⟩ : ∃ x : ℝ, x = 2 * d ^ 2 := ⟨_, rfl⟩
  obtain ⟨cF, hcF⟩ : ∃ x : ℝ, x = 2 * d ^ 2 * (3 + 2 * A + A * p) + d := ⟨_, rfl⟩
  have hHNonneg : 0 ≤ H := by linarith
  obtain ⟨hNuLe, hParamCond, hFStep, hNLe, hMuBound2, hNM, hNF⟩ := explicit_constants_le_bound (Nat.cast_nonneg d)
    (by rw [hk]; positivity) (by rw [hp]; positivity) (by rw [hc]; exact le_max_right _ _)
    (Nat.cast_nonneg A) hOneLeH hdLeH (hk ▸ hCardZetaLe) (hp ▸ hCardPhiLe) (by rw [hc]; exact max_le hCLeH hHNonneg) hALeH hAbsCoeffLe
    hN hcTotal hcAux10 hcHeight2 hcU hcg hcMu hcM hcF
  clear hOneLeH hCardZetaLe hCardPhiLe hALeH hCLeH hAbsCoeffLe hN hHNonneg
  intro F _ _ hd J z β a b hBound hz hβ hzb hza
  subst hd
  have hOneLeFinrank : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hFinrankPos : (0 : ℝ) < finrank ℚ F := by linarith
  have hOneLeFieldBound : 1 ≤ HeightElimination.onePlusLogAbsDiscriminant F := one_le_onePlusLogAbsDiscriminant F
  have hJ1 : 1 ≤ J := hOneLeFieldBound.trans hBound
  have hJNonneg : 0 ≤ J := by linarith
  have hc0 : 0 ≤ c := by rw [hc]; exact le_max_right _ _
  have hCLeMax : C ≤ c := by rw [hc]; exact le_max_left _ _
  have hkNonneg2 : 0 ≤ k := by rw [hk]; positivity
  obtain ⟨v₀⟩ : Nonempty (InfinitePlace F) := inferInstance
  have : Nonempty φ := ⟨a v₀⟩
  have hp1 : 1 ≤ p := by rw [hp]; exact_mod_cast Fintype.card_pos
  have hANonneg : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  obtain ⟨δ, hδ⟩ : ∃ x : ℝ, x = 2 * finrank ℚ F * HeightElimination.onePlusLogAbsDiscriminant F := ⟨_, rfl⟩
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
  have hPlaceBoundsOfHeight : ∀ x : F, ht x ≤ c * J →
      ∀ v : InfinitePlace F, v x ≤ Real.exp B ∧ v x⁻¹ ≤ Real.exp B :=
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
  choose I hI0 hISpec3 hIm using fun f => exists_denominator_ideal_with_norm_bound hCD (z f)
  have hLogAbsNormILe : ∀ f, Real.log (Ideal.absNorm (I f)) ≤ finrank ℚ F * (finrank ℚ F * k * c * J) :=
    fun f => by
      calc _ ≤ (finrank ℚ F : ℝ) ^ 2 * ∑ i, ht (z f i) := hISpec3 f
        _ ≤ (finrank ℚ F : ℝ) ^ 2 * (k * (c * J)) :=
            mul_le_mul_of_nonneg_left (hSumZHeightLe f) (by positivity)
        _ = _ := by ring
  have hAvgLogAbsNormILe : ∀ f, Real.log (Ideal.absNorm (I f)) / finrank ℚ F ≤ T - B := fun f => by
    rw [div_le_iff₀ hFinrankPos, hT]; linarith [hLogAbsNormILe f]
  choose n' hNPrimeMem2 hNPrimeNeZero hNPrimePlaceBounds using fun f => exists_mem_ideal_with_infinite_place_bounds hP (I f) (hI0 f)
    (fun _ => Real.log (Ideal.absNorm (I f)) / finrank ℚ F)
    (le_of_eq (by rw [sum_infinite_mult_mul]; field_simp))
  choose m hm0 hm hmN using fun f => hIm f (n' f) (hNPrimeMem2 f)
  choose n hnI hnLower4 hnb using fun f => exists_mem_ideal_with_infinite_place_bounds hP (I f) (hI0 f)
    (fun v => if a v = f then T else T - B) (by
      calc Real.log (Ideal.absNorm (I f)) ≤ finrank ℚ F * (finrank ℚ F * k * c * J) := hLogAbsNormILe f
        _ = ∑ v : InfinitePlace F, (v.mult : ℝ) * (T - B) := by rw [sum_infinite_mult_mul, hT]; ring
        _ ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * (if a v = f then T else T - B) :=
          Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (by split_ifs <;> linarith)
            (Nat.cast_nonneg _))
  choose mt hMtAux hmt hMtN using fun f => hIm f (n f) (hnI f)
  choose y hyI hy0 hyb using fun f => exists_mem_ideal_with_infinite_place_bounds hP (⊤ : Ideal (𝓞 F)) top_ne_bot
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
  have hAvgLogNormUNonneg : 0 ≤ avgLogNormU := by rw [htU]; exact div_nonneg (Real.log_nonneg hOneLeAbsNormU) hFinrankPos.le
  obtain ⟨U, hUMem, hUNeZero, hUApprox⟩ := exists_mem_ideal_with_infinite_place_bounds hP idealU hIdealUNeZero (fun _ => avgLogNormU)
    (le_of_eq (by rw [sum_infinite_mult_mul, hRankMulAvgLogNormU]))
  obtain ⟨M, g, μ, hMPos, hMN, hrel⟩ := hIdealURelation U hUMem hUNeZero
  have hUUpper : ∀ v : InfinitePlace F, v (U : F) ≤ Real.exp (avgLogNormU + δ) := fun v => by
    have h := (hUApprox v).2; rw [← hδ] at h; exact h
  have hULower : ∀ v : InfinitePlace F, Real.exp (avgLogNormU - δ) ≤ v (U : F) := fun v => by
    have h := (hUApprox v).1; rw [← hδ] at h; exact h
  have hUCastNeZero : (U : F) ≠ 0 := by exact_mod_cast hUNeZero
  have hUPlacePos : ∀ v : InfinitePlace F, 0 < v (U : F) := fun v => InfinitePlace.pos_iff.mpr hUCastNeZero
  have hNormUNeZero := integer_log_height_norm_eq_sum_log hUNeZero
  have hNormUHeightLower : Real.log (Ideal.absNorm idealU) - finrank ℚ F * δ ≤ ArithmeticCore.integerLogHeight (Algebra.norm ℤ U) := by
    rw [hNormUNeZero]
    calc Real.log (Ideal.absNorm idealU) - finrank ℚ F * δ =
          ∑ v : InfinitePlace F, (v.mult : ℝ) * (avgLogNormU - δ) := by
          rw [sum_infinite_mult_mul, mul_sub, hRankMulAvgLogNormU]
      _ ≤ _ := Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
          ((Real.le_log_iff_exp_le (hUPlacePos v)).mpr (hULower v)) (Nat.cast_nonneg _)
  have hNormUHeightUpper : ArithmeticCore.integerLogHeight (Algebra.norm ℤ U) ≤ Real.log (Ideal.absNorm idealU) + finrank ℚ F * δ := by
    rw [hNormUNeZero]
    calc _ ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * (avgLogNormU + δ) := Finset.sum_le_sum fun v _ =>
          mul_le_mul_of_nonneg_left ((Real.log_le_iff_le_exp (hUPlacePos v)).mpr (hUUpper v))
            (Nat.cast_nonneg _)
      _ = _ := by rw [sum_infinite_mult_mul, mul_add, hRankMulAvgLogNormU]
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hMPos
  have hNatHeightEqLog : ∀ q : ℕ, 0 < q → ArithmeticCore.integerLogHeight (q : ℤ) = Real.log q := fun q hq => by
    unfold ArithmeticCore.integerLogHeight
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), max_eq_right (by exact_mod_cast hq)]
  have hLogMLe : Real.log M ≤ finrank ℚ F * δ := by
    have h1 : Real.log M + Real.log (Ideal.absNorm idealU) = ArithmeticCore.integerLogHeight (Algebra.norm ℤ U) := by
      rw [← Real.log_mul (by linarith) (by linarith), ← log_abs_norm_span_eq_integer_log_height_norm hUNeZero]
      congr 1; exact_mod_cast hMN
    linarith
  have hMHeightEqLog : HeightElimination.logHouse (M : 𝓞 F) = Real.log M := by
    rw [← Int.cast_natCast, logHouse_intCast, hNatHeightEqLog M hMPos]
  obtain ⟨m', hm'⟩ : ∃ x : ℤ, x = (Ideal.absNorm (Ideal.span {L₀}) : ℤ) := ⟨_, rfl⟩
  have hLZeroAbsNormNeZero : Ideal.absNorm (Ideal.span {L₀}) ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]; exact hLZeroNeZero
  have hMPrimeNeZero : m' ≠ 0 := by rw [hm']; exact_mod_cast hLZeroAbsNormNeZero
  choose g' hGPrimeExists hGPrimeBound3 using fun f => hIntegralApproximation F rfl (g f) m' hMPrimeNeZero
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
  have hAMulDeltaLe : (A : ℝ) * δ ≤ A * (2 * finrank ℚ F * J) := mul_le_mul_of_nonneg_left hDeltaLe hANonneg
  have hTAddDeltaLe : T + δ ≤ cTotal * J := by rw [hcTotal, hT, hB]; linarith [hDeltaLe]
  have hYAddDeltaLe : Y + δ ≤ cAux3 * J := by rw [hcAux10, hY, hB]; linarith [hDeltaLe, hAMulDeltaLe, hLogTwoCardLe]
  obtain ⟨lZeroHeightBound, hLZeroHeightBoundDef⟩ :
      ∃ x : ℝ, x = Real.log E + (Real.log p + (Y + δ) + A * (T + δ) + B) := ⟨_, rfl⟩
  have hLZeroHeightBoundLe : lZeroHeightBound ≤ cHeight * J := by
    have h1 : (A : ℝ) * (T + δ) ≤ A * (cTotal * J) := mul_le_mul_of_nonneg_left hTAddDeltaLe hANonneg
    rw [hLZeroHeightBoundDef, hcHeight2]; linarith [hLogELe, hLogPLeMulJ, hYAddDeltaLe, h1, hB]
  have hLZeroHeightBoundNonneg : 0 ≤ lZeroHeightBound := by
    have := mul_nonneg hANonneg hTAddDeltaNonneg; rw [hLZeroHeightBoundDef]; linarith [Real.log_nonneg hp1]
  have hEPlaceUpper : ∀ v : InfinitePlace F, v (E : F) ≤ Real.exp (Real.log E) := fun v => by
    have h := infinite_place_le_exp_log_house2 v ((E : ℤ) : 𝓞 F)
    rw [logHouse_intCast, hNatHeightEqLog E hENonneg] at h
    simpa using h
  have hLZeroHeightLe : HeightElimination.logHouse L₀ ≤ lZeroHeightBound :=
      log_house_le_of_forall_infinite_place_le L₀ hLZeroHeightBoundNonneg fun v => by
    rw [hLZeroCast, map_mul, hLZeroHeightBoundDef, Real.exp_add]
    exact mul_le_mul (hEPlaceUpper v) (hThetaUpper v) (apply_nonneg _ _) (Real.exp_pos _).le
  have hLogLZeroAbsNormLe : Real.log (Ideal.absNorm (Ideal.span {L₀})) ≤ finrank ℚ F * lZeroHeightBound := by
    rw [log_abs_norm_span_eq_integer_log_height_norm hLZeroNeZero]
    exact (integer_log_height_norm_le_finrank_mul_house L₀).trans (mul_le_mul_of_nonneg_left hLZeroHeightLe hFinrankPos.le)
  have hAvgLogNormULe : avgLogNormU ≤ lZeroHeightBound := by
    have h1 : Ideal.absNorm idealU ≤ Ideal.absNorm (Ideal.span {L₀}) :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hLZeroAbsNormNeZero)
        ⟨Ideal.absNorm (Ideal.span (Set.range fun o : Option φ => Option.elim o L₀ lFamily)),
          by rw [← hIdealUProp, mul_comm]⟩
    have h2 : Real.log (Ideal.absNorm idealU) ≤ Real.log (Ideal.absNorm (Ideal.span {L₀})) :=
      Real.log_le_log (by linarith) (by exact_mod_cast h1)
    rw [htU, div_le_iff₀ hFinrankPos]; linarith
  have hUHeightLe : HeightElimination.logHouse U ≤ cU * J := by
    have h := log_house_le_of_forall_infinite_place_le U (by linarith : 0 ≤ lZeroHeightBound + δ) fun v =>
      (hUUpper v).trans (Real.exp_le_exp.mpr (by linarith))
    rw [hcU]; linarith [hLZeroHeightBoundLe, hDeltaLe]
  have hMPrimeHeightEq : ArithmeticCore.integerLogHeight m' = Real.log (Ideal.absNorm (Ideal.span {L₀})) := by
    rw [hm']; exact hNatHeightEqLog _ (Nat.pos_of_ne_zero hLZeroAbsNormNeZero)
  have hGPrimeHeightLe : ∀ f, HeightElimination.logHouse (g' f) ≤ cg * J := fun f => by
    have h1 := hGPrimeBound3 f
    have h2 : discrCoeff * HeightElimination.onePlusLogAbsDiscriminant F ≤ |discrCoeff| * J :=
      (mul_le_mul_of_nonneg_right (le_abs_self discrCoeff) (by linarith)).trans
      (mul_le_mul_of_nonneg_left hBound (abs_nonneg _))
    have h3 : (finrank ℚ F : ℝ) * lZeroHeightBound ≤ finrank ℚ F * (cHeight * J) :=
      mul_le_mul_of_nonneg_left hLZeroHeightBoundLe hFinrankPos.le
    rw [hMPrimeHeightEq] at h1; rw [hcg]; linarith [hLogLZeroAbsNormLe]
  have hCgMulJNonneg : 0 ≤ cg * J := (log_house_nonneg (g' (a v₀))).trans (hGPrimeHeightLe (a v₀))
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
      have hAB : 0 ≤ (A : ℝ) * B := mul_nonneg hANonneg hB0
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
    have h := infinite_place_le_exp_log_house2 v (M : 𝓞 F)
    rw [hMHeightEqLog] at h
    have h' : v (M : F) ≤ Real.exp (Real.log M) := by simpa using h
    exact h'.trans (Real.exp_le_exp.mpr hLogMLe)
  have hMuBoundExpand : (2 * (finrank ℚ F : ℝ) ^ 2 + 2 * finrank ℚ F) * J + cg * J + (1 + p) * J =
      cMu * J := by
    rw [hcMu]; ring
  have hMuPrimePlaceUpper : ∀ v : InfinitePlace F, v (μ' : F) ≤ Real.exp (cMu * J) := fun v => by
    obtain ⟨Q, hQ⟩ : ∃ x : ℝ, x = (2 * (finrank ℚ F : ℝ) ^ 2 + 2 * finrank ℚ F) * J := ⟨_, rfl⟩
    have hQNonneg : 0 ≤ Q := by rw [hQ]; positivity
    have hRankDeltaSubLowerLeQ : (finrank ℚ F : ℝ) * δ - (avgLogNormU - δ) ≤ Q := by
      have := mul_le_mul_of_nonneg_left hDeltaLe hFinrankPos.le; rw [hQ]; linarith
    have hp' : 1 + p ≤ Real.exp ((1 + p) * J) :=
      (by linarith [Real.add_one_le_exp p] : 1 + p ≤ Real.exp p).trans (Real.exp_le_exp.mpr (by
        have := mul_le_mul_of_nonneg_left hJ1 (by linarith : (0 : ℝ) ≤ 1 + p); linarith))
    have e1 : Real.exp (finrank ℚ F * δ - (avgLogNormU - δ)) ≤ Real.exp (Q + cg * J) :=
      Real.exp_le_exp.mpr (by linarith)
    have e2 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith : cg * J ≤ Q + cg * J))
      hp0.le
    calc v (μ' : F) ≤ Real.exp (finrank ℚ F * δ - (avgLogNormU - δ)) + p * Real.exp (cg * J) := by
          rw [hMuPrimeCastEq, hp]
          exact infinite_place_approx_bound v _ _ _ _ (hMPlaceUpper v) (hULower v)
            (fun f => (infinite_place_le_exp_log_house2 v (g' f)).trans (Real.exp_le_exp.mpr (hGPrimeHeightLe f))) (hLRatioLeOne v)
      _ ≤ (1 + p) * Real.exp (Q + cg * J) := by linarith
      _ ≤ Real.exp ((1 + p) * J) * Real.exp (Q + cg * J) :=
          mul_le_mul_of_nonneg_right hp' (Real.exp_pos _).le
      _ = Real.exp (cMu * J) := by rw [← Real.exp_add, ← hMuBoundExpand, hQ]; congr 1; ring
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
        ArithmeticCore.integerLogHeight (Algebra.norm ℤ (n' f)) := by
      rw [← Real.log_mul (by exact_mod_cast hSpanRangeAbsNormNeZero) (by exact_mod_cast hAbsNormINeZero),
        ← log_abs_norm_span_eq_integer_log_height_norm (hNPrimeNeZero f)]
      congr 1; exact_mod_cast hmN f
    have h2 : ArithmeticCore.integerLogHeight (Algebra.norm ℤ (n' f)) ≤
        Real.log (Ideal.absNorm (I f)) + finrank ℚ F * δ := by
      rw [integer_log_height_norm_eq_sum_log (hNPrimeNeZero f)]
      calc _ ≤ ∑ v : InfinitePlace F,
            (v.mult : ℝ) * (Real.log (Ideal.absNorm (I f)) / finrank ℚ F + δ) :=
            Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
              ((Real.log_le_iff_le_exp (InfinitePlace.pos_iff.mpr hNPrimeCastNeZero)).mpr
                (by have h := (hNPrimePlaceBounds f v).2; rw [← hδ] at h; exact h)) (Nat.cast_nonneg _)
        _ = _ := by rw [sum_infinite_mult_mul, mul_add]; congr 1; field_simp
    linarith
  have hfin := weighted_log_sum_le_log_abs_norm A z β a b hzb (fun f => (hβ f).1) Θ E hThetaNeZero hEF n' hNPrimeNeZero m hm0 hm
    L₀ lFamily hLZeroCast hLFamilyCast idealU hIdealUProp
  have hinf : (finrank ℚ F : ℝ) * (Y - δ + A * (T - δ) - Real.log 2) ≤
      ∑ v : InfinitePlace F, (v.mult : ℝ) * (Real.log (v Θ) + Real.log (v (β (a v)))) := by
    rw [← sum_infinite_mult_mul]
    exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hThetaPosAndLogLower v).2 (Nat.cast_nonneg _)
  have hAMulSumLogNormLe : (A : ℝ) * ∑ f, Real.log (Ideal.absNorm (Ideal.span (Set.range (m f)))) ≤
      A * (p * (finrank ℚ F * δ)) := by
    apply mul_le_mul_of_nonneg_left _ hANonneg
    calc _ ≤ ∑ _f : φ, (finrank ℚ F : ℝ) * δ := Finset.sum_le_sum fun f _ => hLogSpanRangeNormLe f
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hp]
  have hDeltaTermsBound : 3 * (finrank ℚ F : ℝ) * δ + 2 * A * finrank ℚ F * δ + A * (p * (finrank ℚ F * δ)) +
      finrank ℚ F * Real.log 2 ≤ N * HeightElimination.onePlusLogAbsDiscriminant F := by
    have h1 : (finrank ℚ F : ℝ) * Real.log 2 ≤ finrank ℚ F * HeightElimination.onePlusLogAbsDiscriminant F :=
      mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos two_pos).trans (by linarith))
        hFinrankPos.le
    have h2 : cF * HeightElimination.onePlusLogAbsDiscriminant F ≤ N * HeightElimination.onePlusLogAbsDiscriminant F :=
        mul_le_mul_of_nonneg_right hNF (by linarith)
    rw [hcF] at h2; rw [hδ]; linarith [h1, h2]
  refine ⟨fun f s => cond s (n f) (n' f), fun f s i => cond s (mt f (some i)) (m f (some i)),
    y, g', U,
    (M : 𝓞 F), μ', T + δ, Y + δ, ?_, ?_, hTAddDeltaLe.trans (mul_le_mul_of_nonneg_right hNuLe hJNonneg),
    hYAddDeltaLe.trans (mul_le_mul_of_nonneg_right hParamCond hJNonneg), hUNeZero,
    hUHeightLe.trans (mul_le_mul_of_nonneg_right hFStep hJNonneg),
    ?_, ?_, (log_house_le_of_forall_infinite_place_le μ' hMuBoundMulJNonneg hMuPrimePlaceUpper).trans
        (mul_le_mul_of_nonneg_right hMuBound2 hJNonneg),
    ?_, ?_, ?_⟩
  · intro f s
    cases s <;> simp only [Bool.cond_false, Bool.cond_true]
    · refine ⟨hNPrimeNeZero f, ?_, fun i => ⟨hm f i, ?_⟩⟩
      · exact log_house_le_of_forall_infinite_place_le _ hTAddDeltaNonneg fun v =>
          (hNPrimeUpper v f).trans (Real.exp_le_exp.mpr (by linarith))
      · exact log_house_le_of_forall_infinite_place_le _ hTAddDeltaNonneg fun v => by
          rw [hm f i, map_mul]
          calc v (n' f : F) * v (z f i) ≤ Real.exp (T - B + δ) * Real.exp B :=
                mul_le_mul (hNPrimeUpper v f) (hZPlaceLe v f i) (apply_nonneg _ _) (Real.exp_pos _).le
            _ = Real.exp (T + δ) := by rw [← Real.exp_add]; congr 1; ring
    · refine ⟨hnLower4 f, ?_, fun i => ⟨hmt f i, ?_⟩⟩
      · exact log_house_le_of_forall_infinite_place_le _ hTAddDeltaNonneg fun v => hNUpper v f
      · exact log_house_le_of_forall_infinite_place_le _ hTAddDeltaNonneg fun v => by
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
    exact ⟨log_house_le_of_forall_infinite_place_le _ hYAddDeltaNonneg fun v => hYUpper v f,
      (hGPrimeHeightLe f).trans (mul_le_mul_of_nonneg_right hNLe hJNonneg)⟩
  · exact_mod_cast hMPos.ne'
  · rw [hMHeightEqLog]
    calc Real.log M ≤ finrank ℚ F * δ := hLogMLe
      _ = cM2 * HeightElimination.onePlusLogAbsDiscriminant F := by rw [hcM, hδ]; ring
      _ ≤ N * HeightElimination.onePlusLogAbsDiscriminant F := mul_le_mul_of_nonneg_right hNM (by linarith)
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
  · linarith [hfin, hinf, hAMulSumLogNormLe, hNormUHeightLower, hDeltaTermsBound]

end ArithBounds.EffectiveChain
