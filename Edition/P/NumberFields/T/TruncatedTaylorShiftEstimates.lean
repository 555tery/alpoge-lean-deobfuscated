/- Reading edition
Shows that substitutions with zero constant terms preserve truncated equality and combines
Taylor lifting with exponential estimates to derive truncated shift bounds.
-/

import P.NumberFields.A.ArithmeticPresentationAndJetLiftingInputs

noncomputable section
namespace ArithmeticCore.NumberFields
open NumberField Module MvPolynomial

section RingSections
variable {R : Type} [CommRing R] {r : ℕ}

private def VanishesBelow (n : ℕ) (p : MvPolynomial (Fin r) R) : Prop :=
  ∀ μ : Fin r →₀ ℕ, μ.degree < n → p.coeff μ = 0

private lemma vanishes_below_zero (p : MvPolynomial (Fin r) R) : VanishesBelow 0 p :=
  fun _ h => absurd h (Nat.not_lt_zero _)

private lemma VanishesBelow.mono {a b : ℕ} {p : MvPolynomial (Fin r) R} (h : VanishesBelow a p)
    (hb : b ≤ a) : VanishesBelow b p :=
  fun μ hμ => h μ (lt_of_lt_of_le hμ hb)

private lemma VanishesBelow.mul {a b : ℕ} {p q : MvPolynomial (Fin r) R} (hp : VanishesBelow a p)
    (hq : VanishesBelow b q) : VanishesBelow (a + b) (p * q) := by
  intro μ hμ
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have hDegSum2 : x.1.degree + x.2.degree = μ.degree := by rw [← map_add, hx]
  by_cases h1 : x.1.degree < a
  · rw [hp _ h1, zero_mul]
  · rw [hq _ (by omega), mul_zero]

private lemma vanishes_below_one_of_constant_zero {p : MvPolynomial (Fin r) R} (h : constantCoeff p = 0) :
    VanishesBelow 1 p := by
  intro μ hμ
  have hμ0 : μ = 0 := (Finsupp.degree_eq_zero_iff μ).1 (by omega)
  subst hμ0
  exact h

private lemma VanishesBelow.pow {a : ℕ} {p : MvPolynomial (Fin r) R} (hp : VanishesBelow a p) (k : ℕ) :
    VanishesBelow (a * k) (p ^ k) := by
  induction k with
  | zero => rw [Nat.mul_zero]; exact vanishes_below_zero _
  | succ k ih => rw [pow_succ, Nat.mul_succ]; exact ih.mul hp

private lemma vanishes_below_prod {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin r) R)
    (a : ι → ℕ) (h : ∀ i ∈ s, VanishesBelow (a i) (f i)) :
    VanishesBelow (∑ i ∈ s, a i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using vanishes_below_zero (1 : MvPolynomial (Fin r) R)
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj]
    exact (h j (Finset.mem_insert_self j s)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma vanishes_below_sum {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin r) R) {n : ℕ}
    (h : ∀ i ∈ s, VanishesBelow n (f i)) : VanishesBelow n (∑ i ∈ s, f i) := by
  intro μ hμ
  rw [coeff_sum]
  exact Finset.sum_eq_zero fun i hi => h i hi μ hμ

private lemma vanishes_below_aeval {Φ : Fin r → MvPolynomial (Fin r) R}
    (hΦ : ∀ i, constantCoeff (Φ i) = 0) {n : ℕ} {p : MvPolynomial (Fin r) R}
    (hp : VanishesBelow n p) : VanishesBelow n (aeval Φ p) := by
  rw [aeval_def, eval₂_eq']
  refine vanishes_below_sum _ _ fun d hd => ?_
  have hn : n ≤ d.degree := by
    by_contra hlt
    exact (mem_support_iff.1 hd) (hp d (by omega))
  have hDegreeProd : VanishesBelow d.degree (∏ i, Φ i ^ d i) := by
    have := vanishes_below_prod Finset.univ (fun i => Φ i ^ d i) (fun i => 1 * d i)
      fun i _ => (vanishes_below_one_of_constant_zero (hΦ i)).pow (d i)
    simpa [Finsupp.degree_eq_sum] using this
  simpa using (vanishes_below_zero (algebraMap R (MvPolynomial (Fin r) R) (p.coeff d))).mul
    (hDegreeProd.mono hn)

private lemma aeval_preserves_truncated_eq {Φ : Fin r → MvPolynomial (Fin r) R}
    (hΦ : ∀ i, constantCoeff (Φ i) = 0) {m : ℕ} {η η' : MvPolynomial (Fin r) R}
    (h : congrBelowDegree m η η') : congrBelowDegree m (aeval Φ η) (aeval Φ η') := by
  have hd : VanishesBelow m (η - η') := fun μ hμ => by rw [coeff_sub, h μ hμ, sub_self]
  intro μ hμ
  have := vanishes_below_aeval hΦ hd μ hμ
  rwa [map_sub, coeff_sub, sub_eq_zero] at this

end RingSections

section TranscendenceBasisAlgSize
variable {F : Type} [Field F] [NumberField F] {r : ℕ}

omit [NumberField F] in
private lemma constant_coeff_taylor (s : Fin r → 𝓞 F) (P : MvPolynomial (Fin r) ℤ) :
    constantCoeff (taylorExpansion s P) = aeval s P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [taylorExpansion]
  | add p q hp hq => simp only [taylorExpansion, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp => simp only [taylorExpansion, map_mul] at hp ⊢; rw [hp]; simp

private lemma equation_of_taylor_truncated_eq {s : Fin r → 𝓞 F} {m : ℕ} (hm : 1 ≤ m)
    {P P' : MvPolynomial (Fin r) ℤ} (hP : P ∈ evaluationIdeal s)
    (h : congrBelowDegree m (taylorExpansion s P') (taylorExpansion s P)) : P' ∈ evaluationIdeal s := by
  have h0 := h 0 (by simp; omega)
  change constantCoeff (taylorExpansion s P') = constantCoeff (taylorExpansion s P) at h0
  rw [constant_coeff_taylor, constant_coeff_taylor] at h0
  simp only [evaluationIdeal, RingHom.mem_ker] at hP ⊢
  rw [h0]
  exact hP

private lemma degree_lt_of_mem_degree_range {m : ℕ} {μ : Fin r →₀ ℕ} (h : μ ∈ positiveDegreeIndicesBelow r m) :
    μ.degree < m := by
  simp only [positiveDegreeIndicesBelow, Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_finsuppAntidiag] at h
  obtain ⟨k, ⟨_, hk⟩, hsum, _⟩ := h
  rw [Finsupp.degree_eq_sum, hsum]
  exact hk

private lemma apply_le_degree (μ : Fin r →₀ ℕ) (i : Fin r) : μ i ≤ μ.degree := by
  rw [Finsupp.degree_eq_sum]
  exact Finset.single_le_sum (fun j _ => Nat.zero_le (μ j)) (Finset.mem_univ i)

variable (F) in
private lemma log_root_discriminant_nonneg : 0 ≤ logRootDiscriminant F := by
  unfold logRootDiscriminant
  refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _)
  have h := Int.one_le_abs (NumberField.discr_ne_zero F)
  rw [← Int.cast_abs]
  exact_mod_cast h

variable (F) in
private lemma two_le_ideal_approximation_constant : 2 ≤ idealApproximationConstant F := by
  unfold idealApproximationConstant
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have he : 1 ≤ Real.exp (logRootDiscriminant F) := Real.one_le_exp (log_root_discriminant_nonneg F)
  have hOneLeSq : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
  nlinarith

variable (F) in
private lemma log_ideal_constant_le_log_scale : Real.log (idealApproximationConstant F) ≤ logApproximationScale F := by
  unfold logApproximationScale
  have hc := two_le_ideal_approximation_constant F
  have := Real.log_le_log (by linarith) (by linarith : idealApproximationConstant F ≤ 3 * idealApproximationConstant F)
  linarith [log_root_discriminant_nonneg F]

variable (F) in
private lemma log_approximation_scale_nonneg : 0 ≤ logApproximationScale F := by
  have := Real.log_nonneg (by linarith [two_le_ideal_approximation_constant F] : (1 : ℝ) ≤ idealApproximationConstant F)
  linarith [log_ideal_constant_le_log_scale F]

variable (F) in
private lemma log_integral_basis_constant_nonneg : 0 ≤ Real.log (integralBasisConstant F) := by
  unfold integralBasisConstant
  rw [Real.log_exp]
  positivity

variable (F) in
private lemma two_le_degree_clog_bound : (2 : ℝ) ≤ dual_core_variant F := by
  unfold dual_core_variant
  push_cast
  linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ (Nat.clog 2 (finrank ℚ F) : ℝ))]

private lemma eight_pow_le_exp_three_mul (m : ℕ) : (8 : ℝ) ^ m ≤ Real.exp (3 * m) := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc (8 : ℝ) ^ m = 2 ^ (3 * m) := by rw [pow_mul]; norm_num
    _ ≤ Real.exp 1 ^ (3 * m) := pow_le_pow_left₀ (by norm_num) h2 _
    _ = Real.exp (3 * m) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf

private lemma exp_add_exp_le_of_le_sub_one {a b H : ℝ} (ha : a ≤ H - 1) (hb : b ≤ H - 1) :
    Real.exp a + Real.exp b ≤ Real.exp H := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hH : Real.exp H = Real.exp (H - 1) * Real.exp 1 := by rw [← Real.exp_add]; ring_nf
  have h1 := Real.exp_le_exp.2 ha
  have h3 := Real.exp_le_exp.2 hb
  have h4 := Real.exp_pos (H - 1)
  nlinarith

end TranscendenceBasisAlgSize

theorem assemble_truncated_shift_estimates : taylorShiftFlagReduction := by
  intro hCompare hlift hnormal hinv hshift horder F _ _ r m s i₁ i₂ ℓ Λ δ hs h12 hδ hSurjAux hDeltaMem hFinal
  obtain ⟨hEllNonneg, hRankNonneg, hSizeBound⟩ := hs.size
  have hFieldNonneg := log_approximation_scale_nonneg F
  have hbl := log_integral_basis_constant_nonneg F
  have hDualPos := two_le_degree_clog_bound F
  have hr1 : (1 : ℝ) ≤ r := by
    have : 1 ≤ r := Nat.one_le_iff_ne_zero.2 fun h => by subst h; exact i₁.elim0
    exact_mod_cast this
  have hRLeLambda : (r : ℝ) ≤ Λ := by linarith
  have hFieldLeLambda : logApproximationScale F ≤ Λ := by linarith
  have hEllLeLambda : ℓ ≤ Λ := by
    have := mul_le_mul_of_nonneg_left hr1 hEllNonneg
    linarith
  have hLambdaNonneg : 0 ≤ Λ := by linarith
  have hLambdaDualNonneg : 0 ≤ Λ + dual_core_variant F := by linarith
  have hScaledNonneg : 0 ≤ 500 * ((m : ℝ) + 1) ^ 5 * (Λ + dual_core_variant F) := mul_nonneg (by positivity) hLambdaDualNonneg
  have hSumNonneg : (0 : ℝ) ≤ m ^ 5 * logApproximationScale F + 40 * m ^ 4 * (r + dual_core_variant F) * (r + 1) ^ m :=
    add_nonneg (mul_nonneg (by positivity) hFieldNonneg) (by positivity)
  have hHouseOne : house ((1 : 𝓞 F) : F) = 1 := by simpa using house_intCast (K := F) 1
  by_cases hm : m < 2
  · have hEmpty : positiveDegreeIndicesBelow r m = ∅ := by
      unfold positiveDegreeIndicesBelow
      rw [Finset.Ico_eq_empty_of_le (by omega : m ≤ 1), Finset.biUnion_empty]
    refine ⟨⟨X, ⟨X, fun i => ⟨constantCoeff_X _ i, constantCoeff_X _ i⟩, fun η => ?_⟩,
      fun _ => 0, ?_, fun _ => 1, fun _ => ⟨one_ne_zero, ?_⟩, fun _ => 0, ?_, ?_, ?_⟩⟩
    · simp only [aeval_X_left_apply]
      exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    · rw [hEmpty]
      simp
    · rw [hHouseOne]
      exact Real.one_le_exp hScaledNonneg
    · simp [hEmpty]
    · simp [hEmpty]
    · rw [hEmpty, Finset.sum_empty]
      exact hSumNonneg
  have hTwoLeM : 2 ≤ m := by omega
  have hM : (2 : ℝ) ≤ m := by exact_mod_cast hTwoLeM
  have hM1 : (1 : ℝ) ≤ m := by linarith
  have hsurj : Function.Surjective (value2 s) := fun x => by
    obtain ⟨c, hc, _⟩ := hs.jacobianMatrix.lift x
    exact ⟨c, hc⟩
  have hPowNe : δ ^ m ^ 3 ≠ 0 := pow_ne_zero _ hδ
  have hCompareApp := hCompare F r m s δ hsurj hDeltaMem
  have hHousePowLe : house ((δ ^ m ^ 3 : 𝓞 F) : F) ≤ Real.exp (m ^ 3 * logApproximationScale F) := by
    have hc : ((δ ^ m ^ 3 : 𝓞 F) : F) = (δ : F) ^ m ^ 3 := by push_cast; rfl
    rw [hc, house_pow]
    calc house (δ : F) ^ m ^ 3 ≤ Real.exp (logApproximationScale F) ^ m ^ 3 :=
          pow_le_pow_left₀ (house_nonneg _) hSurjAux _
      _ = Real.exp (m ^ 3 * logApproximationScale F) := by rw [← Real.exp_nat_mul]; push_cast; rfl
  have hFact := two_le_ideal_approximation_constant F
  have hFieldBound := log_ideal_constant_le_log_scale F
  have hLogNonneg : 0 ≤ Real.log (idealApproximationConstant F) := Real.log_nonneg (by linarith)
  obtain ⟨β, hBetaDef⟩ : ∃ β : ℝ, β = Real.log (idealApproximationConstant F) + m ^ 3 * logApproximationScale F := ⟨_, rfl⟩
  obtain ⟨A, hADef⟩ : ∃ A : ℝ, A = ℓ + 3 * β + 3 * m * (r + 3) := ⟨_, rfl⟩
  have hCubeNonneg : 0 ≤ (m : ℝ) ^ 3 * logApproximationScale F := mul_nonneg (by positivity) hFieldNonneg
  have hBetaNonneg : 0 ≤ β := by rw [hBetaDef]; linarith
  have hBetaLeA : β ≤ A := by
    rw [hADef]
    have : (0 : ℝ) ≤ 3 * m * (r + 3) := by positivity
    linarith
  have hANonneg : 0 ≤ A := by linarith
  have hProdLeExp : idealApproximationConstant F * house ((δ ^ m ^ 3 : 𝓞 F) : F) ≤ Real.exp β := by
    rw [hBetaDef, Real.exp_add, Real.exp_log (by linarith)]
    exact mul_le_mul_of_nonneg_left hHousePowLe (by linarith)
  obtain ⟨NF⟩ := hnormal F r m s i₁ i₂ (δ ^ m ^ 3) β A hTwoLeM h12 hPowNe hCompareApp hFinal hProdLeExp hBetaLeA
  obtain ⟨Φ, hΦ⟩ := hinv (𝓞 F) r m i₁ NF.a NF.h NF.first.1 fun i => (NF.hVanishDeg i).1
  have hShift := hshift F r m s i₁ i₂ ℓ β A NF Φ (δ ^ m ^ 3) h12 hEllNonneg hBetaNonneg hADef.ge hΦ hPowNe hCompareApp hProdLeExp
  obtain ⟨⟨rank, hRankPos, hrank⟩, hsum, hcard, hpure⟩ := horder r m i₁ i₂
  have hConstZero : ∀ i, constantCoeff (Φ i) = 0 := fun i => (hΦ.1 i).1
  have hM3 : (m : ℝ) ≤ (m : ℝ) ^ 3 := by
    simpa using pow_le_pow_right₀ hM1 (by norm_num : 1 ≤ 3)
  have hmono : ∀ k ≤ 5, (m : ℝ) ^ k * (Λ + dual_core_variant F) ≤ (m : ℝ) ^ 5 * (Λ + dual_core_variant F) :=
    fun k hk => mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM1 hk) hLambdaDualNonneg
  have hA : A ≤ 15 * (m : ℝ) ^ 3 * (Λ + dual_core_variant F) := by
    have p1 : (m : ℝ) ^ 3 * logApproximationScale F ≤ (m : ℝ) ^ 3 * Λ :=
      mul_le_mul_of_nonneg_left hFieldLeLambda (by positivity)
    have p2 : (m : ℝ) * r ≤ m * Λ := mul_le_mul_of_nonneg_left hRLeLambda (by positivity)
    have hMulLeCube : (m : ℝ) * Λ ≤ m ^ 3 * Λ := mul_le_mul_of_nonneg_right hM3 hLambdaNonneg
    have hLeCube : Λ ≤ (m : ℝ) ^ 3 * Λ := le_mul_of_one_le_left hLambdaNonneg (one_le_pow₀ hM1)
    have hTwoCubeLe : (m : ℝ) ^ 3 * 2 ≤ m ^ 3 * (Λ + dual_core_variant F) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hCubeDualNonneg : 0 ≤ (m : ℝ) ^ 3 * dual_core_variant F := by positivity
    rw [hADef, hBetaDef]
    linarith
  have hFifthPowLe : 500 * (m : ℝ) ^ 5 * (Λ + dual_core_variant F) ≤ 500 * ((m : ℝ) + 1) ^ 5 * (Λ + dual_core_variant F) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith) 5) (by norm_num)) hLambdaDualNonneg
  have hTwoLeFifth : (2 : ℝ) ≤ (m : ℝ) ^ 5 * (Λ + dual_core_variant F) := by
    have := hmono 0 (by norm_num)
    simp only [pow_zero, one_mul] at this
    linarith
  have hCubeRLe : (m : ℝ) ^ 3 * (r + dual_core_variant F) ≤ (m : ℝ) ^ 3 * (Λ + dual_core_variant F) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  obtain ⟨wt, hwt⟩ : ∃ wt : (Fin r →₀ ℕ) → ℝ, ∀ μ, wt μ = 30 * (m : ℝ) ^ 3 * (r + dual_core_variant F) +
      (if μ.degree = μ i₁ then (m : ℝ) ^ 3 * logApproximationScale F else 0) + 3 * m + ℓ * μ.degree -
        ((μ i₁ : ℝ) - μ i₂) * A := ⟨_, fun _ => rfl⟩
  refine ⟨⟨Φ, ⟨_, hΦ⟩, rank, hRankPos, fun μ => if μ.degree = μ i₁ then δ ^ m ^ 3 else 1, ?_, wt,
    ?_, ?_, ?_⟩⟩
  · intro μ
    split_ifs
    · refine ⟨hPowNe, hHousePowLe.trans (Real.exp_le_exp.2 ?_)⟩
      have := hmono 3 (by norm_num)
      have : (m : ℝ) ^ 3 * logApproximationScale F ≤ (m : ℝ) ^ 3 * (Λ + dual_core_variant F) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    · exact ⟨one_ne_zero, by rw [hHouseOne]; exact Real.one_le_exp hScaledNonneg⟩
  · intro μ hμ
    have hD : (μ.degree : ℝ) ≤ m := by exact_mod_cast (degree_lt_of_mem_degree_range hμ).le
    have hFirstLeDeg : (μ i₁ : ℝ) ≤ μ.degree := by exact_mod_cast apply_le_degree μ i₁
    have hSecondLeDeg : (μ i₂ : ℝ) ≤ μ.degree := by exact_mod_cast apply_le_degree μ i₂
    have hp : 0 ≤ (if μ.degree = μ i₁ then (m : ℝ) ^ 3 * logApproximationScale F else 0) ∧
        (if μ.degree = μ i₁ then (m : ℝ) ^ 3 * logApproximationScale F else 0) ≤
          (m : ℝ) ^ 3 * logApproximationScale F := by
      split_ifs
      · exact ⟨hCubeNonneg, le_rfl⟩
      · exact ⟨le_rfl, hCubeNonneg⟩
    have e1 : ℓ * μ.degree ≤ Λ * m := mul_le_mul hEllLeLambda hD (Nat.cast_nonneg _) hLambdaNonneg
    have e2 : 0 ≤ ℓ * μ.degree := mul_nonneg hEllNonneg (Nat.cast_nonneg _)
    have hSecondMulLe : (μ i₂ : ℝ) * A ≤ m * A := mul_le_mul_of_nonneg_right (hSecondLeDeg.trans hD) hANonneg
    have hSecondMulNonneg : 0 ≤ (μ i₂ : ℝ) * A := mul_nonneg (Nat.cast_nonneg _) hANonneg
    have hFirstMulLe : (μ i₁ : ℝ) * A ≤ m * A := mul_le_mul_of_nonneg_right (hFirstLeDeg.trans hD) hANonneg
    have hFirstMulNonneg : 0 ≤ (μ i₁ : ℝ) * A := mul_nonneg (Nat.cast_nonneg _) hANonneg
    have hMALe : (m : ℝ) * A ≤ m * (15 * (m : ℝ) ^ 3 * (Λ + dual_core_variant F)) :=
      mul_le_mul_of_nonneg_left hA (by positivity)
    have hCubeFieldLe : (m : ℝ) ^ 3 * logApproximationScale F ≤ (m : ℝ) ^ 3 * (Λ + dual_core_variant F) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hTwoMLe : (m : ℝ) * 2 ≤ m * (Λ + dual_core_variant F) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hLambdaMLe : Λ * m ≤ m * (Λ + dual_core_variant F) := by
      have : 0 ≤ (m : ℝ) * dual_core_variant F := by positivity
      linarith
    have hThirtyNonneg : 0 ≤ 30 * (m : ℝ) ^ 3 * (r + dual_core_variant F) := by positivity
    have h1 := hmono 1 (by norm_num)
    have h3 := hmono 3 (by norm_num)
    have h4 := hmono 4 (by norm_num)
    rw [hwt μ, abs_le]
    constructor <;> linarith
  · intro μ hμ n
    have hDegSum2 := degree_lt_of_mem_degree_range hμ
    obtain ⟨P, hPDegree, hPCoeff, hPBound, hPEval2⟩ := hShift μ hμ n
    have hc0 : 0 ≤ (if μ.degree = μ i₁ then house ((δ ^ m ^ 3 : 𝓞 F) : F) else 1) := by
      split_ifs
      · exact house_nonneg _
      · exact zero_le_one
    have hc : (if μ.degree = μ i₁ then house ((δ ^ m ^ 3 : 𝓞 F) : F) else 1) ≤
        Real.exp (if μ.degree = μ i₁ then (m : ℝ) ^ 3 * logApproximationScale F else 0) := by
      split_ifs
      · exact hHousePowLe
      · simp
    obtain ⟨P', hLiftSpec, hLiftBound⟩ := hlift F r m s ℓ Λ _ hs
      (add_nonneg (mul_nonneg (abs_nonneg _) (mul_nonneg (mul_nonneg hc0 (by positivity))
        (Real.exp_pos _).le)) (Real.exp_pos _).le) P hPEval2
    refine ⟨P', equation_of_taylor_truncated_eq (by omega) hPDegree hLiftSpec, ?_, ?_, ?_⟩
    · rw [aeval_preserves_truncated_eq hConstZero hLiftSpec μ hDegSum2]
      exact hPCoeff
    · intro ν hν hlt
      rw [aeval_preserves_truncated_eq hConstZero hLiftSpec ν (degree_lt_of_mem_degree_range hν)]
      refine hPBound ν hν ?_ ?_
      · rintro rfl
        exact lt_irrefl _ hlt
      · intro hE
        exact absurd hlt (not_lt.2 (hrank μ hμ ν hν hE).le)
    · refine ⟨hLiftBound.1, fun ν => (hLiftBound.2 ν).trans ?_⟩
      have key : Real.exp (30 * m ^ 3 * (r + dual_core_variant F)) *
          ((if μ.degree = μ i₁ then house ((δ ^ m ^ 3 : 𝓞 F) : F) else 1) * 8 ^ m *
            Real.exp (ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A)) ≤ Real.exp (wt μ) := by
        have e : wt μ = 30 * (m : ℝ) ^ 3 * (r + dual_core_variant F) +
            ((if μ.degree = μ i₁ then (m : ℝ) ^ 3 * logApproximationScale F else 0) +
              (3 * m + (ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A))) := by rw [hwt μ]; ring
        rw [e, Real.exp_add, Real.exp_add, Real.exp_add, mul_assoc _ (8 ^ m)]
        exact mul_le_mul_of_nonneg_left (mul_le_mul hc (mul_le_mul_of_nonneg_right
          (eight_pow_le_exp_three_mul m) (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le)
          (Real.exp_pos _).le
      have hSumLe : 30 * (m : ℝ) ^ 3 * (r + dual_core_variant F) + 6 * m ^ 2 * A ≤
          500 * ((m : ℝ) + 1) ^ 5 * (Λ + dual_core_variant F) - 1 := by
        have f1 : 6 * (m : ℝ) ^ 2 * A ≤ 6 * m ^ 2 * (15 * (m : ℝ) ^ 3 * (Λ + dual_core_variant F)) :=
          mul_le_mul_of_nonneg_left hA (by positivity)
        have h3 := hmono 3 (by norm_num)
        linarith
      have hLambdaTermLe : 200 * (m : ℝ) ^ 3 * Λ ≤ 500 * ((m : ℝ) + 1) ^ 5 * (Λ + dual_core_variant F) - 1 := by
        have h3 := hmono 3 (by norm_num)
        have : (m : ℝ) ^ 3 * Λ ≤ (m : ℝ) ^ 3 * (Λ + dual_core_variant F) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      calc Real.exp (30 * m ^ 3 * (r + dual_core_variant F)) * (|(n : ℝ)| *
            ((if μ.degree = μ i₁ then house ((δ ^ m ^ 3 : 𝓞 F) : F) else 1) * 8 ^ m *
              Real.exp (ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A)) + Real.exp (6 * m ^ 2 * A)) +
            Real.exp (200 * m ^ 3 * Λ)
          = |(n : ℝ)| * (Real.exp (30 * m ^ 3 * (r + dual_core_variant F)) *
            ((if μ.degree = μ i₁ then house ((δ ^ m ^ 3 : 𝓞 F) : F) else 1) * 8 ^ m *
              Real.exp (ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A))) +
            (Real.exp (30 * m ^ 3 * (r + dual_core_variant F) + 6 * m ^ 2 * A) +
              Real.exp (200 * m ^ 3 * Λ)) := by rw [Real.exp_add]; ring
        _ ≤ |(n : ℝ)| * Real.exp (wt μ) + Real.exp (500 * ((m : ℝ) + 1) ^ 5 * (Λ + dual_core_variant F)) :=
          add_le_add (mul_le_mul_of_nonneg_left key (abs_nonneg _))
            (exp_add_exp_le_of_le_sub_one hSumLe hLambdaTermLe)
  · have hDegreeIdentity : ∀ μ ∈ positiveDegreeIndicesBelow r m, ((m : ℝ) - μ.degree) * (wt μ - ℓ * μ.degree) =
        ((m : ℝ) - μ.degree) * (30 * (m : ℝ) ^ 3 * (r + dual_core_variant F) + 3 * m) +
          ((m : ℝ) - μ.degree) * (if μ.degree = μ i₁ then (m : ℝ) ^ 3 * logApproximationScale F else 0) -
          A * (((m : ℝ) - μ.degree) * ((μ i₁ : ℝ) - μ i₂)) := fun μ _ => by rw [hwt μ]; ring
    rw [Finset.sum_congr rfl hDegreeIdentity, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, hsum, mul_zero, sub_zero]
    have h1 : ∑ μ ∈ positiveDegreeIndicesBelow r m, ((m : ℝ) - μ.degree) * (30 * (m : ℝ) ^ 3 * (r + dual_core_variant F) + 3 * m) ≤
        ∑ μ ∈ positiveDegreeIndicesBelow r m, (m : ℝ) * (30 * (m : ℝ) ^ 3 * (r + dual_core_variant F) + 3 * m) :=
      Finset.sum_le_sum fun μ _ => mul_le_mul_of_nonneg_right
        (by linarith [(Nat.cast_nonneg μ.degree : (0 : ℝ) ≤ _)]) (by positivity)
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have h2 : ∑ μ ∈ positiveDegreeIndicesBelow r m, ((m : ℝ) - μ.degree) *
          (if μ.degree = μ i₁ then (m : ℝ) ^ 3 * logApproximationScale F else 0) ≤
        ∑ μ ∈ (positiveDegreeIndicesBelow r m).filter (fun μ => μ.degree = μ i₁),
          (m : ℝ) * ((m : ℝ) ^ 3 * logApproximationScale F) := by
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun μ _ => ?_
      split_ifs
      · exact mul_le_mul_of_nonneg_right
          (by linarith [(Nat.cast_nonneg μ.degree : (0 : ℝ) ≤ _)]) hCubeNonneg
      · simp
    rw [Finset.sum_const, nsmul_eq_mul] at h2
    have hCardLe : ((positiveDegreeIndicesBelow r m).card : ℝ) ≤ ((r : ℝ) + 1) ^ m := by exact_mod_cast hcard
    have hFilterCardLe : (((positiveDegreeIndicesBelow r m).filter fun μ => μ.degree = μ i₁).card : ℝ) ≤ m := by
      exact_mod_cast hpure
    have hT : (2 : ℝ) ≤ r + dual_core_variant F := by linarith
    have hScaledMul := mul_le_mul_of_nonneg_right hCardLe
      (by positivity : (0 : ℝ) ≤ (m : ℝ) * (30 * (m : ℝ) ^ 3 * (r + dual_core_variant F) + 3 * m))
    have hMulTermLe : (m : ℝ) * (30 * (m : ℝ) ^ 3 * (r + dual_core_variant F) + 3 * m) ≤
        40 * m ^ 4 * (r + dual_core_variant F) := by
      have f1 : (m : ℝ) ^ 2 ≤ m ^ 4 := pow_le_pow_right₀ hM1 (by norm_num)
      have f2 : (m : ℝ) ^ 4 * 2 ≤ m ^ 4 * (r + dual_core_variant F) :=
        mul_le_mul_of_nonneg_left hT (by positivity)
      have hFourthNonneg : (0 : ℝ) ≤ (m : ℝ) ^ 4 := by positivity
      linarith
    have hPowMulLe := mul_le_mul_of_nonneg_left hMulTermLe (by positivity : (0 : ℝ) ≤ ((r : ℝ) + 1) ^ m)
    have hFieldMulLe := mul_le_mul_of_nonneg_right hFilterCardLe
      (mul_nonneg (by positivity) hCubeNonneg : (0 : ℝ) ≤ (m : ℝ) * ((m : ℝ) ^ 3 * logApproximationScale F))
    linarith

end ArithmeticCore.NumberFields
