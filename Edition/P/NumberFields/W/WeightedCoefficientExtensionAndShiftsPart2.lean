/- Reading edition
Shows that extending squarefree coefficients along embeddings preserves evaluation and
weight bounds, and controls integer shifts that avoid all integers of bounded magnitude.
-/

import P.NumberFields.P.PresentationAndTaylorLiftingImplications

noncomputable section
namespace ArithmeticCore.NumberFields
open NumberField Module

private lemma squarefree_derivative_empty {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) (J : Finset (Fin r)) :
    squarefreeMonomialDerivative s ∅ J = ∏ i ∈ J, s i := by
  simp [squarefreeMonomialDerivative]

private def extendCoefficients {a b : ℕ} (f : Fin a ↪ Fin b) (c : Finset (Fin a) → ℤ)
    (J : Finset (Fin b)) : ℤ :=
  if (J.preimage f f.injective.injOn).map f = J then c (J.preimage f f.injective.injOn) else 0

private lemma extend_coefficients_map {a b : ℕ} (f : Fin a ↪ Fin b) (c : Finset (Fin a) → ℤ)
    (J : Finset (Fin a)) : extendCoefficients f c (J.map f) = c J := by
  simp [extendCoefficients, Finset.preimage_map]

private lemma extend_coefficients_eq_zero {a b : ℕ} (f : Fin a ↪ Fin b) (c : Finset (Fin a) → ℤ)
    (J : Finset (Fin b)) (hIndexJ : ¬ ∃ J₀ : Finset (Fin a), J₀.map f = J) : extendCoefficients f c J = 0 := by
  unfold extendCoefficients
  split_ifs with h
  · exact absurd ⟨_, h⟩ hIndexJ
  · rfl

private lemma value_extend_coefficients {R : Type} [CommRing R] {a b : ℕ} (f : Fin a ↪ Fin b)
    (s : Fin b → R) (c : Finset (Fin a) → ℤ) : value2 s (extendCoefficients f c) = value2 (s ∘ f) c := by
  unfold value2
  rw [← Finset.sum_subset (Finset.subset_univ
    (Finset.univ.map (Finset.mapEmbedding f).toEmbedding))]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun J _ => ?_
    simp only [RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply, extend_coefficients_map,
      squarefree_derivative_empty, Finset.prod_map, Function.comp_apply]
  · intro J _ hIndexJ
    rw [extend_coefficients_eq_zero f c J, Int.cast_zero, zero_mul]
    rintro ⟨J₀, rfl⟩
    exact hIndexJ (Finset.mem_map_of_mem _ (Finset.mem_univ J₀))

private lemma weight_bound_extend_coefficients {a b : ℕ} (f : Fin a ↪ Fin b) {c : Finset (Fin a) → ℤ}
    {ℓ B : ℝ} (hB : 0 ≤ B) (h : WeightedCoefficientBound ℓ c B) : WeightedCoefficientBound ℓ (extendCoefficients f c) B := by
  intro J
  by_cases hIndexJ : ∃ J₀ : Finset (Fin a), J₀.map f = J
  · obtain ⟨J₀, rfl⟩ := hIndexJ
    rw [extend_coefficients_map, Finset.card_map]
    exact h J₀
  · rw [extend_coefficients_eq_zero f c J hIndexJ]
    simpa using hB

private lemma bounded_integral_presentation_mono {F : Type} [Field F] [NumberField F] {r : ℕ}
    {s : Fin r → 𝓞 F} {Λ Λ' : ℝ} (h : BoundedIntegralPresentation s Λ) (hΛ : Λ ≤ Λ') :
    BoundedIntegralPresentation s Λ' := by
  have he : Real.exp Λ ≤ Real.exp Λ' := Real.exp_le_exp.mpr hΛ
  refine ⟨fun x => ?_, fun x hx => ?_⟩
  · obtain ⟨c, hc, hle⟩ := h.lift x
    refine ⟨c, hc, fun J => (hle J).trans ?_⟩
    have : 0 ≤ 1 + house (x : F) := by linarith [house_nonneg (x : F)]
    gcongr
  · obtain ⟨c, hc, hle⟩ := h.controlled_approx_of_same_point x hx
    exact ⟨c, hc, fun J => (hle J).trans he⟩

private lemma coe_ring_of_integers_int_cast {F : Type} [Field F] (u : ℤ) :
    ((u : 𝓞 F) : F) = (u : F) := by
  rw [RingOfIntegers.coe_eq_algebraMap, map_intCast]

private lemma coe_add_int_cast {F : Type} [Field F] (x : 𝓞 F) (u : ℤ) :
    ((x + u : 𝓞 F) : F) = (x : F) + u := by
  rw [RingOfIntegers.coe_eq_algebraMap, map_add, map_intCast]

private def avoidanceShift {F : Type} [Field F] [NumberField F] (K : ℕ) (x : 𝓞 F) : ℤ :=
  K + 1 + ⌈house (x : F)⌉

private lemma shift_ne_bounded_integer {F : Type} [Field F] [NumberField F] (K : ℕ) (x : 𝓞 F) (u : ℤ)
    (hu : |u| ≤ K) : x + (avoidanceShift K x : 𝓞 F) ≠ u := by
  intro h
  have hF : (x : F) = ((u - avoidanceShift K x : ℤ) : F) := by
    have := congrArg (fun y : 𝓞 F => (y : F)) h
    rw [coe_add_int_cast, coe_ring_of_integers_int_cast] at this
    push_cast
    linear_combination this
  have hh := congrArg house hF
  rw [house_intCast] at hh
  have hc : house (x : F) ≤ (⌈house (x : F)⌉ : ℝ) := Int.le_ceil _
  have hu' : (u : ℝ) ≤ K := by
    have : (|u| : ℝ) ≤ K := by exact_mod_cast hu
    linarith [le_abs_self (u : ℝ)]
  have habs : ((avoidanceShift K x : ℤ) : ℝ) - u ≤ |(u : ℝ) - avoidanceShift K x| := by
    rw [abs_sub_comm]
    exact le_abs_self _
  push_cast at hh
  simp only [avoidanceShift] at habs hh
  push_cast at habs hh
  linarith

private lemma abs_avoidance_shift_le {F : Type} [Field F] [NumberField F] (K : ℕ) (x : 𝓞 F) :
    |(avoidanceShift K x : ℝ)| ≤ house (x : F) + K + 2 := by
  have h0 : 0 ≤ house (x : F) := house_nonneg _
  have hc0 : (0 : ℝ) ≤ ⌈house (x : F)⌉ := by exact_mod_cast Int.ceil_nonneg h0
  have hc1 : (⌈house (x : F)⌉ : ℝ) < house (x : F) + 1 := Int.ceil_lt_add_one _
  unfold avoidanceShift
  push_cast
  rw [abs_of_nonneg (by positivity)]
  linarith

private lemma house_add_avoidance_shift_le {F : Type} [Field F] [NumberField F] (K : ℕ) (x : 𝓞 F) :
    house (((x + (avoidanceShift K x : 𝓞 F) : 𝓞 F)) : F) ≤ 2 * house (x : F) + K + 2 := by
  have h := house_add_le (x : F) ((avoidanceShift K x : ℤ) : F)
  rw [house_intCast] at h
  have := abs_avoidance_shift_le K x
  rw [coe_add_int_cast]
  push_cast at h
  linarith

private lemma linear_sum_le_twice_exp_bound {H X Y g : ℝ} (hH : H ≤ X) (hX : 1 ≤ X) (hY : 1 ≤ Y)
    (hg : Real.exp 1 * X * Y ≤ g) : 2 * H + Y + 1 ≤ 2 * g := by
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hX) (sub_nonneg.mpr hY),
    mul_le_mul_of_nonneg_right he (by positivity : (0 : ℝ) ≤ X * Y)]

private lemma log_root_discriminant_nonneg (F : Type) [Field F] [NumberField F] : 0 ≤ logRootDiscriminant F := by
  unfold logRootDiscriminant
  refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _)
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

private lemma one_le_finrank_real (F : Type) [Field F] [NumberField F] : (1 : ℝ) ≤ finrank ℚ F := by
  exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)

private lemma one_le_log_approximation_scale (F : Type) [Field F] [NumberField F] :
    1 ≤ logApproximationScale F := by
  have hl := log_root_discriminant_nonneg F
  have hn := one_le_finrank_real F
  have h6 : (6 : ℝ) ≤ 3 * idealApproximationConstant F := by
    unfold idealApproximationConstant
    nlinarith [Real.one_le_exp hl, mul_le_mul hn hn zero_le_one (by linarith)]
  have h1 : (1 : ℝ) < Real.log 6 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  unfold logApproximationScale
  linarith [Real.log_le_log (by norm_num) h6]

private lemma degree_and_constant_le_exp_scale (F : Type) [Field F] [NumberField F] :
    (finrank ℚ F : ℝ) ≤ Real.exp (logApproximationScale F) ∧
      idealApproximationConstant F ≤ Real.exp (logApproximationScale F) := by
  have hl := log_root_discriminant_nonneg F
  have hn := one_le_finrank_real F
  have hc : 0 < idealApproximationConstant F := by unfold idealApproximationConstant; positivity
  have he : Real.exp (logApproximationScale F) = 3 * idealApproximationConstant F * Real.exp (logRootDiscriminant F) := by
    unfold logApproximationScale
    rw [Real.exp_add, Real.exp_log (by positivity)]
  have h1 := Real.one_le_exp hl
  have hFinrankLe : (finrank ℚ F : ℝ) ≤ idealApproximationConstant F := by
    unfold idealApproximationConstant
    nlinarith [mul_le_mul hn hn zero_le_one (by linarith)]
  constructor <;> nlinarith

private lemma one_add_log_degree_le_clog_bound (F : Type) [Field F] [NumberField F] :
    1 + Real.log (finrank ℚ F) ≤ dual_core_variant F := by
  have hn := one_le_finrank_real F
  have hp : (finrank ℚ F : ℝ) ≤ 2 ^ Nat.clog 2 (finrank ℚ F) := by
    exact_mod_cast Nat.le_pow_clog (by norm_num) (finrank ℚ F)
  have hl : Real.log (finrank ℚ F) ≤ Nat.clog 2 (finrank ℚ F) * Real.log 2 := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by linarith) hp
  have h2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have h0 : (0 : ℝ) ≤ Nat.clog 2 (finrank ℚ F) := Nat.cast_nonneg _
  unfold dual_core_variant
  push_cast
  nlinarith

private lemma approximation_product_le_exp (F : Type) [Field F] [NumberField F] :
    8 * dual_core_variant F * finrank ℚ F * idealApproximationConstant F ≤
      Real.exp (10 * dual_core_variant F * logApproximationScale F) := by
  obtain ⟨hn, hc⟩ := degree_and_constant_le_exp_scale F
  have hD := one_le_log_approximation_scale F
  have hd : (2 : ℝ) ≤ dual_core_variant F := by
    have : 2 ≤ dual_core_variant F := Nat.le_add_left 2 _
    exact_mod_cast this
  have hLowerBound33 : (8 : ℝ) ≤ Real.exp 7 := by linarith [Real.add_one_le_exp (7 : ℝ)]
  have hDegLeExp : (dual_core_variant F : ℝ) ≤ Real.exp (dual_core_variant F * logApproximationScale F) := by
    have := Real.add_one_le_exp ((dual_core_variant F : ℝ) * logApproximationScale F)
    nlinarith
  calc 8 * (dual_core_variant F : ℝ) * finrank ℚ F * idealApproximationConstant F
      ≤ Real.exp 7 * Real.exp (dual_core_variant F * logApproximationScale F) * Real.exp (logApproximationScale F) *
          Real.exp (logApproximationScale F) := by
        gcongr
        unfold idealApproximationConstant
        have := log_root_discriminant_nonneg F
        positivity
    _ = Real.exp (7 + dual_core_variant F * logApproximationScale F + logApproximationScale F + logApproximationScale F) := by
        simp only [Real.exp_add]
    _ ≤ Real.exp (10 * dual_core_variant F * logApproximationScale F) := by
        apply Real.exp_le_exp.mpr
        nlinarith

private lemma degree_scale_estimates {d D L : ℝ} (hd : 2 ≤ d) (hD : 1 ≤ D) (hDL : D ≤ L) :
    1 + 200 * d * D + (L - D) ≤ 300 * d * L ∧ 10 * d * D ≤ 300 * d * L ∧
      3 * D ≤ 200 * d * D ∧ 1 ≤ 300 * d * L ∧
      (300 * d * L + 2) * (9 * d) ≤ 10 ^ 5 * d ^ 2 * L ∧ 10 ^ 5 * d ^ 2 * D ≤ 10 ^ 5 * d ^ 2 * L ∧
      10 * (10 ^ 5 * d ^ 2 * L) + 5 ≤ 2 * 10 ^ 6 * d ^ 2 * L ∧
      D + 4 * d ^ 2 + 9 * d ≤ 2 * 10 ^ 6 * d ^ 2 * L := by
  have h1 : 2 ≤ d * D := by nlinarith
  have h3 : d * D ≤ d * L := mul_le_mul_of_nonneg_left hDL (by linarith)
  have h4 : 4 ≤ d ^ 2 := by nlinarith
  have h5 : d ≤ d ^ 2 := by nlinarith
  have h6 : d ^ 2 ≤ d ^ 2 * L := le_mul_of_one_le_right (by positivity) (by linarith)
  have h7 : d ^ 2 * D ≤ d ^ 2 * L := mul_le_mul_of_nonneg_left hDL (by positivity)
  have hLowerBound33 : d ≤ d * L := le_mul_of_one_le_right (by linarith) (by linarith)
  have hSqMul : d ^ 2 * L = d * (d * L) := by ring
  have hDLeMul : d * L ≤ d * (d * L) := le_mul_of_one_le_left (by linarith) (by linarith)
  have hLLeMul : L ≤ d * L := le_mul_of_one_le_left (by linarith) (by linarith)
  have h12 : D ≤ d * D := le_mul_of_one_le_left (by linarith) (by linarith)
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_, by linarith, by linarith,
    by linarith⟩
  nlinarith

theorem assemble_bounded_presentation : shiftedPresentationReduction := by
  intro hExistsRS hCF hSE F _ _ K θ hθ
  obtain ⟨r₀, s₀, hr₀, hs₀, hRSSpec⟩ := hExistsRS F
  have hTwoLeDeg : 2 ≤ dual_core_variant F := Nat.le_add_left 2 _
  have hd : (2 : ℝ) ≤ dual_core_variant F := by exact_mod_cast hTwoLeDeg
  have hD := one_le_log_approximation_scale F
  have hK1 : (1 : ℝ) ≤ (K : ℝ) + 1 := by linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
  have hK : 0 ≤ Real.log ((K : ℝ) + 1) := Real.log_nonneg hK1
  set L : ℝ := logApproximationScale F + Real.log ((K : ℝ) + 1) with hL
  have hOneLeL : 1 ≤ L := by linarith
  obtain ⟨hBaseSpec, hLogBound, hBMonic, hThetaSpec, hMuSpec, hDerivValue, hAuxRelation, hConclusion⟩ :=
    degree_scale_estimates (d := (dual_core_variant F : ℝ)) (D := logApproximationScale F) (L := L) hd hD (by linarith)
  set A : ℝ := 300 * dual_core_variant F * L with hA
  set g : ℕ := ⌈Real.exp A⌉₊ with hg
  have hgA : Real.exp A ≤ g := Nat.le_ceil _
  have hGLtExp : (g : ℝ) < Real.exp A + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
  have hExpMulLe : Real.exp 1 * Real.exp (200 * dual_core_variant F * logApproximationScale F) * ((K : ℝ) + 1) ≤ g := by
    refine le_trans ?_ hgA
    rw [← Real.exp_log (by linarith : (0 : ℝ) < (K : ℝ) + 1), ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  have hX1 : 1 ≤ Real.exp (200 * dual_core_variant F * logApproximationScale F) := Real.one_le_exp (by positivity)
  have hTwoLeExpOne : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hXY : 1 ≤ Real.exp (200 * dual_core_variant F * logApproximationScale F) * ((K : ℝ) + 1) :=
    one_le_mul_of_one_le_of_one_le hX1 hK1
  have he1 : Real.exp 1 ≤ g := by
    refine le_trans ?_ hExpMulLe
    rw [mul_assoc]
    exact le_mul_of_one_le_right (Real.exp_pos 1).le hXY
  have h2K : 2 * ((K : ℝ) + 1) ≤ g := by
    refine le_trans ?_ hExpMulLe
    have hTwoLeExp : 2 ≤ Real.exp 1 * Real.exp (200 * dual_core_variant F * logApproximationScale F) := by
      have := mul_le_mul hTwoLeExpOne hX1 zero_le_one (Real.exp_pos 1).le
      linarith
    exact mul_le_mul_of_nonneg_right hTwoLeExp (by linarith)
  have hTwoKLtG : 2 * (K : ℝ) < g := by linarith
  have hg1 : (1 : ℝ) ≤ g := by linarith
  have hGLowerBound : 8 * dual_core_variant F * finrank ℚ F * idealApproximationConstant F ≤ (g : ℝ) := by
    refine (approximation_product_le_exp F).trans (le_trans ?_ hgA)
    apply Real.exp_le_exp.mpr
    linarith
  obtain ⟨t, c, ht, hframe, hCFSpec⟩ := hCF F g hGLowerBound
  set ℓ : ℝ := Real.log (2 * (g : ℝ)) with hℓ
  have hExpEll : Real.exp ℓ = 2 * g := Real.exp_log (by positivity)
  have hOneLeEll : 1 ≤ ℓ := by
    rw [hℓ, Real.le_log_iff_exp_le (by positivity)]
    linarith
  have hEllLe : ℓ ≤ A + 2 := by
    rw [hℓ, Real.log_le_iff_le_exp (by positivity), Real.exp_add]
    have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have hA2 : (2 : ℝ) ≤ Real.exp A := by linarith [Real.add_one_le_exp A]
    have := mul_le_mul_of_nonneg_left h3 (Real.exp_pos A).le
    linarith
  let v₀ : Fin r₀ → ℤ := fun i => avoidanceShift K (s₀ i)
  let s' : Fin (r₀ + (dual_core_variant F + 1) + 1) → 𝓞 F :=
    Fin.append (Fin.append (fun i => s₀ i + (v₀ i : 𝓞 F)) t)
      (fun _ : Fin 1 => θ + (avoidanceShift K θ : 𝓞 F))
  let e₀ : Fin r₀ ↪ Fin (r₀ + (dual_core_variant F + 1) + 1) :=
    ⟨fun i => Fin.castAdd 1 (Fin.castAdd (dual_core_variant F + 1) i), fun a b h => by
      simpa [Fin.ext_iff] using h⟩
  let e₁ : Fin (dual_core_variant F + 1) ↪ Fin (r₀ + (dual_core_variant F + 1) + 1) :=
    ⟨fun j => Fin.castAdd 1 (Fin.natAdd r₀ j), fun a b h => by
      simpa [Fin.ext_iff] using h⟩
  have hs'₀ : ∀ i, s' (Fin.castAdd 1 (Fin.castAdd (dual_core_variant F + 1) i)) = s₀ i + (v₀ i : 𝓞 F) :=
    fun i => by simp only [s', Fin.append_left]
  have hSPrimeT : ∀ j, s' (Fin.castAdd 1 (Fin.natAdd r₀ j)) = t j := fun j => by
    simp only [s', Fin.append_left, Fin.append_right]
  have hSPrimeLast : s' (Fin.natAdd (r₀ + (dual_core_variant F + 1)) 0) = θ + (avoidanceShift K θ : 𝓞 F) := by
    simp [s', Fin.append_right]
  have hHouseTheta : house ((θ : 𝓞 F) : F) ≤ Real.exp (200 * dual_core_variant F * logApproximationScale F) :=
    hθ.trans (Real.exp_le_exp.mpr (by linarith))
  have hHouseImpl : ∀ x : 𝓞 F, house (x : F) ≤ Real.exp (200 * dual_core_variant F * logApproximationScale F) →
      2 * house (x : F) + K + 2 ≤ 2 * g := fun x hx => by
    have := linear_sum_le_twice_exp_bound hx hX1 hK1 hExpMulLe
    linarith
  have hHouseSPrime : ∀ i, house ((s' i : 𝓞 F) : F) ≤ Real.exp ℓ := by
    intro i
    rw [hExpEll]
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · rw [hs'₀ i]
        exact (house_add_avoidance_shift_le K (s₀ i)).trans (hHouseImpl _ (hs₀ i))
      · rw [hSPrimeT j]
        exact (ht j).1
    · rw [Subsingleton.elim j 0, hSPrimeLast]
      exact (house_add_avoidance_shift_le K θ).trans (hHouseImpl _ hHouseTheta)
  set Λ₁ : ℝ := 10 ^ 5 * (dual_core_variant F : ℝ) ^ 2 * L with hLambdaDef4
  have hr' : ((r₀ + (dual_core_variant F + 1) + 1 : ℕ) : ℝ) ≤ 9 * dual_core_variant F := by
    have : r₀ + (dual_core_variant F + 1) + 1 ≤ 9 * dual_core_variant F := by omega
    exact_mod_cast this
  have hEllMulLe : ℓ * ((r₀ + (dual_core_variant F + 1) + 1 : ℕ) : ℝ) ≤ Λ₁ := by
    have h0 : (0 : ℝ) ≤ ((r₀ + (dual_core_variant F + 1) + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    calc ℓ * ((r₀ + (dual_core_variant F + 1) + 1 : ℕ) : ℝ) ≤ (A + 2) * (9 * dual_core_variant F) := by
          gcongr
      _ ≤ Λ₁ := by rw [hA, hLambdaDef4]; exact hMuSpec
  have hS0Bound : BoundedIntegralPresentation s₀ Λ₁ := bounded_integral_presentation_mono hRSSpec (by rw [hLambdaDef4]; exact hDerivValue)
  have hSPrimeBound : BoundedIntegralPresentation s' (10 * Λ₁ + 5) :=
    hSE F r₀ _ s₀ s' e₀ v₀ Λ₁ ℓ hS0Bound (fun i => hs'₀ i) hOneLeEll hEllMulLe
      (fun i => by
        rw [hExpEll]
        have := abs_avoidance_shift_le K (s₀ i)
        have := hHouseImpl _ (hs₀ i)
        have := house_nonneg ((s₀ i : 𝓞 F) : F)
        simp only [v₀]
        linarith)
      hHouseSPrime
  have hΛ : 10 * Λ₁ + 5 ≤ 2 * 10 ^ 6 * (dual_core_variant F : ℝ) ^ 2 * L := by rw [hLambdaDef4]; exact hAuxRelation
  have hG : (0 : ℝ) < (2 * g) ^ dual_core_variant F * g := by positivity
  refine ⟨r₀ + (dual_core_variant F + 1) + 1, s', Fin.natAdd (r₀ + (dual_core_variant F + 1)) 0,
    Fin.castAdd 1 (Fin.natAdd r₀ 0), avoidanceShift K θ, ℓ, ?_, ?_, hSPrimeLast, ?_, ?_⟩
  · omega
  · intro h
    have h' := congrArg Fin.val h
    simp only [Fin.val_natAdd, Fin.val_castAdd, Fin.val_zero] at h'
    omega
  · intro i u hu
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · rw [hs'₀ i]
        exact shift_ne_bounded_integer K (s₀ i) u hu
      · rw [hSPrimeT j]
        intro h
        obtain w : InfinitePlace F := Classical.arbitrary _
        have hw := (ht j).2 w
        have hu' : w ((t j : 𝓞 F) : F) = |(u : ℝ)| := by
          rw [h, ← InfinitePlace.norm_embedding_eq]
          simp
        have : (|u| : ℝ) ≤ K := by exact_mod_cast hu
        rw [hu'] at hw
        linarith
    · rw [Subsingleton.elim j 0, hSPrimeLast]
      exact shift_ne_bounded_integer K θ u hu
  · refine ⟨bounded_integral_presentation_mono hSPrimeBound hΛ, hHouseSPrime, ⟨by linarith, ?_, ?_⟩, ?_⟩
    · linarith
    · have hb := one_add_log_degree_le_clog_bound F
      have hLogNonneg : 0 ≤ 1 + Real.log (finrank ℚ F) := by
        linarith [Real.log_natCast_nonneg (finrank ℚ F)]
      have hsq : (1 + Real.log (finrank ℚ F)) ^ 2 ≤ (dual_core_variant F : ℝ) ^ 2 := by gcongr
      unfold integralBasisConstant
      rw [Real.log_exp]
      linarith
    · refine ⟨fun i => extendCoefficients e₁ (c i), (2 * g) ^ dual_core_variant F * g, hG, ?_, fun i => ?_⟩
      · have : (fun i => value2 s' (extendCoefficients e₁ (c i))) = fun i => value2 t (c i) :=
          funext fun i => by rw [value_extend_coefficients, show s' ∘ e₁ = t from funext hSPrimeT]
        rw [this]
        exact hframe
      · exact weight_bound_extend_coefficients e₁ (by positivity) (hCFSpec i)

theorem bounded_presentation_reduction : shiftedPresentationReduction := assemble_bounded_presentation

end ArithmeticCore.NumberFields
