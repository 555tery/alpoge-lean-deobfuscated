/- Reading edition
Converts prime power approximation into frame data with auxiliary estimates and assembles
Frobenius parameters using interval selection, coordinate bounds and moment estimates.
-/

import P.NumberFields.S.ScaledLatticeRealizationAndFrobeniusData

section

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
  obtain ⟨ζ', ξ, scheme_tensor_admissible, cont, controlled_approx_of_same_point⟩ := h ne sub lam hl
  refine ⟨ζ', ξ, ⟨scheme_tensor_admissible, cont.exact, fun E a hE =>
    le_of_sq_le_sq ((controlled_approx_of_same_point E a hE).trans ?_) (by positivity)⟩, cont⟩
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

end

section

open scoped NNReal
namespace ArithmeticCore.NumberFields
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm ArithmeticCore.E
open ArithmeticCore.E.scaleParams (etaOfScale ceilLogPow)

private theorem twenty_le_scale {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (W : scaleParams.Setup2 d n) :
    (20 : ℝ) ≤ W.t := by
  linarith [W.special_linear.t_lower_bound.2.1, Nat.cast_nonneg (α := ℝ) n]

private theorem scale_pow_le_J_of_le_five_hundred {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (W : scaleParams.Setup2 d n) {i : ℕ}
    (hi : i ≤ 500) : W.t ^ i ≤ W.J := by
  have hb := W.special_linear.hTwentyLeB
  exact (pow_le_pow_right₀ (by linarith [twenty_le_scale W]) (by omega)).trans W.special_linear.hTPowLargeLeJ

private theorem prime_union_card_upper_bound {n : ℕ} {t J : ℝ} (ht : 0 < t) (hIndexJ : 0 < J)
    (htJ : t ^ 3 ≤ J) {𝔖 : Finset ℝ} (hc : 100 * (n : ℝ) * 𝔖.card ≤ t ^ 3)
    (B : ℝ → Fin n → Finset Nat.Primes)
    (hB : ∀ z ∈ 𝔖, ∀ j, ((B z j).card : ℝ) ≤ 2 * t⁻¹ ^ 3 * ScaleAssembly.primeDivisors J + 2 * J ^ 4) :
    ((𝔖.biUnion fun z => Finset.univ.biUnion (B z)).card : ℝ) ≤
      (ScaleAssembly.primeDivisors J : ℝ) / 50 + J ^ 5 := by
  set bound : ℝ := 2 * t⁻¹ ^ 3 * ScaleAssembly.primeDivisors J + 2 * J ^ 4 with hbound
  have hsum : (𝔖.biUnion fun z => Finset.univ.biUnion (B z)).card ≤
      ∑ z ∈ 𝔖, ∑ j : Fin n, (B z j).card :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun z _ => Finset.card_biUnion_le)
  have hCardSum : ((∑ z ∈ 𝔖, ∑ j : Fin n, (B z j).card : ℕ) : ℝ) ≤ 𝔖.card * n * bound := by
    push_cast
    calc ∑ z ∈ 𝔖, ∑ j : Fin n, ((B z j).card : ℝ) ≤ ∑ z ∈ 𝔖, ∑ _j : Fin n, bound :=
          Finset.sum_le_sum fun z hz => Finset.sum_le_sum fun j _ => hB z hz j
      _ = 𝔖.card * n * bound := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hTCubeInv : t ^ 3 * t⁻¹ ^ 3 = 1 := by field_simp
  have hinv : (n : ℝ) * 𝔖.card * t⁻¹ ^ 3 ≤ 1 / 100 := by
    calc (n : ℝ) * 𝔖.card * t⁻¹ ^ 3 ≤ (t ^ 3 / 100) * t⁻¹ ^ 3 :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (t ^ 3 * t⁻¹ ^ 3) / 100 := by ring
      _ = 1 / 100 := by rw [hTCubeInv]
  have hprimes := mul_le_mul_of_nonneg_right hinv (Nat.cast_nonneg (α := ℝ) (ScaleAssembly.primeDivisors J))
  have hScaledLe : (n : ℝ) * 𝔖.card * (2 * J ^ 4) ≤ J / 100 * (2 * J ^ 4) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hJPowNonneg : 0 ≤ J ^ 5 := by positivity
  calc ((𝔖.biUnion fun z => Finset.univ.biUnion (B z)).card : ℝ) ≤ 𝔖.card * n * bound :=
        le_trans (by exact_mod_cast hsum) hCardSum
    _ = 2 * ((n : ℝ) * 𝔖.card * t⁻¹ ^ 3 * ScaleAssembly.primeDivisors J) + (n : ℝ) * 𝔖.card * (2 * J ^ 4) := by
        rw [hbound]; ring
    _ ≤ (ScaleAssembly.primeDivisors J : ℝ) / 50 + J ^ 5 := by linarith

private theorem additive_degree_error_bounds {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (W : scaleParams.Setup2 d n) :
    0 ≤ W.certificateErrorBound ∧ W.certificateErrorBound ≤ ((ceilLogPow W.b W.t : ℕ) : ℝ) ^ 2 * W.J / W.t ^ 17 := by
  have hB := W.special_linear
  have hb := hB.hTwentyLeB
  have hTLower12 := twenty_le_scale W
  have hScalarCondition : 0 ≤ W.t := by linarith
  have hOneLeT : 1 ≤ W.t := by linarith
  have hc₀ : 0 ≤ W.c₀ := W.hA.nonneg
  have hDefEq : W.certificateErrorBound = 2 * W.t ^ 2 *
      (W.t ^ W.b * W.t ^ W.C + 2 * W.c₀ * (W.t ^ W.b * W.t ^ W.b * W.t ^ 10)) := by
    unfold scaleParams.Setup2.certificateErrorBound
    ring
  rw [hDefEq]
  refine ⟨by positivity, ?_⟩
  have hFourTPowLe : 4 * W.t ^ 19 ≤ W.t ^ W.b := by
    calc 4 * W.t ^ 19 ≤ W.t * W.t ^ 19 := by nlinarith [pow_nonneg hScalarCondition 19]
      _ = W.t ^ 20 := by ring
      _ ≤ W.t ^ W.b := pow_le_pow_right₀ hOneLeT (by omega)
  have hEightTPowLe : 8 * W.t ^ 31 ≤ W.J := by
    calc 8 * W.t ^ 31 ≤ W.t * W.t ^ 31 := by nlinarith [pow_nonneg hScalarCondition 31]
      _ = W.t ^ 32 := by ring
      _ ≤ W.J := scale_pow_le_J_of_le_five_hundred W (by norm_num)
  exact scaleParams.Setup2.additive_degree_error_bound W.t (W.t ^ W.b) (W.t ^ W.C) W.J W.c₀ _ hOneLeT hFourTPowLe
    (pow_nonneg hScalarCondition _) hB.t_pow_c_le hEightTPowLe hc₀ hB.t_lower_bound.2.2 scaleParams.log_pow_le_ceil

theorem exists_frobenius_data_with_sizes (hPrimeSel : primeIntervalSelection) (hCentered2 : scaleParams.CoordinateApproxExists) (hUpdate9 : scaleParams.UpdateGramAndWeightBounds)
    (hDataZ : scaleParams.PrimeIntervalLocalLaws) (hK : scaleParams.scaleMomentBounds)
    {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (W : scaleParams.Setup2 d n) (𝔖 : Finset ℝ)
    (h𝔖 : ∀ z ∈ 𝔖, W.t ^ 2 ≤ z ∧ z ≤ 2 * W.J) (hc : 100 * (n : ℝ) * 𝔖.card ≤ W.t ^ 3) :
    ∃ S : FrobeniusData d n, ParameterSet S W.b W.J W.t ∧ S.sizes = 𝔖 ∧ S.c₀ = W.c₀ ∧ S.ζ = W.ζ ∧ S.ζ' = W.ζ' ∧
      S.W ⊆ primeInterval W.J ∧ S.κ' = CoordinateModels.intervalFirstMomentSum (etaOfScale W.t) W.Λ ∧ S.lam = (ceilLogPow W.b W.t : ℝ≥0) := by
  have hB := W.special_linear
  have hb := hB.hTwentyLeB
  have hTLower12 := twenty_le_scale W
  have hScalarCondition : 0 ≤ W.t := by linarith
  have hTPos : 0 < W.t := by linarith
  have hJPos : 0 < W.J := by linarith [hB.powerBound3]
  have hJ1 : 1 ≤ W.J := by linarith [hB.powerBound3]
  have hSqLeJ : (361 : ℝ) ^ 2 ≤ W.J := by
    have h4 : (20 : ℝ) ^ 4 ≤ W.t ^ 4 := pow_le_pow_left₀ (by norm_num) hTLower12 4
    have := scale_pow_le_J_of_le_five_hundred W (i := 4) (by norm_num)
    norm_num at h4 ⊢
    linarith
  have hTSqLe : W.t ^ 2 ≤ 2 * W.J := by linarith [scale_pow_le_J_of_le_five_hundred W (i := 2) (by norm_num)]
  have hTCubeLe : W.t ^ 3 ≤ W.J := scale_pow_le_J_of_le_five_hundred W (by norm_num)
  have hlift : ∀ (z : ℝ) (j : Fin n), ∃ (y : A.M.F) (B : Finset Nat.Primes),
      W.t ^ 2 ≤ z ∧ z ≤ 2 * W.J →
      A.isFiniteBasic y ∧ LocalModels.IsIntegerStep y W.integerStepBound ∧
        d.D y ≤ (1 + W.sqrtSlack) * ((j : ℕ) + 1) * scaleParams.ackermannBound2 W.t W.Λ * z + W.certificateErrorBound ∧
        (B.card : ℝ) ≤ 2 * W.t⁻¹ ^ 3 * ScaleAssembly.primeDivisors W.J + 2 * W.J ^ 4 ∧
        ∀ P ∈ primeInterval W.J, P ∉ B → ∃ E,
          ModApprox ((P : ℕ) ^ n) (fun _ : Unit => PrimeCoordinates.centeredCoord z 0) E (W.J⁻¹ ^ 4) ∧
            dist (A.restrictValue P y) (W.ζ P E (Pi.single ((), j) 1)) ≤ W.approxErrorBound := by
    intro z j
    by_cases hz : W.t ^ 2 ≤ z ∧ z ≤ 2 * W.J
    · obtain ⟨y, B, h⟩ := hCentered2 W j z hz.1 hz.2
      exact ⟨y, B, fun _ => h⟩
    · obtain ⟨y, B, -⟩ := hCentered2 W j (W.t ^ 2) le_rfl hTSqLe
      exact ⟨y, B, fun h => absurd h hz⟩
  choose y B hProps4 using hlift
  set primeUnion : Finset Nat.Primes := 𝔖.biUnion fun z => Finset.univ.biUnion fun j : Fin n => B z j
  have hUnionCard : (primeUnion.card : ℝ) ≤ (ScaleAssembly.primeDivisors W.J : ℝ) / 50 + W.J ^ 5 :=
    prime_union_card_upper_bound hTPos hJPos hTCubeLe hc B fun z hz j => by
      obtain ⟨-, -, -, hcard, -⟩ := hProps4 z j (h𝔖 z hz)
      exact hcard
  obtain ⟨hcard, hSubsetProp⟩ := hPrimeSel W.J hSqLeJ primeUnion hUnionCard
  have hsub : primeInterval W.J \ primeUnion ⊆ primeInterval W.J := Finset.sdiff_subset
  have hKW := hK W
  refine ⟨{
    c₀ := W.c₀
    hA := W.hA
    W := primeInterval W.J \ primeUnion
    pmin := ⌈W.J ^ 10⌉₊
    logP2 := 11 * W.t
    hP := fun P hP => by
      obtain ⟨-, -, hceil, hPBound⟩ := hSubsetProp P (hsub hP)
      exact ⟨hceil, hPBound.trans (by linarith [hB.hLogLe46])⟩
    lam := (ceilLogPow W.b W.t : ℝ≥0)
    κ := scaleParams.ackermannBound2 W.t W.Λ
    κ₁ := scaleParams.linearBudget W.t W.Λ
    κ' := CoordinateModels.intervalFirstMomentSum (etaOfScale W.t) W.Λ
    kappa_nonneg3 := le_trans (by positivity) hKW.1
    firstStandardForm := W.gramScale
    ζ := W.ζ
    ζ' := W.ζ'
    scheme_tensor_admissible := fun P hP => (hDataZ W P (hsub hP)).1
    unit := fun P hP => by
      obtain ⟨-, -, -, hunit⟩ := hDataZ W P (hsub hP)
      exact hunit
    exact := fun P hP => (hDataZ W P (hsub hP)).2.1
    controlled_approx_of_same_point := fun P hP => by
      obtain ⟨-, -, hApproxDist, -⟩ := hDataZ W P (hsub hP)
      exact hApproxDist
    rhoRight2 := W.updateWeightBound
    finalCost := fun P hP => (hUpdate9 W).1 P (hsub hP)
    sizes := 𝔖
    sqLe := fun z hz => le_trans (pow_nonneg hScalarCondition 2) (h𝔖 z hz).1
    rhoLeft := W.integerStepBound
    hL := W.sqrtSlack
    bounds_spec := W.certificateErrorBound
    eL := W.approxErrorBound
    scale25 := W.J⁻¹ ^ 4
    lift := y
    lift_spec3 := by
      intro z hz j
      obtain ⟨hfin, hPrimeProp, hExtraProp, -, hApproxDist⟩ := hProps4 z j (h𝔖 z hz)
      refine ⟨hfin, hPrimeProp, hExtraProp,
        fun P hP => hApproxDist P (hsub hP) fun hMem => (Finset.mem_sdiff.1 hP).2 ?_⟩
      exact Finset.mem_biUnion.2 ⟨z, hz, Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hMem⟩⟩
    depth5 := ⌊W.J ^ (1 / 4 : ℝ)⌋₊
    Db := W.J ^ 3
    η := W.J⁻¹ ^ 2
    one_le := Nat.le_floor (by rw [Nat.cast_one]; exact Real.one_le_rpow hJ1 (by norm_num))
    inv_sq_pos := pow_pos (inv_pos.2 hJPos) 2 }, ?_, rfl, rfl, rfl, rfl, hsub, rfl, rfl⟩
  refine
    { card := hcard
      joinShiftedUnit := fun P hP => by
        obtain ⟨hlo, hhi, -, -⟩ := hSubsetProp P (hsub hP)
        exact ⟨hlo, hhi⟩
      pmin := Nat.le_ceil _
      logP2 := rfl
      c₀ := hB.t_lower_bound.2.2
      lam := NNReal.coe_natCast _
      ackermannBound2 := ?_
      firstStandardForm := ?_
      rhoRight2 := ?_
      rhoLeft := Nat.floor_le (pow_nonneg hScalarCondition _)
      hL := rfl
      bounds_spec := ?_
      eL := ?_
      scale25 := ⟨by positivity, le_rfl⟩
      sizes := h𝔖
      depth5 := rfl
      Db := rfl
      η := rfl }
  all_goals simp only [NNReal.coe_natCast]
  · exact hKW
  · unfold scaleParams.Setup2.gramScale etaOfScale
    refine ⟨by positivity, le_of_eq ?_⟩
    ring
  · exact (hUpdate9 W).2
  · exact additive_degree_error_bounds W
  · unfold scaleParams.Setup2.approxErrorBound
    have hFiveLeB : 5 ≤ W.b := by omega
    refine scaleParams.Setup2.reduction_error_bound W.t _ (W.b - 5) hTLower12 (by omega) ?_
    rw [← pow_add, Nat.sub_add_cancel hFiveLeB]
    exact scaleParams.log_pow_le_ceil

end ArithmeticCore.NumberFields

end
