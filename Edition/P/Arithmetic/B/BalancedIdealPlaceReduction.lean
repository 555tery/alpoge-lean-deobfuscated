/- Reading edition
Constructs a balanced principal multiple of a nonzero ideal and combines ideal norm
identities with bounded remainders to establish the place reduction.
-/

import P.Arithmetic.P.PrimePowerCongruenceSelectors
import P.NumberFields.B.BoundedIntegralPowerDecompositionPart2
import P.NumberFields.N.NumberFieldApproximationConstantBoundsPart2
import P.NumberFields.N.NormalizedLogNormIdentitiesPart2
import P.NumberFields.L.LogHouseProductAndNormBoundsPart2

noncomputable section
namespace ArithmeticCore.Flat
namespace PlaceReduction
open NumberField IsDedekindDomain Module MvPolynomial ArithmeticCore.HeightElimination ArithmeticCore.NumberFields
open ArithmeticCore.NumberFields.CoordDual.Data2 (logApproximationFactor)
open scoped nonZeroDivisors

variable {F : Type} [Field F] [NumberField F]

theorem exists_balanced_principal_multiple (hB : fractionalIdealPlaceBounds) (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) :
    ∃ (u : 𝓞 F) (m : Ideal (𝓞 F)), u ≠ 0 ∧ Ideal.span {u} = I * m ∧
      (∀ w : InfinitePlace F, house (u : F) ≤ 3 * w (u : F)) ∧
      logHouse u ≤ logApproximationFactor F + Real.log (Ideal.absNorm I : ℝ) / finrank ℚ F ∧ 0 < Ideal.absNorm m ∧
      Real.log (Ideal.absNorm m : ℝ) ≤ finrank ℚ F * logApproximationFactor F := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hμ : 2 ≤ idealApproximationConstant F := (ArithmeticCore.NumberFields.CoordDual.Data2.number_field_constant_bounds F).2.1
  have hNormIPos : 0 < Ideal.absNorm I := Nat.pos_of_ne_zero (by rwa [ne_eq, Ideal.absNorm_eq_zero_iff])
  have hN : (0 : ℝ) < Ideal.absNorm I := Nat.cast_pos.2 hNormIPos
  have hN1 : (1 : ℝ) ≤ Ideal.absNorm I := Nat.one_le_cast.2 hNormIPos
  set t : ℝ := (Ideal.absNorm I : ℝ) ^ ((1 : ℝ) / finrank ℚ F) with htDef
  have ht : 0 < t := Real.rpow_pos_of_pos hN _
  have hOneLeT : 1 ≤ t := Real.one_le_rpow hN1 (by positivity)
  have htd : t ^ finrank ℚ F = Ideal.absNorm I := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le, one_div_mul_cancel hd.ne', Real.rpow_one]
  obtain ⟨v, hVMem, hw⟩ := hB F (I : FractionalIdeal (𝓞 F)⁰ F) (fun _ => t)
    (FractionalIdeal.coeIdeal_ne_zero.2 hI) (fun _ => ht) (by
      rw [FractionalIdeal.coeIdeal_absNorm, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, htd]; simp)
  obtain ⟨u, hUMem, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hVMem
  have hw1 : ∀ w : InfinitePlace F, 1 ≤ w (u : F) := fun w =>
    le_trans (by nlinarith) (hw w).1
  have hu0 : u ≠ 0 := by
    rintro rfl
    have := hw1 (Classical.arbitrary _)
    norm_num at this
  have hInd2 : ∀ w : InfinitePlace F, w (u : F) ≤ 3 * idealApproximationConstant F * t := fun w => (hw w).2
  have hB1 : 1 ≤ 3 * idealApproximationConstant F * t := by nlinarith
  have hLogPlaceBound : Real.log (3 * idealApproximationConstant F * t) = logApproximationFactor F + Real.log (Ideal.absNorm I : ℝ) / finrank ℚ F := by
    rw [Real.log_mul (by positivity) ht.ne', htDef, Real.log_rpow hN, ArithmeticCore.NumberFields.CoordDual.Data2.logApproximationFactor]
    ring
  have hh : house (u : F) ≤ 3 * idealApproximationConstant F * t := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun φ => ?_
    have e1 : (canonicalEmbedding F (u : F)) φ = φ (u : F) := by simp
    rw [e1]
    have := hInd2 (InfinitePlace.mk φ)
    rwa [InfinitePlace.apply] at this
  have hSpanLeI : Ideal.span {u} ≤ I := (Ideal.span_singleton_le_iff_mem _).2 hUMem
  obtain ⟨m, hm⟩ := Ideal.dvd_iff_le.2 hSpanLeI
  have hSpanNeBot : Ideal.span {u} ≠ ⊥ := by rwa [ne_eq, Ideal.span_singleton_eq_bot]
  have hmb : m ≠ ⊥ := by
    rintro rfl
    exact hSpanNeBot (by rw [hm, Ideal.mul_bot])
  have hNormMPos : 0 < Ideal.absNorm m := Nat.pos_of_ne_zero (by rwa [ne_eq, Ideal.absNorm_eq_zero_iff])
  refine ⟨u, m, hu0, hm, fun w => ?_, hLogPlaceBound ▸ ArithmeticCore.NumberFields.CoordDual.Data2.BoundedPowerDecomposition.log_house_le_log_of_places_le u hB1 hInd2, hNormMPos, ?_⟩
  · have := (hw w).1
    nlinarith
  have hnorm := ArithmeticCore.NumberFields.CoordDual.Data2.BoundedPowerDecomposition.abs_norm_span_le_pow_of_places_le u hInd2
  rw [hm, map_mul, Nat.cast_mul, mul_pow, htd] at hnorm
  have hm' : (Ideal.absNorm m : ℝ) ≤ (3 * idealApproximationConstant F) ^ finrank ℚ F := by
    rw [mul_comm] at hnorm
    exact le_of_mul_le_mul_right (by linarith) hN
  calc Real.log (Ideal.absNorm m : ℝ) ≤ Real.log ((3 * idealApproximationConstant F) ^ finrank ℚ F) :=
        Real.log_le_log (Nat.cast_pos.2 hNormMPos) hm'
    _ = finrank ℚ F * logApproximationFactor F := by rw [Real.log_pow, ArithmeticCore.NumberFields.CoordDual.Data2.logApproximationFactor]

theorem height_bound_of_unit_outside (x : 𝓞 F) (hx : x ≠ 0) :
    Real.log (Ideal.absNorm (Ideal.span {x}) : ℝ) = finrank ℚ F * logNorm2 x := by
  rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs]
  exact ArithmeticCore.NumberFields.CoordDual.Data2.LogNormProperties.log_abs_norm_eq_degree_mul_log_norm x hx

theorem absNorm_span_pos (x : 𝓞 F) (hx : x ≠ 0) : (0 : ℝ) < Ideal.absNorm (Ideal.span {x}) := by
  refine Nat.cast_pos.2 (Nat.pos_of_ne_zero ?_)
  rw [ne_eq, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
  exact hx

theorem log_absNorm_span_prime_product (S : Finset (HeightOneSpectrum (𝓞 F))) (e : HeightOneSpectrum (𝓞 F) → ℕ) {Δ Θ : 𝓞 F}
    (hΔ : Δ ≠ 0) (hΘ : Θ ≠ 0) :
    Real.log (Ideal.absNorm (Ideal.span {Δ} * (Ideal.span {Θ} * ∏ w ∈ S, w.asIdeal ^ e w)) : ℝ) =
      finrank ℚ F * logNorm2 Δ + (finrank ℚ F * logNorm2 Θ + ∑ w ∈ S, (e w : ℝ) * mass2 w) := by
  have hw : ∀ w : HeightOneSpectrum (𝓞 F), (0 : ℝ) < Ideal.absNorm w.asIdeal := fun w =>
    Nat.cast_pos.2 (Nat.pos_of_ne_zero (by rw [ne_eq, Ideal.absNorm_eq_zero_iff]; exact w.ne_bot))
  have hP : (Ideal.absNorm (∏ w ∈ S, w.asIdeal ^ e w) : ℝ) = ∏ w ∈ S, (Ideal.absNorm w.asIdeal : ℝ) ^ e w := by
    rw [map_prod, Nat.cast_prod]
    exact Finset.prod_congr rfl fun w _ => by rw [map_pow, Nat.cast_pow]
  have hProdPos : (0 : ℝ) < ∏ w ∈ S, (Ideal.absNorm w.asIdeal : ℝ) ^ e w :=
    Finset.prod_pos fun w _ => pow_pos (hw w) _
  rw [map_mul, map_mul, Nat.cast_mul, Nat.cast_mul, hP,
    Real.log_mul (absNorm_span_pos Δ hΔ).ne' (mul_pos (absNorm_span_pos Θ hΘ) hProdPos).ne',
    Real.log_mul (absNorm_span_pos Θ hΘ).ne' hProdPos.ne', height_bound_of_unit_outside Δ hΔ, height_bound_of_unit_outside Θ hΘ,
    Real.log_prod (fun w _ => (pow_pos (hw w) _).ne')]
  congr 2
  exact Finset.sum_congr rfl fun w _ => by rw [Real.log_pow]; rfl

theorem exists_order_deficit_and_support {n k : ℕ} {ι κ Φ Ψ : Type} (c : WeightedPolynomialPlaceData F n k ι κ Φ Ψ) :
    ∃ (e : HeightOneSpectrum (𝓞 F) → ℕ) (S' : Finset (HeightOneSpectrum (𝓞 F))),
      (∀ v, e v = c.up v - primeMultiplicity2 v (aeval c.z (c.Λ (c.fin v)))) ∧ S' = c.S.filter (fun v => 0 < e v) :=
  ⟨_, _, fun _ => rfl, rfl⟩

end PlaceReduction

open NumberField IsDedekindDomain Module MvPolynomial ArithmeticCore.HeightElimination ArithmeticCore.NumberFields
open ArithmeticCore.NumberFields.CoordDual.Data2 (logApproximationFactor)

open PlaceReduction in
theorem place_reduction : PlaceReduction := by
  intro hB hR F _ _ ι κ Φ Ψ _ n k c Δ Θ hΔ hΘ hθ hDivEq2
  classical
  have hC := ArithmeticCore.NumberFields.CoordDual.Data2.number_field_constant_bounds F
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hμ : 2 ≤ idealApproximationConstant F := hC.2.1
  have hClosed4 : 0 ≤ logApproximationFactor F := by
    unfold ArithmeticCore.NumberFields.CoordDual.Data2.logApproximationFactor; exact Real.log_nonneg (by linarith)
  have hLogHouseNonneg : 0 ≤ logHouse Δ := Real.log_nonneg (le_max_left _ _)
  have hFourAux4 : logApproximationFactor F + logHouse Δ ≤ c.θ / 4 := by
    unfold ArithmeticCore.NumberFields.CoordDual.Data2.logApproximationFactor; linarith
  have hTheta : 0 ≤ c.θ := by linarith
  have hΛ : ∀ f, aeval c.z (c.Λ f) ≠ 0 := fun f => (c.lead f).2.1
  have hMass : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ mass2 v := fun v => Real.log_natCast_nonneg _
  obtain ⟨e, S', he, hS'⟩ := exists_order_deficit_and_support c
  have hSPrimeSub : S' ⊆ c.S := hS' ▸ Finset.filter_subset _ _
  have hε : ∀ v ∈ S', ∃ ε : 𝓞 F, 1 - ε ∈ v.asIdeal ^ e v ∧ (∀ w ∈ S', w ≠ v → ε ∈ w.asIdeal ^ e w) ∧
      ∀ y ∈ v.asIdeal ^ (multiplicity v.asIdeal (Ideal.span {aeval c.z (c.Λ (c.fin v))}) + e v),
        ε * y ∈ Ideal.span {aeval c.z (c.Λ (c.fin v))} * ∏ w ∈ S', w.asIdeal ^ e w :=
    fun v hWitness => exists_prime_power_selector S' e hWitness (hΛ _)
  choose! ε hLeOne hε2 hEpsilonThird using hε
  have hP1 : 1 - ∑ v ∈ S', ε v ∈ ∏ w ∈ S', w.asIdeal ^ e w := one_sub_sum_selectors_mem_prod S' e ε hLeOne hε2
  have hP0 : (∏ w ∈ S', w.asIdeal ^ e w) ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot]
    exact Finset.prod_ne_zero_iff.2 fun w _ => pow_ne_zero _ (by rw [Ideal.zero_eq_bot]; exact w.ne_bot)
  have hDSpanBot : ∀ x : 𝓞 F, x ≠ 0 → Ideal.span {x} ≠ ⊥ := fun x hx => by
    rwa [ne_eq, Ideal.span_singleton_eq_bot]
  have hI₁ : Ideal.span {Δ} * (Ideal.span {Θ} * ∏ w ∈ S', w.asIdeal ^ e w) ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot] at hP0 ⊢
    refine mul_ne_zero ?_ (mul_ne_zero ?_ hP0)
    · rw [Ideal.zero_eq_bot]; exact hDSpanBot Δ hΔ
    · rw [Ideal.zero_eq_bot]; exact hDSpanBot Θ hΘ
  obtain ⟨U, m, hU3, hMeasSet, hUProperty2, hUSub2, hm0, _⟩ := exists_balanced_principal_multiple hB _ hI₁
  have hm : m ≠ ⊥ := by
    intro h; rw [h, Ideal.absNorm_bot] at hm0; exact lt_irrefl _ hm0
  have hI₂ : Ideal.span {Δ} ^ 2 * m ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot] at hm ⊢
    refine mul_ne_zero (pow_ne_zero _ ?_) hm
    rw [Ideal.zero_eq_bot]; exact hDSpanBot Δ hΔ
  obtain ⟨M, m₂, hMBound, hMLe3, _, hMProperty, _, _⟩ := exists_balanced_principal_multiple hB _ hI₂
  have hMemM : M ∈ Ideal.span {Δ} ^ 2 * m :=
    (Ideal.span_singleton_le_iff_mem _).1 (hMLe3 ▸ Ideal.mul_le_left)
  have hUSpec15 : U ∈ Ideal.span {Δ} :=
    (Ideal.span_singleton_le_iff_mem _).1 (hMeasSet ▸ (Ideal.mul_le_left.trans Ideal.mul_le_left))
  have hDeltaDvdU : Δ ∣ U := Ideal.mem_span_singleton.1 hUSpec15
  have hDeltaM : Δ ∣ M := Ideal.mem_span_singleton.1 ((Ideal.mul_le_left.trans (Ideal.pow_le_self two_ne_zero)) hMemM)
  have hDualAux3 := log_absNorm_span_prime_product S' e hΔ hΘ
  have hDualSelf := ArithmeticCore.NumberFields.CoordDual.Data2.log_norm_properties F Δ Δ hΔ hΔ
  have hThetaDual := ArithmeticCore.NumberFields.CoordDual.Data2.log_norm_properties F Θ Θ hΘ hΘ
  have hNormBound5 : Real.log (Ideal.absNorm (Ideal.span {Δ} * (Ideal.span {Θ} * ∏ w ∈ S', w.asIdeal ^ e w)) : ℝ) ≤
      finrank ℚ F * logNorm2 U := by
    have hsplit : (Ideal.absNorm (Ideal.span {Δ} * (Ideal.span {Θ} * ∏ w ∈ S', w.asIdeal ^ e w) * m) : ℝ) =
        Ideal.absNorm (Ideal.span {Δ} * (Ideal.span {Θ} * ∏ w ∈ S', w.asIdeal ^ e w)) * Ideal.absNorm m := by
      rw [map_mul Ideal.absNorm (Ideal.span {Δ} * (Ideal.span {Θ} * ∏ w ∈ S', w.asIdeal ^ e w)) m, Nat.cast_mul]
    rw [← height_bound_of_unit_outside U hU3, hMeasSet, hsplit,
      Real.log_mul (Nat.cast_pos.2 (Nat.pos_of_ne_zero (by rwa [ne_eq, Ideal.absNorm_eq_zero_iff]))).ne'
        (Nat.cast_pos.2 hm0).ne']
    linarith [Real.log_natCast_nonneg (Ideal.absNorm m)]
  have hMassSumLe : ∑ w ∈ S', (e w : ℝ) * mass2 w ≤ finrank ℚ F * (k ^ 3 * c.θ) := by
    have h1 : ∑ w ∈ S', (e w : ℝ) * mass2 w ≤ ∑ w ∈ c.S, (c.up w : ℝ) * mass2 w := by
      refine (Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_right ?_ (hMass w)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hSPrimeSub fun w _ _ => mul_nonneg (Nat.cast_nonneg _) (hMass w))
      rw [he w]; exact_mod_cast Nat.sub_le _ _
    have h2 : 0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * |c.V v| :=
      Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
    linarith [c.bounded]
  have hLogNormLeHouse2 : logNorm2 Δ ≤ logHouse Δ := hDualSelf.2.1
  refine ⟨U, M, hU3, hMBound, hDeltaDvdU, hDeltaM, ?_, hUProperty2, ?_, ?_, fun x => ?_⟩
  ·
    have h1 : Real.log (Ideal.absNorm (Ideal.span {Δ} ^ 2 * m) : ℝ) ≤ 2 * (finrank ℚ F * logHouse Δ) + finrank ℚ F * logApproximationFactor F := by
      rw [map_mul, map_pow, Nat.cast_mul, Nat.cast_pow, Real.log_mul (pow_pos (absNorm_span_pos Δ hΔ) 2).ne'
        (Nat.cast_pos.2 hm0).ne', Real.log_pow, height_bound_of_unit_outside Δ hΔ]
      push_cast
      nlinarith [(by assumption : Real.log (Ideal.absNorm m : ℝ) ≤ finrank ℚ F * logApproximationFactor F)]
    have h2 : Real.log (Ideal.absNorm (Ideal.span {Δ} ^ 2 * m) : ℝ) / finrank ℚ F ≤ 2 * logHouse Δ + logApproximationFactor F := by
      rw [div_le_iff₀ hd]; linarith
    linarith
  ·
    have h1 : Real.log (Ideal.absNorm (Ideal.span {Δ} * (Ideal.span {Θ} * ∏ w ∈ S', w.asIdeal ^ e w)) : ℝ) /
        finrank ℚ F ≤ logHouse Δ + logNorm2 Θ + k ^ 3 * c.θ := by
      rw [div_le_iff₀ hd, hDualAux3]; nlinarith
    nlinarith
  ·
    have h1 : ∑ v ∈ c.S, ((c.up v : ℝ) - primeMultiplicity2 v (aeval c.z (c.Λ (c.fin v)))) * mass2 v ≤
        ∑ w ∈ S', (e w : ℝ) * mass2 w := by
      rw [hS', Finset.sum_filter_of_ne (fun v _ h => Nat.pos_of_ne_zero fun h0 => h (by rw [h0]; simp))]
      refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right ?_ (hMass v)
      rw [he v, sub_le_iff_le_add]
      exact_mod_cast le_tsub_add
    nlinarith [hDualSelf.1]
  ·
    have hThetaDiv : ∀ f, ∃ θ' : 𝓞 F, Θ = aeval c.z (c.Λ f) * θ' := fun f =>
      (Finset.dvd_prod_of_mem (fun g => aeval c.z (c.Λ g)) (Finset.mem_univ f)).trans hDivEq2
    choose θ' hThetaCondition using hThetaDiv
    have hAux : Ideal.span {Δ * U} = (Ideal.span {Δ} ^ 2 * m) * (Ideal.span {Θ} * ∏ w ∈ S', w.asIdeal ^ e w) := by
      rw [← Ideal.span_singleton_mul_span_singleton, hMeasSet]; ring
    have hBaseMem2 : ∀ y ∈ Ideal.span {Θ} * ∏ w ∈ S', w.asIdeal ^ e w, Δ * U ∣ M * y := fun y hy => by
      rw [← Ideal.mem_span_singleton, hAux]; exact Ideal.mul_mem_mul hMemM hy
    have h0 : Δ * U ∣ M * Θ * x * (1 - ∑ v ∈ S', ε v) := by
      have : M * Θ * x * (1 - ∑ v ∈ S', ε v) = M * (Θ * (x * (1 - ∑ v ∈ S', ε v))) := by ring
      rw [this]
      exact hBaseMem2 _ (Ideal.mem_span_singleton_mul.2 ⟨_, Ideal.mul_mem_left _ x hP1, rfl⟩)
    obtain ⟨a, ha⟩ := h0
    have hMatVec : ∀ v ∈ S', ∀ ψ ∈ c.use (c.fin v),
        Δ * U ∣ M * θ' (c.fin v) * x * ε v * aeval c.z (c.μ (c.fin v) ψ) := by
      intro v hWitness ψ hψ
      have hMem : v ∈ c.S := hSPrimeSub hWitness
      have hRealization : 0 < e v := by
        have hv' : v ∈ c.S.filter (fun v => 0 < e v) := hS' ▸ hWitness
        exact (Finset.mem_filter.1 hv').2
      have hInd2 : primeMultiplicity2 v (aeval c.z (c.Λ (c.fin v))) + e v = c.up v := by
        have := he v; omega
      have hValMu : aeval c.z (c.μ (c.fin v) ψ) ∈
          v.asIdeal ^ (multiplicity v.asIdeal (Ideal.span {aeval c.z (c.Λ (c.fin v))}) + e v) := by
        show _ ∈ v.asIdeal ^ (primeMultiplicity2 v (aeval c.z (c.Λ (c.fin v))) + e v)
        rw [hInd2]; exact c.finite v hMem ψ hψ
      obtain ⟨π, hπ, hPiSpec⟩ := Ideal.mem_span_singleton_mul.1 (hEpsilonThird v hWitness _ hValMu)
      have : M * θ' (c.fin v) * x * ε v * aeval c.z (c.μ (c.fin v) ψ) = M * (Θ * (x * π)) := by
        rw [hThetaCondition (c.fin v)]; linear_combination (-(M * θ' (c.fin v) * x)) * hPiSpec
      rw [this]
      exact hBaseMem2 _ (Ideal.mem_span_singleton_mul.2 ⟨_, Ideal.mul_mem_left _ x hπ, rfl⟩)
    obtain ⟨B, hB⟩ : ∃ B : Φ → 𝓞 F, B = fun f => ∑ v ∈ S' with c.fin v = f, M * θ' (c.fin v) * x * ε v :=
      ⟨_, rfl⟩
    have hsum : ∑ f, aeval c.z (c.Λ f) * B f = ∑ v ∈ S', M * Θ * x * ε v := by
      calc ∑ f, aeval c.z (c.Λ f) * B f
          = ∑ f, ∑ v ∈ S' with c.fin v = f, aeval c.z (c.Λ (c.fin v)) * (M * θ' (c.fin v) * x * ε v) := by
            refine Finset.sum_congr rfl fun f _ => ?_
            rw [hB, Finset.mul_sum]
            refine Finset.sum_congr rfl fun v hWitness => ?_
            rw [(Finset.mem_filter.1 hWitness).2]
        _ = ∑ v ∈ S', aeval c.z (c.Λ (c.fin v)) * (M * θ' (c.fin v) * x * ε v) :=
            Finset.sum_fiberwise_of_maps_to (fun v _ => Finset.mem_univ _) _
        _ = _ := Finset.sum_congr rfl fun v _ => by rw [hThetaCondition (c.fin v)]; ring
    have e1 : M * Θ * x = a * (Δ * U) + ∑ f, aeval c.z (c.Λ f) * B f := by
      rw [hsum, ← Finset.mul_sum]
      linear_combination ha
    have hBProp : ∀ f, Δ ∣ B f := fun f => by
      rw [hB]; exact Finset.dvd_sum fun v _ => ((hDeltaM.mul_right _).mul_right _).mul_right _
    have hBaseAux7 : ∀ f, ∀ ψ ∈ c.use f, Δ * U ∣ B f * aeval c.z (c.μ f ψ) := by
      intro f ψ hψ
      rw [hB]; dsimp only
      rw [Finset.sum_mul]
      refine Finset.dvd_sum fun v hWitness => ?_
      obtain ⟨hv1, rfl⟩ := Finset.mem_filter.1 hWitness
      exact hMatVec v hv1 ψ hψ
    have hDeltaUMulNe : Δ * U ≠ 0 := mul_ne_zero hΔ hU3
    choose cf hcf using fun f => hR F (B f) (Δ * U) hDeltaUMulNe
    refine ⟨Δ * a + ∑ f, cf f * Δ * aeval c.z (c.Λ f), fun f => B f - cf f * (Δ * U), ?_, ?_, fun f => ⟨?_, ?_, ?_⟩⟩
    · have e2 : ∑ f, (B f - cf f * (Δ * U)) * aeval c.z (c.Λ f) =
          ∑ f, aeval c.z (c.Λ f) * B f - (∑ f, cf f * Δ * aeval c.z (c.Λ f)) * U := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun f _ => by ring
      rw [e2, e1]; ring
    · exact dvd_add (dvd_mul_right _ _) (Finset.dvd_sum fun f _ => (dvd_mul_left Δ (cf f)).mul_right _)
    · exact dvd_sub (hBProp f) ((dvd_mul_right Δ U).mul_left _)
    · have hb1 : 1 ≤ idealApproximationConstant F * Real.exp (logHouse Δ + logHouse U) := by
        have hUHeight : 0 ≤ logHouse U := Real.log_nonneg (le_max_left _ _)
        have := Real.one_le_exp (add_nonneg hLogHouseNonneg hUHeight)
        nlinarith
      have hLabelBound : ∀ w : InfinitePlace F, w ((B f - cf f * (Δ * U) : 𝓞 F) : F) ≤
          idealApproximationConstant F * Real.exp (logHouse Δ + logHouse U) := by
        intro w
        refine (hcf f w).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
        refine (ArithmeticCore.NumberFields.CoordDual.Data2.BoundedPowerDecomposition.place_le_exp_logHouse w (Δ * U)).trans ?_
        exact Real.exp_le_exp.2 ((ArithmeticCore.NumberFields.CoordDual.log_house_product_and_norm_bounds F Δ U).1)
      have h1 := ArithmeticCore.NumberFields.CoordDual.Data2.BoundedPowerDecomposition.log_house_le_log_of_places_le _ hb1 hLabelBound
      rw [Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp] at h1
      have h2 : Real.log (idealApproximationConstant F) ≤ logApproximationFactor F := by
        unfold ArithmeticCore.NumberFields.CoordDual.Data2.logApproximationFactor
        exact Real.log_le_log (by linarith) (by linarith)
      linarith
    · intro ψ hψ
      rw [sub_mul]
      exact dvd_sub (hBaseAux7 f ψ hψ) ((dvd_mul_left (Δ * U) (cf f)).mul_right _)

end ArithmeticCore.Flat
