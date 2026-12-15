/- Reading edition
Bounds the p-adic valuation of p by the field degree and counts the inertia-fixed
valuation levels between v(p) and 1 by an explicit degree product.
-/

import P.Consequences.B.BoundedPadicFrobeniusLift

noncomputable section
namespace ArithmeticResults.LogCotangent2
namespace PrimeAndFrobeniusLiftStatement
open NumberField ArithBounds.Embedding6 frobeniusPlaceExists IsDedekindDomain

variable {p : ℕ} [Fact p.Prime]

theorem padic_valuation_le_finrank (K : Type) [Field K] [NumberField K] (ι : K →+* PadicAlgCl p) :
    -WithZero.log ((IndexSet.primeOfPadicEmbedding ι).valuation K (p : K)) ≤ Module.finrank ℚ K := by
  set v := IndexSet.primeOfPadicEmbedding ι
  set n := Module.finrank ℚ K
  have hp := (Fact.out : p.Prime)
  by_contra h
  have hp0 : (p : K) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have e : v.valuation K (p : K) = v.intValuation (p : 𝓞 K) := by
    rw [← v.valuation_of_algebraMap (K := K) (p : 𝓞 K)]
    simp
  have h1 : v.intValuation (p : 𝓞 K) ≤ WithZero.exp (-((n + 1 : ℕ) : ℤ)) := by
    rw [← e, ← WithZero.exp_log ((map_ne_zero (v.valuation K)).2 hp0), WithZero.exp_le_exp]
    push_cast
    omega
  have h3 : Ideal.absNorm v.asIdeal ^ (n + 1) ∣ p ^ n := by
    rw [← map_pow, ← abs_norm_span_nat_cast K p]
    exact map_dvd Ideal.absNorm ((v.intValuation_le_pow_iff_dvd _ _).1 h1)
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).1
    (absNorm_dvd_pow_of_natCast_mem ((IndexSet.natCast_mem_ideal_iff_dvd ι).2 dvd_rfl))
  have hj0 : j ≠ 0 := by
    rintro rfl
    rw [pow_zero, Ideal.absNorm_eq_one_iff] at hj
    exact v.isPrime.ne_top hj
  rw [hj, ← pow_mul] at h3
  have h4 := (Nat.pow_le_pow_iff_right hp.one_lt).1 (Nat.le_of_dvd (pow_pos hp.pos _) h3)
  have h5 : n + 1 ≤ j * (n + 1) := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hj0)
  omega

theorem exists_padic_norm_power_generator (K : AlgebraicIntermediateField) [NumberField K] (eA : RationalAlgebraicClosure →+* PadicAlgCl p) :
    ∃ π : RationalAlgebraicClosure, ∀ w ∈ K, (p : ℝ)⁻¹ ≤ ‖eA w‖ → ‖eA w‖ ≤ 1 →
      ∃ m ≤ Module.finrank ℚ K, ‖eA w‖ = ‖eA π‖ ^ m := by
  let ι : K →+* PadicAlgCl p := eA.comp (algebraMap K RationalAlgebraicClosure)
  obtain ⟨π, hπ⟩ := HeightOneSpectrum.valuation_exists_uniformizer K (IndexSet.primeOfPadicEmbedding ι)
  have hPiNeZero : π ≠ 0 := by
    rintro rfl
    simp at hπ
    exact WithZero.exp_ne_zero hπ.symm
  have hc0 : 0 < ‖ι π‖ := norm_pos_iff.2 ((map_ne_zero ι).2 hPiNeZero)
  have hc1 : ‖ι π‖ ≤ 1 := (IndexSet.val_le_one_iff_norm_le_one ι).1 (by
    rw [hπ, ← WithZero.exp_zero, WithZero.exp_le_exp]
    norm_num)
  have hp0 : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 (Fact.out : p.Prime).pos)
  have hpn : ‖ι (p : K)‖ = (p : ℝ)⁻¹ := by rw [map_natCast]; exact torsionInput.norm_prime_eq_inv3
  have hk := IndexSet.norm_eq_uniformizer_norm_pow ι hπ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero : (p : K) ≠ 0)
  rw [hpn] at hk
  have hn : ‖ι π‖ ^ Module.finrank ℚ K ≤ (p : ℝ)⁻¹ := by
    rw [hk, ← zpow_natCast]
    exact zpow_le_zpow_right_of_le_one₀ hc0 hc1 (padic_valuation_le_finrank K ι)
  refine ⟨π, fun w hw hlo hhi => ?_⟩
  have hZero : (⟨w, hw⟩ : K) ≠ 0 := fun h => by
    have : w = 0 := congrArg Subtype.val h
    rw [this, map_zero, norm_zero] at hlo
    exact absurd hlo (not_le.2 hp0)
  have hm := IndexSet.norm_eq_uniformizer_norm_pow ι hπ hZero
  set m := -WithZero.log ((IndexSet.primeOfPadicEmbedding ι).valuation K ⟨w, hw⟩)
  change ‖eA w‖ = ‖ι π‖ ^ m at hm
  have hm0 : 0 ≤ m := by
    by_contra h
    have := one_lt_zpow_of_neg₀ hc0 (lt_of_le_of_ne hc1 fun h1 => by
      rw [h1, one_zpow] at hk
      exact (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)).ne hk) (not_le.1 h)
    rw [← hm] at this
    exact absurd hhi (not_le.2 this)
  lift m to ℕ using hm0 with m' hm'
  rw [zpow_natCast] at hm
  refine ⟨m', ?_, hm⟩
  by_contra h
  have hc : ‖ι π‖ < 1 := lt_of_le_of_ne hc1 fun h1 => by
    rw [h1, one_zpow] at hk
    exact (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)).ne hk
  have := pow_lt_pow_right_of_lt_one₀ hc0 hc (not_le.1 h)
  rw [← hm] at this
  linarith

variable {k E : Type} [Field k] [NumberField k] [Field E] [CharZero E] [Algebra k E] [IsAlgClosure k E]

theorem inertia_values_card_le (F : IntermediateField k E) [FiniteDimensional k F] (φ : E ≃ₐ[ℚ] RationalAlgebraicClosure)
    (eA : RationalAlgebraicClosure →+* PadicAlgCl p) :
    {γ | (normValuationSubring (eA.comp (φ : E →+* RationalAlgebraicClosure))).valuation (p : E) ≤ γ ∧ γ ≤ 1 ∧ ∃ a,
      (∀ τ ∈ F.fixingSubgroup, isFrobeniusLift (normValuationSubring (eA.comp (φ : E →+* RationalAlgebraicClosure))) 1 τ → τ a = a) ∧
        (normValuationSubring (eA.comp (φ : E →+* RationalAlgebraicClosure))).valuation a = γ}.encard ≤
      (Module.finrank ℚ k * Module.finrank k F + 1 : ℕ) := by
  set hE5 := eA.comp (φ : E →+* RationalAlgebraicClosure)
  have : Algebra.IsAlgebraic k E := IsAlgClosure.isAlgebraic
  let F' : AlgebraicIntermediateField := (F.restrictScalars ℚ).map (φ : E →ₐ[ℚ] RationalAlgebraicClosure)
  have hF : FiniteDimensional ℚ F := Module.Finite.trans k F
  have : FiniteDimensional ℚ (F.restrictScalars ℚ) := hF
  have : FiniteDimensional ℚ F' :=
    LinearEquiv.finiteDimensional (IntermediateField.equivMap (F.restrictScalars ℚ) (φ : E →ₐ[ℚ] RationalAlgebraicClosure)).toLinearEquiv
  have : NumberField F' := ⟨⟩
  have hdeg : Module.finrank ℚ F' = Module.finrank ℚ k * Module.finrank k F := by
    rw [← (IntermediateField.equivMap (F.restrictScalars ℚ) (φ : E →ₐ[ℚ] RationalAlgebraicClosure)).toLinearEquiv.finrank_eq,
      Module.finrank_mul_finrank ℚ k F]
    rfl
  have hmem : ∀ x ∈ F, φ x ∈ F' := fun x hx => ⟨x, hx, rfl⟩
  have step : ∀ a : E, (∀ τ ∈ F.fixingSubgroup, isFrobeniusLift (normValuationSubring hE5) 1 τ → τ a = a) →
      ∃ w : F', ‖hE5 a‖ = ‖eA w‖ := fun a ha => by
    refine IndexSet.inertia_fixed_norm_descent F' p eA (φ a) fun g hg => ?_
    let τ : E ≃ₐ[k] E := AlgEquiv.ofRingEquiv (f := (φ.toRingEquiv.trans g.1).trans φ.symm.toRingEquiv)
      fun c => φ.injective (by
        change φ (φ.symm (g.1 (φ (algebraMap k E c)))) = φ (algebraMap k E c)
        rw [φ.apply_symm_apply]
        exact g.2 _ (hmem _ (F.algebraMap_mem c)))
    have hτ : ∀ x, φ (τ x) = g.1 (φ x) := fun x => φ.apply_symm_apply _
    have hTauFix : τ ∈ F.fixingSubgroup := (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => φ.injective (by
      rw [hτ]; exact g.2 _ (hmem x hx))
    have hTauMem : isFrobeniusLift (normValuationSubring hE5) 1 τ := frobeniusLike_of_norm hE5 τ 1 fun b hb => by
      change ‖eA (φ (τ b - b ^ 1))‖ < 1
      rw [map_sub, hτ, map_pow]
      exact hg (φ b) hb
    rw [← hτ, ha τ hTauFix hTauMem]
  obtain ⟨π, hN⟩ := exists_padic_norm_power_generator F' eA
  have hsub : {γ | (normValuationSubring hE5).valuation (p : E) ≤ γ ∧ γ ≤ 1 ∧ ∃ a,
      (∀ τ ∈ F.fixingSubgroup, isFrobeniusLift (normValuationSubring hE5) 1 τ → τ a = a) ∧ (normValuationSubring hE5).valuation a = γ} ⊆
      (fun m => (normValuationSubring hE5).valuation (φ.symm (π ^ m))) '' (Finset.range (Module.finrank ℚ F' + 1) : Set ℕ) := by
    rintro γ ⟨hlo, hhi, a, ha, rfl⟩
    have hp : ‖hE5 (p : E)‖ = (p : ℝ)⁻¹ := by rw [map_natCast]; exact torsionInput.norm_prime_eq_inv3
    rw [valuation_le_iff_norm_le, hp] at hlo
    rw [← map_one (normValuationSubring hE5).valuation, valuation_le_iff_norm_le, map_one, norm_one] at hhi
    obtain ⟨w, hw⟩ := step a ha
    obtain ⟨m, hm, hmw⟩ := hN w w.2 (hw ▸ hlo) (hw ▸ hhi)
    refine ⟨m, by simpa [Nat.lt_succ_iff] using hm, ?_⟩
    rw [valuation_eq_iff_norm_eq]
    change ‖eA (φ (φ.symm (π ^ m)))‖ = ‖hE5 a‖
    rw [φ.apply_symm_apply, map_pow, norm_pow, hw, hmw]
  calc _ ≤ _ := Set.encard_le_encard hsub
    _ ≤ _ := Set.encard_image_le _ _
    _ = _ := by rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_range, hdeg]

end PrimeAndFrobeniusLiftStatement
end ArithmeticResults.LogCotangent2
