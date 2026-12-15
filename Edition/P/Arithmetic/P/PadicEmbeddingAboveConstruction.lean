/- Reading edition
Uses nonarchimedean sum estimates and separation of roots of unity to construct a subfield
of ℂ with an absolute value containing many mutually unit-distant integral elements above
a prime.
-/

module
public import P.Arithmetic.T.ThetaLeadingCoefficientUnitCriteria

public section

namespace ArithmeticCore.ExtendedVars.RationalPlaces

open IsDedekindDomain NumberField

private theorem nonarchimedean_sum_le {K ι : Type*} [Field K] {v : AbsoluteValue K ℝ} (hWitness : IsNonarchimedean v)
    {c : ℝ} (hc : 0 ≤ c) (s : Finset ι) (g : ι → K) (h : ∀ i ∈ s, v (g i) ≤ c) :
    v (∑ i ∈ s, g i) ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hWitness _ _).trans (max_le (h i (Finset.mem_insert_self i s))
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk)))

private theorem nonarchimedean_sum_lt2 {K ι : Type*} [Field K] {v : AbsoluteValue K ℝ} (hWitness : IsNonarchimedean v)
    {c : ℝ} (hc : 0 < c) (s : Finset ι) (g : ι → K) (h : ∀ i ∈ s, v (g i) < c) :
    v (∑ i ∈ s, g i) < c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hWitness _ _).trans_lt (max_lt (h i (Finset.mem_insert_self i s))
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk)))

private theorem absolute_value_eq_one_of_pow_eq_one {K : Type*} [Field K] (v : AbsoluteValue K ℝ) {N : ℕ}
    (hN : N ≠ 0) {η : K} (hη : η ^ N = 1) : v η = 1 := by
  have h : v η ^ N = 1 := by rw [← map_pow, hη, map_one]
  exact (pow_eq_one_iff_of_nonneg (v.nonneg η) hN).1 h

private theorem abs_one_sub_root_of_unity {K : Type*} [Field K] {v : AbsoluteValue K ℝ}
    (hWitness : IsNonarchimedean v) {N : ℕ} (hN : v N = 1) {η : K} (hη : η ^ N = 1) (hEtaLe : η ≠ 1) :
    v (1 - η) = 1 := by
  have hNBound : N ≠ 0 := by
    rintro rfl
    simp at hN
  have hPowBound8 : ∀ i : ℕ, v (η ^ i) = 1 := fun i => by
    rw [map_pow, absolute_value_eq_one_of_pow_eq_one v hNBound hη, one_pow]
  have hle : v (1 - η) ≤ 1 := by
    rw [sub_eq_add_neg]
    refine (hWitness _ _).trans (max_le (by simp) ?_)
    rw [AbsoluteValue.map_neg, ← pow_one η, hPowBound8]
  refine le_antisymm hle (not_lt.1 fun hlt => ?_)
  have hPointwise : ∀ i ∈ Finset.range N, v (1 - η ^ i) < 1 := fun i _ => by
    rw [← mul_neg_geom_sum, map_mul]
    have hs : v (∑ k ∈ Finset.range i, η ^ k) ≤ 1 :=
      nonarchimedean_sum_le hWitness zero_le_one _ _ fun k _ => (hPowBound8 k).le
    exact (mul_le_of_le_one_right (v.nonneg _) hs).trans_lt hlt
  have hsum : (N : K) = ∑ i ∈ Finset.range N, (1 - η ^ i) := by
    rw [Finset.sum_sub_distrib, geom_sum_eq hEtaLe, hη, sub_self, zero_div, sub_zero]
    simp
  have := nonarchimedean_sum_lt2 hWitness zero_lt_one _ _ hPointwise
  rw [← hsum, hN] at this
  exact lt_irrefl _ this

private theorem exists_separated_root_set {K : Type*} [Field K] {v : AbsoluteValue K ℝ}
    (hWitness : IsNonarchimedean v) {N M : ℕ} (hN : v N = 1) (hMN : M < N) {ζ : K}
    (hζ : IsPrimitiveRoot ζ N) :
    ∃ S : Finset K, M < S.card ∧ ∀ a ∈ S, v a ≤ 1 ∧ ∀ b ∈ S, a ≠ b → v (a - b) = 1 := by
  classical
  have hNBound : N ≠ 0 := by omega
  have hRoot5 : ∀ a ∈ (Finset.range N).image (ζ ^ ·), a ^ N = 1 := by
    intro a ha
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
    rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  refine ⟨(Finset.range N).image (ζ ^ ·), ?_, fun a ha => ⟨?_, fun b hb hab => ?_⟩⟩
  · rw [Finset.card_image_of_injOn, Finset.card_range]
    · exact hMN
    · intro i hi k hk hik
      exact hζ.pow_inj (Finset.mem_range.1 hi) (Finset.mem_range.1 hk) hik
  · exact (absolute_value_eq_one_of_pow_eq_one v hNBound (hRoot5 a ha)).le
  · have hA7 : v a = 1 := absolute_value_eq_one_of_pow_eq_one v hNBound (hRoot5 a ha)
    have ha0 : a ≠ 0 := by
      rintro rfl
      simp at hA7
    have hdiff : a - b = a * (1 - b / a) := by field_simp
    have hη : (b / a) ^ N = 1 := by rw [div_pow, hRoot5 a ha, hRoot5 b hb, div_one]
    have hEtaLe : b / a ≠ 1 := fun h => hab ((div_eq_one_iff_eq ha0).1 h).symm
    rw [hdiff, map_mul, hA7, abs_one_sub_root_of_unity hWitness hN hη hEtaLe, one_mul]

theorem padic_embedding_above : NonarchimedeanExtensionWithLargeResidueSet := by
  intro F _ _ φ j w p M _ hp hj
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  set chi : ℂ := (ZMod.stdAddChar (1 : ZMod p) : ℂ) with hChiDef2
  set N : ℕ := p ^ (M + 1) with hNDef5
  have hNBound : N ≠ 0 := pow_ne_zero _ hp0
  have hRootUnity : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / N)) N :=
    Complex.isPrimitiveRoot_exp N hNBound
  set zetaN : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)
  have hCharPow : chi ^ p = 1 := by
    rw [hChiDef2, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
      AddChar.map_zero_eq_one]
  let K₀ : IntermediateField ℚ ℂ := φ.toRatAlgHom.fieldRange
  let E : IntermediateField ℚ ℂ := K₀ ⊔ IntermediateField.adjoin ℚ {chi, zetaN}
  have : FiniteDimensional ℚ K₀ :=
    (AlgEquiv.ofInjectiveField φ.toRatAlgHom).toLinearEquiv.finiteDimensional
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ ({chi, zetaN} : Set ℂ)) := by
    refine IntermediateField.finiteDimensional_adjoin fun x hx => ?_
    rcases hx with rfl | rfl
    · exact IsIntegral.of_pow (Nat.pos_of_ne_zero hp0) (by rw [hCharPow]; exact isIntegral_one)
    · exact IsIntegral.of_pow (Nat.pos_of_ne_zero hNBound) (by rw [hRootUnity.pow_eq_one]; exact isIntegral_one)
  have : FiniteDimensional ℚ E := IntermediateField.finiteDimensional_sup _ _
  have : NumberField E := { }
  have hPhiCompat5 : ∀ x, φ x ∈ E := fun x =>
    (le_sup_left : K₀ ≤ E) ⟨x, rfl⟩
  have hadj : ∀ z ∈ ({chi, zetaN} : Set ℂ), z ∈ E := fun z hz =>
    (le_sup_right : IntermediateField.adjoin ℚ {chi, zetaN} ≤ E) (IntermediateField.subset_adjoin ℚ _ hz)
  let _ : Algebra F E := (φ.codRestrict E hPhiCompat5).toAlgebra
  have halg : ∀ x, ((algebraMap F E x : E) : ℂ) = φ x := fun x => rfl
  obtain ⟨P, hPMaximal, hLiesOver7⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 E) w.asIdeal
  have hPNonzero : P ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hPMaximal (RingOfIntegers.not_isField E)
  let W : HeightOneSpectrum (𝓞 E) := ⟨P, hPMaximal.isPrime, hPNonzero⟩
  have : W.asIdeal.LiesOver w.asIdeal := hLiesOver7
  have he : w.asIdeal.ramificationIdx' W.asIdeal ≠ 0 :=
    Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver W.asIdeal w.ne_bot
  have hb : (1 : NNReal) < 2 := by norm_num
  let v : AbsoluteValue E ℝ := W.adicAbv hb
  have hWitness : ∀ x : F, v (algebraMap F E x) =
      (WithZeroMulInt.toNNReal (ne_zero_of_lt hb) (w.valuation F x ^ w.asIdeal.ramificationIdx' W.asIdeal) : ℝ) := by
    intro x
    rw [HeightOneSpectrum.valuation_liesOver E w W x]
    rfl
  have hNonarch2 : IsNonarchimedean v := HeightOneSpectrum.isNonarchimedean_adicAbv W hb
  have hvp : v (p : E) = 1 := by
    rw [← map_natCast (algebraMap F E) p, hWitness, hp, one_pow, map_one, NNReal.coe_one]
  have hvAux4 : 1 < v (algebraMap F E j) := by
    rw [hWitness]
    have h1 := WithZeroMulInt.toNNReal_strictMono hb (one_lt_pow₀ hj he)
    rw [map_one] at h1
    exact_mod_cast h1
  have hV5 : v (N : E) = 1 := by rw [hNDef5, Nat.cast_pow, map_pow, hvp, one_pow]
  have hPrimitiveRoot : IsPrimitiveRoot (⟨zetaN, hadj zetaN (by simp)⟩ : E) N :=
    IsPrimitiveRoot.of_map_of_injective (f := E.val) hRootUnity Subtype.val_injective
  have hMN : M < N := (Nat.lt_succ_self M).trans (Nat.lt_pow_self (Fact.out : p.Prime).one_lt)
  obtain ⟨S, hS⟩ := exists_separated_root_set hNonarch2 hV5 hMN hPrimitiveRoot
  refine ⟨E.toSubfield, v, hNonarch2, hPhiCompat5, hadj chi (by simp), ?_, ?_, S, hS⟩
  · intro a ha
    have h : a = algebraMap F E j := Subtype.ext (ha.trans (halg j).symm)
    rw [h]
    exact hvAux4
  · intro a ha
    have h : a = (p : E) := Subtype.ext (by rw [ha]; simp)
    rw [h]
    exact hvp

end ArithmeticCore.ExtendedVars.RationalPlaces
