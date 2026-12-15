/- Reading edition
Combines denominator and height estimates for rational coordinates, p-adic valuation
integrality criteria and power basis expansions with bounded logarithmic heights to prove
the local encoding statement from its coordinate hypotheses.
-/

module
public import P.AbelianHeights.S.ScaledConeChartArithmeticConditions
public import P.Arithmetic.N.NumberFieldHeightUnderExtension

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial NumberField Height Module AtlasAssembly IsDedekindDomain

private lemma log_den_le_logHeight2 (r : ℚ) : Real.log r.den ≤ logHeight ![(1 : ℚ), r] := by
  rw [logHeight_swap, ← logHeight₁_eq_logHeight, Rat.logHeight₁_eq_log_max]
  apply Real.log_le_log (by exact_mod_cast r.den_pos)
  exact_mod_cast le_max_right _ _

private lemma log_max_abs_le_logHeight (r : ℚ) :
    Real.log (max 1 |(r : ℝ)|) ≤ logHeight ![(1 : ℚ), r] := by
  rw [logHeight_swap, ← logHeight₁_eq_logHeight, Rat.logHeight₁_eq_log_max]
  apply Real.log_le_log (by positivity)
  have hd : (1 : ℝ) ≤ r.den := by exact_mod_cast r.den_pos
  have habs : |(r : ℝ)| ≤ |(r.num : ℝ)| := by
    rw [Rat.cast_def, abs_div, abs_of_pos (by positivity : (0 : ℝ) < r.den)]
    exact div_le_self (abs_nonneg _) hd
  push_cast
  rw [Nat.cast_natAbs, Int.cast_abs]
  exact max_le (le_max_of_le_right hd) (le_max_of_le_left habs)

private lemma exists_common_denominator_with_bounds {ι : Type} [Fintype ι] (r : ι → ℚ) (S : Finset ℕ) (c₀ : ℕ)
    (hS : ∀ q ∈ S, q.Prime)
    (hWitness : ∀ q ∈ S, ∀ i, padicValNat q (r i).den ≤ padicValNat q c₀) (B : ℝ)
    (hB : ∀ i, logHeight ![(1 : ℚ), r i] ≤ B) :
    ∃ n : ℕ, 0 < n ∧ (∀ q ∈ S, padicValNat q n ≤ padicValNat q c₀) ∧
      Real.log n ≤ Fintype.card ι * B ∧
      ∀ i, ∃ N : ℤ, (N : ℚ) / n = r i ∧ ArithmeticCore.integerLogHeight N ≤ (Fintype.card ι + 1) * B := by
  classical
  set n := Finset.univ.lcm (fun i => (r i).den) with hn
  have hLcmNe : ∀ s : Finset ι, s.lcm (fun i => (r i).den) ≠ 0 := fun s => by
    rw [Ne, Finset.lcm_eq_zero_iff]; simp [Rat.den_ne_zero]
  have hNPos25 : 0 < n := Nat.pos_of_ne_zero (hLcmNe _)
  have hdvd : ∀ i, (r i).den ∣ n := fun i => Finset.dvd_lcm (Finset.mem_univ i)
  have hlog : Real.log n ≤ Fintype.card ι * B := by
    have hle : n ≤ ∏ i, (r i).den :=
      Nat.le_of_dvd (Finset.prod_pos fun i _ => (r i).den_pos) (Finset.lcm_dvd_prod _ _)
    calc Real.log n ≤ Real.log ((∏ i, (r i).den : ℕ) : ℝ) :=
          Real.log_le_log (by exact_mod_cast hNPos25) (by exact_mod_cast hle)
      _ = ∑ i, Real.log (r i).den := by
          push_cast; rw [Real.log_prod]; intro i _; have := (r i).den_pos; positivity
      _ ≤ ∑ _i : ι, B := Finset.sum_le_sum fun i _ => (log_den_le_logHeight2 _).trans (hB i)
      _ = _ := by simp
  refine ⟨n, hNPos25, ?_, hlog, ?_⟩
  · intro q hq
    have hp := hS q hq
    have key : ∀ s : Finset ι,
        (s.lcm fun i => (r i).den).factorization q ≤ padicValNat q c₀ := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.lcm_insert]
        change (Nat.lcm (r a).den (s.lcm fun i => (r i).den)).factorization q ≤ _
        rw [Nat.factorization_lcm (r a).den_ne_zero (hLcmNe s), Finsupp.sup_apply]
        exact max_le (by rw [Nat.factorization_def _ hp]; exact hWitness q hq a) ih
    rw [← Nat.factorization_def _ hp]; exact key _
  · intro i
    obtain ⟨k, hk⟩ := hdvd i
    have hden : ((r i).den : ℝ) ≠ 0 := by exact_mod_cast (r i).den_ne_zero
    have hNumEq2 : (((k : ℤ) * (r i).num : ℤ) : ℝ) = n * (r i : ℝ) := by
      rw [hk, Rat.cast_def]; push_cast; field_simp
    refine ⟨k * (r i).num, ?_, ?_⟩
    · have hkReal : (k : ℚ) ≠ 0 := by
        rintro h; simp only [Nat.cast_eq_zero] at h; subst h; simp at hk; omega
      rw [hk]; push_cast
      rw [mul_comm ((r i).den : ℚ), mul_div_mul_left _ _ hkReal, Rat.num_div_den]
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hNPos25
      have hmax : max 1 |(((k : ℤ) * (r i).num : ℤ) : ℝ)| ≤ n * max 1 |(r i : ℝ)| := by
        rw [hNumEq2, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < n)]
        exact max_le (by nlinarith [le_max_left (1 : ℝ) |(r i : ℝ)|])
          (mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith))
      unfold ArithmeticCore.integerLogHeight
      calc Real.log (max 1 |(((k : ℤ) * (r i).num : ℤ) : ℝ)|)
          ≤ Real.log (n * max 1 |(r i : ℝ)|) := Real.log_le_log (by positivity) hmax
        _ = Real.log n + Real.log (max 1 |(r i : ℝ)|) := by
            rw [Real.log_mul (by positivity) (by positivity)]
        _ ≤ Fintype.card ι * B + B := add_le_add hlog ((log_max_abs_le_logHeight _).trans (hB i))
        _ = _ := by ring

private lemma padicValNat_den_le_of_padicValRat {q : ℕ} [hq : Fact q.Prime] {r : ℚ} {m : ℕ}
    (h : r ≠ 0 → -(m : ℤ) ≤ padicValRat q r) : padicValNat q r.den ≤ m := by
  by_cases hd : q ∣ r.den
  · have hr : r ≠ 0 := by
      rintro rfl; simp only [Rat.den_zero, Nat.dvd_one] at hd; exact hq.out.ne_one hd
    have hnum : ¬ q ∣ r.num.natAbs := fun hn =>
      hq.out.ne_one ((Nat.Coprime.coprime_dvd_left hn r.reduced).eq_one_of_dvd hd)
    have h1 := h hr
    have h0 : padicValInt q r.num = 0 :=
      padicValInt.eq_zero_of_not_dvd (by rwa [Int.natCast_dvd])
    simp only [padicValRat, h0] at h1
    omega
  · rw [padicValNat.eq_zero_of_not_dvd hd]; exact Nat.zero_le _

section NumberFieldBounds5

variable {K : Type} [Field K] [NumberField K]

private lemma valuation_le_one_of_is_integral9 {x : K} (hx : IsIntegral ℤ x)
    (w : HeightOneSpectrum (𝓞 K)) : w.valuation K x ≤ 1 := by
  have : x = algebraMap (𝓞 K) K (⟨x, hx⟩ : 𝓞 K) := rfl
  rw [this]; exact w.valuation_le_one _

private lemma valuation_nat_cast_eq_one_of_not_dvd2 {q m : ℕ} (hq : q.Prime) (hm : ¬ q ∣ m)
    (w : HeightOneSpectrum (𝓞 K)) (hw : (q : 𝓞 K) ∈ w.asIdeal) : w.valuation K m = 1 := by
  have hcop : IsCoprime (q : ℤ) (m : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr ((Nat.Prime.coprime_iff_not_dvd hq).mpr hm)
  obtain ⟨a, b, hab⟩ := hcop.map (Int.castRingHom (𝓞 K))
  simp only [eq_intCast, Int.cast_natCast] at hab
  rw [show (m : K) = algebraMap (𝓞 K) K (m : 𝓞 K) by simp, w.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_eq_one_iff]
  intro hmw
  have : (1 : 𝓞 K) ∈ w.asIdeal :=
    hab ▸ add_mem (w.asIdeal.mul_mem_left _ hw) (w.asIdeal.mul_mem_left _ hmw)
  exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr this)

private lemma valuation_nat_cast_pow_eq_one_of_not_mem {q : ℕ} (k : ℕ) (w : HeightOneSpectrum (𝓞 K))
    (hw : (q : 𝓞 K) ∉ w.asIdeal) : w.valuation K ((q : K) ^ k) = 1 := by
  rw [map_pow, show (q : K) = algebraMap (𝓞 K) K (q : 𝓞 K) by simp, w.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_eq_one_iff.mpr hw, one_pow]

private lemma exists_coprime_mul_isIntegral {q : ℕ} (hq : q.Prime) {x : K}
    (hx : ∀ w : HeightOneSpectrum (𝓞 K), (q : 𝓞 K) ∈ w.asIdeal → w.valuation K x ≤ 1) :
    ∃ m : ℕ, ¬ q ∣ m ∧ IsIntegral ℤ ((m : K) * x) := by
  have halg : IsAlgebraic ℤ x :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr (Algebra.IsAlgebraic.isAlgebraic x)
  obtain ⟨y, hy0, hy⟩ := halg.exists_integral_multiple
  obtain ⟨k, m, hm, hMean⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.mpr hy0) q
    hq.ne_one
  refine ⟨m, hm, ?_⟩
  have hyv : ∀ w : HeightOneSpectrum (𝓞 K), w.valuation K ((y.natAbs : K) * x) ≤ 1 := by
    intro w
    have h := valuation_le_one_of_is_integral9 hy w
    rw [zsmul_eq_mul] at h
    rcases Int.natAbs_eq y with hy' | hy'
    · rw [hy'] at h; simpa using h
    · rw [hy'] at h; simpa using h
  have hint : ∀ w : HeightOneSpectrum (𝓞 K), w.valuation K ((m : K) * x) ≤ 1 := by
    intro w
    by_cases hw : (q : 𝓞 K) ∈ w.asIdeal
    · rw [map_mul, valuation_nat_cast_eq_one_of_not_dvd2 hq hm w hw, one_mul]; exact hx w hw
    · have h2 := hyv w
      rw [hMean] at h2; push_cast at h2
      rwa [mul_assoc, map_mul, valuation_nat_cast_pow_eq_one_of_not_mem k w hw, one_mul] at h2
  obtain ⟨z, hz⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 K) K _ hint
  rw [← hz]; exact z.isIntegral_coe

private lemma valuation_le_one_of_coprime_mul_integral {q m : ℕ} (hq : q.Prime) (hm : ¬ q ∣ m) {x : K}
    (hx : IsIntegral ℤ ((m : K) * x)) (w : HeightOneSpectrum (𝓞 K))
    (hw : (q : 𝓞 K) ∈ w.asIdeal) : w.valuation K x ≤ 1 := by
  have h := valuation_le_one_of_is_integral9 hx w
  rwa [map_mul, valuation_nat_cast_eq_one_of_not_dvd2 hq hm w hw, one_mul] at h

end NumberFieldBounds5

private lemma valuation_le_one_of_all_extensions_le_one {L L' : Type} [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] {q : ℕ} (hq : q.Prime) {x : L}
    (hx : ∀ w : HeightOneSpectrum (𝓞 L'), (q : 𝓞 L') ∈ w.asIdeal →
      w.valuation L' (algebraMap L L' x) ≤ 1)
    (v : HeightOneSpectrum (𝓞 L)) (hWitness : (q : 𝓞 L) ∈ v.asIdeal) : v.valuation L x ≤ 1 := by
  obtain ⟨m, hm, hint⟩ := exists_coprime_mul_isIntegral hq hx
  have : IsIntegral ℤ ((m : L) * x) := by
    rw [← isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ L L') (algebraMap L L').injective]
    simpa using hint
  exact valuation_le_one_of_coprime_mul_integral hq hm this v hWitness

private lemma nat_degree_minpoly_eq_finrank_of_adjoin_top2 {K : Type} [Field K] [NumberField K] {θ : K}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) :
    (minpoly ℚ θ).natDegree = finrank ℚ K := by
  rw [← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral θ), hθ,
    IntermediateField.finrank_top']

private lemma power_basis_coeffs_unique2 {K : Type} [Field K] [NumberField K] {θ : K}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) {c c' : Fin (finrank ℚ K) → ℚ}
    (h : ∑ k, (c k : K) * θ ^ (k : ℕ) = ∑ k, (c' k : K) * θ ^ (k : ℕ)) : c = c' := by
  have hli := (linearIndependent_pow (K := ℚ) θ).comp (Fin.cast (nat_degree_minpoly_eq_finrank_of_adjoin_top2 hθ).symm)
    (Fin.cast_injective _)
  have := Fintype.linearIndependent_iff.mp hli (fun k => c k - c' k) (by
    simp only [Function.comp_apply, Fin.val_cast, sub_smul, Finset.sum_sub_distrib, Rat.smul_def]
    exact sub_eq_zero.mpr h)
  funext k; exact sub_eq_zero.mp (this k)

private lemma minpoly_coeff_den_eq_one {K : Type} [Field K] [NumberField K] (θ : 𝓞 K) (k : ℕ) :
    ((minpoly ℚ (θ : K)).coeff k).den = 1 := by
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ θ.isIntegral_coe, Polynomial.coeff_map]
  simp

private lemma minpoly_eq_of_coeff_fractions {K : Type} [Field K] [NumberField K] {θ : K}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) {n : ℤ} {N : Fin (finrank ℚ K) → ℤ}
    (hN : ∀ k, (N k : ℚ) / n = (minpoly ℚ θ).coeff k) :
    minpoly ℚ θ = monicPolynomialOfRatios (finrank ℚ K) n N := by
  conv_lhs => rw [(minpoly.monic (Algebra.IsIntegral.isIntegral θ)).as_sum]
  rw [nat_degree_minpoly_eq_finrank_of_adjoin_top2 hθ, monicPolynomialOfRatios, ← Fin.sum_univ_eq_sum_range
    (fun k => Polynomial.C ((minpoly ℚ θ).coeff k) * Polynomial.X ^ k)]
  simp only [hN]

private lemma power_representation_of_coeff_fractions2 {K : Type} [Field K] [CharZero K] {m : ℕ} {θ : K} {n : ℤ}
    {N : Fin m → ℤ} {c : Fin m → ℚ} {α : K} (hα : α = ∑ k, (c k : K) * θ ^ (k : ℕ))
    (hN : ∀ k, (N k : ℚ) / n = c k) : hasPowerBasisExpansion θ n N α := by
  rw [hasPowerBasisExpansion, hα]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← hN k]; push_cast; rfl

private lemma valuation_aeval_le_one2 {K : Type} [Field K] [NumberField K] {σ : Type}
    (w : HeightOneSpectrum (𝓞 K)) (P : MvPolynomial σ ℤ) (x : σ → K)
    (hx : ∀ i, w.valuation K (x i) ≤ 1) : w.valuation K (aeval x P) ≤ 1 := by
  rw [← Valuation.mem_integer_iff, aeval_def]
  exact eval₂_mem (fun i _ => by rw [eq_intCast]; exact intCast_mem _ _)
    (fun i => (Valuation.mem_integer_iff _ _).mpr (hx i))

private lemma exists_power_basis_coords_bounded {K : Type} [Field K] [NumberField K] {S : Finset ℕ} {c₀ : ℕ}
    (hS : ∀ q ∈ S, q.Prime) {θ : 𝓞 K} (hθ : IntermediateField.adjoin ℚ {(θ : K)} = ⊤)
    (hidx : ∀ q ∈ S, padicValNat q (Algebra.adjoin ℤ {θ}).toSubmodule.toAddSubgroup.index ≤
      padicValNat q c₀)
    (hbc : ∀ (q : Nat.Primes) (α : K), (∀ w : HeightOneSpectrum (𝓞 K),
      ((q : ℕ) : 𝓞 K) ∈ w.asIdeal → w.valuation K α ≤ 1) →
      ∃ c : Fin (finrank ℚ K) → ℚ, α = ∑ k, (c k : K) * (θ : K) ^ (k : ℕ) ∧
        ∀ k, c k ≠ 0 → -(padicValNat (q : ℕ)
          (Algebra.adjoin ℤ {θ}).toSubmodule.toAddSubgroup.index : ℤ) ≤
            padicValRat (q : ℕ) (c k))
    {C₁ : ℝ} (hch : ∀ α : K, ∃ c : Fin (finrank ℚ K) → ℚ,
      α = ∑ k, (c k : K) * (θ : K) ^ (k : ℕ) ∧ ∀ k, logHeight ![(1 : ℚ), c k] ≤
        C₁ * (logHeight ![(1 : K), (θ : K)] + logHeight ![(1 : K), α] + 1))
    (α : K) (hα : ∀ q ∈ S, ∀ w : HeightOneSpectrum (𝓞 K), (q : 𝓞 K) ∈ w.asIdeal →
      w.valuation K α ≤ 1) :
    ∃ c : Fin (finrank ℚ K) → ℚ, α = ∑ k, (c k : K) * (θ : K) ^ (k : ℕ) ∧
      (∀ k, ∀ q ∈ S, padicValNat q (c k).den ≤ padicValNat q c₀) ∧
      ∀ k, logHeight ![(1 : ℚ), c k] ≤
        C₁ * (logHeight ![(1 : K), (θ : K)] + logHeight ![(1 : K), α] + 1) := by
  obtain ⟨c, hc, hHeightC⟩ := hch α
  refine ⟨c, hc, fun k q hq => ?_, hHeightC⟩
  obtain ⟨c', hc', hcSpec⟩ := hbc ⟨q, hS q hq⟩ α (hα q hq)
  have hcc : c = c' := power_basis_coeffs_unique2 hθ (hc.symm.trans hc')
  have : Fact q.Prime := ⟨hS q hq⟩
  exact (padicValNat_den_le_of_padicValRat (by rw [hcc]; exact hcSpec k)).trans (hidx q hq)

private lemma le_degree_mul_max_of_div_le {h C X : ℝ} {f d : ℕ} (hf : 0 < f) (hfd : f ≤ d)
    (hX : 0 ≤ X) (H : h / f ≤ C * X) : h ≤ d * (max C 0 * X) := by
  have hf' : (0 : ℝ) < f := by exact_mod_cast hf
  have h1 : h ≤ (max C 0 * X) * f := by
    rw [div_le_iff₀ hf'] at H
    exact H.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hX) hf'.le)
  have h2 : (max C 0 * X) * f ≤ (max C 0 * X) * d :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hfd) (mul_nonneg (le_max_right _ _) hX)
  linarith

private lemma mul_le_max_mul_of_le {C Y Y' : ℝ} (hY : 0 ≤ Y) (hYLe3 : Y ≤ Y') :
    C * Y ≤ max C 0 * Y' :=
  (mul_le_mul_of_nonneg_right (le_max_left _ _) hY).trans
    (mul_le_mul_of_nonneg_left hYLe3 (le_max_right _ _))

private lemma logHeight_le_logHeight_algebraMap {L L' : Type} [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] (x : L) :
    logHeight ![(1 : L), x] ≤ logHeight ![(1 : L'), algebraMap L L' x] := by
  have hIndexWeightEq : finrank ℚ L * finrank L L' = finrank ℚ L' := Module.finrank_mul_finrank ℚ L L'
  have hFinrankPos8 : 0 < finrank ℚ L' := Module.finrank_pos
  have hrel : 1 ≤ finrank L L' :=
    Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hIndexWeightEq; omega
  have hWitness : ![(1 : L'), algebraMap L L' x] = algebraMap L L' ∘ ![(1 : L), x] := by
    funext i; fin_cases i <;> simp
  rw [hWitness, ArithmeticCore.HeightUnderFieldExtension.log_height_algebra_map]
  exact le_mul_of_one_le_left (logHeight_nonneg _) (by exact_mod_cast hrel)

theorem local_encoding_from_coordinates : LocalEncodingFromCoordinates := by
  intro hBC hCAux4 𝒞 g d K C₀ c₀ a₀ α
  obtain ⟨C₁, hC₁⟩ := hCAux4 d
  obtain ⟨C₂, hC₂⟩ := hBC d 0
  set M : ℕ := (4 + Fintype.card 𝒞.θ + Fintype.card 𝒞.η + Fintype.card 𝒞.Φ) * (d + 1)
    with hM
  refine ⟨(M + 1) * (max C₁ 0 * (2 * d * max C₀ 0 + 1)), ?_⟩
  intro L L' _ _ _ _ _ t y replicatedSquareIndex S hS hGood hvalid hprim hProdAux2 hProd hPoint4 hG hA
  have hIndexWeightEq : finrank ℚ L * finrank L L' = finrank ℚ L' := Module.finrank_mul_finrank ℚ L L'
  have hFinrankPos8 : 0 < finrank ℚ L' := Module.finrank_pos
  have hLower2 : 0 < finrank ℚ L := Module.finrank_pos
  have hrel : 0 < finrank L L' := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hIndexWeightEq; omega
  have hLPrimeAux : finrank ℚ L' ≤ d := hGood.1
  have hLocal : finrank ℚ L ≤ d := (hIndexWeightEq ▸ Nat.le_mul_of_pos_right _ hrel).trans hLPrimeAux
  set X := normalizedLogHeight3 t + 1 with hLiftEq
  have hX1 : 1 ≤ X := by
    have : 0 ≤ normalizedLogHeight3 t := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
    linarith
  have hXZero : 0 ≤ X := by linarith
  set C₀' := max C₀ 0 with hCZero2
  set C₁' := max C₁ 0 with hConstBound8
  have hC0Nonneg2 : 0 ≤ C₀' := le_max_right _ _
  have hCOneNonneg : 0 ≤ C₁' := le_max_right _ _
  set T : ℝ := d * (C₀' * X) with hT
  have hT0 : 0 ≤ T := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hC0Nonneg2 hXZero)
  obtain ⟨hPrimitive3, hValidS, -, hGNonneg, -⟩ := hvalid
  obtain ⟨⟨θ, hThetaEq9, hThetaSpec3⟩, ⟨θ', hThetaPrimeEq2, hThetaPrimeSpec⟩, hSBound2⟩ := hprim
  rw [hThetaPrimeEq2] at hPrimitive3 hProdAux2
  rw [hThetaEq9] at hValidS hProd
  have hHeightPrime : logHeight ![(1 : L'), (θ' : L')] ≤ T := le_degree_mul_max_of_div_le hFinrankPos8 hLPrimeAux hXZero hProdAux2
  have hHeightLe13 : logHeight ![(1 : L), (θ : L)] ≤ T := le_degree_mul_max_of_div_le hLower2 hLocal hXZero hProd
  have hHeightLe11 : ∀ v, logHeight ![(1 : L'), replicatedSquareIndex.trivialAbelianVariety t y v] ≤ T :=
    fun v => le_degree_mul_max_of_div_le hFinrankPos8 hLPrimeAux hXZero (hPoint4 v)
  have hHG : logHeight ![(1 : L'), replicatedSquareIndex.G] ≤ T := le_degree_mul_max_of_div_le hFinrankPos8 hLPrimeAux hXZero hG
  have hScale18 : ∀ f, logHeight ![(1 : L'), replicatedSquareIndex.A f] ≤ T :=
    fun f => le_degree_mul_max_of_div_le hFinrankPos8 hLPrimeAux hXZero (hA f)
  have hHeightT : ∀ a, logHeight ![(1 : L), replicatedSquareIndex.s * t a] ≤ T :=
    fun a => (logHeight_le_logHeight_algebraMap (L' := L') _).trans (hHeightLe11 (Sum.inl a))
  have hHeightAux22 : logHeight ![(1 : L'), algebraMap L L' (θ : L)] ≤ T := by
    have hWitness : ![(1 : L'), algebraMap L L' (θ : L)] = algebraMap L L' ∘ ![(1 : L), (θ : L)] := by
      funext i; fin_cases i <;> simp
    rw [hWitness, ArithmeticCore.HeightUnderFieldExtension.log_height_algebra_map]
    calc (finrank L L' : ℝ) * logHeight ![(1 : L), (θ : L)]
        = logHeight ![(1 : L), (θ : L)] * finrank ℚ L * finrank L L' / finrank ℚ L := by
          field_simp
      _ = logHeight ![(1 : L), (θ : L)] / finrank ℚ L * finrank ℚ L' := by
          rw [← hIndexWeightEq]; push_cast; ring
      _ ≤ T := by
          have h2 : logHeight ![(1 : L), (θ : L)] / finrank ℚ L * finrank ℚ L' ≤
              C₀ * X * finrank ℚ L' :=
            mul_le_mul_of_nonneg_right hProd (Nat.cast_nonneg _)
          have h3 : C₀ * X * finrank ℚ L' ≤ C₀' * X * d :=
            mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) hXZero)
              (by exact_mod_cast hLPrimeAux) (Nat.cast_nonneg _) (mul_nonneg hC0Nonneg2 hXZero)
          rw [hT]; linarith
  have hIntegralQ3 : ∀ q ∈ S, ∀ w : HeightOneSpectrum (𝓞 L'), (q : 𝓞 L') ∈ w.asIdeal →
      w.valuation L' replicatedSquareIndex.G ≤ 1 := by
    intro q hq w hw
    obtain ⟨hLow4, hHigh, -, hOmegaEq⟩ := hSBound2 q hq
    obtain ⟨f₀, hf₀⟩ := (hOmegaEq w hw).2
    have hW : w.valuation L' (aeval (replicatedSquareIndex.trivialAbelianVariety t y) (𝒞.W f₀)) ≤ 1 :=
      valuation_aeval_le_one2 w _ _ fun v => by
        rcases v with a | j
        · exact (hLow4 w hw).1 a
        · exact hHigh j w hw
    have hmul : replicatedSquareIndex.G * replicatedSquareIndex.omega t y f₀ = aeval (replicatedSquareIndex.trivialAbelianVariety t y) (𝒞.W f₀) := by
      rw [AuxiliaryPointData.omega]; field_simp
    rw [← hmul, map_mul, hf₀, mul_one] at hW
    exact hW
  have hIntegralQL : ∀ a, ∀ q ∈ S, ∀ v : HeightOneSpectrum (𝓞 L), (q : 𝓞 L) ∈ v.asIdeal →
      v.valuation L (replicatedSquareIndex.s * t a) ≤ 1 :=
    fun a q hq => valuation_le_one_of_all_extensions_le_one (hS q hq)
      fun w hw => ((hSBound2 q hq).1 w hw).1 a
  have hbc := (hC₂ L hLocal).2 θ hValidS
  have hbc' := (hC₂ L' hLPrimeAux).2 θ' hPrimitive3
  have hch := (hC₁ L hLocal (θ : L) hValidS).2
  have hSelection4 := (hC₁ L' hLPrimeAux (θ' : L') hPrimitive3).2
  obtain ⟨cP2, hGenCond, hCBound8, hCEq3⟩ := exists_power_basis_coords_bounded hS hPrimitive3 hThetaPrimeSpec hbc' hSelection4
    (algebraMap L L' (θ : L)) fun q hq w hw =>
      valuation_le_one_of_is_integral9 (θ.isIntegral_coe.algebraMap) w
  choose cRoot hcRootSpec hValA hHeightA2 using fun a =>
    exists_power_basis_coords_bounded hS hValidS hThetaSpec3 hbc hch (replicatedSquareIndex.s * t a) (hIntegralQL a)
  choose cH hHeightC hValJ hHeightJk using fun j =>
    exists_power_basis_coords_bounded hS hPrimitive3 hThetaPrimeSpec hbc' hSelection4 (replicatedSquareIndex.trivialAbelianVariety t y (Sum.inr j))
      fun q hq => (hSBound2 q hq).2.1 j
  obtain ⟨cG, hMonoEq, hGBound7, hGEq11⟩ := exists_power_basis_coords_bounded hS hPrimitive3 hThetaPrimeSpec hbc' hSelection4 replicatedSquareIndex.G hIntegralQ3
  choose cFactor hcFactorSpec hValF hHeightFk using fun f =>
    exists_power_basis_coords_bounded hS hPrimitive3 hThetaPrimeSpec hbc' hSelection4 (replicatedSquareIndex.A f) fun q hq => (hSBound2 q hq).2.2.1 f
  let r : CopyCoord 𝒞 (finrank ℚ L) (finrank ℚ L') → ℚ :=
    Sum.elim (fun _ => 1) (Sum.elim (fun k => (minpoly ℚ (θ : L)).coeff k)
      (Sum.elim (fun k => (minpoly ℚ (θ' : L')).coeff k) (Sum.elim cP2
        (Sum.elim (fun p => cRoot p.1 p.2) (Sum.elim (fun p => cH p.1 p.2)
          (Sum.elim cG (fun p => cFactor p.1 p.2)))))))
  set B : ℝ := C₁' * (2 * T + 1) with hB
  have hB0 : 0 ≤ B := mul_nonneg hCOneNonneg (by linarith)
  have hY : ∀ {h₁ h₂ : ℝ}, 0 ≤ h₁ → 0 ≤ h₂ → h₁ ≤ T → h₂ ≤ T →
      C₁ * (h₁ + h₂ + 1) ≤ B :=
    fun hConstAux hPsiConst hLe3_2 hLe4_2 => mul_le_max_mul_of_le (by linarith) (by linarith)
  have hWitness : ∀ q ∈ S, ∀ i, padicValNat q (r i).den ≤ padicValNat q c₀ := by
    intro q hq i
    rcases i with _ | k | k | k | ⟨a, k⟩ | ⟨j, k⟩ | k | ⟨f, k⟩
    · simp [r]
    · simp [r, minpoly_coeff_den_eq_one]
    · simp [r, minpoly_coeff_den_eq_one]
    · exact hCBound8 k q hq
    · exact hValA a k q hq
    · exact hValJ j k q hq
    · exact hGBound7 k q hq
    · exact hValF f k q hq
  have hBAux4 : ∀ i, logHeight ![(1 : ℚ), r i] ≤ B := by
    intro i
    rcases i with _ | k | k | k | ⟨a, k⟩ | ⟨j, k⟩ | k | ⟨f, k⟩
    · simp only [r, Sum.elim_inl]
      rw [← logHeight₁_eq_logHeight, logHeight₁_one]; exact hB0
    · exact ((hC₁ L hLocal (θ : L) hValidS).1 k).trans (by
        have := hY (logHeight_nonneg _) (le_refl 0) hHeightLe13 hT0
        simpa using this)
    · exact ((hC₁ L' hLPrimeAux (θ' : L') hPrimitive3).1 k).trans (by
        have := hY (logHeight_nonneg _) (le_refl 0) hHeightPrime hT0
        simpa using this)
    · exact (hCEq3 k).trans (hY (logHeight_nonneg _) (logHeight_nonneg _) hHeightPrime hHeightAux22)
    · exact (hHeightA2 a k).trans (hY (logHeight_nonneg _) (logHeight_nonneg _) hHeightLe13 (hHeightT a))
    · exact (hHeightJk j k).trans
        (hY (logHeight_nonneg _) (logHeight_nonneg _) hHeightPrime (hHeightLe11 (Sum.inr j)))
    · exact (hGEq11 k).trans (hY (logHeight_nonneg _) (logHeight_nonneg _) hHeightPrime hHG)
    · exact (hHeightFk f k).trans (hY (logHeight_nonneg _) (logHeight_nonneg _) hHeightPrime (hScale18 f))
  obtain ⟨n, hNPos25, hNormV, hnLog, hN⟩ := exists_common_denominator_with_bounds r S c₀ hS hWitness B hBAux4
  choose N hNumEq2 hTermLe4 using hN
  have hNatCast : N (Sum.inl ()) = n := by
    have h := hNumEq2 (Sum.inl ())
    have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hNPos25.ne'
    simp only [r, Sum.elim_inl, div_eq_one_iff_eq hn'] at h
    exact_mod_cast h
  let ζ : AtlasAssembly 𝒞 (finrank ℚ L) (finrank ℚ L') → ℤ :=
    Sum.elim (fun p => bif p.1 then 0 else N p.2) 0
  have hden : ζ (den false) = n := hNatCast
  have hCoord : ∀ i, (ζ (Sum.inl (false, i)) : ℚ) / (ζ (den false) : ℚ) = r i := fun i => by
    rw [hden]; exact_mod_cast hNumEq2 i
  have hcard : (Fintype.card (CopyCoord 𝒞 (finrank ℚ L) (finrank ℚ L')) : ℝ) ≤ M := by
    have : Fintype.card (CopyCoord 𝒞 (finrank ℚ L) (finrank ℚ L')) ≤ M := by
      simp only [CopyCoord, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_unit, hM]
      have h1 := Nat.mul_le_mul_left (Fintype.card 𝒞.θ) hLocal
      have h2 := Nat.mul_le_mul_left (Fintype.card 𝒞.η) hLPrimeAux
      have h3 := Nat.mul_le_mul_left (Fintype.card 𝒞.Φ) hLPrimeAux
      nlinarith
    exact_mod_cast this
  have hIneq :
      ((Fintype.card (CopyCoord 𝒞 (finrank ℚ L) (finrank ℚ L')) : ℝ) + 1) * B ≤
      (M + 1) * (C₁' * (2 * d * C₀' + 1)) * X := by
    have hTwoDivT : 2 * T + 1 ≤ (2 * d * C₀' + 1) * X := by
      rw [hT]; nlinarith
    have hBX : B ≤ C₁' * (2 * d * C₀' + 1) * X := by
      rw [hB, mul_assoc]; exact mul_le_mul_of_nonneg_left hTwoDivT hCOneNonneg
    calc _ ≤ ((M : ℝ) + 1) * (C₁' * (2 * d * C₀' + 1) * X) :=
          mul_le_mul (by linarith) hBX hB0 (by positivity)
      _ = _ := by ring
  refine ⟨ζ, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [hden]; exact_mod_cast hNPos25
  · rw [hThetaPrimeEq2]; exact minpoly_eq_of_coeff_fractions hPrimitive3 fun k => hCoord _
  · rw [hThetaEq9]; exact minpoly_eq_of_coeff_fractions hValidS fun k => hCoord _
  · rw [hThetaPrimeEq2, hThetaEq9]; exact power_representation_of_coeff_fractions2 hGenCond fun k => hCoord _
  · intro a; rw [hThetaEq9]; exact power_representation_of_coeff_fractions2 (hcRootSpec a) fun k => hCoord _
  · intro j; rw [hThetaPrimeEq2]; exact power_representation_of_coeff_fractions2 (hHeightC j) fun k => hCoord _
  · rw [hThetaPrimeEq2]; exact power_representation_of_coeff_fractions2 hMonoEq fun k => hCoord _
  · intro f; rw [hThetaPrimeEq2]; exact power_representation_of_coeff_fractions2 (hcFactorSpec f) fun k => hCoord _
  · intro q hq
    rw [hden]
    simpa [padicValInt] using hNormV q hq
  · rw [hden]; push_cast
    calc Real.log n ≤ _ * B := hnLog
      _ ≤ (Fintype.card (CopyCoord 𝒞 (finrank ℚ L) (finrank ℚ L')) + 1) * B := by
          nlinarith
      _ ≤ _ := hIneq
  · intro l hl
    rcases l with ⟨c', i⟩ | l
    · simp only [InComponent] at hl
      subst hl
      exact (hTermLe4 i).trans hIneq
    · exact hl.elim

end ArithmeticCore.AbelianHeights2
