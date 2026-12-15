/- Reading edition
Combines the local Liouville power bound, coefficient value attainment and Kummer root
value descent to show every valuation value in the extension comes from the base field.
-/

module
public import P.AbelianHeights.L.LocalLiouvilleValuationPowerBound
public import P.AbelianHeights.G.GaussValueAttainedAtCoefficient
public import P.AbelianHeights.K.KummerRootValueDescent
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.RingTheory.DedekindDomain.AdicValuation

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Neron2.SmoothFrameFromGaussValuation
open NumberField IsDedekindDomain Module Polynomial
open scoped Nat


theorem values_from_base_of_components (hI : BoundedValuationPowerDescent) (hDenominator : gaussValueAttainedAtCoeff) (hU : ValuationDescentForUnitRoot) :
    valuesFromBaseField := by
  intro L K L' K' _ _ _ _ _ _ _ _ _ _ g δ l w w' u π t O hl hLogAux hDeltaSpec hfin hMonicRel hcomp hLiesOver hPiNeZero hPiValue hValLePi
    ht hgen hValuationLe hres hrank
  classical
  have hsq : ∀ c : L, algebraMap K K' (algebraMap L K c) = algebraMap L' K' (algebraMap L L' c) :=
    fun c => by simpa using RingHom.congr_fun hcomp.1 c
  have hpos : ∀ x : K', x ≠ 0 → 0 < O.valuation x := fun x hx => (Valuation.pos_iff _).2 hx
  have hunit : ∀ c : L', w'.valuation L' c = 1 → O.valuation (algebraMap L' K' c) = 1 := by
    intro c hc
    have hc0 : c ≠ 0 := by rintro rfl; simp at hc
    have h1 : algebraMap L' K' c ∈ O := (hres c).2 hc.le
    have h2 : (algebraMap L' K' c)⁻¹ ∈ O := by
      rw [← map_inv₀]
      exact (hres _).2 (by rw [map_inv₀, hc, inv_one])
    have h3 := (O.valuation_le_one_iff _).2 h2
    rw [map_inv₀] at h3
    exact le_antisymm ((O.valuation_le_one_iff _).2 h1)
      ((inv_le_one₀ (hpos _ ((_root_.map_ne_zero _).2 hc0))).1 h3)
  have hw1 : ∀ z : L, w.valuation L z = 1 → w'.valuation L' (algebraMap L L' z) = 1 := by
    intro z hz
    have hlt : ¬ w'.valuation L' (algebraMap L L' z) < 1 := fun h => by
      have := (hLiesOver z).1 h
      rw [hz] at this
      exact lt_irrefl _ this
    have hlt' : ¬ w'.valuation L' (algebraMap L L' z⁻¹) < 1 := fun h => by
      have := (hLiesOver z⁻¹).1 h
      rw [map_inv₀, hz, inv_one] at this
      exact lt_irrefl _ this
    rw [map_inv₀, map_inv₀] at hlt'
    push_neg at hlt hlt'
    have hp : 0 < w'.valuation L' (algebraMap L L' z) := lt_of_lt_of_le zero_lt_one hlt
    exact le_antisymm ((one_le_inv₀ hp).1 hlt') hlt
  set P := algebraMap K K' (algebraMap L K π) with hP
  have hL : ∀ c : L, c ≠ 0 → ∃ m : ℤ, O.valuation (algebraMap K K' (algebraMap L K c)) = O.valuation P ^ m := by
    intro c hc
    obtain ⟨varpi, hUniformizer8⟩ := w.valuation_exists_uniformizer L
    have hExpLtOne : WithZero.exp (-1 : ℤ) < 1 := by
      rw [← WithZero.exp_zero]
      exact WithZero.exp_lt_exp.2 (by norm_num)
    have hValPi : w.valuation L π = WithZero.exp (-1 : ℤ) := by
      have hle : WithZero.exp (-1 : ℤ) ≤ w.valuation L π := hUniformizer8 ▸ hValLePi varpi (hUniformizer8 ▸ hExpLtOne)
      have hValPiNeZero : w.valuation L π ≠ 0 := (Valuation.ne_zero_iff _).2 hPiNeZero
      have hlt := hPiValue
      rw [← WithZero.exp_log hValPiNeZero] at hle hlt ⊢
      rw [← WithZero.exp_zero] at hlt
      have h1 := WithZero.exp_le_exp.1 hle
      have h2 := WithZero.exp_lt_exp.1 hlt
      congr 1
      omega
    have hc0 : w.valuation L c ≠ 0 := (Valuation.ne_zero_iff _).2 hc
    set m := WithZero.log (w.valuation L c) with hm
    have hz : w.valuation L (c * π ^ m) = 1 := by
      rw [map_mul, map_zpow₀, hValPi, ← WithZero.exp_log hc0, ← WithZero.exp_zsmul, ← WithZero.exp_add, ← hm]
      simp
    have h1 := hunit _ (hw1 _ hz)
    rw [← hsq, map_mul, map_zpow₀, map_mul, map_zpow₀, map_mul, map_zpow₀] at h1
    exact ⟨-m, by rw [zpow_neg]; exact eq_inv_of_mul_eq_one_left h1⟩
  set T := algebraMap L' K' t with hT
  set τ := O.valuation T with hτ
  have hTPow : T ^ δ ! = P := by rw [hT, ← map_pow, ht, hP, hsq]
  have hTauPow : τ ^ δ ! = O.valuation P := by rw [hτ, ← map_pow, hTPow]
  have hP0 : P ≠ 0 := by simpa [hP] using hPiNeZero
  have hValLtOne : ∀ c : L', w'.valuation L' c < 1 → O.valuation (algebraMap L' K' c) < 1 := by
    intro c hc
    rcases eq_or_ne c 0 with rfl | hc0
    · simp
    refine lt_of_le_of_ne ((O.valuation_le_one_iff _).2 ((hres c).2 hc.le)) fun h1 => ?_
    have h2 : algebraMap L' K' c⁻¹ ∈ O := by
      rw [← O.valuation_le_one_iff, map_inv₀, map_inv₀, h1, inv_one]
    have h3 := (hres _).1 h2
    rw [map_inv₀] at h3
    exact absurd h3 (not_le.2 (one_lt_inv_iff₀.2 ⟨(Valuation.pos_iff _).2 hc0, hc⟩))
  have hP1 : O.valuation P < 1 := by
    rw [hP, hsq]
    exact hValLtOne _ ((hLiesOver π).2 hPiValue)
  have hN : 0 < δ ! := Nat.factorial_pos δ
  have hTauPos : 0 < τ := by
    refine hpos _ fun h => hP0 ?_
    rw [← hTPow, h, zero_pow hN.ne']
  have hτ1 : τ < 1 := by
    by_contra h
    push_neg at h
    exact absurd (hTauPow ▸ one_le_pow₀ h) (not_le.2 hP1)
  have hinj : Function.Injective (τ ^ · : ℤ → O.ValueGroup) := (zpow_right_strictAnti₀ hTauPos hτ1).injective
  have hK : ∀ y : K, y ≠ 0 → ∃ k : ℕ, 0 < k ∧ k ≤ δ ∧ ∃ m : ℤ,
      O.valuation (algebraMap K K' y) ^ k = τ ^ ((δ ! : ℤ) * m) := by
    intro y hy
    obtain ⟨k, hkPos14, hDelta15, c, hc0, hkSpec⟩ := hI _ K K' (algebraMap K K') O δ hfin hMonicRel y hy
    have hAdjoinVal : ∀ r ∈ Algebra.adjoin L (Set.range u), r ≠ 0 →
        ∃ m : ℤ, O.valuation (algebraMap K K' r) = O.valuation P ^ m := by
      intro r hr hr0
      rw [Algebra.adjoin_range_eq_range_aeval] at hr
      obtain ⟨Q, rfl⟩ := hr
      have hQNeZero : Q ≠ 0 := by
        rintro rfl
        simp at hr0
      have hAevalMap : algebraMap K K' (MvPolynomial.aeval u Q) =
          MvPolynomial.aeval (algebraMap K K' ∘ u) (MvPolynomial.map (algebraMap L L') Q) := by
        rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.hom_eval₂]
        exact congrArg (fun f => MvPolynomial.eval₂ f (algebraMap K K' ∘ u) Q) hcomp.1
      have hMapNeZero : MvPolynomial.map (algebraMap L L') Q ≠ 0 := by
        simpa using (MvPolynomial.map_injective _ (algebraMap L L').injective).ne hQNeZero
      obtain ⟨d, hdPos5, hdSpec⟩ := hDenominator L' K' g (algebraMap K K' ∘ u) w' O hValuationLe
        (fun q hPiNeZero5 hq => (hrank q hPiNeZero5 hq).2) _ hMapNeZero
      rw [MvPolynomial.coeff_map] at hdPos5 hdSpec
      rw [← hsq] at hdSpec
      have hCoeffNeZero8 : Q.coeff d ≠ 0 := fun h => hdPos5 (by rw [h, map_zero])
      obtain ⟨m, hm⟩ := hL _ hCoeffNeZero8
      refine ⟨m, ?_⟩
      change O.valuation (algebraMap K K' (MvPolynomial.aeval u Q)) = _
      rw [hAevalMap, hdSpec, hm]
    have hcMem := c.2
    rw [IntermediateField.mem_adjoin_iff_div] at hcMem
    obtain ⟨r, hr, s, hs, hrs⟩ := hcMem
    have hcNeZero : (c : K) ≠ 0 := fun h => hc0 (Subtype.ext h)
    have hr0 : r ≠ 0 := by
      rintro rfl
      rw [zero_div] at hrs
      exact hcNeZero hrs
    have hs0 : s ≠ 0 := by
      rintro rfl
      rw [div_zero] at hrs
      exact hcNeZero hrs
    obtain ⟨m₁, hm₁⟩ := hAdjoinVal r hr hr0
    obtain ⟨m₂, hm₂⟩ := hAdjoinVal s hs hs0
    refine ⟨k, hkPos14, hDelta15, m₁ - m₂, ?_⟩
    rw [hkSpec, IntermediateField.algebraMap_apply, hrs, map_div₀, map_div₀, hm₁, hm₂, ← zpow_sub₀
      (ne_of_gt (hpos _ hP0)), ← hTauPow, ← zpow_natCast, ← zpow_mul]
  have hK' : ∀ y : K, y ≠ 0 → ∃ n : ℤ, O.valuation (algebraMap K K' y) = τ ^ n := by
    intro y hy
    obtain ⟨k, hkPos14, hDelta15, m, hm⟩ := hK y hy
    obtain ⟨j, hj⟩ := Nat.dvd_factorial hkPos14 hDelta15
    refine ⟨j * m, (pow_left_inj₀ zero_le' zero_le' hkPos14.ne').1 ?_⟩
    rw [hm, ← zpow_natCast, ← zpow_mul, hj]
    congr 1
    push_cast
    ring
  have hZpowAnti : ∀ a b : ℤ, τ ^ a ≤ τ ^ b ↔ b ≤ a := fun a b => (zpow_right_strictAnti₀ hTauPos hτ1).le_iff_ge
  have hex : ∃ d : ℕ, 0 < d ∧ ∃ y : K, y ≠ 0 ∧ O.valuation (algebraMap K K' y) = τ ^ (d : ℤ) :=
    ⟨δ !, hN, algebraMap L K π, (_root_.map_ne_zero _).2 hPiNeZero, by rw [zpow_natCast, hTauPow]⟩
  set d := Nat.find hex with hd
  obtain ⟨hdPos5, ϖ, hUniformizer8, hϖ⟩ := Nat.find_spec hex
  have hValPow : ∀ y : K, y ≠ 0 → ∃ m : ℤ, O.valuation (algebraMap K K' y) = τ ^ ((d : ℤ) * m) := by
    intro y hy
    obtain ⟨n, hn⟩ := hK' y hy
    have hCoeffNeZero8 : (d : ℤ) ≠ 0 := by exact_mod_cast hdPos5.ne'
    have hr : 0 ≤ n % d := Int.emod_nonneg _ hCoeffNeZero8
    have hr' : n % d < d := Int.emod_lt_of_pos _ (by exact_mod_cast hdPos5)
    have hnd : (d : ℤ) * (n / d) + n % d = n := by
      exact Int.mul_ediv_add_emod n d
    by_cases h0 : n % d = 0
    · refine ⟨n / d, ?_⟩
      rw [hn]
      congr 1
      linarith
    · exfalso
      have hz : O.valuation (algebraMap K K' (y / ϖ ^ (n / d))) = τ ^ (((n % d).toNat : ℕ) : ℤ) := by
        rw [map_div₀, map_zpow₀, map_div₀, map_zpow₀, hn, hϖ, ← zpow_mul, ← zpow_sub₀ hTauPos.ne',
          Int.toNat_of_nonneg hr]
        congr 1
        linarith
      exact Nat.find_min hex (show (n % d).toNat < d by omega)
        ⟨by omega, _, div_ne_zero hy (zpow_ne_zero _ hUniformizer8), hz⟩
  obtain ⟨e, hde⟩ : d ∣ δ ! := by
    obtain ⟨m, hm⟩ := hValPow _ ((_root_.map_ne_zero (algebraMap L K)).2 hPiNeZero)
    rw [← hTauPow, ← zpow_natCast] at hm
    have h1 := hinj hm
    have hm0 : 0 < m := by
      by_contra hle
      push_neg at hle
      have : (d : ℤ) * m ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
      have : (0 : ℤ) < δ ! := by exact_mod_cast hN
      omega
    exact ⟨m.toNat, by zify; rw [Int.toNat_of_nonneg hm0.le]; exact h1⟩
  have he0 : 0 < e := by
    rcases Nat.eq_zero_or_pos e with h | h
    · rw [h, mul_zero] at hde; exact absurd hde hN.ne'
    · exact h
  have heLeDelta : e ≤ δ := by
    obtain ⟨k, hkPos14, hDelta15, m, hm⟩ := hK ϖ hUniformizer8
    rw [hϖ, ← zpow_natCast, ← zpow_mul] at hm
    have h1 := hinj hm
    rw [hde] at h1
    push_cast at h1
    have h2 : (k : ℤ) = e * m := by
      have hCoeffNeZero8 : (d : ℤ) ≠ 0 := by exact_mod_cast hdPos5.ne'
      apply mul_left_cancel₀ hCoeffNeZero8
      linarith
    have hm0 : 0 < m := by
      by_contra hle
      push_neg at hle
      have : (e : ℤ) * m ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
      omega
    have h3 : e ∣ k := ⟨m.toNat, by zify; rw [Int.toNat_of_nonneg hm0.le]; exact h2⟩
    exact (Nat.le_of_dvd hkPos14 h3).trans hDelta15
  have hVarpiNeZero : algebraMap K K' ϖ ≠ 0 := (_root_.map_ne_zero _).2 hUniformizer8
  set s := T ^ d / algebraMap K K' ϖ with hs
  have hVarpiMul : algebraMap K K' ϖ * s = T ^ d := by
    rw [hs]
    field_simp
  set ε := algebraMap L K π / ϖ ^ e with hε
  have hsPow : s ^ e = algebraMap K K' ε := by
    rw [hs, div_pow, ← pow_mul, ← hde, hTPow, hε, map_div₀, map_pow]
  have hValUnit : O.valuation (algebraMap K K' ε) = 1 := by
    rw [hε, map_div₀, map_pow, map_div₀, map_pow, hϖ, zpow_natCast, ← pow_mul, ← hde, hTauPow]
    exact div_self (ne_of_gt (hpos _ hP0))
  have hlMem : (l : 𝓞 L') ∈ w'.asIdeal := by
    have h1 : w.valuation L (l : L) < 1 := by
      simpa using (w.valuation_lt_one_iff_mem (K := L) (l : 𝓞 L)).2 hLogAux
    have h2 : w'.valuation L' (l : L') < 1 := by simpa using (hLiesOver (l : L)).2 h1
    simpa using (w'.valuation_lt_one_iff_mem (K := L') (l : 𝓞 L')).1 (by simpa using h2)
  have he1 : O.valuation (e : K') = 1 := by
    have hnot : (e : 𝓞 L') ∉ w'.asIdeal := by
      intro hmem
      have hcop : IsCoprime (e : ℤ) (l : ℤ) := Nat.isCoprime_iff_coprime.2 (Nat.coprime_comm.1
        ((Nat.Prime.coprime_iff_not_dvd hl).2 fun h => absurd (Nat.le_of_dvd he0 h) (by omega)))
      obtain ⟨a, b, hab⟩ := hcop
      have h1 : ((a : 𝓞 L') * e + b * l) ∈ w'.asIdeal :=
        w'.asIdeal.add_mem (w'.asIdeal.mul_mem_left _ hmem) (w'.asIdeal.mul_mem_left _ hlMem)
      have h2 : ((a : 𝓞 L') * e + b * l) = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → 𝓞 L') hab
      rw [h2] at h1
      exact w'.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
    have hw : w'.valuation L' (e : L') = 1 := by
      refine le_antisymm (by simpa using w'.valuation_le_one (K := L') (e : 𝓞 L')) ?_
      by_contra hlt
      push_neg at hlt
      exact hnot ((w'.valuation_lt_one_iff_mem (K := L') _).1 (by simpa using hlt))
    simpa using hunit _ hw
  have hValVarpiLt : O.valuation (algebraMap K K' ϖ) < 1 := by
    rw [hϖ, zpow_natCast]
    exact pow_lt_one₀ zero_le' hτ1 hdPos5.ne'
  have hValLt2 : ∀ c : K, O.valuation (algebraMap K K' c) < 1 →
      O.valuation (algebraMap K K' c) ≤ O.valuation (algebraMap K K' ϖ) := by
    intro c hc
    rcases eq_or_ne c 0 with rfl | hc0
    · simp
    obtain ⟨m, hm⟩ := hValPow c hc0
    rw [hm, hϖ, hZpowAnti]
    rw [hm, ← zpow_zero τ, ← not_le, hZpowAnti, not_le] at hc
    have hdPos : (0 : ℤ) < d := by exact_mod_cast hdPos5
    have hm1 : 1 ≤ m := by
      have := pos_of_mul_pos_right hc hdPos.le
      omega
    nlinarith
  have hArch : ∀ y : K', y ≠ 0 → ∃ n : ℕ, O.valuation (algebraMap K K' ϖ) ^ n < O.valuation y := by
    intro y hy
    have hPiNeZero5 : algebraMap L L' π ≠ 0 := (_root_.map_ne_zero _).2 hPiNeZero
    obtain ⟨k, hk⟩ := (hrank _ hPiNeZero5 ((hLiesOver π).2 hPiValue)).1 y⁻¹
    have h1 := (O.valuation_le_one_iff _).2 hk
    rw [map_mul, map_inv₀, map_pow, ← hsq, mul_inv_le_iff₀ (hpos _ hy), one_mul, map_pow] at h1
    have h2 : O.valuation (algebraMap K K' ϖ) ^ e = O.valuation P := by
      rw [hϖ, zpow_natCast, ← pow_mul, ← hde, hTauPow]
    refine ⟨e * k + 1, ?_⟩
    rw [pow_succ, pow_mul, h2]
    exact lt_of_lt_of_le (mul_lt_of_lt_one_right (pow_pos (hpos _ hP0) _) hValVarpiLt) h1
  have hUs := hU K K' O s ε ϖ e hsPow hValUnit he1 hValVarpiLt hValLt2 hArch
  have hxQ : ∀ x : K', ∃ Q : K[X], aeval T Q = x := by
    intro x
    have hint : IsIntegral K T := ⟨X ^ (δ !) - C (algebraMap L K π), monic_X_pow_sub_C _ hN.ne', by
      rw [eval₂_sub, eval₂_X_pow, eval₂_C, hTPow]
      exact sub_self _⟩
    have hx : x ∈ IntermediateField.adjoin K {T} := hgen ▸ IntermediateField.mem_top
    have hx' : x ∈ (IntermediateField.adjoin K {T}).toSubalgebra := hx
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at hx'
    obtain ⟨Q, hQ⟩ := hx'
    exact ⟨Q, hQ⟩
  let H : K[X] → ℕ → K[X] := fun Q r =>
    ∑ j ∈ Q.support with j % d = r, C (Q.coeff j * ϖ ^ (j / d)) * X ^ (j / d)
  have hAevalDecomp : ∀ Q : K[X], aeval T Q = ∑ r ∈ Finset.range d, T ^ r * aeval s (H Q r) := by
    intro Q
    have hCoeffSplit : ∀ j, algebraMap K K' (Q.coeff j) * T ^ j =
        T ^ (j % d) * (algebraMap K K' (Q.coeff j * ϖ ^ (j / d)) * s ^ (j / d)) := by
      intro j
      have hj : T ^ j = T ^ (j % d) * (T ^ d) ^ (j / d) := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]
      rw [hj, ← hVarpiMul, map_mul, map_pow, mul_pow]
      ring
    calc aeval T Q = ∑ j ∈ Q.support, algebraMap K K' (Q.coeff j) * T ^ j := by
          rw [aeval_def, eval₂_eq_sum, Polynomial.sum_def]
      _ = ∑ r ∈ Finset.range d, ∑ j ∈ Q.support with j % d = r, algebraMap K K' (Q.coeff j) * T ^ j :=
          (Finset.sum_fiberwise_of_maps_to (fun j _ => Finset.mem_range.2 (Nat.mod_lt j hdPos5)) _).symm
      _ = _ := by
          refine Finset.sum_congr rfl fun r _ => ?_
          simp only [H, map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [hCoeffSplit j, (Finset.mem_filter.1 hj).2]
          simp only [map_mul, aeval_C, map_pow, aeval_X]
  intro x
  rcases eq_or_ne x 0 with rfl | hx0
  · exact ⟨0, by simp⟩
  obtain ⟨Q, rfl⟩ := hxQ x
  rw [hAevalDecomp Q] at hx0 ⊢
  have hz : ∀ r, T ^ r * aeval s (H Q r) ≠ 0 →
      ∃ m : ℤ, O.valuation (T ^ r * aeval s (H Q r)) = τ ^ ((r : ℤ) + d * m) := by
    intro r hr
    have hr' : aeval s (H Q r) ≠ 0 := fun h => hr (by rw [h, mul_zero])
    obtain ⟨c, hc⟩ := hUs _ hr'
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [map_zero, map_zero, Valuation.zero_iff] at hc
      exact hr' hc
    obtain ⟨m, hm⟩ := hValPow c hc0
    exact ⟨m, by rw [map_mul, map_pow, hc, hm, ← zpow_natCast, ← zpow_add₀ hTauPos.ne']⟩
  obtain ⟨maxIndex, hr0, hmax⟩ := Finset.exists_max_image (Finset.range d)
    (fun r => O.valuation (T ^ r * aeval s (H Q r))) ⟨0, Finset.mem_range.2 hdPos5⟩
  have hTermNeZero : T ^ maxIndex * aeval s (H Q maxIndex) ≠ 0 := by
    intro h
    apply hx0
    refine Finset.sum_eq_zero fun r hr => ?_
    have := hmax r hr
    rw [h, map_zero, le_zero_iff, Valuation.zero_iff] at this
    exact this
  obtain ⟨m0, hm0⟩ := hz maxIndex hTermNeZero
  refine ⟨t ^ ((maxIndex : ℤ) + d * m0), ?_⟩
  rw [Valuation.map_sum_eq_of_lt _ hr0, hm0, map_zpow₀, map_zpow₀]
  intro r hr
  rw [Finset.mem_sdiff, Finset.mem_singleton] at hr
  rcases eq_or_ne (T ^ r * aeval s (H Q r)) 0 with h | h
  · rw [h, map_zero]
    exact hpos _ hTermNeZero
  refine lt_of_le_of_ne (hmax r hr.1) fun heq => hr.2 ?_
  obtain ⟨m, hm⟩ := hz r h
  rw [hm, hm0] at heq
  have h1 := congrArg (· % (d : ℤ)) (hinj heq)
  simp only [Int.add_mul_emod_self_left] at h1
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast Finset.mem_range.1 hr.1),
    Int.emod_eq_of_lt (by positivity) (by exact_mod_cast Finset.mem_range.1 hr0)] at h1
  exact_mod_cast h1

public theorem values_from_base_field_holds : valuesFromBaseField :=
  values_from_base_of_components towerBound5 gauss_value_attained_at_coeff_holds kummer_value_group_descent

end ArithmeticCore.AbelianHeights2.Neron2.SmoothFrameFromGaussValuation
