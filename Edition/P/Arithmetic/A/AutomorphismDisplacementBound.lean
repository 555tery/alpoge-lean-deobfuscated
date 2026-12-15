/- Reading edition
Uses iterated differences and a binomial identity for finite order automorphisms to show
that every nonidentity automorphism moves some algebraic integer beyond an explicit
valuation threshold.
-/

module
public import P.Arithmetic.G.GaloisOrbitInterpolationStatements
public import P.Arithmetic.R.RationalValuationThresholdEquivalence

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.Loc
open NumberField IsDedekindDomain ArithmeticCore.UniformSelection.Core

variable {L : Type} [Field L] [NumberField L]

theorem pow_antitone_of_le_one2 {c : WithZero (Multiplicative ℤ)} (hc : c ≤ 1) {k l : ℕ}
    (h : l ≤ k) : c ^ k ≤ c ^ l := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add]
  exact mul_le_of_le_one_right' (pow_le_one' hc d)

theorem eq_zero_of_le_all_powers {x c : WithZero (Multiplicative ℤ)} (hc : c < 1)
    (h : ∀ a : ℕ, x ≤ c ^ a) : x = 0 := by
  by_contra hx
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hx (le_antisymm (by simpa using h 1) zero_le')
  have hl : WithZero.log c < 0 := by
    rw [← WithZero.exp_lt_exp, WithZero.exp_log hc0, WithZero.exp_zero]
    exact hc
  obtain ⟨a, haDef⟩ : ∃ a : ℕ, a = (-WithZero.log x).toNat + 1 := ⟨_, rfl⟩
  have ha := h a
  rw [← WithZero.exp_log hx, ← WithZero.exp_log hc0, ← WithZero.exp_nsmul, WithZero.exp_le_exp,
    nsmul_eq_mul] at ha
  have hb : (a : ℤ) * WithZero.log c ≤ -(a : ℤ) := by nlinarith
  omega

theorem valuation_nat_cast_le_one (w : pairConsistencyIndicator L) (k : ℕ) : w.valuation L (k : L) ≤ 1 := by
  rw [← map_natCast (algebraMap (𝓞 L) L) k]
  exact HeightOneSpectrum.valuation_le_one (K := L) w _

theorem exists_denominator_of_valuation_le_one (w : pairConsistencyIndicator L) {z : L} (hz : w.valuation L z ≤ 1) :
    ∃ s x : 𝓞 L, s ∉ w.asIdeal ∧ algebraMap (𝓞 L) L s * z = algebraMap (𝓞 L) L x := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 L) z
  have hNonneg6 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hbL : algebraMap (𝓞 L) L b ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 L) L)).2 hNonneg6
  have hvb : w.intValuation b ≠ 0 := by
    rw [← HeightOneSpectrum.valuation_of_algebraMap (K := L)]
    exact (Valuation.ne_zero_iff _).2 hbL
  have hlog : WithZero.log (w.intValuation b) ≤ 0 := by
    rw [← WithZero.exp_le_exp, WithZero.exp_log hvb, WithZero.exp_zero]
    exact w.intValuation_le_one b
  set k : ℕ := (-WithZero.log (w.intValuation b)).toNat with hkDef2
  have hk : w.intValuation b = WithZero.exp (-(k : ℤ)) := by
    have e : -(k : ℤ) = WithZero.log (w.intValuation b) := by omega
    rw [e, WithZero.exp_log hvb]
  have hbAux3 : b ∈ w.asIdeal ^ k := (w.intValuation_le_pow_iff_mem b k).1 hk.le
  have hNotMemPow : b ∉ w.asIdeal ^ (k + 1) := by
    intro h
    have h2 := (w.intValuation_le_pow_iff_mem b (k + 1)).2 h
    rw [hk, WithZero.exp_le_exp] at h2
    omega
  have hak : a ∈ w.asIdeal ^ k := by
    apply (w.intValuation_le_pow_iff_mem a k).1
    have e : algebraMap (𝓞 L) L a = algebraMap (𝓞 L) L a / algebraMap (𝓞 L) L b * algebraMap (𝓞 L) L b :=
      (div_mul_cancel₀ _ hbL).symm
    have h3 : w.valuation L (algebraMap (𝓞 L) L a) ≤ w.valuation L (algebraMap (𝓞 L) L b) := by
      rw [e, map_mul]
      exact mul_le_of_le_one_left' hz
    rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap] at h3
    exact h3.trans hk.le
  obtain ⟨J, hIndexJ⟩ : w.asIdeal ^ k ∣ Ideal.span {b} :=
    Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hbAux3)
  have hJAux3 : ¬ J ≤ w.asIdeal := by
    intro hle
    apply hNotMemPow
    have h4 : Ideal.span {b} ≤ w.asIdeal ^ (k + 1) := by
      rw [hIndexJ, pow_succ]
      exact Ideal.mul_mono_right hle
    exact (Ideal.span_singleton_le_iff_mem _).1 h4
  obtain ⟨s, hsBound, hSwap⟩ := SetLike.not_le_iff_exists.1 hJAux3
  have hmem : a * s ∈ Ideal.span {b} := by
    rw [hIndexJ]
    exact Ideal.mul_mem_mul hak hsBound
  obtain ⟨x, hx⟩ := Ideal.mem_span_singleton'.1 hmem
  refine ⟨s, x, hSwap, ?_⟩
  rw [← mul_div_assoc, div_eq_iff hbL, ← map_mul, ← map_mul, mul_comm s a, ← hx]

theorem linearMap_sub_one_apply (γ : L ≃ₐ[ℚ] L) (x : L) :
    (γ.toLinearMap - 1 : Module.End ℚ L) x = γ x - x := by
  simp

theorem displacement_bound_on_valuation_ring (w : pairConsistencyIndicator L) (γ : L ≃ₐ[ℚ] L) {c : WithZero (Multiplicative ℤ)}
    (hc : c < 1) (h : ∀ y : 𝓞 L, w.valuation L (γ (algebraMap (𝓞 L) L y) - algebraMap (𝓞 L) L y) ≤ c)
    {z : L} (hz : w.valuation L z ≤ 1) : w.valuation L (γ z - z) ≤ c := by
  obtain ⟨s, x, hs, hAtomCount2⟩ := exists_denominator_of_valuation_le_one w hz
  set S := algebraMap (𝓞 L) L s with hS
  set X := algebraMap (𝓞 L) L x with hX
  have hMem : w.valuation L S = 1 := (HeightOneSpectrum.valuation_eq_one_iff_notMem (K := L) w (r := s)).2 hs
  have hValOne17 : w.valuation L (γ S) = 1 := by
    rw [← hMem]
    apply Valuation.map_eq_of_sub_lt
    rw [hMem]
    exact (h s).trans_lt hc
  have hS0 : S ≠ 0 := (Valuation.ne_zero_iff _).1 (by rw [hMem]; exact one_ne_zero)
  have hGammaNe6 : γ S ≠ 0 := (Valuation.ne_zero_iff _).1 (by rw [hValOne17]; exact one_ne_zero)
  have hzSpec4 : z = X / S := by
    rw [eq_div_iff hS0, mul_comm]
    exact hAtomCount2
  have key : (γ z - z) * (S * γ S) = (γ X - X) * S - X * (γ S - S) := by
    rw [hzSpec4, map_div₀]
    field_simp
    ring
  have hWitness : w.valuation L (γ z - z) = w.valuation L ((γ X - X) * S - X * (γ S - S)) := by
    rw [← key, map_mul, map_mul, hMem, hValOne17, mul_one, mul_one]
  rw [hWitness]
  apply Valuation.map_sub_le
  · rw [map_mul, hMem, mul_one]
    exact h x
  · rw [map_mul]
    exact (mul_le_of_le_one_left' (HeightOneSpectrum.valuation_le_one (K := L) w x)).trans (h s)

theorem valuation_iterated_difference_le (w : pairConsistencyIndicator L) {q : ℕ} (hw : Over w q) (γ : L ≃ₐ[ℚ] L) {a : ℕ}
    (h : ∀ z : L, w.valuation L z ≤ 1 → w.valuation L (γ z - z) ≤ w.valuation L (q : L) ^ a)
    (k : ℕ) {z : L} (hz : w.valuation L z ≤ 1) :
    w.valuation L (((γ.toLinearMap - 1 : Module.End ℚ L) ^ k) z) ≤ w.valuation L (q : L) ^ (k * a) := by
  induction k with
  | zero => simpa using hz
  | succ k ih =>
    have hqPos2 : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hw.1.ne_zero
    set x := ((γ.toLinearMap - 1 : Module.End ℚ L) ^ k) z with hx
    set Q : L := (q : L) ^ (k * a) with hQ
    have hQNonneg : Q ≠ 0 := pow_ne_zero _ hqPos2
    have hQEval2 : w.valuation L Q = w.valuation L (q : L) ^ (k * a) := map_pow _ _ _
    have hValQNe : w.valuation L Q ≠ 0 := (Valuation.ne_zero_iff _).2 hQNonneg
    have hu : w.valuation L (x / Q) ≤ 1 := by
      rw [map_div₀, div_eq_mul_inv, ← mul_inv_cancel₀ hValQNe]
      have hxv := ih
      rw [hQEval2] at hValQNe ⊢
      gcongr
    have hGammaFix2 : γ Q = Q := by simp [hQ]
    have hDeltaLe : γ x - x = Q * (γ (x / Q) - x / Q) := by
      rw [map_div₀, hGammaFix2]
      field_simp
    rw [pow_succ', Module.End.mul_apply, linearMap_sub_one_apply, hDeltaLe, map_mul, hQEval2, Nat.succ_mul, pow_add]
    gcongr
    exact h _ hu

theorem sum_choose_difference_pow_eq_self (γ : L ≃ₐ[ℚ] L) {n : ℕ} (hn : γ ^ n = 1) (y : L) :
    ∑ j ∈ Finset.range (n + 1), n.choose j • ((γ.toLinearMap - 1 : Module.End ℚ L) ^ j) y = y := by
  have hPowBound8 : ∀ k : ℕ, (γ.toLinearMap : Module.End ℚ L) ^ k = (γ ^ k).toLinearMap := by
    intro k
    induction k with
    | zero => ext x; simp
    | succ k ih => ext x; rw [pow_succ, Module.End.mul_apply, ih, pow_succ]; simp
  have h1 : ((γ.toLinearMap - 1 : Module.End ℚ L) + 1) ^ n = 1 := by
    rw [sub_add_cancel, hPowBound8, hn]
    ext x
    simp
  rw [(Commute.one_right (γ.toLinearMap - 1 : Module.End ℚ L)).add_pow n] at h1
  have h2 := LinearMap.congr_fun h1 y
  have h3 : ∀ j : ℕ, ((γ.toLinearMap - 1 : Module.End ℚ L) ^ j) ((n.choose j : L) * y) =
      (n.choose j : L) * ((γ.toLinearMap - 1 : Module.End ℚ L) ^ j) y := fun j => by
    rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
  simpa [LinearMap.sum_apply, Module.End.natCast_apply, h3] using h2

theorem displacement_bound_succ (w : pairConsistencyIndicator L) {q : ℕ} (hw : Over w q) (γ : L ≃ₐ[ℚ] L) {a : ℕ}
    (ha : padicValNat q (Nat.card (L ≃ₐ[ℚ] L)) + 1 ≤ a)
    (h : ∀ z : L, w.valuation L z ≤ 1 → w.valuation L (γ z - z) ≤ w.valuation L (q : L) ^ a)
    {z : L} (hz : w.valuation L z ≤ 1) : w.valuation L (γ z - z) ≤ w.valuation L (q : L) ^ (a + 1) := by
  set n := Nat.card (L ≃ₐ[ℚ] L) with hn
  set c := w.valuation L (q : L) with hcEq
  set δ : Module.End ℚ L := γ.toLinearMap - 1 with hδ
  have hqPos2 : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hw.1.ne_zero
  have hc0 : c ≠ 0 := (Valuation.ne_zero_iff _).2 hqPos2
  have hc1 : c ≤ 1 := valuation_nat_cast_le_one w q
  have hnNonneg : n ≠ 0 := Nat.card_pos.ne'
  obtain ⟨n', hn'⟩ := Nat.exists_eq_succ_of_ne_zero hnNonneg
  have auxiliaryBlockCompatibility := sum_choose_difference_pow_eq_self γ (pow_card_eq_one' (G := L ≃ₐ[ℚ] L)) z
  rw [← hn, hn', Finset.sum_range_succ', Finset.sum_range_succ'] at auxiliaryBlockCompatibility
  simp only [Nat.choose_zero_right, pow_zero, Module.End.one_apply, one_smul, zero_add, pow_one,
    Nat.choose_one_right] at auxiliaryBlockCompatibility
  rw [← hn'] at auxiliaryBlockCompatibility
  have hnd : n • δ z = -∑ j ∈ Finset.range n', n.choose (j + 1 + 1) • (δ ^ (j + 1 + 1)) z := by
    rw [hδ]
    linear_combination auxiliaryBlockCompatibility
  have hRBound3 : w.valuation L (∑ j ∈ Finset.range n', n.choose (j + 1 + 1) • (δ ^ (j + 1 + 1)) z) ≤
      c ^ (2 * a) := by
    apply Valuation.map_sum_le
    intro j _
    rw [nsmul_eq_mul, map_mul]
    refine (mul_le_of_le_one_left' (valuation_nat_cast_le_one w _)).trans ?_
    refine (valuation_iterated_difference_le w hw γ h (j + 1 + 1) hz).trans ?_
    exact pow_antitone_of_le_one2 hc1 (by nlinarith)
  have hm : w.valuation L (n : L) = c ^ padicValNat q n := valuation_natCast_eq_pow_padicValNat hw hnNonneg
  have h3 : c ^ padicValNat q n * w.valuation L (δ z) ≤ c ^ padicValNat q n * c ^ (a + 1) := by
    have e : c ^ padicValNat q n * w.valuation L (δ z) =
        w.valuation L (∑ j ∈ Finset.range n', n.choose (j + 1 + 1) • (δ ^ (j + 1 + 1)) z) := by
      rw [← hm, ← map_mul, ← nsmul_eq_mul, hnd, Valuation.map_neg]
    rw [e, ← pow_add]
    exact hRBound3.trans (pow_antitone_of_le_one2 hc1 (by omega))
  have hExpFactor : c ^ padicValNat q n ≠ 0 := pow_ne_zero _ hc0
  have h4 : w.valuation L (δ z) ≤ c ^ (a + 1) :=
    calc w.valuation L (δ z) = (c ^ padicValNat q n)⁻¹ * (c ^ padicValNat q n * w.valuation L (δ z)) := by
          rw [inv_mul_cancel_left₀ hExpFactor]
      _ ≤ (c ^ padicValNat q n)⁻¹ * (c ^ padicValNat q n * c ^ (a + 1)) := by gcongr
      _ = c ^ (a + 1) := inv_mul_cancel_left₀ hExpFactor _
  rw [hδ, linearMap_sub_one_apply] at h4
  exact h4

end ArithmeticCore.UniformSelection.Loc

open NumberField IsDedekindDomain ArithmeticCore.UniformSelection.Core ArithmeticCore.UniformSelection.Loc in
theorem ArithmeticCore.UniformSelection.Loc.nontrivial_automorphism_moves_integer :
    ArithmeticCore.UniformSelection.Loc.nontrivialAutomorphismMovesInteger := by
  intro L _ _ _ w q γ hw hγ
  by_contra hcon
  push_neg at hcon
  apply hγ
  set m := padicValNat q (Nat.card (L ≃ₐ[ℚ] L))
  set c := w.valuation L (q : L) with hcEq
  have hc1 : c < 1 := by
    rw [hcEq, ← map_natCast (algebraMap (𝓞 L) L) q]
    exact (w.valuation_lt_one_iff_mem (q : 𝓞 L)).2 hw.2
  have h0 : ∀ y : 𝓞 L, w.valuation L (γ (algebraMap (𝓞 L) L y) - algebraMap (𝓞 L) L y) ≤ c ^ (m + 1) := by
    intro y
    have hy := hcon (algebraMap (𝓞 L) L y) (RingOfIntegers.isIntegral_coe y)
    unfold ValuationAtMostPow at hy
    rwa [← Nat.cast_succ, zpow_natCast, map_pow] at hy
  have hExpFactor : c ^ (m + 1) < 1 :=
    (pow_antitone_of_le_one2 hc1.le (Nat.le_add_left 1 m)).trans_lt (by rwa [pow_one])
  have imported_bound_spec : ∀ a, m + 1 ≤ a → ∀ z : L, w.valuation L z ≤ 1 → w.valuation L (γ z - z) ≤ c ^ a := by
    intro a ha
    induction a, ha using Nat.le_induction with
    | base => exact fun z hz => displacement_bound_on_valuation_ring w γ hExpFactor h0 hz
    | succ a ha ih => exact fun z hz => displacement_bound_succ w hw γ ha ih hz
  have hfix : ∀ y : 𝓞 L, γ (algebraMap (𝓞 L) L y) = algebraMap (𝓞 L) L y := by
    intro y
    have hWitness : w.valuation L (γ (algebraMap (𝓞 L) L y) - algebraMap (𝓞 L) L y) = 0 := by
      refine eq_zero_of_le_all_powers hc1 fun a => ?_
      refine (imported_bound_spec (a + (m + 1)) (Nat.le_add_left _ _) _
        (HeightOneSpectrum.valuation_le_one (K := L) w y)).trans ?_
      exact pow_antitone_of_le_one2 hc1.le (Nat.le_add_right _ _)
    exact sub_eq_zero.1 ((Valuation.zero_iff _).1 hWitness)
  ext z
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 L) z
  rw [map_div₀, hfix, hfix, AlgEquiv.one_apply]
