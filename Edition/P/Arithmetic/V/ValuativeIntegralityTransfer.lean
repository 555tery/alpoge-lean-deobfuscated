/- Reading edition
Transfers homogeneous coordinate quotients across specializations, identifies membership
in lifted valuation subrings with the place domain, and deduces a finite-place equation
norm bound for composite specializations from valuative integrality.
-/

import P.Arithmetic.S.SpecializationComposition
import P.Arithmetic.F.FinitePlaceNormEstimates

noncomputable section

open MvPolynomial ArithmeticCore.V ArithmeticCore.V.SchemeSetting2 NumberField Module Height

namespace ArithmeticCore.ImportedLogarithmicSpecialAck.IntegralRatioFiniteness

open ArithmeticCore.ImportedLogarithmicSpecialAck.FinitePlaceCertificateBound

section PluriformRegularity

variable {k K F E : Type} [Field k] [Field K] [Algebra k K] [Field F] [Algebra k F] [Field E]

theorem homogeneous_ratio_mem_and_val {M : ℕ} (s : RationalPoint2 K F) (hk : ∀ a : k, s.val (algebraMap k K a) = algebraMap k F a)
    (x : Fin (M + 1) → K) (y : Fin (M + 1) → F) (hx : ∀ i, x i ∈ s.A ∧ y i = y 0 * s.val (x i)) (hy0 : y 0 ≠ 0)
    {b : Fin (M + 1)} (hb : (x b)⁻¹ ∈ s.A) {Q : MvPolynomial (Fin (M + 1)) k} {n : ℕ} (hQ : Q.IsHomogeneous n) :
    aeval x Q / x b ^ n ∈ s.A ∧ aeval y Q / y b ^ n = s.val (aeval x Q / x b ^ n) := by
  obtain ⟨hm, hPow⟩ := homogeneous_aeval_mem_and_val s hk x y hx hQ
  have hinv : (x b ^ n)⁻¹ ∈ s.A := by
    rw [← inv_pow]
    exact pow_mem hb n
  refine ⟨by rw [div_eq_mul_inv]; exact mul_mem hm hinv, ?_⟩
  have hyb : y b ^ n = y 0 ^ n * s.val (x b) ^ n := by rw [(hx b).2, mul_pow]
  rw [val_div_of_mem s hm (pow_mem (hx b).1 n) hinv, val_pow_of_mem4 s (hx b).1, hPow, hyb, mul_div_mul_left _ _ (pow_ne_zero n hy0)]

theorem mem_domain_of_mem_valuation_subring {π : RationalPoint2 F E} (hπ : IsFieldPlace π) (w : AbsoluteValue E ℝ) (O : ValuationSubring F)
    (hO : ∀ a ∈ π.A, (a ∈ O ↔ w (π.val a) ≤ 1) ∧ (O.valuation a < 1 ↔ w (π.val a) < 1)) {a : F} (ha : a ∈ O) :
    a ∈ π.A := by
  by_contra hna
  rcases hπ a with h | ⟨h1, h2⟩
  · exact hna h
  have ha0 : a ≠ 0 := fun h0 => hna (h0 ▸ zero_mem _)
  have hlt : O.valuation a⁻¹ < 1 := (hO a⁻¹ h1).2.2 (by rw [h2, map_zero]; exact zero_lt_one)
  have hle : O.valuation a ≤ 1 := (O.valuation_le_one_iff a).2 ha
  have hValMulInv : O.valuation a * O.valuation a⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ ha0, map_one]
  have hValMulLt : O.valuation a * O.valuation a⁻¹ < 1 := (mul_le_of_le_one_left' hle).trans_lt hlt
  rw [hValMulInv] at hValMulLt
  exact lt_irrefl _ hValMulLt

variable [NumberField E]

theorem place_bound_of_valuatively_integral (sum_product_of_injective_placement : SpecializationValuationLift) {Y : ImportedModel k K} (Δ : WeightedEquationSystem Y) (s : RationalPoint2 K F) {π : RationalPoint2 F E}
    (hπ : IsFieldPlace π) (y : Fin (Y.M + 1) → F) (T : Finset F)
    (hk : ∀ a : k, s.val (algebraMap k K a) = algebraMap k F a)
    (hy : ∀ i, Y.x i ∈ s.A ∧ y i = y 0 * s.val (Y.x i)) (hy0 : y 0 ≠ 0) (hInvMem44 : ∀ i, (Y.x i)⁻¹ ∈ s.A)
    (hT : ∀ c ∈ T, c ∈ π.A) (hc : Δ.IsValuativelyIntegral T y)
    (w : FinitePlace E) (hw : ∀ c ∈ T, w (π.val c) ≤ 1) : Δ.IsGeometricallyGood (comp π s) w := by
  intro j b l hl hx hr he hlt
  obtain ⟨O, hO⟩ := sum_product_of_injective_placement F E π w.1 (fun a c => w.add_le a c)
  have hsub : ∀ a ∈ O, a ∈ π.A := fun a ha => mem_domain_of_mem_valuation_subring hπ w.1 O hO ha
  have hMemOfLe : ∀ a ∈ π.A, w (π.val a) ≤ 1 → a ∈ O := fun a ha h => (hO a ha).1.2 h
  have hLeOfMem : ∀ a ∈ O, w (π.val a) ≤ 1 := fun a ha => (hO a (hsub a ha)).1.1 ha
  have hLtOfLt : ∀ a, O.valuation a < 1 → w (π.val a) < 1 := fun a ha =>
    (hO a (hsub a ((O.valuation_le_one_iff a).1 ha.le))).2.1 ha
  have hxb := hy b
  have hValNe : s.val (Y.x b) ≠ 0 := val_ne_zero_of_inv_mem s hxb.1 (hInvMem44 b) (Y.x_ne b)
  have hyb : y b ≠ 0 := by
    rw [hxb.2]
    exact mul_ne_zero hy0 hValNe
  have hRatioMem : ∀ i, y i / y b ∈ O := fun i => by
    obtain ⟨hm, hxi⟩ := hx i
    have hRatioEq : y i / y b = s.val (Y.x i / Y.x b) := by
      rw [val_div_of_mem s (hy i).1 hxb.1 (hInvMem44 b), (hy i).2, hxb.2, mul_div_mul_left _ _ hy0]
    rw [hRatioEq]
    exact hMemOfLe _ (mem_comp_iff.1 hm).2 (by rwa [comp_val] at hxi)
  have hE : ∀ l', aeval Y.x (Δ.eqn j l') / Y.x b ^ Δ.deg j ∈ s.A ∧
      aeval y (Δ.eqn j l') / y b ^ Δ.deg j = s.val (aeval Y.x (Δ.eqn j l') / Y.x b ^ Δ.deg j) := fun l' =>
    homogeneous_ratio_mem_and_val s hk Y.x y hy hy0 (hInvMem44 b) (Δ.homogeneous j l')
  obtain ⟨hInner, hOuter⟩ := mem_comp_iff.1 he
  rw [comp_val] at hlt ⊢
  have hvu : O.valuation (s.val (aeval Y.x (Δ.eqn j l) / Y.x b ^ Δ.deg j)) < 1 := (hO _ hOuter).2.2 hlt
  have hValLt : ∀ l', O.valuation (aeval y (Δ.eqn j l') / y b ^ Δ.deg j) < 1 := by
    intro l'
    obtain ⟨hrm, hrw⟩ := hr l'
    obtain ⟨hr1, hrMem⟩ := mem_comp_iff.1 hrm
    have hAevalMem2 := hMemOfLe _ hrMem (by rwa [comp_val] at hrw)
    have heq : aeval Y.x (Δ.eqn j l') / Y.x b ^ Δ.deg j =
        aeval Y.x (Δ.eqn j l') / aeval Y.x (Δ.eqn j l) * (aeval Y.x (Δ.eqn j l) / Y.x b ^ Δ.deg j) := by
      rw [div_mul_div_cancel₀ hl]
    rw [(hE l').2, heq, mem_and_val_mul s hr1 hInner, map_mul]
    exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 hAevalMem2)).trans_lt hvu
  rcases hc O (fun c hcMem => hMemOfLe c (hT c hcMem) (hw c hcMem)) j b hyb hRatioMem with ⟨l', hl'⟩ | ⟨x', hxPrimeScale, hXBound7⟩
  · exact absurd hl' (not_le.2 (hValLt l'))
  have hl2 := hXBound7 l
  rw [(hE l).2] at hl2
  set u := s.val (aeval Y.x (Δ.eqn j l) / Y.x b ^ Δ.deg j) with hUDef7
  have hLevelPos := Δ.levelPos
  have hPowLt : O.valuation x' ^ Δ.level < 1 := pow_lt_one₀ zero_le hxPrimeScale hLevelPos.ne'
  rcases Nat.eq_zero_or_pos (Δ.weight j) with hw0 | hwPos
  · rw [hw0, pow_zero] at hl2
    exact absurd hl2 (not_le.2 hPowLt)
  have hxMem : x' ∈ O := (O.valuation_le_one_iff x').1 hxPrimeScale.le
  have hxSub := hsub x' hxMem
  have hwx' := place_le_inv_norm_of_lt_one w (hLtOfLt x' hxPrimeScale)
  have key : w (π.val u) ^ Δ.weight j ≤ w (π.val x') ^ Δ.level := by
    by_cases hx0 : x' = 0
    · have hValZero : O.valuation u = 0 := by
        rw [hx0, map_zero, zero_pow hLevelPos.ne'] at hl2
        exact (pow_eq_zero_iff hwPos.ne').1 (le_antisymm hl2 zero_le)
      rw [(Valuation.zero_iff _).1 hValZero, val_zero4, map_zero, zero_pow hwPos.ne']
      exact pow_nonneg (apply_nonneg w _) _
    have hPowNe : x' ^ Δ.level ≠ 0 := pow_ne_zero _ hx0
    have hDivMem : u ^ Δ.weight j / x' ^ Δ.level ∈ O := by
      rw [← O.valuation_le_one_iff, map_div₀, map_pow, map_pow]
      exact div_le_one_of_le₀ hl2 zero_le
    have hq := hsub _ hDivMem
    calc w (π.val u) ^ Δ.weight j = w (π.val (u ^ Δ.weight j)) := by rw [val_pow_of_mem4 π hOuter, map_pow]
      _ = w (π.val (u ^ Δ.weight j / x' ^ Δ.level)) * w (π.val x') ^ Δ.level := by
          conv_lhs => rw [← div_mul_cancel₀ (u ^ Δ.weight j) hPowNe]
          rw [mem_and_val_mul π hq (pow_mem hxSub _), val_pow_of_mem4 π hxSub, map_mul, map_pow]
      _ ≤ 1 * w (π.val x') ^ Δ.level :=
          mul_le_mul_of_nonneg_right (hLeOfMem _ hDivMem) (pow_nonneg (apply_nonneg w _) _)
      _ = _ := one_mul _
  have hN : (0 : ℝ) < Ideal.absNorm w.maximalIdeal.asIdeal := lt_trans zero_lt_one (one_lt_abs_norm_maximal_ideal3 w)
  calc w (π.val u) ^ Δ.weight j * (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ Δ.level ≤
        ((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹) ^ Δ.level *
          (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ Δ.level :=
        mul_le_mul_of_nonneg_right (key.trans (pow_le_pow_left₀ (apply_nonneg w _) hwx' _)) (by positivity)
    _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ hN.ne', one_pow]

end PluriformRegularity

end ArithmeticCore.ImportedLogarithmicSpecialAck.IntegralRatioFiniteness
