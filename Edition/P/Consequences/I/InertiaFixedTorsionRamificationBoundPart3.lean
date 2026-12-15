/- Reading edition
Under the stated local hypotheses, bounds p by 24 times its vanishing order plus one when
inertia elements fixing u also fix all specified torsion x-coordinates.
-/

module
public import P.Consequences.I.InertiaScalarActionHypothesesPart3
public import P.Consequences.I.InertiaDividesVanishingOrderPart3
public import P.Consequences.N.NormalizedTorsionProductValuationsPart3
public import P.Consequences.V.ValuationXCoordinateAdditionPart3

@[expose] public section

namespace ArithmeticResults

open IsDedekindDomain NumberField WeierstrassCurve Module

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
variable {p : ℕ} [Fact p.Prime] {v : HeightOneSpectrum (𝓞 F)} {P : HeightOneSpectrum (𝓞 L)}
  {u : L} {W : WeierstrassCurve L}
  {e : open Classical in (Fin 2 → ZMod p) →+ W.toAffine.Point} {ρ : Option (ZMod p) → F}

private lemma one_lt_valuation_of_order_neg2 {y : L} (hy : projectiveVanishingOrder P y < 0) :
    1 < P.valuation L y := by
  by_contra h
  rw [not_lt] at h
  by_cases h0 : P.valuation L y = 0
  · simp [projectiveVanishingOrder, h0] at hy
  · have h1 : WithZero.log (P.valuation L y) ≤ 0 := by
      rw [← WithZero.log_one]
      exact (WithZero.log_le_log h0 one_ne_zero).2 h
    unfold projectiveVanishingOrder at hy
    omega

open Classical in
private lemma reduces_to_infinity_nsmul (hW : ShortGoodReductionModel (P.valuation L) W) {S : W.toAffine.Point}
    (hS : reducesToInfinity (P.valuation L) S) (n : ℕ) :
    reducesToInfinity (P.valuation L) (n • S) := by
  have h0 : reducesToInfinity (P.valuation L) (0 : W.toAffine.Point) := Or.inl rfl
  have hneg : reducesToInfinity (P.valuation L) (-S) := by
    simpa using reducesToInfinity.sub2 hW h0 hS
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    rw [succ_nsmul]
    simpa using reducesToInfinity.sub2 hW ih hneg

private lemma smul_projective_line_rep_ne_zero (c : Option (ZMod p)) {m : ZMod p} (hm : m ≠ 0) :
    m • projectiveLineRep p c ≠ 0 := by
  refine smul_ne_zero hm fun h => ?_
  cases c with
  | none => simpa [projectiveLineRep] using congrFun h 1
  | some t => simpa [projectiveLineRep] using congrFun h 0

private lemma cast_ne_zero_of_mem_ico_one_prime {k : ℕ} (hk : k ∈ Finset.Ico 1 p) : (k : ZMod p) ≠ 0 := by
  rw [Finset.mem_Ico] at hk
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h => (Nat.le_of_dvd (by omega) h).not_gt hk.2

theorem prime_le_of_inertia_fixes_torsion_x (hD : InertiaScalarActionData p v P u W e ρ)
    (h : ∀ σ ∈ inertiaSubgroup2 F P, σ u = u → ∀ a, σ ((e a).xRep 0) = (e a).xRep 0) :
    (p : ℤ) ≤ 24 * projectiveVanishingOrder v (p : F) + 1 := by
  classical
  have : Module.Finite F L := Module.Finite.of_restrictScalars_finite ℚ F L
  set H := inertiaSubgroup2 F P ⊓ MulAction.stabilizer (L ≃ₐ[F] L) u
  have hPositive : 0 < Nat.card H := Nat.card_pos
  have hAbsNormPos4 : 0 < Nat.card (inertiaSubgroup2 F P) := Nat.card_pos
  have hOrderPos := hD.vanishingOrder_pos_of_lt_one
  obtain ⟨c0, hc0⟩ : ∃ c, projectiveVanishingOrder v (ρ c) < 0 := by
    by_contra hn
    push Not at hn
    have hs := Finset.sum_nonneg (s := Finset.univ) fun c _ => hn c
    rw [hD.hOrderSum2] at hs
    omega
  have hLow4 : -12 * projectiveVanishingOrder v (p : F) ≤ projectiveVanishingOrder v (ρ c0) := by
    rw [← hD.hOrderSum2, ← Finset.add_sum_erase _ _ (Finset.mem_univ c0)]
    have hs : ∑ c ∈ Finset.univ.erase c0, projectiveVanishingOrder v (ρ c) ≤ 0 :=
      Finset.sum_nonpos fun c _ => hD.projectiveVanishingOrder_le c
    omega
  set g := projectiveLineRep p c0
  have hDivBound : projectiveVanishingOrder P (normalizedTorsionProduct W p (e g)) =
      Nat.card (inertiaSubgroup2 F P) * projectiveVanishingOrder v (ρ c0) := by
    rw [← hD.ratio, hD.order_algebraMap_eq_ramification_mul]
  have hNeg5 : projectiveVanishingOrder P (normalizedTorsionProduct W p (e g)) < 0 := by
    rw [hDivBound]
    exact mul_neg_of_pos_of_neg (by exact_mod_cast hAbsNormPos4) hc0
  obtain ⟨k, hk, hkx⟩ : ∃ k ∈ Finset.Ico 1 p, 1 < P.valuation L ((k • e g).xRep 0) := by
    by_contra hn
    push Not at hn
    exact (valuation_torsion_product_le_one hD.good hn).not_gt (one_lt_valuation_of_order_neg2 hNeg5)
  have hkReal := cast_ne_zero_of_mem_ico_one_prime hk
  have imported_bound_spec : ∀ m ∈ Finset.Ico 1 p, 1 < P.valuation L ((m • e g).xRep 0) := by
    intro m hm
    have hm0 := cast_ne_zero_of_mem_ico_one_prime hm
    have hmul : m • e g = ((m : ZMod p) / k).val • (k • e g) := by
      rw [← map_nsmul, ← map_nsmul, ← map_nsmul, smul_smul, ← Nat.cast_smul_eq_nsmul (ZMod p),
        ← Nat.cast_smul_eq_nsmul (ZMod p) (_ * _), Nat.cast_mul, ZMod.natCast_zmod_val,
        div_mul_cancel₀ _ hkReal]
    rcases reduces_to_infinity_nsmul hD.good (Or.inr hkx) ((m : ZMod p) / k).val with h0 | h1
    · rw [← hmul, ← map_nsmul, ← map_zero e] at h0
      exact absurd (hD.injective h0) (by
        rw [← Nat.cast_smul_eq_nsmul (ZMod p)]
        exact smul_projective_line_rep_ne_zero c0 hm0)
    · rwa [hmul]
  have hExp : ∀ m ∈ Finset.Ico 1 p,
      WithZero.exp (Nat.card H : ℤ) ≤ P.valuation L ((m • e g).xRep 0) := by
    intro m hm
    have hdvd : (Nat.card H : ℤ) ∣ projectiveVanishingOrder P ((m • e g).xRep 0) := by
      refine card_subgroup_dvd_vanishing_order P H inf_le_left fun σ hσ => ?_
      have hSigmaBound : σ u = u := MulAction.mem_stabilizer_iff.1 hσ.2
      rw [← map_nsmul]
      exact h σ hσ.1 hSigmaBound _
    have hneg := imported_bound_spec m hm
    have h0 : P.valuation L ((m • e g).xRep 0) ≠ 0 := ne_of_gt (zero_lt_one.trans hneg)
    have hlt : 0 < WithZero.log (P.valuation L ((m • e g).xRep 0)) := by
      rw [← WithZero.log_one]
      exact (WithZero.log_lt_log one_ne_zero h0).2 hneg
    rw [← WithZero.le_log_iff_exp_le h0]
    obtain ⟨q, hq⟩ := hdvd
    unfold projectiveVanishingOrder at hq
    have hqPos2 : q < 0 := by nlinarith
    nlinarith
  have hProdBound := Finset.prod_le_prod fun m hm => pow_le_pow_left' (hExp m hm) 6
  rw [← valuation_torsion_product_eq_prod_pow hD.good imported_bound_spec, Finset.prod_const, Nat.card_Ico, ← pow_mul,
    ← WithZero.exp_nsmul] at hProdBound
  have hlog := WithZero.le_log_of_exp_le hProdBound
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  rw [nsmul_eq_mul, Nat.cast_mul, Nat.cast_sub hp1] at hlog
  push_cast at hlog
  have hValEq : projectiveVanishingOrder P (normalizedTorsionProduct W p (e g)) ≤ -(6 * ((p : ℤ) - 1) * Nat.card H) := by
    unfold projectiveVanishingOrder
    linarith
  rw [hDivBound] at hValEq
  have hcard : (Nat.card (inertiaSubgroup2 F P) : ℤ) ≤ 12 * Nat.card H := by exact_mod_cast hD.card_le
  have hI0 : (0 : ℤ) ≤ Nat.card (inertiaSubgroup2 F P) := by positivity
  have hHNonneg : (0 : ℤ) < Nat.card H := by exact_mod_cast hPositive
  by_contra hlt
  rw [not_le] at hlt
  nlinarith [mul_nonneg hI0 (show 0 ≤ projectiveVanishingOrder v (ρ c0) + 12 * projectiveVanishingOrder v (p : F) by linarith),
    mul_nonneg (show (0 : ℤ) ≤ 12 * Nat.card H - Nat.card (inertiaSubgroup2 F P) by linarith) hOrderPos.le,
    mul_pos hHNonneg (show (0 : ℤ) < p - 1 - 24 * projectiveVanishingOrder v (p : F) by linarith)]

end ArithmeticResults
