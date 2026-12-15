/- Reading edition
Combines valuation inequalities, Galois compatibility of x-coordinates and a primitive
twelfth root identity to establish a local congruence for a torsion multiple after field
extension.
-/

module
public import P.Consequences.I.InertiaTorsionCoordinateAlternatives
public import P.Consequences.P.PrimeNormRepresentationsWithCongruences
public import P.Consequences.S.SpecialJCoordinateCongruenceTransfer
public import P.Consequences.L.LocalDenominatorBoundEllipticPoints
public import P.Consequences.D.DiscriminantNormalizedPointSeparation

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField WeierstrassCurve
open scoped Classical

open TorsionInertia2

section Main

variable {L : Type} [Field L] [NumberField L] {w : HeightOneSpectrum (𝓞 L)}

private lemma valuation_add_lt_of_lt {a b : L} {r : WithZero (Multiplicative ℤ)} (ha : w.valuation L a < r)
    (hb : w.valuation L b < r) : w.valuation L (a + b) < r :=
  Valuation.map_add_lt _ ha hb

private lemma valuation_mul_lt_of_le_one {a b : L} {r : WithZero (Multiplicative ℤ)} (ha : w.valuation L a ≤ 1)
    (hb : w.valuation L b < r) : w.valuation L (a * b) < r := by
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' ha) hb

private lemma valuation_mul_lt {a b : L} {r : WithZero (Multiplicative ℤ)} (ha : w.valuation L a < 1)
    (hb : w.valuation L b ≤ r) (hr : r ≠ 0) : w.valuation L (a * b) < r := by
  rw [map_mul]
  calc w.valuation L a * w.valuation L b ≤ w.valuation L a * r := by gcongr
    _ < 1 * r := mul_lt_mul_of_pos_right ha (zero_lt_iff.2 hr)
    _ = r := one_mul r

private lemma valuation_le_one_of_sub_lt_one {a c : L} (h : w.valuation L (a - c) < 1) (hc : w.valuation L c ≤ 1) :
    w.valuation L a ≤ 1 := by
  have e : a = (a - c) + c := by ring
  rw [e]
  exact le_trans (Valuation.map_add _ _ _) (max_le h.le hc)

omit [NumberField L] in
private lemma xRep_eq_of_eq_at_zero {E : WeierstrassCurve L} {P Q : E.toAffine.Point} (hP : P ≠ 0)
    (hQ : Q ≠ 0) (h : P.xRep 0 = Q.xRep 0) : P.xRep = Q.xRep := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y h₁ =>
    cases Q with
    | zero => exact absurd rfl hQ
    | some x' y' h₂ =>
      simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at h ⊢
      rw [h]

end Main

section Final

private lemma xRep_galois_action_at_zero {F L : Type} [Field F] [Field L] [Algebra F L] (W : WeierstrassCurve F)
    (σ : L ≃ₐ[F] L) (P : (W.baseChange L).toAffine.Point) :
    (galoisPointMap W σ P).xRep 0 = σ (P.xRep 0) := by
  cases P with
  | zero =>
    change (galoisPointMap W σ 0).xRep 0 = σ ((0 : (W.baseChange L).toAffine.Point).xRep 0)
    rw [map_zero, Affine.Point.xRep_zero]; simp
  | some x y h => rfl

private lemma primitive_twelfth_cube_sq_add_one {L : Type} [Field L] {ξ : L} (hξ : IsPrimitiveRoot ξ 12) :
    (ξ ^ 3) ^ 2 + 1 = 0 := by
  have h12 : ξ ^ 12 = 1 := hξ.pow_eq_one
  have h6 : ξ ^ 6 ≠ 1 := hξ.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
  have : (ξ ^ 6 - 1) * (ξ ^ 6 + 1) = 0 := by linear_combination h12
  rcases mul_eq_zero.1 this with h | h
  · exact absurd (sub_eq_zero.1 h) h6
  · linear_combination h

private lemma not_dvd_pos_le_three_of_five_le {p : ℕ} (hFifth : 5 ≤ p) {c : ℤ} (hc0 : 0 < c) (hc : c ≤ 3)
    (h : (p : ℤ) ∣ c) : False := by
  have := Int.le_of_dvd hc0 h
  omega

theorem torsion_x_congruence_of_inputs : SpecialJTorsionCongruenceReduction := by
  intro hI hIndexJ F L _ _ _ _ W p T w ξ hΔ hp hFifth hT hξ hAlong
  obtain ⟨h6, hc', σ, hσ, hCardSigma2, S, hS, hSx⟩ := hAlong
  have hDeltaMapNe : (W.baseChange L).Δ ≠ 0 := by
    simp only [WeierstrassCurve.baseChange, map_Δ]
    exact (map_ne_zero_iff _ (algebraMap F L).injective).2 hΔ
  have hDiscNeZero : w.valuation L (W.baseChange L).Δ ≠ 0 := by simpa using hDeltaMapNe
  have hc : w.valuation L ((W.baseChange L).c₄ ^ 3) ≤ w.valuation L (W.baseChange L).Δ := by
    have e1 : algebraMap F L (W.c₄ ^ 3 / W.Δ) =
        (W.baseChange L).c₄ ^ 3 / (W.baseChange L).Δ := by
      simp [WeierstrassCurve.baseChange]
    rw [e1, map_div₀] at hc'
    calc w.valuation L ((W.baseChange L).c₄ ^ 3)
        = w.valuation L ((W.baseChange L).c₄ ^ 3) / w.valuation L (W.baseChange L).Δ *
          w.valuation L (W.baseChange L).Δ := (div_mul_cancel₀ _ hDiscNeZero).symm
      _ ≤ 1 * w.valuation L (W.baseChange L).Δ := by gcongr
      _ = _ := one_mul _
  have hG : LocalIntegralJConditions w (W.baseChange L) p := ⟨hDeltaMapNe, hp, hFifth, h6, hc⟩
  obtain ⟨v2, v3, -⟩ := valuation_two_three_and_prime_eq_one w p h6
  have h12 : w.valuation L 12 = 1 := by
    rw [show (12 : L) = 2 * 2 * 3 by norm_num, map_mul, map_mul, v2, v3]; simp
  have hSigmaAux17 : galoisPointMap W σ T ∈ AddSubgroup.zmultiples T := hCardSigma2
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 hSigmaAux17
  have hpT : p • T = 0 := by rw [← hT]; exact addOrderOf_nsmul_eq_zero T
  have hT0 : T ≠ 0 := by
    intro h; rw [h, addOrderOf_zero] at hT; exact hp.one_lt.ne hT
  obtain ⟨k, hk, hXZero2⟩ := exists_first_two_scaled_x_sharp hI hIndexJ hG T hT
  set P₀ := k • T with hP0_2
  have hcop : Nat.Coprime p k := by
    rcases hk with rfl | rfl
    · exact Nat.coprime_one_right p
    · exact (Nat.coprime_primes hp Nat.prime_two).2 (by omega)
  have hOrderPZero : addOrderOf P₀ = p := by
    have hcBound3 : (addOrderOf T).Coprime k := by rw [hT]; exact hcop
    rw [hP0_2, hcBound3.addOrderOf_nsmul, hT]
  have hTorsion2 : ∀ m : ℤ, p • (m • P₀) = 0 := by
    intro m; rw [smul_comm, hP0_2, smul_comm p k T, hpT, smul_zero, smul_zero]
  have hdvd : ∀ m : ℤ, m • P₀ = 0 → (p : ℤ) ∣ m := by
    intro m hm; rw [← hOrderPZero]; exact addOrderOf_dvd_iff_zsmul_eq_zero.2 hm
  have hP₀ : p • P₀ = 0 := by simpa using hTorsion2 1
  have hPZeroNe2 : P₀ ≠ 0 := by
    intro h; rw [h, addOrderOf_zero] at hOrderPZero; exact hp.one_lt.ne hOrderPZero
  have hGaloisPZero : galoisPointMap W σ P₀ = n • P₀ := by
    rw [hP0_2, map_nsmul, ← hn, smul_comm]
  have hGaloisSmul : ∀ m : ℤ, galoisPointMap W σ (m • P₀) = (m * n) • P₀ := by
    intro m; rw [map_zsmul, hGaloisPZero, smul_smul]
  have hWAuxiliary := scaled_y_valuation_pow_eq_delta hI hIndexJ hG P₀ hP₀ hPZeroNe2
  have hXiNeZero : w.valuation L (scaledX _ P₀) ≠ 0 := by
    intro h; rw [h, zero_pow (by norm_num)] at hXZero2; exact hDiscNeZero hXZero2.symm
  have hEta : w.valuation L (scaledY _ P₀) ≠ 0 := by
    intro h; rw [h, zero_pow (by norm_num)] at hWAuxiliary; exact hDiscNeZero hWAuxiliary.symm
  have hXiNonzero2 : scaledX _ P₀ ≠ 0 := by simpa using hXiNeZero
  have hEtaNonzero : scaledY _ P₀ ≠ 0 := by simpa using hEta
  have hSizeBound2 : ∀ P : (W.baseChange L).toAffine.Point, p • P = 0 →
      w.valuation L (scaledX _ P) ≤ w.valuation L (scaledX _ P₀) := by
    intro P hP
    refine le_of_pow_le_pow_left₀ (n := 6) (by norm_num) zero_le ?_
    rw [hXZero2]; exact (scaled_torsion_valuation_bounds hI hG P hP).1
  have hTorsionPair : ∀ P Q : (W.baseChange L).toAffine.Point, p • P = 0 → p • Q = 0 → P ≠ 0 → Q ≠ 0 →
      w.valuation L (scaledX _ P - scaledX _ Q) < w.valuation L (scaledX _ P₀) →
      w.valuation L (scaledY _ P - scaledY _ Q) < w.valuation L (scaledY _ P₀) → P = Q := by
    intro P Q hP hQ hP0 hQNonneg hx hy
    refine eq_of_scaled_differences_small hIndexJ hG P Q hP hQ hP0 hQNonneg ?_ ?_
    · rw [← hXZero2]; exact pow_lt_pow_left₀ hx zero_le (by norm_num)
    · rw [← hWAuxiliary]; exact pow_lt_pow_left₀ hy zero_le (by norm_num)
  obtain ⟨α, hEqAux5⟩ : ∃ α, α = scaledX _ (galoisPointMap W σ P₀) / scaledX _ P₀ := ⟨_, rfl⟩
  obtain ⟨χ, hChiE⟩ : ∃ χ, χ = scaledY _ (galoisPointMap W σ P₀) / scaledY _ P₀ := ⟨_, rfl⟩
  have hKPow : ∀ P, p • P = 0 →
      w.valuation L (scaledX _ (galoisPointMap W σ P) - α * scaledX _ P) <
        w.valuation L (scaledX _ P₀) := by
    intro P hP; rw [hEqAux5]; exact inertia_scaled_x_difference_lt hI hG hσ P₀ hXZero2 P hP
  have E2 : ∀ P, p • P = 0 →
      w.valuation L (scaledY _ (galoisPointMap W σ P) - χ * scaledY _ P) <
        w.valuation L (scaledY _ P₀) := by
    intro P hP; rw [hChiE]; exact inertia_scaled_y_difference_lt hI hIndexJ hG hσ P₀ hP₀ hPZeroNe2 P hP
  have hX1 : scaledX _ (galoisPointMap W σ P₀) = α * scaledX _ P₀ := by rw [hEqAux5, div_mul_cancel₀ _ hXiNonzero2]
  have hYBound : scaledY _ (galoisPointMap W σ P₀) = χ * scaledY _ P₀ := by rw [hChiE, div_mul_cancel₀ _ hEtaNonzero]
  have hP1 : galoisPointMap W σ P₀ = n • P₀ := hGaloisPZero
  have hP2 : galoisPointMap W σ (galoisPointMap W σ P₀) = (n * n) • P₀ := by rw [hP1, hGaloisSmul]
  have hPowLe3 : galoisPointMap W σ (galoisPointMap W σ (galoisPointMap W σ P₀)) = (n * n * n) • P₀ := by rw [hP2, hGaloisSmul]
  have t1 : p • galoisPointMap W σ P₀ = 0 := by rw [hP1]; exact hTorsion2 n
  have t2 : p • galoisPointMap W σ (galoisPointMap W σ P₀) = 0 := by rw [hP2]; exact hTorsion2 _
  have hTorsionAux2 := hKPow T hpT
  have hxScale : T.xRep 0 = 1 → (p : ℤ) ∣ n - 1 ∨ (p : ℤ) ∣ n + 1 := by
    intro h1
    have hx : (galoisPointMap W σ T).xRep = T.xRep := by
      refine xRep_eq_of_eq_at_zero (galois_point_map_ne_zero W σ hT0) hT0 ?_
      rw [xRep_galois_action_at_zero, h1, map_one]
    have hd : ∀ c : ℤ, c • T = 0 → (p : ℤ) ∣ c := by
      intro c hc; rw [← hT]; exact addOrderOf_dvd_iff_zsmul_eq_zero.2 hc
    rcases Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep hx with h | h
    · left; apply hd; rw [sub_smul, hn, h, one_smul, sub_self]
    · right; apply hd; rw [add_smul, hn, h, one_smul, neg_add_cancel]
  have hSmallVal3 : ∀ c : L, w.valuation L c < 1 → ∀ P, p • P = 0 →
      w.valuation L (c * scaledX _ P) < w.valuation L (scaledX _ P₀) :=
    fun c hc P hP => valuation_mul_lt hc (hSizeBound2 P hP) hXiNeZero
  have hv1 : ∀ c : L, w.valuation L c ≤ 1 → w.valuation L (c - 1) ≤ 1 := fun c hc =>
    le_trans (Valuation.map_sub _ _ _) (max_le hc (by simp))
  rcases inertia_coordinate_ratio_alternatives hI hIndexJ hG hσ P₀ hP₀ hPZeroNe2 hXZero2 S hS hSx ξ hξ with
    ⟨hα, hχ, hcFour, hj⟩ | ⟨θ, hθ, hα, hχ, hSixAux, hj⟩
  ·
    rw [← hEqAux5] at hα
    rw [← hChiE] at hχ
    have hα1 : w.valuation L α ≤ 1 :=
      valuation_le_one_of_sub_lt_one (c := -1) (by rwa [sub_neg_eq_add]) (by simp)
    have h2 : galoisPointMap W σ (galoisPointMap W σ P₀) = -P₀ := by
      refine hTorsionPair _ _ t2 (by rw [smul_neg, hP₀, neg_zero])
        (galois_point_map_ne_zero W σ (galois_point_map_ne_zero W σ hPZeroNe2))
        (neg_ne_zero.2 hPZeroNe2) ?_ ?_
      · rw [(scaled_coordinates_neg _ P₀).1]
        have e : scaledX _ (galoisPointMap W σ (galoisPointMap W σ P₀)) - scaledX _ P₀ =
            (scaledX _ (galoisPointMap W σ (galoisPointMap W σ P₀)) - α * scaledX _ (galoisPointMap W σ P₀)) +
              (α + 1) * ((α - 1) * scaledX _ P₀) := by rw [hX1]; ring
        rw [e]
        refine valuation_add_lt_of_lt (hKPow _ t1) (valuation_mul_lt hα ?_ hXiNeZero)
        rw [map_mul]; exact mul_le_of_le_one_left' (hv1 α hα1)
      · rw [(scaled_coordinates_neg _ P₀).2]
        have e : scaledY _ (galoisPointMap W σ (galoisPointMap W σ P₀)) - -scaledY _ P₀ =
            (scaledY _ (galoisPointMap W σ (galoisPointMap W σ P₀)) - χ * scaledY _ (galoisPointMap W σ P₀)) +
              (χ ^ 2 + 1) * scaledY _ P₀ := by rw [hYBound]; ring
        rw [e]
        exact valuation_add_lt_of_lt (E2 _ t1) (valuation_mul_lt hχ le_rfl hEta)
    have hdn : (p : ℤ) ∣ n * n + 1 := by
      apply hdvd; rw [add_smul, ← hP2, h2, one_smul, neg_add_cancel]
    obtain ⟨l, hl⟩ : ∃ l : ℕ, (l : ℤ) = n % p :=
      ⟨(n % p).toNat, Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hp.ne_zero))⟩
    have hLogT : l • T = galoisPointMap W σ T := by
      rw [← natCast_zsmul, hl, ← hn]
      have := mod_addOrderOf_zsmul T n
      rwa [hT] at this
    have hlMod : (l : ℤ) ≡ n [ZMOD p] := by rw [hl]; exact Int.mod_modEq n p
    have hdl : (p : ℤ) ∣ (l : ℤ) ^ 2 + 1 := by
      refine Int.modEq_zero_iff_dvd.1 (((hlMod.pow 2).add_right 1).trans ?_)
      refine Int.modEq_zero_iff_dvd.2 ?_
      rw [sq]; exact hdn
    obtain ⟨a, b, hab, hDistBound4⟩ := sum_two_squares_with_congruence p hp l hdl
    have hLogTNonneg2 : l • T ≠ 0 := by rw [hLogT]; exact galois_point_map_ne_zero W σ hT0
    have hxRepNeOne : T.xRep 0 ≠ 1 := by
      intro h1
      rcases hxScale h1 with h | h
      · have := dvd_sub hdn (dvd_mul_of_dvd_left h (n + 1))
        rw [show n * n + 1 - (n - 1) * (n + 1) = 2 by ring] at this
        exact not_dvd_pos_le_three_of_five_le hFifth (by norm_num) (by norm_num) this
      · have := dvd_sub hdn (dvd_mul_of_dvd_left h (n - 1))
        rw [show n * n + 1 - (n + 1) * (n - 1) = 2 by ring] at this
        exact not_dvd_pos_le_three_of_five_le hFifth (by norm_num) (by norm_num) this
    have hDataZ : w.valuation L (12 * ((l • T).xRep 0 - (-1) * T.xRep 0) +
        (1 - (-1)) * (W.baseChange L).b₂) ^ 6 < w.valuation L (W.baseChange L).Δ := by
      have e : 12 * ((l • T).xRep 0 - (-1) * T.xRep 0) + (1 - (-1)) * (W.baseChange L).b₂ =
          (scaledX _ (galoisPointMap W σ T) - α * scaledX _ T) + (α + 1) * scaledX _ T := by
        rw [← hLogT, scaled_x_eq_of_ne_zero _ _ hLogTNonneg2, scaled_x_eq_of_ne_zero _ _ hT0]; ring
      rw [e, ← hXZero2]
      exact pow_lt_pow_left₀ (valuation_add_lt_of_lt hTorsionAux2 (hSmallVal3 _ hα T hpT)) zero_le (by norm_num)
    refine ⟨1728, a, b, l, ξ ^ 3, ⟨Or.inl ⟨rfl, primitive_twelfth_cube_sq_add_one hξ, hab, hdl⟩, hDistBound4⟩,
      by push_cast; exact hj, ?_⟩
    intro L' _ _ _ w' e t₀ C ε T' he hWitness _
    exact special_j_x_congr_of_variable_change (W.baseChange L) w T l 1728 (ξ ^ 3) (-1)
      (Or.inl ⟨rfl, rfl, hcFour⟩) h12 hT0 hxRepNeOne hLogTNonneg2 hDataZ L' w' e t₀ C ε T' he hWitness
  ·
    rw [← hEqAux5] at hα
    rw [← hChiE] at hχ
    have hThetaPow3 : θ ^ 3 = 1 := by linear_combination (θ - 1) * hθ
    have hThetaVal : w.valuation L θ = 1 := by
      refine (pow_left_inj₀ zero_le zero_le (n := 3) (by norm_num)).1 ?_
      rw [← map_pow, hThetaPow3, map_one, one_pow]
    have hα1 : w.valuation L α ≤ 1 := valuation_le_one_of_sub_lt_one hα hThetaVal.le
    obtain ⟨s, hs, hχs⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ w.valuation L (χ - s) < 1 := by
      rcases hχ with h | h
      · exact ⟨1, Or.inl rfl, by simpa using h⟩
      · exact ⟨-1, Or.inr rfl, by simpa [sub_neg_eq_add] using h⟩
    have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hvs : w.valuation L (s : L) ≤ 1 := by rcases hs with rfl | rfl <;> simp
    have hEvalAux19 : w.valuation L χ ≤ 1 := valuation_le_one_of_sub_lt_one hχs hvs
    have hsP : ∀ P : (W.baseChange L).toAffine.Point,
        scaledX _ (s • P) = scaledX _ P ∧ scaledY _ (s • P) = s * scaledY _ P := by
      intro P
      rcases hs with rfl | rfl
      · simp
      · refine ⟨by rw [neg_smul, one_smul, (scaled_coordinates_neg _ P).1], ?_⟩
        rw [neg_smul, one_smul, (scaled_coordinates_neg _ P).2]; push_cast; ring
    have hα3 : w.valuation L (α ^ 3 - 1) < 1 := by
      have e : α ^ 3 - 1 = (α ^ 2 + α * θ + θ ^ 2) * (α - θ) := by linear_combination hThetaPow3
      rw [e]
      refine valuation_mul_lt_of_le_one ?_ hα
      refine le_trans (Valuation.map_add _ _ _) (max_le (le_trans (Valuation.map_add _ _ _)
        (max_le ?_ ?_)) ?_)
      · rw [map_pow]; exact pow_le_one₀ zero_le hα1
      · rw [map_mul, hThetaVal, mul_one]; exact hα1
      · rw [map_pow, hThetaVal, one_pow]
    have hChiCubeSmall : w.valuation L (χ ^ 3 - s) < 1 := by
      have e : χ ^ 3 - s = (χ ^ 2 + s * χ + s * s) * (χ - s) := by
        linear_combination (s : L) * (by exact_mod_cast hss : ((s : L) * s = 1))
      rw [e]
      refine valuation_mul_lt_of_le_one ?_ hχs
      refine le_trans (Valuation.map_add _ _ _) (max_le (le_trans (Valuation.map_add _ _ _)
        (max_le ?_ ?_)) ?_)
      · rw [map_pow]; exact pow_le_one₀ zero_le hEvalAux19
      · rw [map_mul]; exact mul_le_one' hvs hEvalAux19
      · rw [map_mul]; exact mul_le_one' hvs hvs
    have h3 : galoisPointMap W σ (galoisPointMap W σ (galoisPointMap W σ P₀)) = s • P₀ := by
      refine hTorsionPair _ _ (by rw [hPowLe3]; exact hTorsion2 _) (by rw [smul_comm, hP₀, smul_zero])
        (galois_point_map_ne_zero W σ (galois_point_map_ne_zero W σ (galois_point_map_ne_zero W σ hPZeroNe2))) ?_ ?_ ?_
      · intro h0
        have := congrArg (scaledX _) h0
        rw [(hsP P₀).1] at this
        exact hXiNonzero2 this
      · rw [(hsP P₀).1]
        have e : scaledX _ (galoisPointMap W σ (galoisPointMap W σ (galoisPointMap W σ P₀))) - scaledX _ P₀ =
            (scaledX _ (galoisPointMap W σ (galoisPointMap W σ (galoisPointMap W σ P₀))) -
              α * scaledX _ (galoisPointMap W σ (galoisPointMap W σ P₀))) +
              α * (scaledX _ (galoisPointMap W σ (galoisPointMap W σ P₀)) - α * scaledX _ (galoisPointMap W σ P₀)) +
              (α ^ 3 - 1) * scaledX _ P₀ := by rw [hX1]; ring
        rw [e]
        exact valuation_add_lt_of_lt (valuation_add_lt_of_lt (hKPow _ t2) (valuation_mul_lt_of_le_one hα1 (hKPow _ t1)))
            (valuation_mul_lt hα3 le_rfl hXiNeZero)
      · rw [(hsP P₀).2]
        have e : scaledY _ (galoisPointMap W σ (galoisPointMap W σ (galoisPointMap W σ P₀))) - s * scaledY _ P₀ =
            (scaledY _ (galoisPointMap W σ (galoisPointMap W σ (galoisPointMap W σ P₀))) -
              χ * scaledY _ (galoisPointMap W σ (galoisPointMap W σ P₀))) +
              χ * (scaledY _ (galoisPointMap W σ (galoisPointMap W σ P₀)) - χ * scaledY _ (galoisPointMap W σ P₀)) +
              (χ ^ 3 - s) * scaledY _ P₀ := by rw [hYBound]; ring
        rw [e]
        exact valuation_add_lt_of_lt (valuation_add_lt_of_lt (E2 _ t2) (valuation_mul_lt_of_le_one hEvalAux19
            (E2 _ t1))) (valuation_mul_lt hChiCubeSmall le_rfl hEta)
    have hDvdCubeSub : (p : ℤ) ∣ n * n * n - s := by
      apply hdvd; rw [sub_smul, ← hPowLe3, h3, sub_self]
    have hns : ¬ (p : ℤ) ∣ n - s := by
      intro h
      have h0 : (n - s) • P₀ = 0 := addOrderOf_dvd_iff_zsmul_eq_zero.1 (by rw [hOrderPZero]; exact h)
      rw [sub_smul, sub_eq_zero, ← hP1] at h0
      have hx := congrArg (scaledX _) h0
      rw [(hsP P₀).1, hX1] at hx
      have hα' : α = 1 := by
        have := mul_right_cancel₀ hXiNonzero2 (hx.trans (one_mul _).symm); exact this
      rw [hα'] at hα
      have e : (3 : L) = (2 + θ) * (1 - θ) := by linear_combination hθ
      have : w.valuation L (3 : L) < 1 := by
        rw [e]; refine valuation_mul_lt_of_le_one ?_ hα
        refine le_trans (Valuation.map_add _ _ _) (max_le ?_ hThetaVal.le)
        have := v2; simp [this]
      rw [v3] at this; exact lt_irrefl _ this
    have hQuadraticForm : (p : ℤ) ∣ n * n + s * n + 1 := by
      have e : n * n * n - s = (n - s) * (n * n + s * n + 1) := by linear_combination n * hss
      rw [e] at hDvdCubeSub
      rcases (Nat.prime_iff_prime_int.1 hp).dvd_or_dvd hDvdCubeSub with h | h
      · exact absurd h hns
      · exact h
    obtain ⟨l, hl⟩ : ∃ l : ℕ, (l : ℤ) = s * n % p :=
      ⟨(s * n % p).toNat, Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hp.ne_zero))⟩
    have hLogT : l • T = s • galoisPointMap W σ T := by
      rw [← natCast_zsmul, hl, ← hn, smul_smul]
      have := mod_addOrderOf_zsmul T (s * n)
      rwa [hT] at this
    have hlMod : (l : ℤ) ≡ s * n [ZMOD p] := by rw [hl]; exact Int.mod_modEq _ p
    have hdl : (p : ℤ) ∣ (l : ℤ) ^ 2 + l + 1 := by
      refine Int.modEq_zero_iff_dvd.1 ((((hlMod.pow 2).add hlMod).add_right 1).trans ?_)
      refine Int.modEq_zero_iff_dvd.2 ?_
      have e : (s * n) ^ 2 + s * n + 1 = n * n + s * n + 1 := by linear_combination (n * n) * hss
      rw [e]; exact hQuadraticForm
    obtain ⟨a, b, hab, hDistBound4⟩ := eisenstein_norm_with_congruence p hp hFifth l hdl
    have hLogTNonneg2 : l • T ≠ 0 := by
      rw [hLogT]; intro h0
      rcases hs with rfl | rfl
      · rw [one_smul] at h0; exact galois_point_map_ne_zero W σ hT0 h0
      · rw [neg_smul, one_smul, neg_eq_zero] at h0; exact galois_point_map_ne_zero W σ hT0 h0
    have hxRepNeOne : T.xRep 0 ≠ 1 := by
      intro h1
      rcases hxScale h1 with h | h
      · have := dvd_sub hQuadraticForm (dvd_mul_of_dvd_left h (n + 1 + s))
        rw [show n * n + s * n + 1 - (n - 1) * (n + 1 + s) = 2 + s by ring] at this
        rcases hs with rfl | rfl
        · exact not_dvd_pos_le_three_of_five_le hFifth (by norm_num) (by norm_num) this
        · exact not_dvd_pos_le_three_of_five_le hFifth (by norm_num) (by norm_num) this
      · have := dvd_sub hQuadraticForm (dvd_mul_of_dvd_left h (n - 1 + s))
        rw [show n * n + s * n + 1 - (n + 1) * (n - 1 + s) = 2 - s by ring] at this
        rcases hs with rfl | rfl
        · exact not_dvd_pos_le_three_of_five_le hFifth (by norm_num) (by norm_num) this
        · exact not_dvd_pos_le_three_of_five_le hFifth (by norm_num) (by norm_num) this
    have hDataZ : w.valuation L (12 * ((l • T).xRep 0 - θ * T.xRep 0) +
        (1 - θ) * (W.baseChange L).b₂) ^ 6 < w.valuation L (W.baseChange L).Δ := by
      have e : 12 * ((l • T).xRep 0 - θ * T.xRep 0) + (1 - θ) * (W.baseChange L).b₂ =
          (scaledX _ (galoisPointMap W σ T) - α * scaledX _ T) + (α - θ) * scaledX _ T := by
        rw [← (hsP (galoisPointMap W σ T)).1, ← hLogT, scaled_x_eq_of_ne_zero _ _ hLogTNonneg2, scaled_x_eq_of_ne_zero _ _ hT0]; ring
      rw [e, ← hXZero2]
      exact pow_lt_pow_left₀ (valuation_add_lt_of_lt hTorsionAux2 (hSmallVal3 _ hα T hpT)) zero_le (by norm_num)
    refine ⟨0, a, b, l, θ, ⟨Or.inr ⟨rfl, hθ, hab, hdl⟩, hDistBound4⟩, by push_cast; simpa using hj, ?_⟩
    intro L' _ _ _ w' e t₀ C ε T' he hWitness _
    exact special_j_x_congr_of_variable_change (W.baseChange L) w T l 0 θ θ
      (Or.inr ⟨rfl, rfl, hSixAux⟩) h12 hT0 hxRepNeOne hLogTNonneg2 hDataZ L' w' e t₀ C ε T' he hWitness

theorem local_torsion_x_congruence : SpecialJTorsionCongruence :=
  torsion_x_congruence_of_inputs local_denominator_bound local_affine_point_separation

end Final

end ArithmeticResults
