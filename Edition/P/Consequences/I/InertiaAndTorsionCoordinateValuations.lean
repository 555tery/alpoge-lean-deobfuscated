/- Reading edition
Develops valuation congruences for inertia actions and uses Weierstrass identities to
relate powers of transformed torsion coordinates to the discriminant under specified local
hypotheses.
-/

module

public import P.Consequences.T.TorsionValuationAndInertiaReduction

@[expose] public section

namespace ArithmeticResults.TorsionInertiaValuations

open ArithmeticResults StatementData IsDedekindDomain NumberField WeierstrassCurve
open scoped Classical

section Transport

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

lemma valuation_bounds_of_liesOver {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 L)}
    (hvw : w.asIdeal.LiesOver v.asIdeal) {z : F} (hz : v.valuation F z ≤ 1) :
    w.valuation L (algebraMap F L z) ≤ 1 ∧
      (v.valuation F z < 1 → w.valuation L (algebraMap F L z) < 1) := by
  obtain ⟨n, ⟨d, hd⟩, hnd⟩ := v.exists_primeCompl_mul_eq_of_integer (K := F) z hz
  have hcomm : ∀ r : 𝓞 F, algebraMap F L (algebraMap (𝓞 F) F r) =
      algebraMap (𝓞 L) L (algebraMap (𝓞 F) (𝓞 L) r) := fun r => rfl
  have hdAux : algebraMap (𝓞 F) (𝓞 L) d ∉ w.asIdeal := by
    intro h
    apply hd
    rw [hvw.over]
    exact h
  have hWeightEq : w.valuation L (algebraMap F L (algebraMap (𝓞 F) F d)) = 1 := by
    rw [hcomm]
    exact le_antisymm (w.valuation_le_one _)
      (not_lt.mp fun h => hdAux ((w.valuation_lt_one_iff_mem _).mp h))
  have hmul : w.valuation L (algebraMap F L z) =
      w.valuation L (algebraMap (𝓞 L) L (algebraMap (𝓞 F) (𝓞 L) n)) := by
    rw [← hcomm, ← hnd, map_mul, map_mul, hWeightEq, mul_one]
  refine ⟨hmul ▸ w.valuation_le_one _, fun hlt => ?_⟩
  rw [hmul, w.valuation_lt_one_iff_mem]
  have hValD : v.valuation F (algebraMap (𝓞 F) F d) = 1 :=
    le_antisymm (v.valuation_le_one _) (not_lt.mp fun h => hd ((v.valuation_lt_one_iff_mem _).mp h))
  have hn' : v.valuation F (algebraMap (𝓞 F) F n) < 1 := by
    rw [← hnd, map_mul]
    simpa [hValD] using hlt
  have hn : n ∈ v.asIdeal := (v.valuation_lt_one_iff_mem (K := F) n).mp hn'
  rw [hvw.over] at hn
  exact hn

end Transport

section Local

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

lemma valuation_nat_cast_le_one17 (n : ℕ) : w.valuation L (n : L) ≤ 1 := by
  simpa using w.valuation_le_one (K := L) (n : 𝓞 L)

lemma eq_one_of_mul_eq_one_of_le_one4 {Γ : Type} [LinearOrderedCommMonoidWithZero Γ] {a b : Γ}
    (ha : a ≤ 1) (hb : b ≤ 1) (h : a * b = 1) : a = 1 :=
  le_antisymm ha (by
    calc (1 : Γ) = a * b := h.symm
      _ ≤ a * 1 := by gcongr
      _ = a := mul_one a)

lemma valuation_two_three_of_six_p {p : ℕ} (hSixP : w.valuation L (6 * p : L) = 1) :
    w.valuation L (2 : L) = 1 ∧ w.valuation L (3 : L) = 1 := by
  have h2 : w.valuation L (2 : L) ≤ 1 := by simpa using valuation_nat_cast_le_one17 w 2
  have h3 : w.valuation L (3 : L) ≤ 1 := by simpa using valuation_nat_cast_le_one17 w 3
  have hp := valuation_nat_cast_le_one17 w p
  have h6 : w.valuation L (6 * p : L) = w.valuation L (2 : L) * w.valuation L (3 : L) *
      w.valuation L (p : L) := by
    rw [← map_mul, ← map_mul]; norm_num
  rw [h6] at hSixP
  have h23 := eq_one_of_mul_eq_one_of_le_one4 (mul_le_one' h2 h3) hp hSixP
  refine ⟨eq_one_of_mul_eq_one_of_le_one4 h2 h3 h23, ?_⟩
  rw [mul_comm] at h23
  exact eq_one_of_mul_eq_one_of_le_one4 h3 h2 h23


lemma valuation_mul_lt_one4 {a b : L} (ha : w.valuation L a ≤ 1)
    (hb : w.valuation L b < 1) : w.valuation L (a * b) < 1 := by
  rw [Valuation.map_mul]
  calc w.valuation L a * w.valuation L b ≤ 1 * w.valuation L b := by gcongr
    _ < 1 := by simpa using hb

lemma valuation_mul_sub_mul_lt_one {a b c d : L} (ha : w.valuation L a ≤ 1)
    (hd : w.valuation L d ≤ 1) (hac : w.valuation L (a - c) < 1)
    (hBounded3 : w.valuation L (b - d) < 1) : w.valuation L (a * b - c * d) < 1 := by
  have e : a * b - c * d = a * (b - d) + d * (a - c) := by ring
  rw [e]
  exact Valuation.map_add_lt _ (valuation_mul_lt_one4 w ha hBounded3)
    (valuation_mul_lt_one4 w hd hac)

lemma valuation_eq_one_of_sub_lt_one {a b : L} (hb : w.valuation L b = 1)
    (hab : w.valuation L (a - b) < 1) : w.valuation L a = 1 := by
  have e : a = (a - b) + b := by ring
  rw [e, Valuation.map_add_eq_of_lt_right _ (hab.trans_eq hb.symm), hb]

lemma valuation_zpow_sub_zpow_lt_one {a b : L} (ha : w.valuation L a = 1) (hb : w.valuation L b = 1)
    (hab : w.valuation L (a - b) < 1) (n : ℤ) : w.valuation L (a ^ n - b ^ n) < 1 := by
  have hEstimate20 : ∀ m : ℕ, w.valuation L (a ^ m - b ^ m) < 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have e : a ^ (m + 1) - b ^ (m + 1) = a * (a ^ m - b ^ m) + b ^ m * (a - b) := by ring
      rw [e]
      refine Valuation.map_add_lt _ ?_ ?_
      · exact valuation_mul_lt_one4 w ha.le ih
      · exact valuation_mul_lt_one4 w (by simp [Valuation.map_pow, hb]) hab
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha
  have hNonneg6 : b ≠ 0 := by rintro rfl; simp at hb
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simpa using hEstimate20 m
  · have e : a ^ (-(m : ℤ)) - b ^ (-(m : ℤ)) = (b ^ m - a ^ m) * (a ^ m * b ^ m)⁻¹ := by
      rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
      field_simp
    rw [e, Valuation.map_mul, Valuation.map_inv, Valuation.map_mul, Valuation.map_pow,
      Valuation.map_pow, ha, hb, Valuation.map_sub_swap]
    simpa using hEstimate20 m

lemma valuation_zpow_sub_one_of_order {ζ : L} {d : ℕ} (hd : 0 < d) (hζ : w.valuation L (ζ ^ d - 1) < 1)
    (hprim : ∀ i : ℕ, 0 < i → i < d → w.valuation L (ζ ^ i - 1) = 1) (n : ℤ) :
    w.valuation L ζ = 1 ∧ ((d : ℤ) ∣ n → w.valuation L (ζ ^ n - 1) < 1) ∧
      (¬ (d : ℤ) ∣ n → w.valuation L (ζ ^ n - 1) = 1) := by
  have hBasicBound : w.valuation L (ζ ^ d) = 1 :=
    valuation_eq_one_of_sub_lt_one w (by simp) hζ
  have hz : w.valuation L ζ = 1 := by
    rw [Valuation.map_pow] at hBasicBound
    rcases lt_trichotomy (w.valuation L ζ) 1 with h | h | h
    · exact absurd hBasicBound (pow_lt_one₀ zero_le h hd.ne').ne
    · exact h
    · exact absurd hBasicBound (one_lt_pow₀ h hd.ne').ne'
  have hZeta : ζ ≠ 0 := by rintro rfl; simp at hz
  have hzDist : (0 : ℤ) < d := by exact_mod_cast hd
  set q := n / d
  set r := n % d
  have hr0 : 0 ≤ r := Int.emod_nonneg _ hzDist.ne'
  have hrd : r < d := Int.emod_lt_of_pos _ hzDist
  have hsplit : ζ ^ n = (ζ ^ d) ^ q * ζ ^ r := by
    rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ hZeta, Int.mul_ediv_add_emod]
  have hnr : w.valuation L (ζ ^ n - ζ ^ r) < 1 := by
    have e : ζ ^ n - ζ ^ r = ζ ^ r * ((ζ ^ d) ^ q - 1 ^ q) := by rw [hsplit, one_zpow]; ring
    rw [e]
    refine valuation_mul_lt_one4 w (by rw [map_zpow₀, hz, one_zpow]) ?_
    exact valuation_zpow_sub_zpow_lt_one w hBasicBound (by simp) (by simpa using hζ) q
  refine ⟨hz, fun hdn => ?_, fun hdn => ?_⟩
  · have : r = 0 := Int.emod_eq_zero_of_dvd hdn
    simpa [this] using hnr
  · have hr : r ≠ 0 := fun h => hdn (Int.dvd_of_emod_eq_zero h)
    obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le hr0
    have hiBound3 : 0 < i := by omega
    have auxiliaryBlockCompatibility : i < d := by omega
    have e : ζ ^ n - 1 = (ζ ^ n - ζ ^ r) + (ζ ^ r - 1) := by ring
    have hri : w.valuation L (ζ ^ r - 1) = 1 := by
      rw [hi, zpow_natCast]; exact hprim i hiBound3 auxiliaryBlockCompatibility
    rw [e, Valuation.map_add_eq_of_lt_right _ (hnr.trans_eq hri.symm), hri]

lemma inertial_preserves_valuation_le_one {F : Type} [Field F] [Algebra F L] {σ : L ≃ₐ[F] L}
    (hσ : IsInertiaAt3 w σ) {x : L} (hx : w.valuation L x ≤ 1) : w.valuation L (σ x) ≤ 1 := by
  have e : σ x = x + (σ x - x) := by ring
  rw [e]
  exact Valuation.map_add_le _ hx (hσ x hx).le

lemma isInertial_pow {F : Type} [Field F] [Algebra F L] {σ : L ≃ₐ[F] L} (hσ : IsInertiaAt3 w σ)
    (j : ℕ) : IsInertiaAt3 w (σ ^ j) := by
  induction j with
  | zero => intro x _; simp
  | succ j ih =>
    intro x hx
    rw [pow_succ, AlgEquiv.mul_apply]
    have e : (σ ^ j) (σ x) - x = ((σ ^ j) (σ x) - σ x) + (σ x - x) := by ring
    rw [e]
    exact Valuation.map_add_lt _ (ih _ (inertial_preserves_valuation_le_one w hσ hx)) (hσ x hx)

lemma inertial_pow_leading_term {F : Type} [Field F] [Algebra F L] {σ : L ≃ₐ[F] L}
    (hσ : IsInertiaAt3 w σ) {ϖ ζ : L} (hϖ : ϖ ≠ 0) (hζ : w.valuation L ζ = 1)
    (hSigmaUniformizer : w.valuation L (σ ϖ - ζ * ϖ) < w.valuation L ϖ)
    (j : ℕ) (n : ℤ) (t : L) (ht : t ≠ 0) (htv : w.valuation L t = w.valuation L ϖ ^ n) :
    w.valuation L ((σ ^ j) t - ζ ^ ((j : ℤ) * n) * t) < w.valuation L t := by
  have hNz2 : w.valuation L ϖ ≠ 0 := by simpa using hϖ
  have hvPos : 0 < w.valuation L ϖ := zero_lt_iff.mpr hNz2
  set r₁ := σ ϖ / ϖ with hr₁
  have hValSubLt : w.valuation L (r₁ - ζ) < 1 := by
    have e : σ ϖ - ζ * ϖ = ϖ * (r₁ - ζ) := by rw [hr₁]; field_simp
    rw [e, Valuation.map_mul] at hSigmaUniformizer
    exact lt_of_mul_lt_mul_left (hSigmaUniformizer.trans_eq (mul_one _).symm) zero_le
  have hValR1 : w.valuation L r₁ ≤ 1 := (valuation_eq_one_of_sub_lt_one w hζ hValSubLt).le
  have hStep17 : ∀ j : ℕ, ∃ r : L, (σ ^ j) ϖ = ϖ * r ∧ w.valuation L (r - ζ ^ j) < 1 := by
    intro j
    induction j with
    | zero => exact ⟨1, by simp, by simp⟩
    | succ j ih =>
      obtain ⟨r, hr, hStepSpec8⟩ := ih
      refine ⟨r * (σ ^ j) r₁, ?_, ?_⟩
      · have e : σ ϖ = ϖ * r₁ := by rw [hr₁]; field_simp
        rw [pow_succ, AlgEquiv.mul_apply, e, map_mul, hr, mul_assoc]
      · rw [pow_succ]
        refine valuation_mul_sub_mul_lt_one w
          (valuation_eq_one_of_sub_lt_one w (by simp [Valuation.map_pow, hζ]) hStepSpec8).le hζ.le hStepSpec8 ?_
        have e : (σ ^ j) r₁ - ζ = ((σ ^ j) r₁ - r₁) + (r₁ - ζ) := by ring
        rw [e]
        exact Valuation.map_add_lt _ (isInertial_pow w hσ j r₁ hValR1) hValSubLt
  obtain ⟨r, hr, hStepSpec8⟩ := hStep17 j
  have hValZetaPow : w.valuation L (ζ ^ j) = 1 := by simp [Valuation.map_pow, hζ]
  have hrv : w.valuation L r = 1 := valuation_eq_one_of_sub_lt_one w hValZetaPow hStepSpec8
  set u := t / ϖ ^ n with hu
  have htu : t = ϖ ^ n * u := by rw [hu]; field_simp
  have huv : w.valuation L u = 1 := by
    have hnNonneg : w.valuation L ϖ ^ n ≠ 0 := zpow_ne_zero _ hNz2
    rw [hu, Valuation.map_div, map_zpow₀, ← htv, div_self (htv ▸ hnNonneg)]
  have hSigmaBound : w.valuation L ((σ ^ j) u - u) < 1 := isInertial_pow w hσ j u huv.le
  have hMainBound : w.valuation L (r ^ n * (σ ^ j) u - (ζ ^ j) ^ n * u) < 1 :=
    valuation_mul_sub_mul_lt_one w (by rw [map_zpow₀, hrv, one_zpow]) huv.le
      (valuation_zpow_sub_zpow_lt_one w hrv hValZetaPow hStepSpec8 n) hSigmaBound
  have e : (σ ^ j) t - ζ ^ ((j : ℤ) * n) * t =
      ϖ ^ n * (r ^ n * (σ ^ j) u - (ζ ^ j) ^ n * u) := by
    rw [htu, map_mul, map_zpow₀, hr, zpow_mul, zpow_natCast, mul_zpow]
    ring
  rw [e, Valuation.map_mul, htu, Valuation.map_mul, huv, mul_one, map_zpow₀]
  exact mul_lt_of_lt_one_right (zpow_pos hvPos n) hMainBound

end Local

section CurveCells

variable {L : Type} [Field L] (W : WeierstrassCurve L)

lemma transformed_weierstrass_equation2 {x y : L} (h : W.toAffine.Equation x y) :
    432 * (2 * y + W.a₁ * x + W.a₃) ^ 2 =
      (12 * x + W.b₂) ^ 3 - 3 * W.c₄ * (12 * x + W.b₂) - 2 * W.c₆ := by
  rw [Affine.equation_iff] at h
  simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.c₄,
    WeierstrassCurve.c₆]
  linear_combination 1728 * h

end CurveCells

section Doubling

open WeierstrassCurve

variable {K : Type} [Field K] (W : WeierstrassCurve K)

lemma transformed_double_x_formula [CharZero K] {x y : K} (hY : 2 * y + W.a₁ * x + W.a₃ ≠ 0) :
    12 * W.toAffine.addX x x (W.toAffine.slope x x y y) + W.b₂ =
      ((12 * x + W.b₂) ^ 2 - W.c₄) ^ 2 / (192 * (2 * y + W.a₁ * x + W.a₃) ^ 2) -
        2 * (12 * x + W.b₂) := by
  have hNonzero : y ≠ W.toAffine.negY x y := by
    intro h
    apply hY
    rw [Affine.negY] at h
    linear_combination h
  have hℓ : W.toAffine.slope x x y y * (2 * y + W.a₁ * x + W.a₃) =
      3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y := by
    rw [Affine.slope_of_Y_ne rfl hNonzero,
      show y - W.toAffine.negY x y = 2 * y + W.a₁ * x + W.a₃ by rw [Affine.negY]; ring,
      div_mul_cancel₀ _ hY]
  rw [Affine.addX]
  generalize W.toAffine.slope x x y y = ℓ at hℓ ⊢
  rw [eq_sub_iff_add_eq, eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero 2 hY))]
  simp only [b₂, b₄, c₄]
  linear_combination (2304 * (ℓ * (2 * y + W.a₁ * x + W.a₃) + (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ -
    W.a₁ * y)) + 2304 * W.a₁ * (2 * y + W.a₁ * x + W.a₃)) * hℓ

lemma torsion_eq_zero_of_double_or_triple {p : ℕ} (hp : p.Prime) (hFifth : 5 ≤ p) (R : W.toAffine.Point)
    (hR : p • R = 0) (h : R + R = 0 ∨ R + R + R = 0) : R = 0 := by
  have hDeg5 : addOrderOf R ∣ p := addOrderOf_dvd_of_nsmul_eq_zero hR
  have hUpper : ∃ k, k ≤ 3 ∧ addOrderOf R ∣ k ∧ 0 < k := by
    rcases h with h | h
    · exact ⟨2, by norm_num, addOrderOf_dvd_of_nsmul_eq_zero (by rw [two_nsmul]; exact h),
        by norm_num⟩
    · refine ⟨3, le_rfl, addOrderOf_dvd_of_nsmul_eq_zero ?_, by norm_num⟩
      rw [succ_nsmul, two_nsmul]; exact h
  obtain ⟨k, hKCube, hdk, hkReal⟩ := hUpper
  rcases hp.eq_one_or_self_of_dvd _ hDeg5 with h1 | h1
  · exact AddMonoid.addOrderOf_eq_one_iff.mp h1
  · have := Nat.le_of_dvd hkReal hdk
    omega

end Doubling

section FieldScaling

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

lemma mul_lt_mul_left_of_ne_zero5 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {a b c : Γ}
    (hc : c ≠ 0) (h : a < b) : c * a < c * b := by
  exact mul_lt_mul_of_pos_left h (zero_lt_iff.mpr hc)

lemma pow_lt_pow_of_ne_zero {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {a b : Γ} (h : a < b)
    (n : ℕ) (hn : n ≠ 0) : a ^ n < b ^ n := by
  exact pow_lt_pow_left₀ h zero_le hn

lemma valuation_add_pow_lt {n : ℕ} {a b : L} {D : WithZero (Multiplicative ℤ)}
    (ha : w.valuation L (a ^ n) < D)
    (hb : w.valuation L (b ^ n) < D) : w.valuation L ((a + b) ^ n) < D := by
  rw [map_pow] at *
  rcases le_total (w.valuation L a) (w.valuation L b) with h | h
  · exact lt_of_le_of_lt (pow_le_pow_left' (Valuation.map_add_le _ h le_rfl) n) hb
  · exact lt_of_le_of_lt (pow_le_pow_left' (Valuation.map_add_le _ le_rfl h) n) ha

lemma valuation_neg_pow_lt {n : ℕ} {a : L} {D : WithZero (Multiplicative ℤ)}
    (ha : w.valuation L (a ^ n) < D) :
    w.valuation L ((-a) ^ n) < D := by
  rwa [map_pow, Valuation.map_neg, ← map_pow]

lemma valuation_sub_pow_lt {n : ℕ} {a b : L} {D : WithZero (Multiplicative ℤ)}
    (ha : w.valuation L (a ^ n) < D)
    (hb : w.valuation L (b ^ n) < D) : w.valuation L ((a - b) ^ n) < D := by
  rw [sub_eq_add_neg]
  exact valuation_add_pow_lt w ha (valuation_neg_pow_lt w hb)

lemma valuation_unit_mul_pow {n : ℕ} {u a : L} (hu : w.valuation L u = 1) :
    w.valuation L ((u * a) ^ n) = w.valuation L (a ^ n) := by
  rw [map_pow, map_pow, map_mul, hu, one_mul]

lemma valuation_mul_sq_lt_of_cube_sixth {c X : L} {D : WithZero (Multiplicative ℤ)} (hc : w.valuation L (c ^ 3) ≤ D)
    (hX : w.valuation L (X ^ 6) < D) : w.valuation L ((c * X) ^ 2) < D := by
  have hD : D ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hX)
  rw [map_pow] at hc hX ⊢
  rw [map_mul]
  refine lt_of_pow_lt_pow_left' 3 ?_
  calc ((w.valuation L c * w.valuation L X) ^ 2) ^ 3 =
        (w.valuation L c ^ 3) ^ 2 * w.valuation L X ^ 6 := by
        simp only [← pow_mul, mul_pow]
    _ ≤ D ^ 2 * w.valuation L X ^ 6 := by gcongr
    _ < D ^ 2 * D := mul_lt_mul_left_of_ne_zero5 (pow_ne_zero 2 hD) hX
    _ = D ^ 3 := (pow_succ D 2).symm

end FieldScaling

section Exact

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

lemma torsion_y_fourth_valuation_eq_disc (hInt : TorsionCoordinateValuationBounds) (hInj : TorsionCoordinateSeparation)
    (W : WeierstrassCurve L) {p : ℕ} (hΔ : W.Δ ≠ 0) (hp : p.Prime) (hFifth : 5 ≤ p)
    (hSixP : w.valuation L (6 * p : L) = 1) (hc : w.valuation L (W.c₄ ^ 3) ≤ w.valuation L W.Δ)
    {x y : L} (h : W.toAffine.Nonsingular x y)
    (hR : p • (Affine.Point.some x y h : W.toAffine.Point) = 0) :
    w.valuation L ((2 * y + W.a₁ * x + W.a₃) ^ 4) = w.valuation L W.Δ := by
  have hIntBound2 := (hInt L W w p x y h hΔ hp hSixP hc hR).2
  refine le_antisymm hIntBound2 (not_lt.mp fun hlt => ?_)
  have h' : W.toAffine.Nonsingular x (W.toAffine.negY x y) := (Affine.nonsingular_neg x y).mpr h
  have hR' : p • (Affine.Point.some x (W.toAffine.negY x y) h' : W.toAffine.Point) = 0 := by
    rw [← Affine.Point.neg_some h, smul_neg, hR, neg_zero]
  have hD0 : w.valuation L W.Δ ≠ 0 := by simpa using hΔ
  have hYY := (hInj L W w p x y x (W.toAffine.negY x y) h h' hΔ hp hSixP hc hR hR'
    (by rw [sub_self, mul_zero, zero_pow (by norm_num), map_zero]; exact zero_lt_iff.mpr hD0)
    (by
      have e : 2 * (y - W.toAffine.negY x y) + W.a₁ * (x - x) =
          2 * (2 * y + W.a₁ * x + W.a₃) := by simp only [Affine.negY]; ring
      rw [e, valuation_unit_mul_pow w (valuation_two_three_of_six_p w hSixP).1]
      exact hlt)).2
  have hneg : (Affine.Point.some x y h : W.toAffine.Point) = -Affine.Point.some x y h := by
    rw [Affine.Point.neg_some]
    simp only [Affine.Point.some.injEq, true_and]
    exact hYY
  have h2 : (Affine.Point.some x y h : W.toAffine.Point) + Affine.Point.some x y h = 0 := by
    nth_rewrite 2 [hneg]
    exact add_neg_cancel _
  exact absurd (torsion_eq_zero_of_double_or_triple W hp hFifth _ hR (Or.inl h2)) (by rintro ⟨⟩)

lemma torsion_x_sixth_valuation_eq_disc (hInt : TorsionCoordinateValuationBounds) (hInj : TorsionCoordinateSeparation)
    (W : WeierstrassCurve L) {p : ℕ} (hΔ : W.Δ ≠ 0) (hp : p.Prime) (hFifth : 5 ≤ p)
    (hSixP : w.valuation L (6 * p : L) = 1)
    (hc : (w.valuation L (W.c₆ ^ 2) < w.valuation L W.Δ ∧
        w.valuation L (W.c₄ ^ 3) = w.valuation L W.Δ) ∨
      (w.valuation L (W.c₄ ^ 3) < w.valuation L W.Δ ∧
        w.valuation L (W.c₆ ^ 2) = w.valuation L W.Δ))
    {x y : L} (h : W.toAffine.Nonsingular x y)
    (hR : p • (Affine.Point.some x y h : W.toAffine.Point) = 0) :
    w.valuation L ((12 * x + W.b₂) ^ 6) = w.valuation L W.Δ := by
  have hc' : w.valuation L (W.c₄ ^ 3) ≤ w.valuation L W.Δ := by
    rcases hc with hc | hc
    · exact hc.2.le
    · exact hc.1.le
  refine le_antisymm (hInt L W w p x y h hΔ hp hSixP hc' hR).1 (not_lt.mp fun hX => ?_)
  obtain ⟨h2, h3⟩ := valuation_two_three_of_six_p w hSixP
  have hD0 : w.valuation L W.Δ ≠ 0 := by simpa using hΔ
  have hIntBound2 := torsion_y_fourth_valuation_eq_disc w hInt hInj W hΔ hp hFifth hSixP hc' h hR
  have hVal432 : w.valuation L (432 : L) = 1 := by
    rw [show (432 : L) = 2 ^ 4 * 3 ^ 3 by norm_num, map_mul, map_pow, map_pow, h2, h3]
    simp
  have hOneNinetyTwo : w.valuation L (192 : L) = 1 := by
    rw [show (192 : L) = 2 ^ 6 * 3 by norm_num, map_mul, map_pow, h2, h3]
    simp
  have hrhs : ∀ X' : L, w.valuation L (X' ^ 6) < w.valuation L W.Δ →
      w.valuation L ((X' ^ 3 - 3 * W.c₄ * X') ^ 2) < w.valuation L W.Δ := by
    intro X' hX'
    refine valuation_sub_pow_lt w (by rw [← pow_mul]; exact hX') ?_
    rw [mul_assoc, valuation_unit_mul_pow w h3]
    exact valuation_mul_sq_lt_of_cube_sixth w hc' hX'
  have hValDelta2 : w.valuation L (((2 * y + W.a₁ * x + W.a₃) ^ 2) ^ 2) = w.valuation L W.Δ := by
    rw [← pow_mul]; exact hIntBound2
  rcases hc with ⟨hSixAux, -⟩ | ⟨hcFour, -⟩
  · have e := transformed_weierstrass_equation2 W h.1
    have hUpper : w.valuation L ((432 * (2 * y + W.a₁ * x + W.a₃) ^ 2) ^ 2) <
        w.valuation L W.Δ := by
      rw [e]
      refine valuation_sub_pow_lt w (hrhs _ hX) ?_
      rw [valuation_unit_mul_pow w h2]
      exact hSixAux
    rw [valuation_unit_mul_pow w hVal432, hValDelta2] at hUpper
    exact lt_irrefl _ hUpper
  · have hYNonneg : 2 * y + W.a₁ * x + W.a₃ ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by norm_num), map_zero] at hIntBound2
      exact hD0 hIntBound2.symm
    have hNonzero : y ≠ W.toAffine.negY x y := by
      intro h'
      apply hYNonneg
      rw [Affine.negY] at h'
      linear_combination h'
    have h₂ := Affine.nonsingular_add h h (fun hxy => hNonzero hxy.right)
    have hAdd2 : (Affine.Point.some x y h : W.toAffine.Point) + Affine.Point.some x y h =
        Affine.Point.some _ _ h₂ := Affine.Point.add_self_of_Y_ne hNonzero
    have hX₂ := transformed_double_x_formula W hYNonneg
    generalize W.toAffine.addY x x y (W.toAffine.slope x x y y) = y₂ at h₂ hAdd2
    generalize W.toAffine.addX x x (W.toAffine.slope x x y y) = x₂ at h₂ hAdd2 hX₂
    have hR₂ : p • (Affine.Point.some x₂ y₂ h₂ : W.toAffine.Point) = 0 := by
      rw [← hAdd2, nsmul_add, hR, add_zero]
    have hA : w.valuation L (((12 * x + W.b₂) ^ 2 - W.c₄) ^ 3) < w.valuation L W.Δ :=
      valuation_sub_pow_lt w (by rw [← pow_mul]; exact hX) hcFour
    have hT : w.valuation L ((((12 * x + W.b₂) ^ 2 - W.c₄) ^ 2 /
        (192 * (2 * y + W.a₁ * x + W.a₃) ^ 2)) ^ 6) < w.valuation L W.Δ := by
      have auxiliaryBlockCompatibility : ∀ A B : L, B ≠ 0 → (A ^ 2 / (192 * B ^ 2)) ^ 6 * ((192 : L) ^ 6 * (B ^ 4) ^ 3) =
          (A ^ 3) ^ 4 := by
        intro A B hB
        field_simp
      have hWitness := congrArg (w.valuation L) (auxiliaryBlockCompatibility ((12 * x + W.b₂) ^ 2 - W.c₄) _ hYNonneg)
      rw [map_mul, map_mul, map_pow (w.valuation L) (192 : L), hOneNinetyTwo, one_pow, one_mul,
        map_pow (w.valuation L) ((2 * y + W.a₁ * x + W.a₃) ^ 4), hIntBound2,
        map_pow (w.valuation L) (((12 * x + W.b₂) ^ 2 - W.c₄) ^ 3)] at hWitness
      by_contra hControl4
      push Not at hControl4
      have hle : w.valuation L W.Δ ^ 4 ≤
          w.valuation L (((12 * x + W.b₂) ^ 2 - W.c₄) ^ 3) ^ 4 := by
        rw [← hWitness, pow_succ']
        exact mul_le_mul' hControl4 le_rfl
      exact absurd hle (not_le.mpr (pow_lt_pow_of_ne_zero hA 4 (by norm_num)))
    have hValLtDelta : w.valuation L ((12 * x₂ + W.b₂) ^ 6) < w.valuation L W.Δ := by
      rw [hX₂]
      refine valuation_sub_pow_lt w hT ?_
      rw [valuation_unit_mul_pow w h2]
      exact hX
    have e₁ := transformed_weierstrass_equation2 W h.1
    have e₂ := transformed_weierstrass_equation2 W h₂.1
    have hz : w.valuation L (((2 * y + W.a₁ * x + W.a₃ - (2 * y₂ + W.a₁ * x₂ + W.a₃)) *
        (2 * y + W.a₁ * x + W.a₃ + (2 * y₂ + W.a₁ * x₂ + W.a₃))) ^ 2) < w.valuation L W.Δ := by
      rw [← valuation_unit_mul_pow w hVal432]
      have e : 432 * ((2 * y + W.a₁ * x + W.a₃ - (2 * y₂ + W.a₁ * x₂ + W.a₃)) *
          (2 * y + W.a₁ * x + W.a₃ + (2 * y₂ + W.a₁ * x₂ + W.a₃))) =
          ((12 * x + W.b₂) ^ 3 - 3 * W.c₄ * (12 * x + W.b₂)) -
            ((12 * x₂ + W.b₂) ^ 3 - 3 * W.c₄ * (12 * x₂ + W.b₂)) := by
        linear_combination e₁ - e₂
      rw [e]
      exact valuation_sub_pow_lt w (hrhs _ hX) (hrhs _ hValLtDelta)
    have hOrderCond : w.valuation L ((2 * y + W.a₁ * x + W.a₃ - (2 * y₂ + W.a₁ * x₂ + W.a₃)) ^ 4) <
          w.valuation L W.Δ ∨
        w.valuation L ((2 * y + W.a₁ * x + W.a₃ + (2 * y₂ + W.a₁ * x₂ + W.a₃)) ^ 4) <
          w.valuation L W.Δ := by
      by_contra hno
      push Not at hno
      have h4 := pow_lt_pow_of_ne_zero hz 2 (by norm_num)
      rw [← map_pow, ← pow_mul, mul_pow, map_mul] at h4
      have hle : w.valuation L W.Δ ^ 2 ≤
          w.valuation L ((2 * y + W.a₁ * x + W.a₃ - (2 * y₂ + W.a₁ * x₂ + W.a₃)) ^ (2 * 2)) *
            w.valuation L ((2 * y + W.a₁ * x + W.a₃ + (2 * y₂ + W.a₁ * x₂ + W.a₃)) ^ (2 * 2)) := by
        rw [sq]
        exact mul_le_mul' hno.1 hno.2
      exact absurd h4 (not_lt.mpr hle)
    have hdStep : w.valuation L ((12 * (x₂ - x)) ^ 6) < w.valuation L W.Δ := by
      rw [show 12 * (x₂ - x) = (12 * x₂ + W.b₂) - (12 * x + W.b₂) by ring]
      exact valuation_sub_pow_lt w hValLtDelta hX
    have hPNonzero : (Affine.Point.some x y h : W.toAffine.Point) ≠ 0 := by rintro ⟨⟩
    rcases hOrderCond with hm | hm
    · obtain ⟨ex, hScale8⟩ := hInj L W w p x₂ y₂ x y h₂ h hΔ hp hSixP hc' hR₂ hR hdStep (by
        rw [show 2 * (y₂ - y) + W.a₁ * (x₂ - x) =
          -(2 * y + W.a₁ * x + W.a₃ - (2 * y₂ + W.a₁ * x₂ + W.a₃)) by ring]
        exact valuation_neg_pow_lt w hm)
      subst x₂ y₂
      have hGrowthLe3 : (Affine.Point.some x y h : W.toAffine.Point) + Affine.Point.some x y h =
          Affine.Point.some x y h := hAdd2
      simp at hGrowthLe3
    · have h' : W.toAffine.Nonsingular x (W.toAffine.negY x y) :=
        (Affine.nonsingular_neg x y).mpr h
      have hR' : p • (Affine.Point.some x (W.toAffine.negY x y) h' : W.toAffine.Point) = 0 := by
        rw [← Affine.Point.neg_some h, smul_neg, hR, neg_zero]
      obtain ⟨ex, hScale8⟩ := hInj L W w p x₂ y₂ x (W.toAffine.negY x y) h₂ h' hΔ hp hSixP hc' hR₂ hR'
        hdStep (by
          rw [show 2 * (y₂ - W.toAffine.negY x y) + W.a₁ * (x₂ - x) =
            2 * y + W.a₁ * x + W.a₃ + (2 * y₂ + W.a₁ * x₂ + W.a₃) by simp only [Affine.negY]; ring]
          exact hm)
      subst x₂ y₂
      have hneg : (Affine.Point.some x y h : W.toAffine.Point) + Affine.Point.some x y h =
          -Affine.Point.some x y h := by
        rw [hAdd2, Affine.Point.neg_some]
      have hThreeP : (Affine.Point.some x y h : W.toAffine.Point) + Affine.Point.some x y h +
          Affine.Point.some x y h = 0 := by
        rw [hneg, neg_add_cancel]
      exact hPNonzero (torsion_eq_zero_of_double_or_triple W hp hFifth _ hR (Or.inr hThreeP))

end Exact


section IntegralCoordinatesClose

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

lemma leading_term_of_congruent_multiplier {t s η ε : L} (ht : t ≠ 0)
    (h1 : w.valuation L (s - η * t) < w.valuation L t) (h2 : w.valuation L (η - ε) < 1) :
    w.valuation L (s - ε * t) < w.valuation L t := by
  have e1 : s - ε * t = (s - η * t) + (η - ε) * t := by ring
  have hPos12 : w.valuation L t ≠ 0 := by simpa using ht
  rw [e1]
  refine Valuation.map_add_lt _ h1 ?_
  rw [map_mul, mul_comm]
  simpa using mul_lt_mul_left_of_ne_zero5 hPos12 h2

end IntegralCoordinatesClose

end ArithmeticResults.TorsionInertiaValuations
