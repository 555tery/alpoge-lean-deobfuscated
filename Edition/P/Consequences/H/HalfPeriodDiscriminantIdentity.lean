/- Reading edition
Relates period pairs, unimodular basis changes, and the Weierstrass ℘ function. It proves
the product of 6℘²−g2/2 at half periods equals −Δ/2 and derives bounds for lattices
parametrizing a curve.
-/

module
public import P.Consequences.E.ExceptionalPrimeBoundReductionSteps

public section

namespace ArithmeticResults.EllipticTorsionTheory

open StatementData Real Complex UpperHalfPlane

private lemma linearIndependent_pair_of_im_ne_zero {a b : ℂ} (h : (b / a).im ≠ 0) : LinearIndependent ℝ ![a, b] := by
  have ha : a ≠ 0 := by rintro rfl; simp at h
  refine LinearIndependent.pair_iff.mpr fun s t hst => ?_
  rw [Complex.real_smul, Complex.real_smul] at hst
  have h1 : (s : ℂ) + t * (b / a) = 0 := by
    field_simp
    linear_combination hst
  have h2 := congrArg Complex.im h1
  simp only [add_im, ofReal_im, mul_im, ofReal_re, zero_mul, add_zero, zero_add, zero_im] at h2
  have ht : t = 0 := by
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact h3
    · exact absurd h3 h
  subst ht
  simpa using h1

private noncomputable def periodPairOfIm (a b : ℂ) (h : (b / a).im ≠ 0) : PeriodPair := ⟨a, b, linearIndependent_pair_of_im_ne_zero h⟩

private lemma lattice_eq_of_unimodular_change {L Λ : PeriodPair} (p q r s e : ℤ) (he : e * e = 1) (hd : p * s - q * r = e)
    (h₁ : Λ.ω₁ = p * L.ω₁ + q * L.ω₂) (h₂ : Λ.ω₂ = r * L.ω₁ + s * L.ω₂) : Λ.lattice = L.lattice := by
  ext x
  simp only [PeriodPair.mem_lattice]
  constructor
  · rintro ⟨m, n, rfl⟩
    refine ⟨m * p + n * r, m * q + n * s, ?_⟩
    rw [h₁, h₂]; push_cast; ring
  · rintro ⟨m, n, rfl⟩
    refine ⟨e * (m * s - n * r), e * (n * p - m * q), ?_⟩
    rw [h₁, h₂]
    have hdNonneg : (p * s - q * r) * e = 1 := by rw [hd, he]
    have hd' : ((p : ℂ) * s - q * r) * e = 1 := by exact_mod_cast hdNonneg
    push_cast
    linear_combination (m * L.ω₁ + n * L.ω₂) * hd'

private lemma weierstrassP_eq_of_lattice_eq {L Λ : PeriodPair} (h : Λ.lattice = L.lattice) :
    Λ.weierstrassP = L.weierstrassP := by
  unfold PeriodPair.weierstrassP; rw [h]

private lemma eisenstein_eq_of_lattice_eq {L Λ : PeriodPair} (h : Λ.lattice = L.lattice) : Λ.G = L.G := by
  unfold PeriodPair.G; rw [h]

private lemma im_ratio_ne_zero (L : PeriodPair) : (L.ω₂ / L.ω₁).im ≠ 0 := by
  have h0 : L.ω₁ ≠ 0 := by simpa using L.indep.ne_zero 0
  intro hMapAux4
  have hTailBound : ((L.ω₂ / L.ω₁).re : ℂ) = L.ω₂ / L.ω₁ := Complex.ext (by simp) (by simp [hMapAux4])
  have := LinearIndependent.pair_iff.mp L.indep (L.ω₂ / L.ω₁).re (-1) (by
    rw [Complex.real_smul, Complex.real_smul, hTailBound]; field_simp; push_cast; ring)
  norm_num at this

private lemma exists_reduced_period_pair_same_lattice (L : PeriodPair) : ∃ Λ : PeriodPair, Λ.lattice = L.lattice ∧
    IsReducedPeriodPair Λ := by
  have h0 : L.ω₁ ≠ 0 := by simpa using L.indep.ne_zero 0
  have hi := im_ratio_ne_zero L
  set ε : ℤ := if 0 < (L.ω₂ / L.ω₁).im then 1 else -1 with hε
  have hε2 : ε * ε = 1 := by rw [hε]; split_ifs <;> norm_num
  have hpos : 0 < ((ε * L.ω₂) / L.ω₁).im := by
    rw [mul_div_assoc]
    rw [hε]; split_ifs with hc
    · simpa using hc
    · push_cast; simp only [neg_mul, one_mul, neg_im]
      exact neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hc) hi)
  obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd (UpperHalfPlane.mk _ hpos)
  have hw := UpperHalfPlane.coe_specialLinearGroup_apply g (UpperHalfPlane.mk _ hpos)
  simp only [algebraMap_int_eq, eq_intCast, ofReal_intCast] at hw
  set w : ℂ := ((g • UpperHalfPlane.mk _ hpos : ℍ) : ℂ) with hwDef
  set τ := (ε * L.ω₂) / L.ω₁ with hτ
  have hDetAux4 : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have := g.prop; rw [Matrix.det_fin_two] at this; exact this
  have key : (g 0 0 * ε * L.ω₂ + g 0 1 * L.ω₁) / (g 1 0 * ε * L.ω₂ + g 1 1 * L.ω₁) = w := by
    rw [hw]
    have e1 : (g 0 0 : ℂ) * ε * L.ω₂ + g 0 1 * L.ω₁ = (g 0 0 * τ + g 0 1) * L.ω₁ := by
      rw [hτ]; field_simp
    have e2 : (g 1 0 : ℂ) * ε * L.ω₂ + g 1 1 * L.ω₁ = (g 1 0 * τ + g 1 1) * L.ω₁ := by
      rw [hτ]; field_simp
    rw [e1, e2, mul_div_mul_right _ _ h0]
  have hImNe2 : w.im ≠ 0 := (UpperHalfPlane.im_pos _).ne'
  refine ⟨periodPairOfIm (g 1 0 * ε * L.ω₂ + g 1 1 * L.ω₁) (g 0 0 * ε * L.ω₂ + g 0 1 * L.ω₁) (key ▸ hImNe2), ?_, ?_⟩
  · refine lattice_eq_of_unimodular_change (g 1 1) (g 1 0 * ε) (g 0 1) (g 0 0 * ε) ε hε2 ?_ ?_ ?_
    · linear_combination ε * hDetAux4
    · simp [periodPairOfIm]; ring
    · simp [periodPairOfIm]; ring
  · obtain ⟨hn, hr⟩ := hg
    have hn' : 1 ≤ normSq w := hn
    have hr' : |w.re| ≤ 1 / 2 := hr
    unfold IsReducedPeriodPair periodPairOfIm
    dsimp only
    rw [key]
    refine ⟨?_, hr'⟩
    have hw1 : 1 ≤ ‖w‖ := by
      rw [Complex.normSq_eq_norm_sq] at hn'
      nlinarith [norm_nonneg w]
    set A := (g 1 0 : ℂ) * ε * L.ω₂ + g 1 1 * L.ω₁
    set B := (g 0 0 : ℂ) * ε * L.ω₂ + g 0 1 * L.ω₁
    rcases eq_or_ne A 0 with hA | hA
    · rw [hA, norm_zero]; exact norm_nonneg _
    · have : B = w * A := by rw [← key]; field_simp
      rw [this, norm_mul]
      nlinarith [norm_nonneg A]

private lemma weierstrassP_half_period_root (Λ : PeriodPair) (h : ℂ) (h2 : 2 * h ∈ Λ.lattice) (hn : h ∉ Λ.lattice) :
    4 * Λ.weierstrassP h ^ 3 - Λ.g₂ * Λ.weierstrassP h - Λ.g₃ = 0 := by
  have hd : Λ.derivWeierstrassP h = 0 := by
    have e1 := Λ.derivWeierstrassP_add_coe (-h) ⟨2 * h, h2⟩
    have e2 := Λ.derivWeierstrassP_neg h
    rw [show -h + 2 * h = h by ring, e2] at e1
    linear_combination e1 / 2
  have := Λ.derivWeierstrassP_sq h hn
  rw [hd] at this
  linear_combination -this

private lemma product_derivative_cubic_roots {g₂ g₃ a b c : ℂ} (ha : 4 * a ^ 3 - g₂ * a - g₃ = 0)
    (hb : 4 * b ^ 3 - g₂ * b - g₃ = 0) (hc : 4 * c ^ 3 - g₂ * c - g₃ = 0) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) :
    (6 * a ^ 2 - g₂ / 2) * (6 * b ^ 2 - g₂ / 2) * (6 * c ^ 2 - g₂ / 2) = -(g₂ ^ 3 - 27 * g₃ ^ 2) / 2 := by
  have h1 : 4 * (a ^ 2 + a * b + b ^ 2) = g₂ := by
    have : (a - b) * (4 * (a ^ 2 + a * b + b ^ 2) - g₂) = 0 := by linear_combination ha - hb
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h) hab
    · linear_combination h
  have h2 : 4 * (a ^ 2 + a * c + c ^ 2) = g₂ := by
    have : (a - c) * (4 * (a ^ 2 + a * c + c ^ 2) - g₂) = 0 := by linear_combination ha - hc
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h) hac
    · linear_combination h
  have hs : c = -a - b := by
    have : (b - c) * (a + b + c) = 0 := by linear_combination (h1 - h2) / 4
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h) hbc
    · linear_combination h
  have hg3 : g₃ = 4 * a ^ 3 - g₂ * a := by linear_combination -ha
  subst hs
  rw [hg3, ← h1]
  ring

private lemma x_rep_eq_pair_of_ne_zero {W : WeierstrassCurve ℂ} {P : W.toAffine.Point} (h : P ≠ 0) :
    P.xRep = ![P.xRep 0, 1] := by
  cases P with
  | zero => exact absurd rfl h
  | some x y hxy => simp [WeierstrassCurve.Affine.Point.xRep]

private lemma sub_or_add_mem_lattice_of_weierstrass_p_eq {W : WeierstrassCurve ℂ} {Λ : PeriodPair} {φ : ℂ →+ W.toAffine.Point}
    (hk : ∀ z, φ z = 0 ↔ z ∈ Λ.lattice)
    (hx : ∀ z ∉ Λ.lattice, (φ z).xRep 0 = Λ.weierstrassP z - W.b₂ / 12) {a b : ℂ}
    (ha : a ∉ Λ.lattice) (hb : b ∉ Λ.lattice) (h : Λ.weierstrassP a = Λ.weierstrassP b) :
    a - b ∈ Λ.lattice ∨ a + b ∈ Λ.lattice := by
  have pa : φ a ≠ 0 := fun e => ha ((hk a).mp e)
  have pb : φ b ≠ 0 := fun e => hb ((hk b).mp e)
  have : (φ a).xRep = (φ b).xRep := by
    rw [x_rep_eq_pair_of_ne_zero pa, x_rep_eq_pair_of_ne_zero pb, hx a ha, hx b hb, h]
  rcases WeierstrassCurve.Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep this with e | e
  · left; rw [← hk, map_sub, e, sub_self]
  · right; rw [← hk, map_add, e, neg_add_cancel]

private lemma not_mem_lattice_of_non_integral (Λ : PeriodPair) (α β : ℚ) {x : ℂ} (hx : x = α * Λ.ω₁ + β * Λ.ω₂)
    (h : ¬ (α.den = 1 ∧ β.den = 1)) : x ∉ Λ.lattice := by
  rw [hx]; exact PeriodPair.mul_ω₁_add_mul_ω₂_mem_lattice.not.mpr h

private lemma half_period_derivative_product {W : WeierstrassCurve ℂ} {Λ : PeriodPair} {φ : ℂ →+ W.toAffine.Point}
    (hk : ∀ z, φ z = 0 ↔ z ∈ Λ.lattice)
    (hx : ∀ z ∉ Λ.lattice, (φ z).xRep 0 = Λ.weierstrassP z - W.b₂ / 12) :
    (6 * Λ.weierstrassP (Λ.ω₁ / 2) ^ 2 - Λ.g₂ / 2) * (6 * Λ.weierstrassP (Λ.ω₂ / 2) ^ 2 - Λ.g₂ / 2) *
      (6 * Λ.weierstrassP ((Λ.ω₁ + Λ.ω₂) / 2) ^ 2 - Λ.g₂ / 2) = -(Λ.g₂ ^ 3 - 27 * Λ.g₃ ^ 2) / 2 := by
  have m1 := Λ.ω₁_mem_lattice
  have rho_inv_mul_rho := Λ.ω₂_mem_lattice
  have n1 : Λ.ω₁ / 2 ∉ Λ.lattice := not_mem_lattice_of_non_integral Λ (1 / 2) 0 (by push_cast; ring) (by norm_num)
  have hFirstBound4 : Λ.ω₂ / 2 ∉ Λ.lattice := not_mem_lattice_of_non_integral Λ 0 (1 / 2) (by push_cast; ring) (by norm_num)
  have sampleDegrees : (Λ.ω₁ + Λ.ω₂) / 2 ∉ Λ.lattice := not_mem_lattice_of_non_integral Λ (1 / 2) (1 / 2)
      (by push_cast; ring) (by norm_num)
  refine product_derivative_cubic_roots (weierstrassP_half_period_root Λ _ (by rwa [mul_div_cancel₀ _ two_ne_zero]) n1)
    (weierstrassP_half_period_root Λ _ (by rwa [mul_div_cancel₀ _ two_ne_zero]) hFirstBound4)
    (weierstrassP_half_period_root Λ _ (by rw [mul_div_cancel₀ _ two_ne_zero]; exact add_mem m1 rho_inv_mul_rho) sampleDegrees) ?_ ?_ ?_
  · intro e
    rcases sub_or_add_mem_lattice_of_weierstrass_p_eq hk hx n1 hFirstBound4 e with h | h
    · exact not_mem_lattice_of_non_integral Λ (1 / 2) (-1 / 2) (by push_cast; ring) (by norm_num) h
    · exact not_mem_lattice_of_non_integral Λ (1 / 2) (1 / 2) (by push_cast; ring) (by norm_num) h
  · intro e
    rcases sub_or_add_mem_lattice_of_weierstrass_p_eq hk hx n1 sampleDegrees e with h | h
    · exact not_mem_lattice_of_non_integral Λ 0 (-1 / 2) (by push_cast; ring) (by norm_num) h
    · exact not_mem_lattice_of_non_integral Λ 1 (1 / 2) (by push_cast; ring) (by norm_num) h
  · intro e
    rcases sub_or_add_mem_lattice_of_weierstrass_p_eq hk hx hFirstBound4 sampleDegrees e with h | h
    · exact not_mem_lattice_of_non_integral Λ (-1 / 2) 0 (by push_cast; ring) (by norm_num) h
    · exact not_mem_lattice_of_non_integral Λ (1 / 2) 1 (by push_cast; ring) (by norm_num) h

private lemma height_bound_from_inequality {R X M y : ℝ} (hXZero : 0 ≤ X) (hXR : X ≤ R) (hR : R ^ 2 ≤ 16900 * M)
    (hM : 1 ≤ M) (hy0 : 0 ≤ y)
    (h : 1 ≤ y → (6 : ℝ) ^ 12 / 2 ≤ (6 * (4 * R + 300 * (y ^ 2 + 1 / 4) * X) ^ 2 + 54 * M) *
      (10 ^ 4 * X ^ 2 * Real.exp (-π * y)) ^ 2) :
    (y ^ 2 + 1 / 4) * X ≤ 3 * 10 ^ 5 * M := by
  have hRBound : 0 ≤ R := hXZero.trans hXR
  have hX2 : X ^ 2 ≤ 16900 * M := (pow_le_pow_left₀ hXZero hXR 2).trans hR
  rcases lt_or_ge y 1 with hy | hy
  · have hR1 : R ≤ 130 * M :=
      (pow_le_pow_iff_left₀ hRBound (by positivity) two_ne_zero).mp (by nlinarith)
    have : y ^ 2 ≤ 1 := by nlinarith
    nlinarith
  set T := y ^ 2 + 1 / 4 with hT
  have hT0 : 0 ≤ T := by positivity
  have hySpec3 : T ≤ 5 / 4 * y ^ 2 := by nlinarith
  have hFourth : 1 ≤ y ^ 4 := one_le_pow₀ hy
  have hUpperBound : T ^ 2 ≤ 25 / 16 * y ^ 4 := by nlinarith [pow_le_pow_left₀ hT0 hySpec3 2]
  have hTLeX : (T * X) ^ 2 ≤ 25 / 16 * y ^ 4 * (16900 * M) := by
    rw [mul_pow]; exact mul_le_mul hUpperBound hX2 (by positivity) (by positivity)
  have hS : 6 * (4 * R + 300 * T * X) ^ 2 + 54 * M ≤ 3 * 10 ^ 10 * y ^ 4 * M := by
    have : (4 * R + 300 * T * X) ^ 2 ≤ 32 * R ^ 2 + 180000 * (T * X) ^ 2 := by
      nlinarith [sq_nonneg (4 * R - 300 * T * X)]
    nlinarith
  set q := Real.exp (-π * y) with hq
  have hXFourth : X ^ 4 ≤ (16900 * M) ^ 2 := by
    calc X ^ 4 = (X ^ 2) ^ 2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hX2 2
  have h6 : (6 : ℝ) ^ 12 / 2 ≤ 3 * 10 ^ 10 * y ^ 4 * M * (10 ^ 8 * (16900 * M) ^ 2) * q ^ 2 := by
    calc (6 : ℝ) ^ 12 / 2 ≤ _ := h hy
      _ = (6 * (4 * R + 300 * T * X) ^ 2 + 54 * M) * (10 ^ 8 * X ^ 4) * q ^ 2 := by ring
      _ ≤ _ := by gcongr
  have hExp : (6 * y) ^ 16 / (Nat.factorial 16 : ℝ) * q ^ 2 ≤ 1 := by
    have e1 := Real.pow_div_factorial_le_exp (6 * y) (by positivity) 16
    have e2 : Real.exp (6 * y) ≤ Real.exp (2 * π * y) := Real.exp_le_exp.mpr (by nlinarith [pi_gt_three])
    have e3 : Real.exp (2 * π * y) * q ^ 2 = 1 := by
      rw [hq, sq, ← mul_assoc, ← Real.exp_add, ← Real.exp_add,
        show 2 * π * y + -π * y + -π * y = 0 by ring, Real.exp_zero]
    calc (6 * y) ^ 16 / (Nat.factorial 16 : ℝ) * q ^ 2 ≤ Real.exp (2 * π * y) * q ^ 2 := by gcongr; linarith
      _ = 1 := e3
  set C : ℝ := 3 * 10 ^ 10 * (10 ^ 8 * 16900 ^ 2) with hC
  have h7 : (6 : ℝ) ^ 12 / 2 * ((6 * y) ^ 16 / (Nat.factorial 16 : ℝ)) ≤ C * y ^ 4 * M ^ 3 := by
    calc (6 : ℝ) ^ 12 / 2 * ((6 * y) ^ 16 / (Nat.factorial 16 : ℝ))
        ≤ (C * y ^ 4 * M ^ 3 * q ^ 2) * ((6 * y) ^ 16 / (Nat.factorial 16 : ℝ)) := by
          gcongr; rw [hC]; linarith [h6]
      _ = C * y ^ 4 * M ^ 3 * ((6 * y) ^ 16 / (Nat.factorial 16 : ℝ) * q ^ 2) := by ring
      _ ≤ C * y ^ 4 * M ^ 3 * 1 := by gcongr
      _ = _ := mul_one _
  have hAuxBound : y ^ 4 * ((6 : ℝ) ^ 28 / (2 * Nat.factorial 16) * (y ^ 4) ^ 3) ≤
      y ^ 4 * ((6 : ℝ) ^ 28 / (2 * Nat.factorial 16) * (2 * 10 ^ 6 * M) ^ 3) := by
    have hk : C ≤ (6 : ℝ) ^ 28 / (2 * Nat.factorial 16) * (2 * 10 ^ 6) ^ 3 := by
      rw [hC]; norm_num [Nat.factorial]
    calc y ^ 4 * ((6 : ℝ) ^ 28 / (2 * Nat.factorial 16) * (y ^ 4) ^ 3)
        = (6 : ℝ) ^ 12 / 2 * ((6 * y) ^ 16 / (Nat.factorial 16 : ℝ)) := by ring
      _ ≤ C * y ^ 4 * M ^ 3 := h7
      _ ≤ _ := by
        have : 0 ≤ y ^ 4 * M ^ 3 := by positivity
        nlinarith
  have hGrowth : (y ^ 4) ^ 3 ≤ (2 * 10 ^ 6 * M) ^ 3 := by
    have := le_of_mul_le_mul_left hAuxBound (by positivity)
    exact le_of_mul_le_mul_left this (by positivity)
  have hAux2 : y ^ 4 ≤ 2 * 10 ^ 6 * M :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp hGrowth
  have hEleven : (T * X) ^ 2 ≤ (3 * 10 ^ 5 * M) ^ 2 := by nlinarith
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp hEleven

private lemma dist_lattice_ge_of_torsion {Λ : PeriodPair} {r : ℝ} (hr : ∀ ω ∈ Λ.lattice, ω ≠ 0 → r ≤ ‖ω‖) {k : ℕ}
    (hk : 1 ≤ k) {w : ℂ} (hw : w ∉ Λ.lattice) (hWeightAux2 : (k : ℂ) * w ∈ Λ.lattice) :
    ∀ ω ∈ Λ.lattice, r / k ≤ ‖w - ω‖ := by
  intro ω hω
  have hkReal : (0 : ℝ) < k := by exact_mod_cast hk
  have hmem : (k : ℂ) * (w - ω) ∈ Λ.lattice := by
    rw [mul_sub]
    refine sub_mem hWeightAux2 ?_
    simpa [nsmul_eq_mul] using Λ.lattice.nsmul_mem hω k
  have hNonzero : (k : ℂ) * (w - ω) ≠ 0 := by
    refine mul_ne_zero (by exact_mod_cast (by omega : k ≠ 0)) ?_
    intro e; rw [sub_eq_zero] at e; exact hw (e ▸ hω)
  have := hr _ hmem hNonzero
  rw [norm_mul, Complex.norm_natCast] at this
  rw [div_le_iff₀ hkReal]; linarith

theorem lattice_bound_from_curve : ComplexTorsionBoundFromPeriods := by
  intro hU hA hS hL hD c₄ c₆ x y m hxy hc hm hP
  set W : WeierstrassCurve ℂ := ⟨0, 0, 0, -27 * c₄, -54 * c₆⟩ with hW
  set M := max 1 ‖c₄‖ with hMDef
  have hM : 1 ≤ M := le_max_left _ _
  have hcFourLe : ‖c₄‖ ≤ M := le_max_right _ _
  have hb2 : W.b₂ = 0 := by simp [hW, WeierstrassCurve.b₂]
  have hC4_3 : W.c₄ = 1296 * c₄ := by
    simp [hW, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; ring
  have hC6_3 : W.c₆ = 46656 * c₆ := by
    simp [hW, WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]; ring
  have hDiscNe5 : W.Δ = 6 ^ 12 := by
    simp [hW, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈]
    linear_combination 1259712 * hc
  obtain ⟨L, relativeDegreeError⟩ := hU W (by rw [hDiscNe5]; norm_num)
  obtain ⟨Λ, hLambdaCoords, hReductionBound⟩ := exists_reduced_period_pair_same_lattice L
  have hCompatible9 : IsCompatiblePeriodPair W Λ := by
    unfold IsCompatiblePeriodPair PeriodPair.g₂ PeriodPair.g₃ at *; rw [eisenstein_eq_of_lattice_eq hLambdaCoords];
        exact relativeDegreeError
  have hg2 : Λ.g₂ = 108 * c₄ := by rw [hCompatible9.1, hC4_3]; ring
  have hg3 : Λ.g₃ = 216 * c₆ := by rw [hCompatible9.2, hC6_3]; ring
  have hdisc : Λ.g₂ ^ 3 - 27 * Λ.g₃ ^ 2 = 6 ^ 12 := by
    rw [hg2, hg3]; linear_combination 1259712 * hc
  obtain ⟨φ, hsurj, hk, hx⟩ := hA W Λ hCompatible9
  obtain ⟨z, hz⟩ := hsurj (.some x y hxy)
  have hLevel : z ∉ Λ.lattice := by
    intro h; rw [← hk, hz] at h; exact WeierstrassCurve.Affine.Point.some_ne_zero hxy h
  have hZBound : (m : ℂ) * z ∈ Λ.lattice := by
    rw [← hk, ← nsmul_eq_mul, map_nsmul, hz, hP]
  have hxz : x = Λ.weierstrassP z := by
    have := hx z hLevel; rw [hz, hb2] at this; simpa using this
  set s := invariantSize W with hsDef
  have hs1 : s ≤ 6 ^ 12 * 1729 * M ^ 3 := by
    have h6 : ‖c₆‖ ^ 2 ≤ 1729 * M ^ 3 := by
      have e : c₆ ^ 2 = c₄ ^ 3 - 1728 := by linear_combination -hc
      have : ‖c₆‖ ^ 2 = ‖c₄ ^ 3 - 1728‖ := by rw [← e, norm_pow]
      rw [this]
      have h3 : ‖c₄‖ ^ 3 ≤ M ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hcFourLe 3
      have : (1 : ℝ) ≤ M ^ 3 := one_le_pow₀ hM
      calc ‖c₄ ^ 3 - 1728‖ ≤ ‖c₄ ^ 3‖ + ‖(1728 : ℂ)‖ := norm_sub_le _ _
        _ ≤ _ := by rw [norm_pow]; norm_num; linarith
    rw [hsDef, invariantSize, hC4_3, hC6_3, norm_mul, norm_mul, mul_pow, mul_pow]
    have h3 : ‖c₄‖ ^ 3 ≤ M ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hcFourLe 3
    have : (0 : ℝ) ≤ M ^ 3 := by positivity
    refine max_le ?_ ?_ <;> norm_num <;> nlinarith
  have hs0 : 0 < s := by
    rw [hsDef, invariantSize]
    rcases eq_or_ne c₄ 0 with h0 | h0
    · have : c₆ ≠ 0 := by rintro rfl; rw [h0] at hc; norm_num at hc
      exact lt_max_of_lt_right (pow_pos (norm_pos_iff.mpr (by rw [hC6_3]; exact mul_ne_zero (by norm_num) this)) 2)
    · exact lt_max_of_lt_left (pow_pos (norm_pos_iff.mpr (by rw [hC4_3]; exact mul_ne_zero (by norm_num) h0)) 3)
  set r := s ^ (-(1 / 12 : ℝ)) with hrDef2
  have hr0 : 0 < r := Real.rpow_pos_of_pos hs0 _
  have hrAux8 : s = (r ^ 12)⁻¹ := by
    rw [hrDef2, ← Real.rpow_natCast, ← Real.rpow_mul hs0.le]; norm_num; rw [Real.rpow_neg_one, inv_inv]
  have hLatticeNorm : ∀ ω ∈ Λ.lattice, ω ≠ 0 → r ≤ ‖ω‖ := hS W Λ hCompatible9
  set R := (r ^ 2)⁻¹ with hRDef
  have hR : R ^ 2 ≤ 16900 * M := by
    have : (R ^ 2) ^ 3 ≤ (16900 * M) ^ 3 := by
      rw [hRDef, show ((r ^ 2)⁻¹ ^ 2) ^ 3 = (r ^ 12)⁻¹ by rw [inv_pow, inv_pow, ← pow_mul, ← pow_mul],
        ← hrAux8]
      have : (0 : ℝ) ≤ M ^ 3 := by positivity
      nlinarith
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp this
  have hRLe14 : R ≤ 130 * M :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp (by nlinarith)
  have hOmega2 : Λ.ω₁ ≠ 0 := by simpa using Λ.indep.ne_zero 0
  set X := (‖Λ.ω₁‖ ^ 2)⁻¹ with hLiftEq
  have hXR : X ≤ R := by
    have := hLatticeNorm _ Λ.ω₁_mem_lattice hOmega2
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hr0.le this 2)
  set τ := Λ.ω₂ / Λ.ω₁ with hTauDef2
  have hτ : ‖τ‖ ^ 2 ≤ |τ.im| ^ 2 + 1 / 4 := by
    rw [Complex.sq_norm, Complex.normSq_apply, sq_abs]
    have := hReductionBound.2; rw [← hTauDef2] at this
    nlinarith [abs_le.mp this, sq_abs τ.re]
  have hbound : ∀ (k : ℕ) (w : ℂ), 1 ≤ k → w ∉ Λ.lattice → (k : ℂ) * w ∈ Λ.lattice →
      ‖Λ.weierstrassP w‖ ≤ k ^ 2 * R + 300 * (|τ.im| ^ 2 + 1 / 4) * X := by
    intro k w hk hw hWeightAux2
    have hkReal : (0 : ℝ) < k := by exact_mod_cast hk
    have := (hL Λ hReductionBound).1 w (r / k) (by positivity) (dist_lattice_ge_of_torsion hLatticeNorm hk hw hWeightAux2)
    rw [← hTauDef2] at this
    calc _ ≤ _ := this
      _ = k ^ 2 * R + 300 * ‖τ‖ ^ 2 * X := by rw [hRDef, hLiftEq]; field_simp
      _ ≤ _ := by gcongr
  have hx1 : ‖x‖ ≤ m ^ 2 * R + 300 * (|τ.im| ^ 2 + 1 / 4) * X := hxz ▸ hbound m z hm hLevel hZBound
  have hTLeX : (|τ.im| ^ 2 + 1 / 4) * X ≤ 3 * 10 ^ 5 * M := by
    refine height_bound_from_inequality (by positivity) hXR hR hM (abs_nonneg _) fun hy1 => ?_
    have hProdBound := half_period_derivative_product hk hx
    rw [hdisc] at hProdBound
    have hn := congrArg norm hProdBound
    rw [norm_mul, norm_mul] at hn
    have hB := (hD Λ).2 hy1
    have hi' : ((Λ.ω₁ + Λ.ω₂) / Λ.ω₁).im ≠ 0 := by
      rw [add_div, div_self hOmega2]; simpa using im_ratio_ne_zero Λ
    set Λ' := periodPairOfIm Λ.ω₁ (Λ.ω₁ + Λ.ω₂) hi'
    have e1 : Λ'.ω₁ = Λ.ω₁ := rfl
    have e2 : Λ'.ω₂ = Λ.ω₁ + Λ.ω₂ := rfl
    have hLambdaBound : Λ'.lattice = Λ.lattice := lattice_eq_of_unimodular_change 1 0 1 1 1 (by norm_num) (by norm_num)
      (by rw [e1]; push_cast; ring) (by rw [e2]; push_cast; ring)
    have hC := (hD Λ').2 (by rw [e1, e2, add_div, div_self hOmega2]; simpa using hy1)
    have e3 : ((Λ.ω₁ + Λ.ω₂) / Λ.ω₁).im = τ.im := by rw [add_div, div_self hOmega2]; simp [hTauDef2]
    rw [e1, e2, weierstrassP_eq_of_lattice_eq hLambdaBound, show Λ'.g₂ =
        Λ.g₂ by unfold PeriodPair.g₂; rw [eisenstein_eq_of_lattice_eq hLambdaBound],
      e3] at hC
    rw [← hTauDef2] at hB
    set T := |τ.im| ^ 2 + 1 / 4 with hTDef
    have hX2 : 10 ^ 4 / ‖Λ.ω₁‖ ^ 4 = 10 ^ 4 * X ^ 2 := by
      rw [hLiftEq, inv_pow, ← pow_mul, div_eq_mul_inv]
    rw [hX2] at hB hC
    have hA1 : ‖6 * Λ.weierstrassP (Λ.ω₁ / 2) ^ 2 - Λ.g₂ / 2‖ ≤ 6 * (4 * R + 300 * T * X) ^ 2 + 54 * M := by
      have he := hbound 2 (Λ.ω₁ / 2) (by norm_num)
        (not_mem_lattice_of_non_integral Λ (1 / 2) 0 (by push_cast; ring) (by norm_num))
        (by push_cast; rw [mul_div_cancel₀ _ two_ne_zero]; exact Λ.ω₁_mem_lattice)
      push_cast at he
      have he0 := norm_nonneg (Λ.weierstrassP (Λ.ω₁ / 2))
      calc _ ≤ ‖6 * Λ.weierstrassP (Λ.ω₁ / 2) ^ 2‖ + ‖Λ.g₂ / 2‖ := norm_sub_le _ _
        _ = 6 * ‖Λ.weierstrassP (Λ.ω₁ / 2)‖ ^ 2 + 54 * ‖c₄‖ := by
          rw [hg2, norm_mul, norm_pow, norm_div, norm_mul]; norm_num; ring
        _ ≤ _ := by
          have h4 : ‖Λ.weierstrassP (Λ.ω₁ / 2)‖ ^ 2 ≤ (4 * R + 300 * T * X) ^ 2 :=
            pow_le_pow_left₀ he0 (by linarith) 2
          linarith
    have hQNonneg : 0 ≤ 10 ^ 4 * X ^ 2 * Real.exp (-π * |τ.im|) := by positivity
    have hS0 : 0 ≤ 6 * (4 * R + 300 * T * X) ^ 2 + 54 * M := by
      have := sq_nonneg (4 * R + 300 * T * X); linarith
    have hHalfPeriodProduct : (6 : ℝ) ^ 12 / 2 = ‖6 * Λ.weierstrassP (Λ.ω₁ / 2) ^ 2 - Λ.g₂ / 2‖ *
        ‖6 * Λ.weierstrassP (Λ.ω₂ / 2) ^ 2 - Λ.g₂ / 2‖ *
        ‖6 * Λ.weierstrassP ((Λ.ω₁ + Λ.ω₂) / 2) ^ 2 - Λ.g₂ / 2‖ := by
      rw [hn]; simp [norm_pow]
    rw [hHalfPeriodProduct]
    calc _ ≤ (6 * (4 * R + 300 * T * X) ^ 2 + 54 * M) * (10 ^ 4 * X ^ 2 * Real.exp (-π * |τ.im|)) *
          (10 ^ 4 * X ^ 2 * Real.exp (-π * |τ.im|)) :=
        mul_le_mul (mul_le_mul hA1 hB (norm_nonneg _) hS0) hC (norm_nonneg _) (mul_nonneg hS0 hQNonneg)
      _ = _ := by ring
  have : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hm)
  calc ‖x‖ ≤ _ := hx1
    _ ≤ m ^ 2 * (130 * M) + 300 * (3 * 10 ^ 5 * M) := by
      nlinarith [mul_le_mul_of_nonneg_left hRLe14 (sq_nonneg (m : ℝ)), hTLeX]
    _ ≤ 10 ^ 9 * m ^ 2 * M := by nlinarith

end ArithmeticResults.EllipticTorsionTheory
