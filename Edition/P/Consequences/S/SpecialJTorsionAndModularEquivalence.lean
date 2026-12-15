/- Reading edition
Uses quadratic lattice symmetries and prime norm congruences to show that a torsion
condition at j = 0 or 1728 yields an equivalent modular parameter.
-/

module
public import P.Consequences.A.AdaptedLiftAnalyticReductions
public import P.Consequences.F.FrickeInvariantOfCyclicIsogenies
public import P.Consequences.W.WeierstrassPLatticeScaling
public import P.Consequences.W.WeierstrassPSurjectiveEvenFibers

@[expose] public section

namespace ArithmeticResults

open PeriodPair

private lemma exists_sl2_of_norm_congruences (p : ℕ) (hp : p.Prime) (e : ℤ) (τ₀ : ℂ)
    (hτ : τ₀ ^ 2 + e * τ₀ + 1 = 0) (hTauIm : τ₀.im ≠ 0) (β u v : ℤ)
    (hN : u ^ 2 - e * u * v + v ^ 2 = p) (h₁ : (p : ℤ) ∣ u - β * v)
    (h₂ : (p : ℤ) ∣ v + (u - e * v) * β) :
    ∃ a' b' c' d' : ℤ, a' * d' - b' * c' = 1 ∧
      integerMobiusTransform a' b' c' d' ((τ₀ + β) / p) = τ₀ := by
  obtain ⟨d', hd⟩ := h₁
  obtain ⟨q, hq⟩ := h₂
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hCp : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hWitness : v ≠ 0 := by
    rintro rfl
    have hu : u ^ 2 = (p : ℤ) := by linear_combination hN
    have h2 : u.natAbs ^ 2 = p := by
      have := congrArg Int.natAbs hu
      simpa [Int.natAbs_pow] using this
    have hdvd : u.natAbs ∣ p := ⟨u.natAbs, by rw [← h2]; ring⟩
    have hTwoLe2 := hp.two_le
    rcases hp.eq_one_or_self_of_dvd _ hdvd with h | h
    · rw [h] at h2
      omega
    · rw [h] at h2
      nlinarith
  refine ⟨u - e * v, -q, v, d', ?_, ?_⟩
  · apply mul_left_cancel₀ hp0
    linear_combination -(u - e * v) * hd - v * hq + hN
  · unfold integerMobiusTransform
    generalize hTauDef : (τ₀ + β) / (p : ℂ) = τ'
    have hτ' : (p : ℂ) * τ' = τ₀ + β := by
      rw [← hTauDef]
      field_simp
    have hNeZero2 : (u : ℂ) - β * v = p * d' := by exact_mod_cast hd
    have hqCoeff : (v : ℂ) + (u - e * v) * β = p * q := by exact_mod_cast hq
    have hden : (v : ℂ) * τ' + d' ≠ 0 := by
      intro h0
      have h1 : (v : ℂ) * (τ₀ + β) + p * d' = 0 := by
        linear_combination (p : ℂ) * h0 - (v : ℂ) * hτ'
      have := congrArg Complex.im h1
      simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
        add_zero, Complex.add_re, zero_mul, Complex.natCast_re, mul_zero, Complex.natCast_im,
        Complex.zero_im, mul_eq_zero, Int.cast_eq_zero] at this
      rcases this with h | h
      · exact hWitness (by exact_mod_cast h)
      · exact hTauIm h
    push_cast
    rw [div_eq_iff hden]
    apply mul_left_cancel₀ hCp
    linear_combination (u - e * v - τ₀ * v) * hτ' + hqCoeff + τ₀ * hNeZero2 - v * hτ

private lemma coords_zero_mod_of_div_mem_lattice (L : PeriodPair) {p : ℕ} (hp : p ≠ 0) (P Q : ℤ)
    (h : ((P : ℂ) * L.ω₁ + Q * L.ω₂) / p ∈ L.lattice) :
    (P : ZMod p) = 0 ∧ (Q : ZMod p) = 0 := by
  obtain ⟨m, n, hmn⟩ := mem_lattice.mp h
  have hCp : (p : ℂ) ≠ 0 := by exact_mod_cast hp
  rw [eq_div_iff hCp] at hmn
  obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.mp L.indep ((p * m - P : ℤ) : ℝ)
    ((p * n - Q : ℤ) : ℝ) (by
      simp only [Complex.real_smul]
      push_cast
      linear_combination hmn)
  have hFirst : (p : ℤ) * m - P = 0 := by exact_mod_cast h1
  have h2' : (p : ℤ) * n - Q = 0 := by exact_mod_cast h2
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ⟨m, by linarith⟩,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ⟨n, by linarith⟩⟩

private lemma tau_mul_period_coords (e : ℤ) {τ₀ ω₁ ω₂ : ℂ} (hω : ω₁ = τ₀ * ω₂)
    (hτ : τ₀ ^ 2 + e * τ₀ + 1 = 0) (A B : ℤ) :
    τ₀ * (A * ω₁ + B * ω₂) = ((B - e * A : ℤ) : ℂ) * ω₁ + ((-A : ℤ) : ℂ) * ω₂ := by
  subst hω
  push_cast
  linear_combination (A * ω₂) * hτ

private lemma conjugate_tau_mul_period_coords (e : ℤ) {τ₀ ω₁ ω₂ : ℂ} (hω : ω₁ = τ₀ * ω₂)
    (hτ : τ₀ ^ 2 + e * τ₀ + 1 = 0) (A B : ℤ) :
    (-e - τ₀) * (A * ω₁ + B * ω₂) = ((-B : ℤ) : ℂ) * ω₁ + ((A - e * B : ℤ) : ℂ) * ω₂ := by
  subst hω
  push_cast
  linear_combination (-A * ω₂) * hτ

private lemma quadratic_root_eq_or_conjugate {e : ℤ} {τ₀ θ : ℂ} (hτ : τ₀ ^ 2 + e * τ₀ + 1 = 0)
    (hθ : θ ^ 2 + e * θ + 1 = 0) : θ = τ₀ ∨ θ = -e - τ₀ := by
  have : (θ - τ₀) * (θ - (-e - τ₀)) = 0 := by linear_combination hθ - hτ
  rcases mul_eq_zero.mp this with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (sub_eq_zero.mp h)

private lemma mul_mem_lattice_of_cm (L : PeriodPair) (e : ℤ) {τ₀ ζ : ℂ} (hω : L.ω₁ = τ₀ * L.ω₂)
    (hτ : τ₀ ^ 2 + e * τ₀ + 1 = 0) (hζ : ζ = τ₀ ∨ ζ = -e - τ₀) {v : ℂ}
    (hWitness : v ∈ L.lattice) : ζ * v ∈ L.lattice := by
  obtain ⟨m, n, rfl⟩ := mem_lattice.mp hWitness
  rcases hζ with rfl | rfl
  · rw [tau_mul_period_coords e hω hτ]
    exact mem_lattice.mpr ⟨_, _, rfl⟩
  · rw [conjugate_tau_mul_period_coords e hω hτ]
    exact mem_lattice.mpr ⟨_, _, rfl⟩

private lemma conjugate_mem_root_pair {e : ℤ} {τ₀ θ : ℂ} (hContAux : θ = τ₀ ∨ θ = -e - τ₀) :
    -e - θ = τ₀ ∨ -e - θ = -e - τ₀ := by
  rcases hContAux with rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl (by ring)

private lemma lattice_mem_iff_root_mul (L : PeriodPair) (e : ℤ) {τ₀ θ : ℂ} (hω : L.ω₁ = τ₀ * L.ω₂)
    (hτ : τ₀ ^ 2 + e * τ₀ + 1 = 0) (hθ : θ ^ 2 + e * θ + 1 = 0) (w : ℂ) :
    w ∈ L.lattice ↔ ∃ v ∈ L.lattice, w = θ * v := by
  have hContAux := quadratic_root_eq_or_conjugate hτ hθ
  constructor
  · intro hw
    refine ⟨(-e - θ) * w, mul_mem_lattice_of_cm L e hω hτ (conjugate_mem_root_pair hContAux) hw, ?_⟩
    linear_combination w * hθ
  · rintro ⟨v, hWitness, rfl⟩
    exact mul_mem_lattice_of_cm L e hω hτ hContAux hWitness

private lemma signed_coords_of_lattice_congruence (L : PeriodPair) {p : ℕ} (hp : p ≠ 0) (θ : ℂ) (A B A' B' X Y : ℤ)
    (hX : θ * (A * L.ω₁ + B * L.ω₂) = X * L.ω₁ + Y * L.ω₂)
    (h : (A' * L.ω₁ + B' * L.ω₂) / p - θ * ((A * L.ω₁ + B * L.ω₂) / p) ∈ L.lattice ∨
      (A' * L.ω₁ + B' * L.ω₂) / p + θ * ((A * L.ω₁ + B * L.ω₂) / p) ∈ L.lattice) :
    ∃ s : ZMod p, s ^ 2 = 1 ∧ (A' : ZMod p) = s * X ∧ (B' : ZMod p) = s * Y := by
  rw [← mul_div_assoc, hX] at h
  rcases h with h | h
  · have h' : (((A' - X : ℤ) : ℂ) * L.ω₁ + ((B' - Y : ℤ) : ℂ) * L.ω₂) / p ∈ L.lattice := by
      convert h using 1
      push_cast
      ring
    obtain ⟨h1, h2⟩ := coords_zero_mod_of_div_mem_lattice L hp _ _ h'
    push_cast at h1 h2
    exact ⟨1, one_pow _, by linear_combination h1, by linear_combination h2⟩
  · have h' : (((A' + X : ℤ) : ℂ) * L.ω₁ + ((B' + Y : ℤ) : ℂ) * L.ω₂) / p ∈ L.lattice := by
      convert h using 1
      push_cast
      ring
    obtain ⟨h1, h2⟩ := coords_zero_mod_of_div_mem_lattice L hp _ _ h'
    push_cast at h1 h2
    exact ⟨-1, by ring, by linear_combination h1, by linear_combination h2⟩

private lemma torsion_slope_quadratic_of_wp_eq (L : PeriodPair) (p : ℕ) [Fact p.Prime] (e : ℤ) (τ₀ θ : ℂ)
    (hω : L.ω₁ = τ₀ * L.ω₂) (hτ : τ₀ ^ 2 + e * τ₀ + 1 = 0) (hθ : θ ^ 2 + e * θ + 1 = 0)
    (l : ℕ) (hl : (l : ZMod p) ≠ 0) {a₀ : Fin 2 → ZMod p} (ha₀ : a₀ ≠ 0)
    (hEigen5 : L.weierstrassP (torsionPeriodRepresentative L p (l • a₀)) =
      L.weierstrassP (θ * torsionPeriodRepresentative L p a₀)) :
    a₀ 0 ≠ 0 ∧ (a₀ 1 / a₀ 0) ^ 2 - e * (a₀ 1 / a₀ 0) + 1 = 0 := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hDivEq2 : ∀ c : Fin 2 → ZMod p, torsionPeriodRepresentative L p c =
      ((((c 0).val : ℤ) : ℂ) * L.ω₁ + (((c 1).val : ℤ) : ℂ) * L.ω₂) / p := by
    intro c
    simp [torsionPeriodRepresentative]
  have hcast : ∀ u : ZMod p, (((u.val : ℤ)) : ZMod p) = u := by
    intro u
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hOff2 : ∀ i, (l • a₀) i = (l : ZMod p) * a₀ i := by
    intro i
    simp [nsmul_eq_mul]
  have hnot : ∀ c : Fin 2 → ZMod p, c ≠ 0 → torsionPeriodRepresentative L p c ∉ L.lattice := by
    intro c hc hmem
    rw [hDivEq2] at hmem
    obtain ⟨h1, h2⟩ := coords_zero_mod_of_div_mem_lattice L hp0 _ _ hmem
    rw [hcast] at h1 h2
    exact hc (funext fun i ↦ by fin_cases i <;> simp [h1, h2])
  have hla : l • a₀ ≠ 0 := by
    intro h
    apply ha₀
    funext i
    have := congrFun h i
    rw [hOff2] at this
    simpa [hl] using this
  have hContAux := quadratic_root_eq_or_conjugate hτ hθ
  have hThetaAux22 : θ * torsionPeriodRepresentative L p a₀ ∉ L.lattice := by
    intro hmem
    apply hnot a₀ ha₀
    have := mul_mem_lattice_of_cm L e hω hτ (conjugate_mem_root_pair hContAux) hmem
    have hinv : (-(e : ℂ) - θ) * θ = 1 := by linear_combination -hθ
    rwa [← mul_assoc, hinv, one_mul] at this
  have hFiberSum := (weierstrassP_surjective_and_fibers L).2 _ (hnot _ hla) _ hThetaAux22 hEigen5
  rw [hDivEq2, hDivEq2] at hFiberSum
  have hQ : a₀ 0 ^ 2 - (e : ZMod p) * a₀ 0 * a₀ 1 + a₀ 1 ^ 2 = 0 := by
    rcases hContAux with rfl | rfl
    · obtain ⟨s, hs, h1, h2⟩ := signed_coords_of_lattice_congruence L hp0 _ _ _ _ _ _ _ (tau_mul_period_coords e hω hτ _ _) hFiberSum
      simp only [Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_sub, Int.cast_mul,
        Int.cast_neg, hOff2] at h1 h2
      linear_combination (-s * a₀ 1) * h1 + (s * a₀ 0) * h2 -
        (a₀ 0 ^ 2 - (e : ZMod p) * a₀ 0 * a₀ 1 + a₀ 1 ^ 2) * hs
    · obtain ⟨s, hs, h1, h2⟩ := signed_coords_of_lattice_congruence L hp0 _ _ _ _ _ _ _
        (conjugate_tau_mul_period_coords e hω hτ _ _) hFiberSum
      simp only [Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_sub, Int.cast_mul,
        Int.cast_neg, hOff2] at h1 h2
      linear_combination (s * a₀ 1) * h1 - (s * a₀ 0) * h2 -
        (a₀ 0 ^ 2 - (e : ZMod p) * a₀ 0 * a₀ 1 + a₀ 1 ^ 2) * hs
  have hx : a₀ 0 ≠ 0 := by
    intro hx0
    have hy : a₀ 1 = 0 := by
      rw [hx0] at hQ
      simpa using hQ
    apply ha₀
    funext i
    fin_cases i <;> simp [hx0, hy]
  refine ⟨hx, ?_⟩
  generalize hb : a₀ 1 / a₀ 0 = β
  have hy : a₀ 1 = β * a₀ 0 := by rw [← hb, div_mul_cancel₀ _ hx]
  apply mul_left_cancel₀ (pow_ne_zero 2 hx)
  linear_combination hQ - (a₀ 1 + β * a₀ 0 - e * a₀ 0) * hy

private lemma exists_sl2_of_torsion_wp_eq (p : ℕ) [hp : Fact p.Prime] (e : ℤ) (τ₀ θ : ℂ)
    (hτ : τ₀ ^ 2 + e * τ₀ + 1 = 0) (hTauIm : τ₀.im ≠ 0) (hθ : θ ^ 2 + e * θ + 1 = 0) (a b : ℤ)
    (l : ℕ) (hN : a ^ 2 - e * a * b + b ^ 2 = p) (hl : (p : ℤ) ∣ (l : ℤ) ^ 2 + e * l + 1)
    (hab : (p : ℤ) ∣ a + b * l) (L : PeriodPair) (hω : L.ω₁ = τ₀ * L.ω₂)
    {a₀ : Fin 2 → ZMod p} (ha₀ : a₀ ≠ 0)
    (hEigen5 : L.weierstrassP (torsionPeriodRepresentative L p (l • a₀)) =
      L.weierstrassP (θ * torsionPeriodRepresentative L p a₀)) :
    ∃ a' b' c' d' : ℤ, a' * d' - b' * c' = 1 ∧
      integerMobiusTransform a' b' c' d' (integerMobiusTransform (isogenyTopLeft p (slopeIndex a₀))
        (isogenyTopRight p (slopeIndex a₀)) 0 (isogenyBottomRight p (slopeIndex a₀)) τ₀) = τ₀ := by
  have hLogNonneg2 : (l : ZMod p) ^ 2 + e * l + 1 = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hl
    push_cast at this
    exact this
  have habCast : (a : ZMod p) + b * l = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hab
    push_cast at this
    exact this
  have hLowerBound : (l : ZMod p) ≠ 0 := by
    intro h
    rw [h] at hLogNonneg2
    simp at hLogNonneg2
  obtain ⟨hx, hβ⟩ := torsion_slope_quadratic_of_wp_eq L p e τ₀ θ hω hτ hθ l hLowerBound ha₀ hEigen5
  have hidx : slopeIndex a₀ = (a₀ 1 / a₀ 0).val := by simp [slopeIndex, hx]
  have hlt : slopeIndex a₀ < p := hidx ▸ ZMod.val_lt _
  have hDeriv15 : integerMobiusTransform (isogenyTopLeft p (slopeIndex a₀)) (isogenyTopRight p (slopeIndex a₀)) 0
      (isogenyBottomRight p (slopeIndex a₀)) τ₀ = (τ₀ + ((slopeIndex a₀ : ℤ) : ℂ)) / (p : ℂ) := by
    simp [integerMobiusTransform, isogenyTopLeft, isogenyTopRight, isogenyBottomRight, hlt]
  rw [hDeriv15]
  have hSlopeCast : ((slopeIndex a₀ : ℕ) : ZMod p) = a₀ 1 / a₀ 0 := by
    rw [hidx]
    exact ZMod.natCast_zmod_val _
  generalize a₀ 1 / a₀ 0 = β at hβ hSlopeCast
  have hfac : (β + l) * (β - e - l) = 0 := by linear_combination hβ - hLogNonneg2
  rcases mul_eq_zero.mp hfac with hc | hc
  · refine exists_sl2_of_norm_congruences p hp.out e τ₀ hτ hTauIm _ a b hN ?_ ?_
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
      push_cast
      rw [hSlopeCast]
      linear_combination habCast - b * hc
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
      push_cast
      rw [hSlopeCast]
      linear_combination b * hβ + β * (habCast - b * hc)
  · refine exists_sl2_of_norm_congruences p hp.out e τ₀ hτ hTauIm _ (a - e * b) (-b)
      (by linear_combination hN) ?_ ?_
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
      push_cast
      rw [hSlopeCast]
      linear_combination habCast + b * hc
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
      push_cast
      rw [hSlopeCast]
      linear_combination β * habCast - b * hLogNonneg2 - b * l * hc

private lemma cubic_root_exp_quadratic (ρ : ℂ) (hρ : ρ = Complex.exp (2 * Real.pi * Complex.I / 3)) :
    ρ ^ 2 + (1 : ℤ) * ρ + 1 = 0 := by
  have h := (Complex.isPrimitiveRoot_exp 3 (by norm_num)).geom_sum_eq_zero (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_ofNat] at h
  rw [hρ]
  push_cast
  linear_combination h

private lemma quadratic_root_im_ne_zero {e : ℤ} (he : e = 0 ∨ e = 1) {τ₀ : ℂ}
    (hτ : τ₀ ^ 2 + e * τ₀ + 1 = 0) : τ₀.im ≠ 0 := by
  intro hMapAux4
  have hTailBound := congrArg Complex.re hτ
  simp [pow_two, hMapAux4] at hTailBound
  rcases he with rfl | rfl
  · simp at hTailBound
    nlinarith [sq_nonneg τ₀.re]
  · simp at hTailBound
    nlinarith [sq_nonneg (τ₀.re + 1 / 2)]

theorem special_j_torsion_modular_equivalence (j₀ : ℤ) (hj : j₀ = 0 ∨ j₀ = 1728) (p : ℕ) [Fact p.Prime]
    (a b : ℤ) (l : ℕ) (θ : ℂ) (hab : SpecialJPrimeNormData p j₀ a b l θ) {μ₀ : ℂ}
    (L : PeriodPair) (hL₁ : L.ω₁ = 2 * Real.pi / μ₀ * specialJBasePoint j₀)
    (hL₂ : L.ω₂ = 2 * Real.pi / μ₀) {a₀ : Fin 2 → ZMod p} (ha₀ : a₀ ≠ 0)
    (hEigen5 : L.weierstrassP (torsionPeriodRepresentative L p (l • a₀)) =
      specialJAutomorphismX j₀ θ (L.weierstrassP (torsionPeriodRepresentative L p a₀))) :
    ∃ a' b' c' d' : ℤ, a' * d' - b' * c' = 1 ∧
      integerMobiusTransform a' b' c' d' (integerMobiusTransform (isogenyTopLeft p (slopeIndex a₀))
        (isogenyTopRight p (slopeIndex a₀)) 0 (isogenyBottomRight p (slopeIndex a₀)) (specialJBasePoint j₀)) =
        specialJBasePoint j₀ := by
  have hω : L.ω₁ = specialJBasePoint j₀ * L.ω₂ := by
    rw [hL₁, hL₂]
    ring
  obtain ⟨hCases, hAbsBounds2⟩ := hab
  rcases hj with rfl | rfl
  · rcases hCases with ⟨h, -⟩ | ⟨-, hθ, hN, hl⟩
    · norm_num at h
    have hτ : specialJBasePoint 0 ^ 2 + (1 : ℤ) * specialJBasePoint 0 + 1 = 0 :=
      cubic_root_exp_quadratic _ (by simp [specialJBasePoint])
    have hInt2 : θ ^ 2 + ((1 : ℤ) : ℂ) * θ + 1 = 0 := by
      push_cast
      linear_combination hθ
    have hThetaPow3 : θ ^ 3 = 1 := by linear_combination (θ - 1) * hθ
    have hMeasure := weierstrassP_mul_cube_root_one L θ hThetaPow3
      (lattice_mem_iff_root_mul L 1 hω hτ hInt2) (torsionPeriodRepresentative L p a₀)
    refine exists_sl2_of_torsion_wp_eq p 1 _ θ hτ (quadratic_root_im_ne_zero (Or.inr rfl) hτ) hInt2 a b l
      (by linear_combination hN) (by simpa using hl) hAbsBounds2 L hω ha₀ ?_
    rw [hEigen5, hMeasure]
    simp [specialJAutomorphismX]
  · rcases hCases with ⟨-, hθ, hN, hl⟩ | ⟨h, -⟩
    swap
    · norm_num at h
    have hτ : specialJBasePoint 1728 ^ 2 + (0 : ℤ) * specialJBasePoint 1728 + 1 = 0 := by
      simp [specialJBasePoint]
    have hInt2 : θ ^ 2 + ((0 : ℤ) : ℂ) * θ + 1 = 0 := by
      push_cast
      linear_combination hθ
    have hGAux6 : θ ^ 2 = -1 := by linear_combination hθ
    have hMeasure := weierstrassP_mul_sq_eq_neg_one L θ hGAux6
      (lattice_mem_iff_root_mul L 0 hω hτ hInt2) (torsionPeriodRepresentative L p a₀)
    refine exists_sl2_of_torsion_wp_eq p 0 _ θ hτ (quadratic_root_im_ne_zero (Or.inl rfl) hτ) hInt2 a b l
      (by linear_combination hN) (by simpa using hl) hAbsBounds2 L hω ha₀ ?_
    rw [hEigen5, hMeasure]
    simp [specialJAutomorphismX]

end ArithmeticResults
