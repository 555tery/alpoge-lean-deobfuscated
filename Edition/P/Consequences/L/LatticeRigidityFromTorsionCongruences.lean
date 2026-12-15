/- Reading edition
Shows that two lattices containing the period lattice of τ with coprime index coincide
when their normalized Weierstrass torsion values are congruent modulo a prime of good
reduction, using lattice coset and valuation transfer lemmas.
-/

module
public import P.Consequences.V.VeluIsogenyGoodReduction
public import P.Consequences.S.SuperlatticeEqualityFromPoleData
public import P.Consequences.L.LatticeCurveSubfieldValuation
public import P.Consequences.L.LatticeFrickeScalingInvariance
public import P.Consequences.V.VanishingOrderOfNaturalProducts
public import P.Consequences.L.LatticeInvariantsAsEisenstein
public import P.Consequences.L.LatticeAndModularJEquality
public import P.Consequences.L.LatticeIndexAnnihilation

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical NNReal

private lemma int_lattice_combo_eq_zero {τ : ℍ} {m n : ℤ} (h : (m : ℂ) + n * τ = 0) :
    m = 0 ∧ n = 0 := by
  have hMapAux4 := congrArg Complex.im h
  simp only [Complex.add_im, Complex.intCast_im, Complex.mul_im, Complex.intCast_re, coe_im,
    coe_re, zero_mul, add_zero, zero_add, Complex.zero_im, mul_eq_zero] at hMapAux4
  have hn : n = 0 := by
    rcases hMapAux4 with h' | h'
    · exact_mod_cast h'
    · exact absurd h' τ.im_pos.ne'
  subst hn
  exact ⟨by simpa using h, rfl⟩

private lemma cosetReps_scale {L Λ L' Λ' : PeriodPair} {s : Finset ℂ} {c : ℂ}
    (hc : c ≠ 0) (hL : ∀ z, z ∈ L'.lattice ↔ c * z ∈ L.lattice)
    (hΛ : ∀ z, z ∈ Λ'.lattice ↔ c * z ∈ Λ.lattice) (hs : NonzeroLatticeCosetRepresentatives L Λ s) :
    NonzeroLatticeCosetRepresentatives L' Λ' (s.image (c⁻¹ * ·)) := by
  obtain ⟨hle, hmem, hinj, hcov⟩ := hs
  have hcc : ∀ t : ℂ, c * (c⁻¹ * t) = t := fun t ↦ mul_inv_cancel_left₀ hc t
  refine ⟨fun z hz ↦ (hΛ z).2 (hle ((hL z).1 hz)), ?_, ?_, ?_⟩
  · simp only [Finset.mem_image, forall_exists_index, and_imp]
    rintro _ t ht rfl
    rw [hΛ, hL, hcc]
    exact hmem t ht
  · simp only [Finset.mem_image, forall_exists_index, and_imp]
    rintro _ t ht rfl _ t' ht' rfl h
    rw [hL, mul_sub, hcc, hcc] at h
    rw [hinj t ht t' ht' h]
  · intro z hz
    rcases hcov (c * z) ((hΛ z).1 hz) with h | ⟨t, ht, h⟩
    · exact Or.inl ((hL z).2 h)
    · refine Or.inr ⟨c⁻¹ * t, Finset.mem_image_of_mem _ ht, ?_⟩
      rw [hL, mul_sub, hcc]
      exact h

private lemma p_mul_torsionPoint_mem {p : ℕ} [Fact p.Prime] (τ : ℍ) (a : Fin 2 → ZMod p) :
    (p : ℂ) * torsionPoint p a τ ∈ (periodPairOf τ).lattice := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have e : (p : ℂ) * torsionPoint p a τ = (a 0).val - (a 1).val * τ := by
    rw [torsionPoint]
    field_simp
  rw [e, PeriodPair.mem_lattice]
  refine ⟨(a 0).val, -((a 1).val : ℤ), ?_⟩
  simp only [periodPairOf]
  push_cast
  ring

private lemma torsionPoint_injective_mod {p : ℕ} [Fact p.Prime] {τ : ℍ} {a b : Fin 2 → ZMod p}
    (h : torsionPoint p a τ - torsionPoint p b τ ∈ (periodPairOf τ).lattice) : a = b := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.1 h
  simp only [periodPairOf, torsionPoint] at hmn
  rw [div_sub_div_same, eq_div_iff hp] at hmn
  have h0 : ((((a 0).val - (b 0).val - p * m : ℤ)) : ℂ) +
      ((((b 1).val - (a 1).val - p * n : ℤ)) : ℂ) * τ = 0 := by
    push_cast
    linear_combination -hmn
  obtain ⟨h₀, h₁⟩ := int_lattice_combo_eq_zero h0
  have hVal2 : ∀ x y : ZMod p, ∀ k : ℤ, (x.val : ℤ) - y.val - p * k = 0 → x = y := by
    intro x y k hk
    have hx := ZMod.val_lt x
    have hy := ZMod.val_lt y
    have hd : (x.val : ℤ) - y.val = 0 :=
      Int.eq_zero_of_abs_lt_dvd (m := (p : ℤ)) ⟨k, by linarith⟩ (by rw [abs_lt]; constructor <;> omega)
    exact ZMod.val_injective p (by omega)
  funext i
  fin_cases i
  · exact hVal2 _ _ m h₀
  · exact (hVal2 _ _ n h₁).symm

private lemma torsionPoint_not_mem_lattice {p : ℕ} [Fact p.Prime] {τ : ℍ} {Λ : PeriodPair}
    {s : Finset ℂ} (hs : NonzeroLatticeCosetRepresentatives (periodPairOf τ) Λ s) (hp : Nat.Coprime p (s.card + 1))
    {a : Fin 2 → ZMod p} (ha : a ≠ 0) : torsionPoint p a τ ∉ Λ.lattice := by
  intro h
  have h₁ := lattice_index_annihilation _ _ s hs _ h
  have h₂ := p_mul_torsionPoint_mem τ a
  have hg := Nat.gcd_eq_gcd_ab p (s.card + 1)
  rw [Nat.Coprime.gcd_eq_one hp, Nat.cast_one] at hg
  have hx : torsionPoint p a τ ∈ (periodPairOf τ).lattice := by
    have e : torsionPoint p a τ =
        ((p.gcdA (s.card + 1) : ℤ) : ℂ) * ((p : ℂ) * torsionPoint p a τ) +
          ((p.gcdB (s.card + 1) : ℤ) : ℂ) * (((s.card : ℂ) + 1) * torsionPoint p a τ) := by
      have hg' := congrArg (fun k : ℤ ↦ (k : ℂ)) hg
      push_cast at hg'
      linear_combination torsionPoint p a τ * hg'
    rw [e, ← zsmul_eq_mul, ← zsmul_eq_mul]
    exact add_mem (Submodule.smul_mem _ _ h₂) (Submodule.smul_mem _ _ h₁)
  apply ha
  refine torsionPoint_injective_mod (τ := τ) (b := 0) ?_
  simpa [torsionPoint] using hx

section AuxSection3

variable {L : Type} [Field L] [NumberField L] {ι : L →+* ℂ} {w : HeightOneSpectrum (𝓞 L)}
  {K : Subfield ℂ} {hK : ∀ x : L, ι x ∈ K} {v : Valuation K ℝ≥0}

private lemma valuation_le_one_of_order_nonneg (hLimit4 : ValuationExtendsPrimeOrder ι w K hK v) {x : L}
    (hx : 0 ≤ projectiveVanishingOrder w x) : v ⟨ι x, hK x⟩ ≤ 1 := by
  rcases eq_or_ne x 0 with rfl | hx0
  · have e : (⟨ι 0, hK 0⟩ : K) = 0 := Subtype.ext (by simp)
    rw [e, map_zero]
    exact zero_le_one
  · rw [hLimit4 x hx0]
    exact zpow_le_one_of_nonpos₀ one_le_two (neg_nonpos.2 hx)

private lemma valuation_lt_one_of_lt (hLimit4 : ValuationExtendsPrimeOrder ι w K hK v) {x : L}
    (hx : w.valuation L x < 1) : v ⟨ι x, hK x⟩ < 1 := by
  rcases eq_or_ne x 0 with rfl | hx0
  · have e : (⟨ι 0, hK 0⟩ : K) = 0 := Subtype.ext (by simp)
    rw [e, map_zero]
    exact zero_lt_one
  · rw [hLimit4 x hx0]
    refine zpow_lt_one_of_neg₀ one_lt_two (neg_lt_zero.2 ?_)
    unfold projectiveVanishingOrder
    rw [neg_pos, ← WithZero.log_one]
    exact (WithZero.log_lt_log ((Valuation.ne_zero_iff _).2 hx0) one_ne_zero).2 hx

private lemma natCast_valuation_eq_one (hLimit4 : ValuationExtendsPrimeOrder ι w K hK v) {n : ℕ} (hnNonneg : n ≠ 0)
    (hn : projectiveVanishingOrder w (n : L) = 0) : v (n : K) = 1 := by
  have e : (n : K) = ⟨ι n, hK n⟩ := Subtype.ext (by simp)
  rw [e, hLimit4 _ (Nat.cast_ne_zero.2 hnNonneg), hn, neg_zero, zpow_zero]

end AuxSection3

theorem lattice_eq_of_torsion_congruence {L : Type} [Field L] [NumberField L] (ι : L →+* ℂ)
    (w : HeightOneSpectrum (𝓞 L)) {p : ℕ} [Fact p.Prime] (τ : ℍ) (j : L)
    (hj : ι j = modularJ τ) (hValAux3 : 0 ≤ projectiveVanishingOrder w j) {Λ₁ Λ₂ : PeriodPair} {s₁ s₂ : Finset ℂ}
    (hs₁ : NonzeroLatticeCosetRepresentatives (periodPairOf τ) Λ₁ s₁) (hs₂ : NonzeroLatticeCosetRepresentatives (periodPairOf τ) Λ₂ s₂)
    (hw : projectiveVanishingOrder w ((6 * p * (s₁.card + 1) * (s₂.card + 1) : ℕ) : L) = 0)
    (hsize : 24 * (s₁.card + s₂.card + 2) < p ^ 2)
    (hNotDvd : Nat.Coprime p ((s₁.card + 1) * (s₂.card + 1)))
    (ξ : Fin 2 → Fin 3 → (Fin 2 → ZMod p) → L)
    (hMemTarget2 : ∀ k v, ι (ξ 0 k v) = latticeFrickeFunction k Λ₁ (torsionPoint p v τ))
    (hXi7 : ∀ k v, ι (ξ 1 k v) = latticeFrickeFunction k Λ₂ (torsionPoint p v τ))
    (hcong : ∀ k v, v ≠ 0 → w.valuation L (ξ 0 k v - ξ 1 k v) < 1) :
    Λ₁.lattice = Λ₂.lattice := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have : NeZero p := ⟨hp0⟩
  have hD : latticeDiscriminant τ = latticeDiscriminant2 (periodPairOf τ) := by
    simp only [latticeDiscriminant, latticeC4, latticeC6, latticeDiscriminant2]
    ring
  have hD0 : latticeDiscriminant2 (periodPairOf τ) ≠ 0 := hD ▸ latticeDisc_ne_zero τ
  obtain ⟨c, hcPair⟩ :=
    IsAlgClosed.exists_pow_nat_eq (latticeDiscriminant2 (periodPairOf τ))⁻¹ (by norm_num : 0 < 12)
  have hc : c ≠ 0 := by
    rintro rfl
    exact inv_ne_zero hD0 (by simpa using hcPair.symm)
  obtain ⟨M, hM, hGTwo2, hGThree, -⟩ := exists_rescaled_period_pair (periodPairOf τ) hc
  obtain ⟨firstLattice, hDeriv5, -, -, -⟩ := exists_rescaled_period_pair Λ₁ hc
  obtain ⟨secondLattice, hBetaPowLeLambda, -, -, -⟩ := exists_rescaled_period_pair Λ₂ hc
  have hFirstSum2 := cosetReps_scale hc hM hDeriv5 hs₁
  have hSecondAux11 := cosetReps_scale hc hM hBetaPowLeLambda hs₂
  have hcard : ∀ s : Finset ℂ, (s.image (c⁻¹ * ·)).card = s.card := fun s ↦
    Finset.card_image_of_injective _ (mul_right_injective₀ (inv_ne_zero hc))
  have hΔ : latticeDiscriminant2 M = 1 := by
    have e : latticeDiscriminant2 M = c ^ 12 * latticeDiscriminant2 (periodPairOf τ) := by
      simp only [latticeDiscriminant2, hGTwo2, hGThree]
      ring
    rw [e, hcPair, inv_mul_cancel₀ hD0]
  have hIndexJ : latticeJ τ = ι j := by rw [hj]; exact lattice_j_eq_modular_j τ
  have hgTwoCubeEq : M.g₂ ^ 3 * 1728 = ι j := by
    rw [← hIndexJ, latticeJ, hD, latticeC4, hGTwo2]
    have e : (c ^ 4 * (periodPairOf τ).g₂) ^ 3 = c ^ 12 * (periodPairOf τ).g₂ ^ 3 := by ring
    rw [e, hcPair]
    field_simp
    ring
  have hgThreeSqEq : 27 * M.g₃ ^ 2 * 1728 = ι j - 1728 := by
    have h := hΔ
    rw [latticeDiscriminant2] at h
    linear_combination (-1728) * h + hgTwoCubeEq
  have halg : ∀ x : L, IsAlgebraic ℚ (ι x) := fun x ↦
    (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).algHom ι.toRatAlgHom
  have hgTwoAlg : IsAlgebraic ℚ M.g₂ := by
    refine IsAlgebraic.of_pow (n := 3) (by norm_num) ?_
    have e : M.g₂ ^ 3 = ι (j / 1728) := by
      rw [map_div₀, map_ofNat, ← hgTwoCubeEq]
      field_simp
    rw [e]
    exact halg _
  have hgThreeAlg : IsAlgebraic ℚ M.g₃ := by
    refine IsAlgebraic.of_pow (n := 2) (by norm_num) ?_
    have e : M.g₃ ^ 2 = ι ((j - 1728) / (27 * 1728)) := by
      rw [map_div₀, map_sub, map_mul, map_ofNat, map_ofNat, ← hgThreeSqEq]
      field_simp
    rw [e]
    exact halg _
  obtain ⟨m, hValMul⟩ : ∃ m, m = p * (s₁.card + 1) * (s₂.card + 1) := ⟨_, rfl⟩
  have hm0 : 0 < m := by
    rw [hValMul]
    exact Nat.mul_pos (Nat.mul_pos (Nat.pos_of_ne_zero hp0) (Nat.succ_pos _)) (Nat.succ_pos _)
  obtain ⟨K, hK, v, hLimit4, hgTwoMem, hgThreeMem, hScaledK⟩ := exists_subfield_valuation_with_torsion ι w M hgTwoAlg hgThreeAlg hm0
  have hw' : ∀ x y : ℕ, x * y = 6 * p * (s₁.card + 1) * (s₂.card + 1) → y ≠ 0 →
      projectiveVanishingOrder w (x : L) = 0 := by
    intro x y hxy hy
    refine order_left_eq_zero_of_mul hy ?_
    rw [← Nat.cast_mul, hxy]
    exact hw
  have hVSpec3 : v 2 = 1 := by
    have h := natCast_valuation_eq_one hLimit4 (n := 2) (by norm_num)
      (hw' 2 (3 * m) (by rw [hValMul]; ring) (by omega))
    simpa using h
  have hVal : v 3 = 1 := by
    have h := natCast_valuation_eq_one hLimit4 (n := 3) (by norm_num)
      (hw' 3 (2 * m) (by rw [hValMul]; ring) (by omega))
    simpa using h
  have hvm : v (m : K) = 1 :=
    natCast_valuation_eq_one hLimit4 hm0.ne' (hw' m 6 (by rw [hValMul]; ring) (by norm_num))
  have hVal1728 : v (1728 : K) = 1 := by
    rw [show (1728 : K) = 2 ^ 6 * 3 ^ 3 by norm_num, map_mul, map_pow, map_pow, hVSpec3, hVal]
    norm_num
  have hVal27 : v (27 : K) = 1 := by
    rw [show (27 : K) = 3 ^ 3 by norm_num, map_pow, hVal]
    norm_num
  have hUpper6 : v ⟨ι j, hK j⟩ ≤ 1 := valuation_le_one_of_order_nonneg hLimit4 hValAux3
  have hv₂ : v ⟨M.g₂, hgTwoMem⟩ ≤ 1 := by
    have e : (⟨M.g₂, hgTwoMem⟩ : K) ^ 3 * 1728 = ⟨ι j, hK j⟩ :=
      Subtype.ext (by push_cast; exact hgTwoCubeEq)
    have h := congrArg v e
    rw [map_mul, map_pow, hVal1728, mul_one] at h
    exact (pow_le_one_iff_of_nonneg zero_le (by norm_num)).1 (h ▸ hUpper6)
  have hgThreeValLe : v ⟨M.g₃, hgThreeMem⟩ ≤ 1 := by
    have e : 27 * (⟨M.g₃, hgThreeMem⟩ : K) ^ 2 * 1728 = ⟨ι j, hK j⟩ - 1728 :=
      Subtype.ext (by push_cast; exact hgThreeSqEq)
    have h := congrArg v e
    rw [map_mul, map_mul, map_pow, hVal1728, hVal27, one_mul, mul_one] at h
    have hle : v (⟨ι j, hK j⟩ - 1728) ≤ 1 := (v.map_sub _ _).trans (max_le hUpper6 hVal1728.le)
    exact (pow_le_one_iff_of_nonneg zero_le (by norm_num)).1 (h ▸ hle)
  obtain ⟨f, hf⟩ : ∃ f : (Fin 2 → ZMod p) → ℂ, f = fun a ↦ c⁻¹ * torsionPoint p a τ := ⟨_, rfl⟩
  have hcf : ∀ a, c * f a = torsionPoint p a τ := fun a ↦ by
    rw [hf]
    exact mul_inv_cancel_left₀ hc _
  have hfinj : ∀ a b, f a - f b ∈ M.lattice → a = b := by
    intro a b h
    rw [hM, mul_sub, hcf, hcf] at h
    exact torsionPoint_injective_mod h
  obtain ⟨Z, hDataZ⟩ : ∃ Z : Finset ℂ, Z = (Finset.univ.filter (· ≠ (0 : Fin 2 → ZMod p))).image f :=
    ⟨_, rfl⟩
  have hZSpec12 : ∀ z ∈ Z, ∃ a, a ≠ 0 ∧ f a = z := by
    intro z hz
    rw [hDataZ] at hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hz
    exact ⟨a, (Finset.mem_filter.1 ha).2, rfl⟩
  have hCardEq18 : Z.card = p ^ 2 - 1 := by
    rw [hDataZ, Finset.card_image_of_injOn, Finset.filter_ne', Finset.card_erase_of_mem
      (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    intro a _ b _ hab
    exact hfinj a b (by rw [hab, sub_self]; exact M.lattice.zero_mem)
  have hSetAux3 : ∀ z ∈ Z, (m : ℂ) * z ∈ M.lattice := by
    intro z hz
    obtain ⟨a, -, rfl⟩ := hZSpec12 z hz
    rw [hM, mul_left_comm, hcf]
    have e : (m : ℂ) * torsionPoint p a τ =
        (((s₁.card + 1) * (s₂.card + 1) : ℕ) : ℂ) * ((p : ℂ) * torsionPoint p a τ) := by
      rw [hValMul]
      push_cast
      ring
    rw [e, ← nsmul_eq_mul]
    exact nsmul_mem (p_mul_torsionPoint_mem τ a) _
  have hZProp2 : ∀ z ∈ Z, ∀ z' ∈ Z, z - z' ∈ M.lattice → z = z' := by
    intro z hz z' hz' h
    obtain ⟨a, -, rfl⟩ := hZSpec12 z hz
    obtain ⟨b, -, rfl⟩ := hZSpec12 z' hz'
    rw [hfinj a b h]
  have hFirst2 : ∀ z ∈ Z, z ∉ firstLattice.lattice := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := hZSpec12 z hz
    rw [hDeriv5, hcf]
    exact torsionPoint_not_mem_lattice hs₁ (Nat.Coprime.coprime_dvd_right (dvd_mul_right _ _) hNotDvd) ha
  have hZNondeg3 : ∀ z ∈ Z, z ∉ secondLattice.lattice := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := hZSpec12 z hz
    rw [hBetaPowLeLambda, hcf]
    exact torsionPoint_not_mem_lattice hs₂ (Nat.Coprime.coprime_dvd_right (dvd_mul_left _ _) hNotDvd) ha
  have hZc : 12 * ((s₁.image (c⁻¹ * ·)).card + (s₂.image (c⁻¹ * ·)).card + 1) < Z.card := by
    have h := hsize
    rw [hCardEq18, hcard, hcard]
    generalize p ^ 2 = P at h ⊢
    omega
  have hXiEq3 : ∀ (k : Fin 3), ∀ z ∈ Z, ∀ (h₁ : latticeFrickeFunction k firstLattice z ∈ K)
      (h₂ : latticeFrickeFunction k secondLattice z ∈ K), v (⟨_, h₁⟩ - ⟨_, h₂⟩) < 1 := by
    intro k z hz h₁ h₂
    obtain ⟨a, ha, rfl⟩ := hZSpec12 z hz
    have e : (⟨_, h₁⟩ - ⟨_, h₂⟩ : K) = ⟨ι (ξ 0 k a - ξ 1 k a), hK _⟩ := by
      apply Subtype.ext
      show latticeFrickeFunction k firstLattice (f a) - latticeFrickeFunction k secondLattice (f a) = ι (ξ 0 k a - ξ 1 k a)
      rw [lattice_function_eq_of_homothety k hc hDeriv5, lattice_function_eq_of_homothety k hc hBetaPowLeLambda,
          hcf, ← hMemTarget2, ← hXi7, map_sub]
    rw [e]
    exact valuation_lt_one_of_lt hLimit4 (hcong k a ha)
  obtain ⟨k, _, a, c', d, e, l, he, hl, hTwoK, auxiliaryBlockCompatibility, ha, hcd, hUpperEstimate⟩ :=
    exists_reduced_isogeny_data M K v hVSpec3 hVal hgTwoMem hgThreeMem hv₂ hgThreeValLe hΔ hm0 hvm hScaledK hFirstSum2 hSecondAux11
      (by rw [hcard, hValMul]; exact ⟨p * (s₂.card + 1), by ring⟩)
      (by rw [hcard, hValMul]; exact ⟨p * (s₁.card + 1), by ring⟩) Z hSetAux3 hFirst2 hZNondeg3 hZProp2 hZc hXiEq3
  have heq := lattice_eq_of_power_identity hFirstSum2 hSecondAux11 he hl hTwoK auxiliaryBlockCompatibility ha hcd hUpperEstimate
  have h₁ : ∀ z, z ∈ Λ₁.lattice ↔ c⁻¹ * z ∈ firstLattice.lattice := fun z ↦ by
    rw [hDeriv5, mul_inv_cancel_left₀ hc]
  have h₂ : ∀ z, z ∈ Λ₂.lattice ↔ c⁻¹ * z ∈ secondLattice.lattice := fun z ↦ by
    rw [hBetaPowLeLambda, mul_inv_cancel_left₀ hc]
  ext z
  rw [h₁, h₂, heq]

end ArithmeticResults.DegreeTheory
