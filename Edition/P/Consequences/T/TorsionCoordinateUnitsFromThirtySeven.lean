/- Reading edition
Uses modular expansion hypotheses to establish integrality of normalized shifted torsion
coordinates and unit differences for distinct points modulo sign when p ≥ 37 and j is
integral away from 6p.
-/

module
public import P.Consequences.E.ExceptionalPrimesAndTorsionGaloisDataPart2
public import P.Consequences.F.FrickeFunctionStatementsDuplicate
public import P.Consequences.R.RamificationSumOverPrimesAbovePart2
public import P.Consequences.T.TorsionIntegralitySmallPrimeVariant
public import P.Consequences.P.PeriodLatticeRescalingIdentitiesPart2
public import P.Consequences.C.ConstantOrbitProductsOfWpRatiosPart2

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical WithZero

section NumberFieldBounds5

private lemma eq_one_of_mul_eq_one_of_le_one5 {a b : ℤᵐ⁰} (ha : a ≤ 1) (hb : b ≤ 1) (h : a * b = 1) :
    a = 1 := by
  refine le_antisymm ha (not_lt.1 fun hlt => ?_)
  exact (mul_lt_one_of_lt_of_le hlt hb).ne h

variable {K : Type*} [Field K] (V : Valuation K ℤᵐ⁰)

private lemma valuation_twelfth_le_of_fricke_bounds {c₄ c₆ Δ X : K} (hΔ : Δ ≠ 0) (h1728 : V 1728 = 1)
    (hrel : 1728 * Δ = c₄ ^ 3 - c₆ ^ 2) (h₁ : V (c₄ ^ 2 * X ^ 2 / Δ) ≤ 1)
    (h₂ : V (c₆ * X ^ 3 / Δ) ≤ 1) : V (X ^ 12 / Δ ^ 2) ≤ 1 := by
  have hd : V Δ ≠ 0 := (Valuation.ne_zero_iff V).2 hΔ
  have key : ∀ y : K, V (y / Δ) ≤ 1 → V y ≤ V Δ := fun y hy =>
    calc V y = V (y / Δ) * V Δ := by rw [← map_mul, div_mul_cancel₀ _ hΔ]
      _ ≤ 1 * V Δ := mul_le_mul_left hy _
      _ = V Δ := one_mul _
  have k₁ := key _ h₁
  have k₂ := key _ h₂
  simp only [map_mul, map_pow] at k₁ k₂
  have hmax : V Δ ≤ max (V c₄ ^ 3) (V c₆ ^ 2) := by
    have h := V.map_sub (c₄ ^ 3) (c₆ ^ 2)
    rwa [← hrel, map_mul, h1728, one_mul, map_pow, map_pow] at h
  set d := V Δ with hdDef
  set x := V X with hxDef3
  have hDistLe5 : d ^ 2 ≠ 0 := pow_ne_zero _ hd
  have h6 : x ^ 6 ≤ d := by
    suffices hs : d ^ 2 * x ^ 6 ≤ d ^ 2 * d by
      calc x ^ 6 = (d ^ 2)⁻¹ * (d ^ 2 * x ^ 6) := by rw [inv_mul_cancel_left₀ hDistLe5]
        _ ≤ (d ^ 2)⁻¹ * (d ^ 2 * d) := mul_le_mul_right hs _
        _ = d := by rw [inv_mul_cancel_left₀ hDistLe5]
    rcases le_max_iff.1 hmax with h | h
    · calc d ^ 2 * x ^ 6 ≤ (V c₄ ^ 3) ^ 2 * x ^ 6 :=
            mul_le_mul_left (pow_le_pow_left₀ zero_le h 2) _
        _ = (V c₄ ^ 2 * x ^ 2) ^ 3 := by rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
        _ ≤ d ^ 3 := pow_le_pow_left₀ zero_le k₁ 3
        _ = d ^ 2 * d := pow_succ _ _
    · calc d ^ 2 * x ^ 6 = d * (d * x ^ 6) := by rw [pow_two, mul_assoc]
        _ ≤ d * (V c₆ ^ 2 * x ^ 6) := mul_le_mul_right (mul_le_mul_left h _) _
        _ = d * (V c₆ * x ^ 3) ^ 2 := by rw [mul_pow, ← pow_mul]
        _ ≤ d * d ^ 2 := mul_le_mul_right (pow_le_pow_left₀ zero_le k₂ 2) _
        _ = d ^ 2 * d := mul_comm _ _
  rw [map_div₀, map_pow, map_pow, div_eq_mul_inv, ← hxDef3, ← hdDef]
  calc x ^ 12 * (d ^ 2)⁻¹ = (x ^ 6) ^ 2 * (d ^ 2)⁻¹ := by rw [← pow_mul]
    _ ≤ d ^ 2 * (d ^ 2)⁻¹ := mul_le_mul_left (pow_le_pow_left₀ zero_le h6 2) _
    _ = 1 := mul_inv_cancel₀ hDistLe5

private lemma valuation_sub_twelfth_le_one {A B D : K} (hA : V (A ^ 12 / D ^ 2) ≤ 1)
    (hB : V (B ^ 12 / D ^ 2) ≤ 1) : V ((A - B) ^ 12 / D ^ 2) ≤ 1 := by
  simp only [map_div₀, map_pow] at hA hB ⊢
  simp only [div_eq_mul_inv] at hA hB ⊢
  rcases le_max_iff.1 (V.map_sub A B) with h | h
  · exact (mul_le_mul_left (pow_le_pow_left₀ zero_le h 12) _).trans hA
  · exact (mul_le_mul_left (pow_le_pow_left₀ zero_le h 12) _).trans hB

end NumberFieldBounds5

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

private lemma valuation_p_and_1728_eq_one {p : ℕ} [Fact p.Prime] {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : LiesAbovePrime2 w v) (hvSix : projectiveVanishingOrder v (6 * p : F) = 0) :
    w.valuation L (p : L) = 1 ∧ w.valuation L (1728 : L) = 1 := by
  have hp0 : (6 * p : F) ≠ 0 :=
    mul_ne_zero (by norm_num) (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have h := vanishing_order_algebraMap_eq_mul_ramification hwv (6 * p : F)
  rw [hvSix, mul_zero] at h
  have hNonzero : w.valuation L (algebraMap F L (6 * p : F)) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hp0)
  have hlog : WithZero.log (w.valuation L (algebraMap F L (6 * p : F))) = 0 := by
    unfold projectiveVanishingOrder at h
    omega
  have h1 : w.valuation L (algebraMap F L (6 * p : F)) = 1 := by
    rw [← WithZero.exp_log hNonzero, hlog]
    rfl
  rw [map_mul, map_ofNat, map_natCast, map_mul] at h1
  have hn : ∀ n : ℕ, w.valuation L (n : L) ≤ 1 := fun n => by
    simpa using w.valuation_le_one (n : 𝓞 L)
  have hValSixLe2 : w.valuation L (6 : L) ≤ 1 := by exact_mod_cast hn 6
  have h6 : w.valuation L (6 : L) = 1 := eq_one_of_mul_eq_one_of_le_one5 hValSixLe2 (hn p) h1
  have hp : w.valuation L (p : L) = 1 :=
    eq_one_of_mul_eq_one_of_le_one5 (hn p) hValSixLe2 (by rw [mul_comm]; exact h1)
  have h23 : w.valuation L (2 : L) * w.valuation L (3 : L) = 1 := by
    rw [← map_mul, show (2 : L) * 3 = 6 by norm_num, h6]
  have h2 : w.valuation L (2 : L) = 1 :=
    eq_one_of_mul_eq_one_of_le_one5 (by exact_mod_cast hn 2) (by exact_mod_cast hn 3) h23
  refine ⟨hp, ?_⟩
  rw [show (1728 : L) = 6 ^ 3 * 2 ^ 3 by norm_num, map_mul, map_pow, map_pow, h6, h2, one_pow,
    one_mul]

private lemma period_pair_omega_two_ne_zero (Λ : PeriodPair) : Λ.ω₂ ≠ 0 := by
  simpa using Λ.indep.ne_zero 1

private lemma mem_scaled_period_lattice_iff {Λ : PeriodPair} {τ : ℍ} (hτ : (τ : ℂ) = Λ.ω₁ / Λ.ω₂) (z : ℂ) :
    z ∈ (periodPairOf τ).lattice ↔ Λ.ω₂ * z ∈ Λ.lattice := by
  have hc := period_pair_omega_two_ne_zero Λ
  simp only [PeriodPair.mem_lattice, periodPairOf, hτ]
  constructor
  · rintro ⟨m, n, rfl⟩
    exact ⟨n, m, by field_simp; ring⟩
  · rintro ⟨m, n, h⟩
    refine ⟨n, m, mul_left_cancel₀ hc ?_⟩
    rw [← h]
    field_simp
    ring

private lemma map_x_difference_eq_wp_ratio {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime]
    {ι : L →+* ℂ} {ζ : L} (P : CompatibleTorsionBasis F L W p ι ζ) {a b : Fin 2 → ZMod p} (ha : a ≠ 0)
    (hb : b ≠ 0) :
    ι (((P.e a).xRep 0 - (P.e b).xRep 0) ^ 12 / algebraMap F L W.Δ ^ 2) =
      wpDifferenceRatio p a b P.τ := by
  obtain ⟨Λ, ⟨hg₂, hg₃⟩, hτ, hx⟩ := P.lattice
  have hc := period_pair_omega_two_ne_zero Λ
  obtain ⟨hScale9, hG₂, hOneLeG⟩ :=
    weierstrass_rescaling_identities Λ (periodPairOf P.τ) Λ.ω₂ hc (mem_scaled_period_lattice_iff hτ)
  rw [WeierstrassCurve.map_c₄, RingHom.comp_apply] at hg₂
  rw [WeierstrassCurve.map_c₆, RingHom.comp_apply] at hg₃
  have hrel := congrArg (fun t => ι (algebraMap F L t)) W.c_relation
  simp only [map_mul, map_sub, map_pow, map_ofNat] at hrel
  have hD : ι (algebraMap F L W.Δ) ≠ 0 := (map_ne_zero ι).2 ((map_ne_zero _).2 hΔ)
  have hDeltaAux : latticeDiscriminant P.τ = Λ.ω₂ ^ 12 * ι (algebraMap F L W.Δ) := by
    rw [latticeDiscriminant, latticeC4, latticeC6, hG₂, hOneLeG, hg₂, hg₃]
    linear_combination (-Λ.ω₂ ^ 12 / 1728) * hrel
  have hX : ∀ c : Fin 2 → ZMod p, c ≠ 0 →
      torsionWeierstrassP p c P.τ = Λ.ω₂ ^ 2 * (ι ((P.e c).xRep 0) + ι (algebraMap F L W.b₂) / 12) := by
    intro c hc0
    rw [torsionWeierstrassP, hScale9, hx c hc0, torsionPoint]
    congr 2
    rw [sub_add_cancel]
    congr 1
    rw [hτ]
    field_simp
  rw [wpDifferenceRatio, hX a ha, hX b hb, hDeltaAux, map_div₀, map_pow, map_pow, map_sub]
  field_simp
  ring

private lemma exists_integral_cyclotomic_lift2 {p : ℕ} [Fact p.Prime] {ι : L →+* ℂ} {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) (w : HeightOneSpectrum (𝓞 L)) {y : ℂ} (hy : y ∈ cyclotomicIntegers p) :
    ∃ y' : L, ι y' = y ∧ w.valuation L y' ≤ 1 := by
  have hle : cyclotomicIntegers p ≤ (w.valuation L).integer.map ι := by
    unfold cyclotomicIntegers
    refine Subring.closure_le.2 (Set.singleton_subset_iff.2 ?_)
    have hι := hζ.map_of_injective ι.injective
    have hPowBound8 : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1 := by
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
        AddChar.map_zero_eq_one]
    obtain ⟨i, -, hi⟩ := hι.eq_pow_of_pow_eq_one hPowBound8
    refine ⟨ζ ^ i, ?_, by rw [map_pow, hi]⟩
    change w.valuation L (ζ ^ i) ≤ 1
    rw [map_pow]
    refine pow_le_one' (not_lt.1 fun h => ?_) _
    have h1 := one_lt_pow' h (Fact.out : p.Prime).ne_zero
    rw [← map_pow, hζ.pow_eq_one, map_one] at h1
    exact lt_irrefl _ h1
  obtain ⟨y', hy', rfl⟩ := Subring.mem_map.1 (hle hy)
  exact ⟨y', rfl, hy'⟩

variable [FiniteDimensional F L] [IsGalois F L]

theorem valuation_normalized_torsion_x_le_one
    (hW8 : frickeInvariance) (hWBound : frickeIntegralExpansion) (hWAux4 : frickeRelations) (hScale : wpDifferenceUnits)
    (hTranslate2 : orbitPolynomialIntegral) (hHoms : matrixAgreementRigidity) (hGen4 : jSurjectiveOrbits) (hIndexJ : latticeJEqJ)
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime] (hp : 37 ≤ p) {ι : L →+* ℂ} {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) (P : CompatibleTorsionBasis F L W p ι ζ) {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : LiesAbovePrime2 w v) (hvSix : projectiveVanishingOrder v (6 * p : F) = 0)
    (hj : 0 ≤ projectiveVanishingOrder v (jInv2 W)) (a : Fin 2 → ZMod p) (ha : a ≠ 0) :
    w.valuation L (((P.e a).xRep 0 + algebraMap F L W.b₂ / 12) ^ 12 / algebraMap F L W.Δ ^ 2) ≤ 1 := by
  have h₁ : w.valuation L (algebraMap F L W.c₄ ^ 2 * ((P.e a).xRep 0 + algebraMap F L W.b₂ / 12) ^ 2 /
      algebraMap F L W.Δ) ≤ 1 :=
    valuation_fricke_value_le_one2 hW8 hWBound hWAux4 hScale hTranslate2 hHoms hGen4 hIndexJ hΔ hp hζ P hwv hvSix hj 1 ha
  have h₂ : w.valuation L (algebraMap F L W.c₆ * ((P.e a).xRep 0 + algebraMap F L W.b₂ / 12) ^ 3 /
      algebraMap F L W.Δ) ≤ 1 :=
    valuation_fricke_value_le_one2 hW8 hWBound hWAux4 hScale hTranslate2 hHoms hGen4 hIndexJ hΔ hp hζ P hwv hvSix hj 2 ha
  have hrel : (1728 : L) * algebraMap F L W.Δ = algebraMap F L W.c₄ ^ 3 - algebraMap F L W.c₆ ^ 2 := by
    have h := congrArg (algebraMap F L) W.c_relation
    simpa only [map_mul, map_sub, map_pow, map_ofNat] using h
  exact valuation_twelfth_le_of_fricke_bounds _ ((map_ne_zero _).2 hΔ)
    (valuation_p_and_1728_eq_one hwv hvSix).2 hrel h₁ h₂

theorem valuation_normalized_x_difference_eq_one
    (hW8 : frickeInvariance) (hWBound : frickeIntegralExpansion) (hWAux4 : frickeRelations) (hScale : wpDifferenceUnits)
    (hTranslate2 : orbitPolynomialIntegral) (hHoms : matrixAgreementRigidity) (hGen4 : jSurjectiveOrbits) (hIndexJ : latticeJEqJ)
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime] (hp : 37 ≤ p) {ι : L →+* ℂ} {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) (P : CompatibleTorsionBasis F L W p ι ζ) {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : LiesAbovePrime2 w v) (hvSix : projectiveVanishingOrder v (6 * p : F) = 0)
    (hj : 0 ≤ projectiveVanishingOrder v (jInv2 W)) (a b : Fin 2 → ZMod p) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (hab' : a ≠ -b) :
    w.valuation L (((P.e a).xRep 0 - (P.e b).xRep 0) ^ 12 / algebraMap F L W.Δ ^ 2) = 1 := by
  have hvAux6 := (valuation_p_and_1728_eq_one hwv hvSix).1
  let U : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) → L := fun x =>
    ((P.e x.1).xRep 0 - (P.e x.2).xRep 0) ^ 12 / algebraMap F L W.Δ ^ 2
  have hint : ∀ x : (Fin 2 → ZMod p) × (Fin 2 → ZMod p), x.1 ≠ 0 → x.2 ≠ 0 →
      w.valuation L (U x) ≤ 1 := by
    intro x h₁ h₂
    have hsub : (P.e x.1).xRep 0 - (P.e x.2).xRep 0 =
        ((P.e x.1).xRep 0 + algebraMap F L W.b₂ / 12) -
          ((P.e x.2).xRep 0 + algebraMap F L W.b₂ / 12) := by ring
    simp only [U]
    rw [hsub]
    exact valuation_sub_twelfth_le_one _
      (valuation_normalized_torsion_x_le_one hW8 hWBound hWAux4 hScale hTranslate2 hHoms hGen4 hIndexJ hΔ hp hζ P hwv hvSix hj _ h₁)
      (valuation_normalized_torsion_x_le_one hW8 hWBound hWAux4 hScale hTranslate2 hHoms hGen4 hIndexJ hΔ hp hζ P hwv hvSix hj _ h₂)
  obtain ⟨s, k, m, c, y, has_transfer, hk, hs, -, hy, hCoeff3, hProdBound⟩ :=
    wp_ratio_orbit_product_constant hTranslate2 hGen4 p a b ha hb hab hab'
  obtain ⟨y', hMapY4, hyPrimeSpec3⟩ := exists_integral_cyclotomic_lift2 hζ w hy
  set u : L := (∏ x ∈ s, (p : L) ^ 24 * U x) ^ k with hu
  have hIotaU2 : ι u = c := by
    rw [← hProdBound P.τ, hu, map_pow, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun x hx => ?_
    rw [map_mul, map_pow, map_natCast]
    exact congrArg _ (map_x_difference_eq_wp_ratio hΔ P (hs x hx).1 (hs x hx).2.1)
  have huy : u * y' = (p : L) ^ m :=
    ι.injective (by rw [map_mul, hIotaU2, hMapY4, hCoeff3, map_pow, map_natCast])
  have hControl4 : 1 ≤ w.valuation L u := by
    refine not_lt.1 fun hlt => ?_
    have h := congrArg (w.valuation L) huy
    rw [map_mul, map_pow (w.valuation L) (p : L) m, hvAux6, one_pow] at h
    exact (mul_lt_one_of_lt_of_le hlt hyPrimeSpec3).ne h
  have hvu : w.valuation L u = (∏ x ∈ s, w.valuation L (U x)) ^ k := by
    rw [hu, map_pow, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [map_mul, map_pow, hvAux6, one_pow, one_mul]
  show w.valuation L (U (a, b)) = 1
  refine le_antisymm (hint (a, b) ha hb) (not_lt.1 fun hlt => ?_)
  have hlt' : ∏ x ∈ s, w.valuation L (U x) < 1 := by
    rw [← Finset.mul_prod_erase s _ has_transfer]
    refine mul_lt_one_of_lt_of_le hlt (Finset.prod_le_one fun x hx => ?_)
    have hxs := hs x (Finset.mem_of_mem_erase hx)
    exact hint x hxs.1 hxs.2.1
  have h := pow_lt_one₀ zero_le hlt' hk.ne'
  rw [← hvu] at h
  exact absurd hControl4 (not_le.2 h)

end ArithmeticResults
