/- Reading edition
Combines valuation estimates and local interpolation hypotheses to construct rational
polynomials of bounded height that separate points or distinguish orbits at several
primes.
-/

module
public import P.Arithmetic.L.LocalFrameReductionStatements
public import P.Arithmetic.C.CoefficientOrdersControlEvaluations
public import P.Arithmetic.S.SimultaneousValuationAvoidance
public import P.Arithmetic.U.UnitDisplacementOfOrbitCoefficients

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.UniformSelection.Loc
open Polynomial NumberField IsDedekindDomain ArithmeticCore.UniformSelection.Core

section Val
variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]

theorem le_of_mul_le_mul_right_ne_zero4 {a b c : Γ} (hc : c ≠ 0) (h : a * c ≤ b * c) : a ≤ b := by
  have := mul_le_mul' h (le_refl c⁻¹)
  rwa [mul_inv_cancel_right₀ hc, mul_inv_cancel_right₀ hc] at this

theorem zpow_antitone_of_le_one {u : Γ} (hu0 : u ≠ 0) (hu1 : u ≤ 1) {m n : ℤ} (h : m ≤ n) :
    u ^ n ≤ u ^ m := by
  have hk : n = m + ((n - m).toNat : ℤ) := by omega
  rw [hk, zpow_add₀ hu0, zpow_natCast]
  calc u ^ m * u ^ (n - m).toNat ≤ u ^ m * 1 := mul_le_mul' le_rfl (pow_le_one' hu1 _)
    _ = u ^ m := mul_one _

theorem zpow_strict_antitone_of_lt_one {u : Γ} (hu0 : u ≠ 0) (hu1 : u < 1) {m n : ℤ} (h : m < n) :
    u ^ n < u ^ m := by
  have hk : n = (m + 1) + ((n - m - 1).toNat : ℤ) := by omega
  have h1 : u ^ n ≤ u ^ (m + 1) := zpow_antitone_of_le_one hu0 hu1.le (by omega)
  refine lt_of_le_of_lt h1 ?_
  rw [zpow_add₀ hu0, zpow_one]
  by_contra hc
  push_neg at hc
  have : (1 : Γ) * u ^ m ≤ u * u ^ m := by rw [mul_comm u]; simpa using hc
  exact absurd (le_of_mul_le_mul_right_ne_zero4 (zpow_ne_zero m hu0) this) (not_le.2 hu1)

theorem valuation_add_eq_left_of_lt2 {R : Type*} [Ring R] (v : Valuation R Γ) {x y : R} (h : v y < v x) :
    v (x + y) = v x := by
  apply le_antisymm (v.map_add_le le_rfl h.le)
  by_contra hc
  push_neg at hc
  have : v x ≤ max (v (x + y)) (v y) := by
    have e : x = x + y - y := by abel
    calc v x = v (x + y - y) := by rw [← e]
      _ ≤ max (v (x + y)) (v y) := v.map_sub _ _
  rcases le_max_iff.1 this with h' | h'
  · exact absurd h' (not_le.2 hc)
  · exact absurd h' (not_le.2 h)
end Val

variable {L : Type} [Field L] [NumberField L]

theorem valuation_prime_ne_zero_of_over {w : pairConsistencyIndicator L} {q : ℕ} (hq : Over w q) : w.valuation L (q : L) ≠ 0 :=
  (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 hq.1.ne_zero)

theorem valuation_lt_one_of_over {w : pairConsistencyIndicator L} {q : ℕ} (hq : Over w q) : w.valuation L (q : L) < 1 := by
  rw [← map_natCast (algebraMap (𝓞 L) L) q]
  exact (HeightOneSpectrum.valuation_lt_one_iff_mem w _).2 hq.2

theorem valuation_at_most_pow_iff {w : pairConsistencyIndicator L} {q : ℕ} {N : ℤ} {y : L} : ValuationAtMostPow w q N y ↔ w.valuation L y ≤ w.valuation L (q : L) ^ N := by
  unfold ValuationAtMostPow
  rw [map_zpow₀]

theorem ValuationAtMostPow.mul {w : pairConsistencyIndicator L} {q : ℕ} {N M : ℤ} {x y : L} (hq : Over w q) (hx : ValuationAtMostPow w q N x) (hy : ValuationAtMostPow w q M y) :
    ValuationAtMostPow w q (N + M) (x * y) := by
  rw [valuation_at_most_pow_iff] at *
  rw [map_mul, zpow_add₀ (valuation_prime_ne_zero_of_over hq)]
  exact mul_le_mul' hx hy

theorem ValuationAtMostPow.add {w : pairConsistencyIndicator L} {q : ℕ} {N : ℤ} {x y : L} (hx : ValuationAtMostPow w q N x) (hy : ValuationAtMostPow w q N y) :
    ValuationAtMostPow w q N (x + y) := by
  rw [valuation_at_most_pow_iff] at *
  exact (w.valuation L).map_add_le hx hy

theorem ValuationAtMostPow.neg2 {w : pairConsistencyIndicator L} {q : ℕ} {N : ℤ} {x : L} (hx : ValuationAtMostPow w q N x) : ValuationAtMostPow w q N (-x) := by
  rw [valuation_at_most_pow_iff] at *
  rwa [Valuation.map_neg]

theorem ValuationAtMostPow.sub2 {w : pairConsistencyIndicator L} {q : ℕ} {N : ℤ} {x y : L} (hx : ValuationAtMostPow w q N x) (hy : ValuationAtMostPow w q N y) :
    ValuationAtMostPow w q N (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg2

theorem ValuationAtMostPow.mono {w : pairConsistencyIndicator L} {q : ℕ} {N M : ℤ} {x : L} (hq : Over w q) (h : M ≤ N) (hx : ValuationAtMostPow w q N x) :
    ValuationAtMostPow w q M x := by
  rw [valuation_at_most_pow_iff] at *
  exact hx.trans (zpow_antitone_of_le_one (valuation_prime_ne_zero_of_over hq) (valuation_lt_one_of_over hq).le h)

theorem ValuationAtMostPow.sum2 {w : pairConsistencyIndicator L} {q : ℕ} {N : ℤ} {ι : Type*} (s : Finset ι) (f : ι → L) (h : ∀ i ∈ s, ValuationAtMostPow w q N (f i)) :
    ValuationAtMostPow w q N (∑ i ∈ s, f i) := by
  rw [valuation_at_most_pow_iff]
  exact (w.valuation L).map_sum_le fun i hi => valuation_at_most_pow_iff.1 (h i hi)

theorem zero_satisfies_valuation_bound {w : pairConsistencyIndicator L} {q : ℕ} (N : ℤ) : ValuationAtMostPow w q N 0 := by
  rw [valuation_at_most_pow_iff, Valuation.map_zero]
  exact zero_le'

theorem valuation_at_most_pow_zero_iff {w : pairConsistencyIndicator L} {q : ℕ} {y : L} : ValuationAtMostPow w q 0 y ↔ w.valuation L y ≤ 1 := by
  rw [valuation_at_most_pow_iff, zpow_zero]

theorem ValuationAtMostPow.map {w : pairConsistencyIndicator L} {q : ℕ} {N : ℤ} {γ : L ≃ₐ[ℚ] L} (hγ : CancelsOnSteps w γ) {y : L} :
    ValuationAtMostPow w q N (γ y) ↔ ValuationAtMostPow w q N y := by
  rw [valuation_at_most_pow_iff, valuation_at_most_pow_iff, hγ]

theorem valuation_add_eq_of_exponent_gap {w : pairConsistencyIndicator L} {q : ℕ} (hq : Over w q) {M N : ℤ} (hMN : M < N) {x y : L}
    (hx : w.valuation L (q : L) ^ M ≤ w.valuation L x) (hy : ValuationAtMostPow w q N y) :
    w.valuation L (x + y) = w.valuation L x :=
  valuation_add_eq_left_of_lt2 _ ((valuation_at_most_pow_iff.1 hy).trans_lt
    ((zpow_strict_antitone_of_lt_one (valuation_prime_ne_zero_of_over hq) (valuation_lt_one_of_over hq) hMN).trans_le hx))

theorem valuation_le_zpow_floor_order {w : pairConsistencyIndicator L} {q : ℕ} (hq : Over w q) {y : L} (hy : y ≠ 0) :
    w.valuation L y ≤ w.valuation L (q : L) ^ ⌊normalizedValue2 w q y⌋ := by
  set u := w.valuation L (q : L)
  have hu0 : u ≠ 0 := valuation_prime_ne_zero_of_over hq
  have hy0 : w.valuation L y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  have hLogBound28 : WithZero.log u < 0 := by
    have := valuation_lt_one_of_over hq
    rw [← WithZero.log_one]
    exact (WithZero.log_lt_log hu0 one_ne_zero).2 this
  have hValPos10 : (0 : ℝ) < (ord2 w (q : L) : ℝ) := by
    unfold ord2
    exact_mod_cast neg_pos.2 hLogBound28
  have hfl : (⌊normalizedValue2 w q y⌋ : ℝ) * (ord2 w (q : L) : ℝ) ≤ (ord2 w y : ℝ) := by
    have := Int.floor_le (normalizedValue2 w q y)
    unfold normalizedValue2 at this
    exact (le_div_iff₀ hValPos10).1 this
  have hint : ⌊normalizedValue2 w q y⌋ * ord2 w (q : L) ≤ ord2 w y := by exact_mod_cast hfl
  unfold ord2 at hint
  rw [← WithZero.log_le_log hy0 (zpow_ne_zero _ hu0), WithZero.log_zpow, smul_eq_mul]
  have h2 : ⌊normalizedValue2 w q y⌋ * -(WithZero.log u) ≤ -(WithZero.log (w.valuation L y)) := hint
  linarith

theorem aeval_rat_alg_equiv (γ : L ≃ₐ[ℚ] L) (x : L) (P : ℚ[X]) : aeval (γ x) P = γ (aeval x P) := by
  simpa using Polynomial.aeval_algHom_apply (γ : L →ₐ[ℚ] L) x P

theorem alg_equiv_div_rat_cast (γ : L ≃ₐ[ℚ] L) (x : L) (D : ℚ) : γ (x / (D : L)) = γ x / (D : L) := by
  rw [map_div₀, map_ratCast]

theorem alg_equiv_maps_root_to_root {ι : Type} [Fintype ι] (P : ℚ[X]) (ρ : ι → L)
    (hP : P.map (algebraMap ℚ L) = ∏ i, (X - C (ρ i))) (γ : L ≃ₐ[ℚ] L) (i : ι) : ∃ j, γ (ρ i) = ρ j := by
  have h0 : ∀ x : L, aeval x P = ∏ j, (x - ρ j) := by
    intro x
    rw [aeval_def, ← eval_map, hP, eval_prod]
    simp
  have hz : aeval (γ (ρ i)) P = 0 := by
    rw [aeval_rat_alg_equiv, h0 (ρ i), Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _), map_zero]
  rw [h0] at hz
  obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.1 hz
  exact ⟨j, sub_eq_zero.1 hj⟩

section SplittingData
variable {η ζ A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)] {𝒞 : LocalPolynomialData ℚ η ζ}
  (S : 𝒞.SplittingData (algebraMap ℚ L) A E)

def LocalPolynomialData.SplittingData.thetaFiber (a₀ : A) : EquivariantFamilyData L A :=
  ⟨S.Θ, S.inj.1, fun γ a => alg_equiv_maps_root_to_root _ _ S.exists_iterated_contraction.1 γ a, a₀⟩

def LocalPolynomialData.SplittingData.coordinateFiber (i : ζ) (σ₀ : E i) : EquivariantFamilyData L (E i) :=
  ⟨S.ρ i, S.inj.2 i, fun γ σ => alg_equiv_maps_root_to_root _ _ (S.exists_iterated_contraction.2 i) γ σ, σ₀⟩

theorem LocalPolynomialData.SplittingData.coordinate_root_eq_aeval (i : ζ) (a : A) : S.ρ i (S.s i a) = aeval (S.Θ a) (𝒞.exceptionRateNNReal i) := by
  rw [← S.exceptionRateNNReal i a, aeval_def]

theorem LocalPolynomialData.SplittingData.coordinate_root_eq_conjugate {γ : L ≃ₐ[ℚ] L} {a₀ a : A} (h : γ (S.Θ a₀) = S.Θ a) (i : ζ) :
    S.ρ i (S.s i a) = γ (S.ρ i (S.s i a₀)) := by
  rw [S.coordinate_root_eq_aeval, S.coordinate_root_eq_aeval, ← h, aeval_rat_alg_equiv]

theorem LocalPolynomialData.SplittingData.coordinate_map_preserves_orbit {w : pairConsistencyIndicator L} {a₀ a : A} (h : (S.thetaFiber a₀).ControlledApprox w a) (i : ζ) :
    (S.coordinateFiber i (S.s i a₀)).ControlledApprox w (S.s i a) := by
  obtain ⟨γ, hγ, hΘ⟩ := h
  exact ⟨γ, hγ, (S.coordinate_root_eq_conjugate hΘ i).symm⟩
end SplittingData

theorem valuation_mul_le_one_of_clear_denom (w : pairConsistencyIndicator L) {E X c d : L} (hc : c ≠ 0) (h : X * c = d)
    (hle : w.valuation L E * w.valuation L d ≤ w.valuation L c) : w.valuation L (E * X) ≤ 1 := by
  have hc0 : w.valuation L c ≠ 0 := (Valuation.ne_zero_iff _).2 hc
  apply le_of_mul_le_mul_right_ne_zero4 hc0
  rw [one_mul, ← map_mul, mul_assoc, h, map_mul]
  exact hle

theorem zpow_card_le_valuation_prod (w : pairConsistencyIndicator L) {κ : Type*} (s : Finset κ) (f : κ → L) (u : WithZero (Multiplicative ℤ))
    (K : ℤ) (h : ∀ i ∈ s, u ^ K ≤ w.valuation L (f i)) : u ^ (K * s.card) ≤ w.valuation L (∏ i ∈ s, f i) := by
  rw [map_prod, zpow_mul, zpow_natCast, ← Finset.prod_const]
  exact Finset.prod_le_prod' h

theorem ValuationAtMostPow.pow_sub_one {w : pairConsistencyIndicator L} {q : ℕ} (hq : Over w q) {N : ℤ} {x : L} (hx : ValuationAtMostPow w q 0 x) (h : ValuationAtMostPow w q N (x - 1))
    (k : ℕ) : ValuationAtMostPow w q N (x ^ k - 1) := by
  rw [← geom_sum_mul, mul_comm]
  have hs : ValuationAtMostPow w q 0 (∑ i ∈ Finset.range k, x ^ i) := by
    apply ValuationAtMostPow.sum2
    intro i _
    rw [valuation_at_most_pow_zero_iff] at *
    rw [map_pow]
    exact pow_le_one' hx i
  simpa using h.mul hq hs

theorem exponent_le_floor_order {w : pairConsistencyIndicator L} {q : ℕ} (hq : Over w q) {N : ℤ} {y : L} (hy : y ≠ 0) (h : ValuationAtMostPow w q N y) :
    N ≤ ⌊normalizedValue2 w q y⌋ := by
  rw [valuation_at_most_pow_iff] at h
  have hu0 : w.valuation L (q : L) ≠ 0 := valuation_prime_ne_zero_of_over hq
  have hy0 : w.valuation L y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  have hLogBound28 : WithZero.log (w.valuation L (q : L)) < 0 := by
    rw [← WithZero.log_one]
    exact (WithZero.log_lt_log hu0 one_ne_zero).2 (valuation_lt_one_of_over hq)
  have hValPos10 : (0 : ℝ) < (ord2 w (q : L) : ℝ) := by
    unfold ord2
    exact_mod_cast neg_pos.2 hLogBound28
  rw [← WithZero.log_le_log hy0 (zpow_ne_zero _ hu0), WithZero.log_zpow, smul_eq_mul] at h
  have hint : N * ord2 w (q : L) ≤ ord2 w y := by
    unfold ord2
    linarith
  apply Int.le_floor.2
  unfold normalizedValue2
  rw [le_div_iff₀ hValPos10]
  exact_mod_cast hint

theorem LocalFrame.valuation_le_one_of_mem {η ζ A : Type} {E : ζ → Type} [Fintype η] [Fintype ζ] [Fintype A] [∀ i, Fintype (E i)]
    [∀ i, DecidableEq (E i)] (T : LocalFrame L η ζ A E) (w : pairConsistencyIndicator L)
    (hProd : ∀ i σ, w.valuation L (T.exceptionRateNNReal i σ) ≤ 1) (hScaleEstimate13 : ∀ i σ, w.valuation L (T.ep' i σ) ≤ 1)
    (hz : ∀ i σ, w.valuation L (T.ep' i σ * T.z i σ) ≤ 1) (hYY : ∀ j a, w.valuation L (T.auxCoord2 j a) ≤ 1)
    (hNormV : w.valuation L T.binaryEncode ≤ 1) : ∀ t ∈ T.forms2, w.valuation L t ≤ 1 := by
  have hCoeffBound27 : ∀ (i : ζ) (c : E i → L), (∀ σ, w.valuation L (c σ) ≤ 1) →
      ∀ k, w.valuation L ((T.interpolationNumerator i c).coeff k) ≤ 1 := by
    intro i c hc k
    unfold LocalFrame.interpolationNumerator
    rw [finset_sum_coeff]
    apply (w.valuation L).map_sum_le
    intro σ _
    rw [coeff_C_mul, map_mul]
    exact mul_le_one' (hc σ) (valuation_coeff_prod_X_sub_C_le_one (w.valuation L) _ _ (fun σ' => hProd i σ') k)
  rintro t (rfl | ⟨i, k, rfl | rfl | rfl⟩ | ⟨j, k, rfl⟩ | ⟨μ, -, rfl⟩)
  · exact hNormV
  · exact valuation_coeff_prod_X_sub_C_le_one (w.valuation L) _ _ (hProd i) k
  · exact hCoeffBound27 i _ (hScaleEstimate13 i) k
  · exact hCoeffBound27 i _ (fun σ => by simpa using hz i σ) k
  · exact valuation_coeff_prod_X_sub_C_le_one (w.valuation L) _ _ (hYY j) k
  · apply (w.valuation L).map_sum_le
    intro a _
    rw [map_prod]
    exact Finset.prod_le_one' (fun j _ => by rw [map_pow]; exact pow_le_one' (hYY j a) _)

theorem log_height_int_cast_eq_integer_log_height (z : ℤ) : Height.logHeight₁ (z : ℚ) = integerLogHeight z := by
  rw [Height.logHeight₁_eq_log_mulHeight₁, Rat.mulHeight₁_eq_max, integerLogHeight]
  simp [max_comm]

theorem logHeight₁_natCast {M : ℕ} (hM : 0 < M) : Height.logHeight₁ (M : ℚ) = Real.log M := by
  have := log_height_int_cast_eq_integer_log_height (M : ℤ)
  rw [Int.cast_natCast] at this
  have h1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  rw [this, integerLogHeight, Int.cast_natCast, Nat.abs_cast, max_eq_right h1]

theorem log_height_coeff_le_twice {a : ℚ[X]} {h : ℝ} (ha : HasHeightBound a h) (k : ℕ) :
    Height.logHeight₁ (a.coeff k) ≤ 2 * h := by
  obtain ⟨M, hM, hLogM2, hz⟩ := ha
  obtain ⟨z, hSizeBound18, hLogHeight2⟩ := hz k
  rw [hSizeBound18, div_eq_mul_inv]
  calc Height.logHeight₁ ((z : ℚ) * (M : ℚ)⁻¹)
      ≤ Height.logHeight₁ (z : ℚ) + Height.logHeight₁ ((M : ℚ)⁻¹) := Height.logHeight₁_mul_le _ _
    _ = integerLogHeight z + Real.log M := by rw [Height.logHeight₁_inv, log_height_int_cast_eq_integer_log_height, logHeight₁_natCast hM]
    _ ≤ 2 * h := by linarith

def prodRatZPow (s : Finset ℕ) (n : ℕ → ℤ) : ℚ := ∏ q ∈ s, (q : ℚ) ^ n q

theorem prime_power_product_ne_zero {s : Finset ℕ} (hs : ∀ q ∈ s, q ≠ 0) (n : ℕ → ℤ) : prodRatZPow s n ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun q hq => zpow_ne_zero _ (Nat.cast_ne_zero.2 (hs q hq))

theorem padic_val_prime_power_product {s : Finset ℕ} (hs : ∀ q ∈ s, q.Prime) (n : ℕ → ℤ) {p : ℕ} (hp : p ∈ s) :
    padicValRat p (prodRatZPow s n) = n p := by
  haveI : Fact p.Prime := ⟨hs p hp⟩
  have key : ∀ t ⊆ s, padicValRat p (∏ q ∈ t, (q : ℚ) ^ n q) = ∑ q ∈ t, if q = p then n q else 0 := by
    intro t ht
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      have htSpec : t ⊆ s := (Finset.subset_insert _ _).trans ht
      have has_transfer : a ∈ s := ht (Finset.mem_insert_self _ _)
      have ha0 : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (hs a has_transfer).ne_zero
      have hz : padicValRat p ((a : ℚ) ^ n a) = n a * padicValRat p a := by
        obtain ⟨m, hm | hm⟩ := Int.eq_nat_or_neg (n a)
        · rw [hm, zpow_natCast, padicValRat.pow _]
        · rw [hm, zpow_neg, zpow_natCast, padicValRat.inv, padicValRat.pow _]
          ring
      rw [Finset.prod_insert ha, Finset.sum_insert ha,
        padicValRat.mul (zpow_ne_zero _ ha0)
          (show (∏ q ∈ t, (q : ℚ) ^ n q) ≠ 0 from prime_power_product_ne_zero (fun q hq => (hs q (htSpec hq)).ne_zero) n),
        hz, ih htSpec]
      congr 1
      by_cases hap : a = p
      · rw [if_pos hap, hap, padicValRat.self (hs p hp).one_lt, mul_one]
      · haveI : Fact a.Prime := ⟨hs a has_transfer⟩
        rw [if_neg hap, padicValRat.of_nat, padicValNat_primes (Ne.symm hap)]
        simp
  rw [prodRatZPow, key s le_rfl, Finset.sum_ite_eq' s p n, if_pos hp]

theorem log_height_prime_power_product_le {s : Finset ℕ} (hs : ∀ q ∈ s, q ≠ 0) (n : ℕ → ℤ) :
    Height.logHeight₁ (prodRatZPow s n) ≤ ∑ q ∈ s, (|n q| : ℝ) * Real.log q := by
  unfold prodRatZPow
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hPowBound8 : Height.logHeight₁ ((a : ℚ) ^ n a) = (|n a| : ℝ) * Real.log a := by
      have ha0 : 0 < a := Nat.pos_of_ne_zero (hs a (Finset.mem_insert_self _ _))
      obtain ⟨m, hm | hm⟩ := Int.eq_nat_or_neg (n a)
      · rw [hm, zpow_natCast, Height.logHeight₁_pow, logHeight₁_natCast ha0]
        simp
      · rw [hm, zpow_neg, zpow_natCast, Height.logHeight₁_inv, Height.logHeight₁_pow, logHeight₁_natCast ha0]
        simp
    calc Height.logHeight₁ ((a : ℚ) ^ n a * ∏ q ∈ t, (q : ℚ) ^ n q)
        ≤ Height.logHeight₁ ((a : ℚ) ^ n a) + Height.logHeight₁ (∏ q ∈ t, (q : ℚ) ^ n q) :=
          Height.logHeight₁_mul_le _ _
      _ ≤ _ := by
          rw [hPowBound8]
          exact add_le_add le_rfl (ih fun q hq => hs q (Finset.mem_insert_of_mem hq))

def separationExponent (δ B : ℕ) : ℕ := (δ + 1) ^ 4 + 1 + δ ^ 2 * (2 * B + 1)

def interpolationExponent2 (δ B : ℕ) : ℕ := δ * separationExponent δ B + 2 * B + δ + 2

def uniformInterpolationBound (δ k₁ : ℕ) : ℕ := 32 * (δ + 1) ^ 5 * (k₁ + 2)

theorem interpolation_exponent_add_le (δ B : ℕ) : interpolationExponent2 δ B + 4 * δ * B ≤ 8 * (δ + 1) ^ 5 * (B + 1) := by
  unfold interpolationExponent2 separationExponent
  have h1 : δ * (δ + 1) ^ 4 ≤ (δ + 1) ^ 5 := by
    rw [pow_succ]
    exact Nat.mul_le_mul_left _ (Nat.le_succ δ) |>.trans_eq' (Nat.mul_comm _ _)
  have h2 : δ ^ 3 ≤ (δ + 1) ^ 5 :=
    (Nat.pow_le_pow_left (Nat.le_succ δ) 3).trans (Nat.pow_le_pow_right (Nat.succ_pos δ) (by norm_num))
  have h3 : δ ≤ (δ + 1) ^ 5 :=
    (Nat.le_succ δ).trans (by simpa using Nat.pow_le_pow_right (Nat.succ_pos δ) (show 1 ≤ 5 by norm_num))
  have h4 : 1 ≤ (δ + 1) ^ 5 := Nat.one_le_pow _ _ (Nat.succ_pos δ)
  have h5 : δ ^ 3 * B ≤ (δ + 1) ^ 5 * B := Nat.mul_le_mul_right _ h2
  have h6 : δ * B ≤ (δ + 1) ^ 5 * B := Nat.mul_le_mul_right _ h3
  have h7 : B ≤ (δ + 1) ^ 5 * B := by nlinarith
  nlinarith

section AllEffectiveValueStatements
variable [IsGalois ℚ L]

def integralEvaluationSubgroup {ι : Type} [Fintype ι] (Φ : EquivariantFamilyData L ι) (w : pairConsistencyIndicator L) (q : ℕ) : AddSubgroup ℚ[X] where
  carrier := {a | a.degree < Fintype.card ι ∧ ∀ i, ValuationAtMostPow w q 0 (aeval (Φ.ρ i) a)}
  zero_mem' := by
    refine ⟨by rw [degree_zero]; exact WithBot.bot_lt_coe _, fun i => ?_⟩
    rw [map_zero]
    exact zero_satisfies_valuation_bound 0
  add_mem' := by
    intro a b ha hb
    exact ⟨(degree_add_le _ _).trans_lt (max_lt ha.1 hb.1), fun i => by rw [map_add]; exact (ha.2 i).add (hb.2 i)⟩
  neg_mem' := by
    intro a ha
    exact ⟨by rw [degree_neg]; exact ha.1, fun i => by rw [map_neg]; exact (ha.2 i).neg2⟩

def evaluationDifferenceHom {ι : Type} [Fintype ι] (Φ : EquivariantFamilyData L ι) (w : pairConsistencyIndicator L) (q : ℕ) (σ σ' : ι) : integralEvaluationSubgroup Φ w q →+ L where
  toFun g := aeval (Φ.ρ σ) (g : ℚ[X]) - aeval (Φ.ρ σ') (g : ℚ[X])
  map_zero' := by simp
  map_add' x y := by simp only [AddSubgroup.coe_add, map_add]; ring

theorem prime_pow_valuation_bound {w : pairConsistencyIndicator L} {q : ℕ} (B : ℕ) : ValuationAtMostPow w q (B : ℤ) ((q : L) ^ B) := by
  rw [valuation_at_most_pow_iff, map_pow, zpow_natCast]

theorem exists_local_separating_polynomial (hPairs : separatingInterpolantExists) (hDirLatticeFormula : ForwardChain) {ι : Type} [Fintype ι] (Φ : EquivariantFamilyData L ι) (w : pairConsistencyIndicator L)
    (q B C : ℕ) (hq : Over w q) (hB : Φ.Control w q B)
    (hC : C = (Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 4 ∨
      C = 0 ∧ Nat.card (L ≃ₐ[ℚ] L) < q ∧ ∀ h, ActsTriviallyOnResidueField2 w h → h (Φ.ρ Φ.i₀) = Φ.ρ Φ.i₀) :
    ∃ a : ℚ[X], a.degree < Fintype.card ι ∧ (∀ i, ValuationAtMostPow w q 0 (aeval (Φ.ρ i) a)) ∧
      (∀ i j, i ≠ j → ¬ ValuationAtMostPow w q ((C + 1 + Fintype.card ι ^ 2 * (2 * B + 1) : ℕ) : ℤ)
        (aeval (Φ.ρ i) a - aeval (Φ.ρ j) a)) ∧
      ∀ i, i ≠ Φ.i₀ →
        w.valuation L (q : L) ^ (C : ℤ) ≤ w.valuation L (aeval (Φ.ρ Φ.i₀) a - aeval (Φ.ρ i) a) := by
  classical
  obtain ⟨a₀, hPairMem10, hPairNe, hPairBound12⟩ := hPairs L ι Φ w q C hq hC
  have hu0 : w.valuation L (q : L) ≠ 0 := valuation_prime_ne_zero_of_over hq
  have hu1 : w.valuation L (q : L) < 1 := valuation_lt_one_of_over hq
  let P := {p : ι × ι // p.1 ≠ p.2}
  let e := Fintype.equivFin P
  let f : Fin (Fintype.card P) → integralEvaluationSubgroup Φ w q →+ L := fun j => evaluationDifferenceHom Φ w q (e.symm j).1.1 (e.symm j).1.2
  have hf : ∀ (j : Fin (Fintype.card P)) (g : integralEvaluationSubgroup Φ w q),
      f j g = aeval (Φ.ρ (e.symm j).1.1) (g : ℚ[X]) - aeval (Φ.ρ (e.symm j).1.2) (g : ℚ[X]) := fun _ _ => rfl
  have hfNeZero2 : ∀ j g, ValuationAtMostPow w q 0 (f j g) := fun j g => by rw [hf]; exact (g.2.2 _).sub2 (g.2.2 _)
  have hfC : ∀ j, ∃ g, ¬ ValuationAtMostPow w q ((2 * B + 1 : ℕ) : ℤ) (f j g) := by
    intro j
    have hNonzero : (e.symm j).1.1 ≠ (e.symm j).1.2 := (e.symm j).2
    have hcard : 1 < Fintype.card ι := Fintype.one_lt_card_iff.2 ⟨_, _, hNonzero⟩
    have hValEq14 : ∀ i, aeval (Φ.ρ i) (Polynomial.C ((q : ℚ) ^ B) * X) = (q : L) ^ B * Φ.ρ i := fun i => by simp
    have hmem : Polynomial.C ((q : ℚ) ^ B) * X ∈ integralEvaluationSubgroup Φ w q := by
      refine ⟨(degree_C_mul_X_le _).trans_lt (by exact_mod_cast hcard), fun i => ?_⟩
      rw [hValEq14]
      have := (prime_pow_valuation_bound (w := w) (q := q) B).mul hq (hB.1 i)
      simpa using this
    refine ⟨⟨_, hmem⟩, ?_⟩
    show ¬ ValuationAtMostPow w q _ (aeval (Φ.ρ (e.symm j).1.1) (Polynomial.C ((q : ℚ) ^ B) * X) -
      aeval (Φ.ρ (e.symm j).1.2) (Polynomial.C ((q : ℚ) ^ B) * X))
    rw [hValEq14, hValEq14, ← mul_sub]
    intro hNegOne2
    rw [valuation_at_most_pow_iff, map_mul] at hNegOne2
    have hd : w.valuation L (q : L) ^ B ≤ w.valuation L (Φ.ρ (e.symm j).1.1 - Φ.ρ (e.symm j).1.2) := by
      have := hB.2 _ _ hNonzero
      rwa [map_pow] at this
    have h1 : w.valuation L (q : L) ^ ((2 * B : ℕ) : ℤ) ≤
        w.valuation L ((q : L) ^ B) * w.valuation L (Φ.ρ (e.symm j).1.1 - Φ.ρ (e.symm j).1.2) := by
      rw [map_pow, zpow_natCast, two_mul, pow_add]
      exact mul_le_mul' le_rfl hd
    have h2 := zpow_strict_antitone_of_lt_one hu0 hu1 (show ((2 * B : ℕ) : ℤ) < ((2 * B + 1 : ℕ) : ℤ) by omega)
    exact absurd (hNegOne2.trans_lt h2) (not_lt.2 h1)
  obtain ⟨g, hg⟩ := hDirLatticeFormula L (integralEvaluationSubgroup Φ w q) w q (2 * B + 1) (Fintype.card P) f ⟨a₀, hPairMem10, hPairNe⟩ (C + 1)
    hq hfNeZero2 hfC
  let x : integralEvaluationSubgroup Φ w q := ⟨a₀, hPairMem10, hPairNe⟩ + (q ^ (C + 1)) • g
  have hxv : ∀ y : L, aeval y (x : ℚ[X]) = aeval y a₀ + (q : L) ^ (C + 1) * aeval y (g : ℚ[X]) := by
    intro y
    simp [x, nsmul_eq_mul]
  have hP : Fintype.card P ≤ Fintype.card ι ^ 2 := by
    rw [sq, ← Fintype.card_prod]
    exact Fintype.card_subtype_le _
  refine ⟨(x : ℚ[X]), x.2.1, x.2.2, fun i j hij hNegOne2 => ?_, fun i hi => ?_⟩
  · have h := hg (e ⟨(i, j), hij⟩)
    rw [hf] at h
    simp only [Equiv.symm_apply_apply] at h
    apply h
    refine hNegOne2.mono hq ?_
    have := Nat.mul_le_mul_right (2 * B + 1) hP
    push_cast
    push_cast at this
    linarith
  · have hs := hPairBound12 i hi
    rw [map_pow, Valuation.map_sub_swap] at hs
    have heq : aeval (Φ.ρ Φ.i₀) (x : ℚ[X]) - aeval (Φ.ρ i) (x : ℚ[X]) =
        (aeval (Φ.ρ Φ.i₀) a₀ - aeval (Φ.ρ i) a₀) +
          (q : L) ^ (C + 1) * (aeval (Φ.ρ Φ.i₀) (g : ℚ[X]) - aeval (Φ.ρ i) (g : ℚ[X])) := by
      rw [hxv, hxv]
      ring
    have hUpper : ValuationAtMostPow w q ((C + 1 : ℕ) : ℤ)
        ((q : L) ^ (C + 1) * (aeval (Φ.ρ Φ.i₀) (g : ℚ[X]) - aeval (Φ.ρ i) (g : ℚ[X]))) := by
      simpa using (prime_pow_valuation_bound (w := w) (q := q) (C + 1)).mul hq ((g.2.2 _).sub2 (g.2.2 _))
    rw [heq, valuation_add_eq_of_exponent_gap hq (M := (C : ℤ)) (by push_cast; omega) _ hUpper]
    · rwa [zpow_natCast]
    · rwa [zpow_natCast]

theorem exists_local_orbit_weight_polynomial (hBase33 : orbitIndicatorInterpolant) {ι : Type} [Fintype ι] (Φ : EquivariantFamilyData L ι) (w : pairConsistencyIndicator L) (q B : ℕ)
    (hq : Over w q) :
    ∃ a : ℚ[X], a.degree < Fintype.card ι ∧ (∀ i, ValuationAtMostPow w q 0 (aeval (Φ.ρ i) a)) ∧
      (∀ i, Φ.ControlledApprox w i → ValuationAtMostPow w q 1 (aeval (Φ.ρ i) a - 1)) ∧
      ∀ i, ¬ Φ.ControlledApprox w i → ValuationAtMostPow w q ((B + 2 : ℕ) : ℤ) (aeval (Φ.ρ i) a - (q : L) ^ (B + 1)) := by
  obtain ⟨a₀, hIndexWeightEq, ha₀⟩ := hBase33 L ι Φ w q (B + 2) hq
  have hcard : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨Φ.i₀⟩
  have hValEq14 : ∀ i, aeval (Φ.ρ i) (a₀ + C ((q : ℚ) ^ (B + 1))) = aeval (Φ.ρ i) a₀ + (q : L) ^ (B + 1) :=
    fun i => by simp
  have hqLower : ValuationAtMostPow w q 1 ((q : L) ^ (B + 1)) := (prime_pow_valuation_bound (B + 1)).mono hq (by omega)
  have hqPos2 : ValuationAtMostPow w q 0 ((q : L) ^ (B + 1)) := (prime_pow_valuation_bound (B + 1)).mono hq (by omega)
  have hBase4 : ValuationAtMostPow w q 0 (1 : L) := valuation_at_most_pow_zero_iff.2 (by rw [map_one])
  refine ⟨a₀ + C ((q : ℚ) ^ (B + 1)), ?_, fun i => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · exact (degree_add_le _ _).trans_lt (max_lt hIndexWeightEq (degree_C_le.trans_lt (by exact_mod_cast hcard)))
  · rw [hValEq14]
    by_cases hi : Φ.ControlledApprox w i
    · have h1 := ((ha₀ i).1 hi).mono hq (show (0 : ℤ) ≤ ((B + 2 : ℕ) : ℤ) by omega)
      have : aeval (Φ.ρ i) a₀ = (aeval (Φ.ρ i) a₀ - 1) + 1 := by ring
      rw [this]
      exact (h1.add hBase4).add hqPos2
    · exact (((ha₀ i).2 hi).mono hq (by omega)).add hqPos2
  · rw [hValEq14, add_sub_right_comm]
    exact (((ha₀ i).1 hi).mono hq (by omega)).add hqLower
  · rw [hValEq14, add_sub_cancel_right]
    exact (ha₀ i).2 hi
end AllEffectiveValueStatements

section Approx
variable [IsGalois ℚ L]

theorem exists_global_separating_polynomial (hPairs : separatingInterpolantExists) (hDirLatticeFormula : ForwardChain) (hLift20 : combinedLocalInterpolant) {ι : Type} [Fintype ι] (Φ : EquivariantFamilyData L ι)
    (Ps : Finset ℕ) (w : ℕ → pairConsistencyIndicator L) (B C : ℕ → ℕ)
    (h : ∀ q ∈ Ps, Over (w q) q ∧ Φ.Control (w q) q (B q) ∧ (C q = (Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 4 ∨
      C q = 0 ∧ Nat.card (L ≃ₐ[ℚ] L) < q ∧ ∀ h, ActsTriviallyOnResidueField2 (w q) h → h (Φ.ρ Φ.i₀) = Φ.ρ Φ.i₀)) :
    ∃ b : ℚ[X], b.degree < Fintype.card ι ∧
      HasHeightBound b (∑ q ∈ Ps, (((C q + 1 + Fintype.card ι ^ 2 * (2 * B q + 1) : ℕ) : ℝ) + 4 * Fintype.card ι * B q) *
        Real.log q + 2 * Fintype.card ι + 2) ∧
      (∀ i, aeval (Φ.ρ i) b ≠ 0) ∧ Function.Injective (fun i => aeval (Φ.ρ i) b) ∧
      ∀ q ∈ Ps, (∀ i, ValuationAtMostPow (w q) q 0 (aeval (Φ.ρ i) b)) ∧
        (∀ i j, i ≠ j → ¬ ValuationAtMostPow (w q) q ((C q + 1 + Fintype.card ι ^ 2 * (2 * B q + 1) : ℕ) : ℤ)
          (aeval (Φ.ρ i) b - aeval (Φ.ρ j) b)) ∧
        ∀ i, i ≠ Φ.i₀ →
          (w q).valuation L (q : L) ^ (C q : ℤ) ≤ (w q).valuation L (aeval (Φ.ρ Φ.i₀) b - aeval (Φ.ρ i) b) := by
  classical
  have hex := fun q (hq : q ∈ Ps) =>
    exists_local_separating_polynomial hPairs hDirLatticeFormula Φ (w q) q (B q) (C q) (h q hq).1 (h q hq).2.1 (h q hq).2.2
  choose a ha using hex
  let a' : ℕ → ℚ[X] := fun q => if hq : q ∈ Ps then a q hq else 0
  have ha' : ∀ q (hq : q ∈ Ps), a' q = a q hq := fun q hq => dif_pos hq
  obtain ⟨b, hIndexWeightEq, hHeightBound2, happ, hNonzero, hinj⟩ := hLift20 L ι Φ Ps w B
    (fun q => C q + 1 + Fintype.card ι ^ 2 * (2 * B q + 1)) a'
    (fun q hq => ⟨(h q hq).1, (h q hq).2.1, by rw [ha' q hq]; exact (ha q hq).1,
      by rw [ha' q hq]; exact (ha q hq).2.1⟩)
  refine ⟨b, hIndexWeightEq, hHeightBound2, hNonzero, hinj, fun q hq => ?_⟩
  have hq' := (h q hq).1
  have hApprox29 : ∀ i, ValuationAtMostPow (w q) q ((C q + 1 + Fintype.card ι ^ 2 * (2 * B q + 1) : ℕ) : ℤ)
      (aeval (Φ.ρ i) b - aeval (Φ.ρ i) (a q hq)) := fun i => by
    have := happ q hq i
    rwa [map_sub, ha' q hq] at this
  obtain ⟨-, hint, hNondeg, hbase⟩ := ha q hq
  refine ⟨fun i => ?_, fun i j hij hNegOne2 => ?_, fun i hi => ?_⟩
  · have e : aeval (Φ.ρ i) b = (aeval (Φ.ρ i) b - aeval (Φ.ρ i) (a q hq)) + aeval (Φ.ρ i) (a q hq) := by ring
    rw [e]
    exact ((hApprox29 i).mono hq' (by positivity)).add (hint i)
  · have e : aeval (Φ.ρ i) b - aeval (Φ.ρ j) b =
        ((aeval (Φ.ρ i) b - aeval (Φ.ρ i) (a q hq)) - (aeval (Φ.ρ j) b - aeval (Φ.ρ j) (a q hq))) +
          (aeval (Φ.ρ i) (a q hq) - aeval (Φ.ρ j) (a q hq)) := by ring
    rw [e, valuation_at_most_pow_iff] at hNegOne2
    exact Valuation4.not_add_le_of_le_of_not_le _ (valuation_at_most_pow_iff.1 ((hApprox29 i).sub2 (hApprox29 j)))
      (fun h' => hNondeg i j hij (valuation_at_most_pow_iff.2 h')) hNegOne2
  · have e : aeval (Φ.ρ Φ.i₀) b - aeval (Φ.ρ i) b =
        (aeval (Φ.ρ Φ.i₀) (a q hq) - aeval (Φ.ρ i) (a q hq)) +
          ((aeval (Φ.ρ Φ.i₀) b - aeval (Φ.ρ Φ.i₀) (a q hq)) - (aeval (Φ.ρ i) b - aeval (Φ.ρ i) (a q hq))) := by
      ring
    rw [e, valuation_add_eq_of_exponent_gap hq' (M := (C q : ℤ)) (by omega) (hbase i hi)
      ((hApprox29 Φ.i₀).sub2 (hApprox29 i))]
    exact hbase i hi

theorem exists_global_orbit_valuation_poly (hBase33 : orbitIndicatorInterpolant) (hLift20 : combinedLocalInterpolant) {ι : Type} [Fintype ι] (Φ : EquivariantFamilyData L ι)
    (Ps : Finset ℕ) (w : ℕ → pairConsistencyIndicator L) (B : ℕ → ℕ) (h : ∀ q ∈ Ps, Over (w q) q ∧ Φ.Control (w q) q (B q)) :
    ∃ b : ℚ[X], b.degree < Fintype.card ι ∧
      HasHeightBound b (∑ q ∈ Ps, (((B q + 2 : ℕ) : ℝ) + 4 * Fintype.card ι * B q) * Real.log q + 2 * Fintype.card ι + 2) ∧
      (∀ i, aeval (Φ.ρ i) b ≠ 0) ∧
      ∀ q ∈ Ps, ∀ i, (Φ.ControlledApprox (w q) i → (w q).valuation L (aeval (Φ.ρ i) b) = 1) ∧
        (¬ Φ.ControlledApprox (w q) i → (w q).valuation L (aeval (Φ.ρ i) b) = (w q).valuation L (q : L) ^ (B q + 1)) := by
  classical
  have hex := fun q (hq : q ∈ Ps) => exists_local_orbit_weight_polynomial hBase33 Φ (w q) q (B q) (h q hq).1
  choose a ha using hex
  let a' : ℕ → ℚ[X] := fun q => if hq : q ∈ Ps then a q hq else 0
  have ha' : ∀ q (hq : q ∈ Ps), a' q = a q hq := fun q hq => dif_pos hq
  obtain ⟨b, hIndexWeightEq, hHeightBound2, happ, hNonzero, -⟩ := hLift20 L ι Φ Ps w B (fun q => B q + 2) a'
    (fun q hq => ⟨(h q hq).1, (h q hq).2, by rw [ha' q hq]; exact (ha q hq).1,
      by rw [ha' q hq]; exact (ha q hq).2.1⟩)
  refine ⟨b, hIndexWeightEq, hHeightBound2, hNonzero, fun q hq i => ?_⟩
  have hq' := (h q hq).1
  have hApprox29 : ValuationAtMostPow (w q) q ((B q + 2 : ℕ) : ℤ) (aeval (Φ.ρ i) b - aeval (Φ.ρ i) (a q hq)) := by
    have := happ q hq i
    rwa [map_sub, ha' q hq] at this
  obtain ⟨-, -, hApproxDist, hIdentity⟩ := ha q hq
  refine ⟨fun hi => ?_, fun hi => ?_⟩
  · have e : aeval (Φ.ρ i) b = 1 + ((aeval (Φ.ρ i) (a q hq) - 1) + (aeval (Φ.ρ i) b - aeval (Φ.ρ i) (a q hq))) := by
      ring
    rw [e, valuation_add_eq_of_exponent_gap hq' (M := 0) (N := 1) (by norm_num) (by rw [map_one, zpow_zero])
      ((hApproxDist i hi).add (hApprox29.mono hq' (by omega))), map_one]
  · have e : aeval (Φ.ρ i) b = (q : L) ^ (B q + 1) +
        ((aeval (Φ.ρ i) (a q hq) - (q : L) ^ (B q + 1)) + (aeval (Φ.ρ i) b - aeval (Φ.ρ i) (a q hq))) := by ring
    rw [e, valuation_add_eq_of_exponent_gap hq' (M := ((B q + 1 : ℕ) : ℤ)) (N := ((B q + 2 : ℕ) : ℤ)) (by omega)
      (by rw [map_pow, zpow_natCast]) ((hIdentity i hi).add hApprox29), map_pow]

theorem exists_global_orbit_indicator (hBase33 : orbitIndicatorInterpolant) (hLift20 : combinedLocalInterpolant) {ι : Type} [Fintype ι] (Φ : EquivariantFamilyData L ι)
    (Ps : Finset ℕ) (w : ℕ → pairConsistencyIndicator L) (B N : ℕ → ℕ) (h : ∀ q ∈ Ps, Over (w q) q ∧ Φ.Control (w q) q (B q)) :
    ∃ b : ℚ[X], b.degree < Fintype.card ι ∧
      HasHeightBound b (∑ q ∈ Ps, ((N q : ℝ) + 4 * Fintype.card ι * B q) * Real.log q + 2 * Fintype.card ι + 2) ∧
      ∀ q ∈ Ps, ∀ i, ValuationAtMostPow (w q) q 0 (aeval (Φ.ρ i) b) ∧
        (Φ.ControlledApprox (w q) i → ValuationAtMostPow (w q) q (N q : ℤ) (aeval (Φ.ρ i) b - 1)) ∧
        (¬ Φ.ControlledApprox (w q) i → ValuationAtMostPow (w q) q (N q : ℤ) (aeval (Φ.ρ i) b)) := by
  classical
  have hex := fun q (hq : q ∈ Ps) => hBase33 L ι Φ (w q) q (N q) (h q hq).1
  choose a ha using hex
  let a' : ℕ → ℚ[X] := fun q => if hq : q ∈ Ps then a q hq else 0
  have ha' : ∀ q (hq : q ∈ Ps), a' q = a q hq := fun q hq => dif_pos hq
  have hBase4 : ∀ q, ValuationAtMostPow (w q) q 0 (1 : L) := fun q => valuation_at_most_pow_zero_iff.2 (by rw [map_one])
  have hint : ∀ q (hq : q ∈ Ps) i, ValuationAtMostPow (w q) q 0 (aeval (Φ.ρ i) (a q hq)) := by
    intro q hq i
    by_cases hi : Φ.ControlledApprox (w q) i
    · have e : aeval (Φ.ρ i) (a q hq) = (aeval (Φ.ρ i) (a q hq) - 1) + 1 := by ring
      rw [e]
      exact ((((ha q hq).2 i).1 hi).mono (h q hq).1 (by positivity)).add (hBase4 q)
    · exact (((ha q hq).2 i).2 hi).mono (h q hq).1 (by positivity)
  obtain ⟨b, hIndexWeightEq, hHeightBound2, happ, -, -⟩ := hLift20 L ι Φ Ps w B N a'
    (fun q hq => ⟨(h q hq).1, (h q hq).2, by rw [ha' q hq]; exact (ha q hq).1,
      by rw [ha' q hq]; exact hint q hq⟩)
  refine ⟨b, hIndexWeightEq, hHeightBound2, fun q hq i => ?_⟩
  have hq' := (h q hq).1
  have hApprox29 : ValuationAtMostPow (w q) q (N q : ℤ) (aeval (Φ.ρ i) b - aeval (Φ.ρ i) (a q hq)) := by
    have := happ q hq i
    rwa [map_sub, ha' q hq] at this
  have e : aeval (Φ.ρ i) b = (aeval (Φ.ρ i) b - aeval (Φ.ρ i) (a q hq)) + aeval (Φ.ρ i) (a q hq) := by ring
  refine ⟨?_, fun hi => ?_, fun hi => ?_⟩
  · rw [e]
    exact (hApprox29.mono hq' (by positivity)).add (hint q hq i)
  · rw [e, add_sub_assoc]
    exact hApprox29.add (((ha q hq).2 i).1 hi)
  · rw [e]
    exact hApprox29.add (((ha q hq).2 i).2 hi)
end Approx

end ArithmeticCore.UniformSelection.Loc
