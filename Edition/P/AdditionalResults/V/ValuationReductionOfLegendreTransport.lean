/- Reading edition
Uses reduction modulo the valuation ideal and diagonal changes of basis to prove
nonnegative valuation of the transformed upper right entry of a Legendre transport matrix.
-/

import Mathlib
import P.AdditionalResults.D.DerivationTransportMatrixDefinitions

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.M.LegendreTransportValuations

open Matrix

section Val

variable {K : Type*} [Field K] (v : AddValuation K (WithTop ℤ))

def CoordPolynomial : Subring K where
  carrier := {x | 0 ≤ v x}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, AddValuation.map_mul] at *
    exact add_nonneg ha hb
  one_mem' := by simp
  add_mem' {a b} ha hb := le_trans (le_min ha hb) (v.map_add a b)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa [Set.mem_ofPred_eq, AddValuation.map_neg] using ha

def I : Ideal (CoordPolynomial v) where
  carrier := {x | 1 ≤ v (x : K)}
  add_mem' {a b} ha hb := le_trans (le_min ha hb) (v.map_add _ _)
  zero_mem' := by simp
  smul_mem' c x hx := by
    show 1 ≤ v ((c : K) * x)
    rw [AddValuation.map_mul]
    calc (1 : WithTop ℤ) = 0 + 1 := by simp
      _ ≤ v c + v x := add_le_add c.2 hx

noncomputable def reduce2 (x : K) : CoordPolynomial v ⧸ I v :=
  if h : 0 ≤ v x then Ideal.Quotient.mk _ ⟨x, h⟩ else 0

variable {v}

theorem cartan_embedding {x : K} (h : 0 ≤ v x) : reduce2 v x = Ideal.Quotient.mk _ ⟨x, h⟩ := dif_pos h

theorem val_add_nonneg {x y : K} (hx : 0 ≤ v x) (hy : 0 ≤ v y) : 0 ≤ v (x + y) :=
  le_trans (le_min hx hy) (v.map_add x y)

theorem val_mul_nonneg {x y : K} (hx : 0 ≤ v x) (hy : 0 ≤ v y) : 0 ≤ v (x * y) := by
  rw [AddValuation.map_mul]; exact add_nonneg hx hy

theorem valuation_neg_nonneg {x : K} (hx : 0 ≤ v x) : 0 ≤ v (-x) := by rwa [AddValuation.map_neg]

theorem reduction_add3 {x y : K} (hx : 0 ≤ v x) (hy : 0 ≤ v y) :
    reduce2 v (x + y) = reduce2 v x + reduce2 v y := by
  rw [cartan_embedding hx, cartan_embedding hy, cartan_embedding (val_add_nonneg hx hy), ← map_add]; rfl

theorem reduction_mul5 {x y : K} (hx : 0 ≤ v x) (hy : 0 ≤ v y) :
    reduce2 v (x * y) = reduce2 v x * reduce2 v y := by
  rw [cartan_embedding hx, cartan_embedding hy, cartan_embedding (val_mul_nonneg hx hy), ← map_mul]; rfl

theorem reduction_neg {x : K} (hx : 0 ≤ v x) : reduce2 v (-x) = -reduce2 v x := by
  rw [cartan_embedding hx, cartan_embedding (valuation_neg_nonneg hx), ← map_neg]; rfl

theorem reduction_one3 : reduce2 v (1 : K) = 1 := by
  rw [cartan_embedding (by simp), ← map_one (Ideal.Quotient.mk (I v))]; rfl

theorem reduce_eq_zero_iff {x : K} (hx : 0 ≤ v x) : reduce2 v x = 0 ↔ 1 ≤ v x := by
  rw [cartan_embedding hx, Ideal.Quotient.eq_zero_iff_mem]; rfl

theorem reduce_eq_zero_of_one_le {x : K} (hx : 1 ≤ v x) : reduce2 v x = 0 :=
  (reduce_eq_zero_iff (le_trans zero_le_one hx)).2 hx

theorem reduce_eq_of_sub_valuation_ge_one {x y : K} (hx : 0 ≤ v x) (hy : 0 ≤ v y) (h : 1 ≤ v (x - y)) :
    reduce2 v x = reduce2 v y := by
  have : reduce2 v (x - y) = 0 := reduce_eq_zero_of_one_le h
  rw [sub_eq_add_neg, reduction_add3 hx (valuation_neg_nonneg hy), reduction_neg hy] at this
  exact sub_eq_zero.1 (by rw [sub_eq_add_neg]; exact this)

def IsIntegralMatrix (A : Matrix (Fin 3) (Fin 3) K) : Prop := ∀ i j, 0 ≤ v (A i j)

theorem reduce_matrix_mul2 {A B : Matrix (Fin 3) (Fin 3) K} (hA : IsIntegralMatrix (v := v) A) (hB : IsIntegralMatrix (v := v) B) :
    (A * B).map (reduce2 v) = A.map (reduce2 v) * B.map (reduce2 v) := by
  ext i j
  simp only [map_apply, mul_apply, Fin.sum_univ_three]
  have h0 := val_mul_nonneg (hA i 0) (hB 0 j)
  have h1 := val_mul_nonneg (hA i 1) (hB 1 j)
  have h2 := val_mul_nonneg (hA i 2) (hB 2 j)
  rw [reduction_add3 (val_add_nonneg h0 h1) h2, reduction_add3 h0 h1, reduction_mul5 (hA i 0) (hB 0 j),
    reduction_mul5 (hA i 1) (hB 1 j), reduction_mul5 (hA i 2) (hB 2 j)]

theorem integral_matrix_mul {A B : Matrix (Fin 3) (Fin 3) K} (hA : IsIntegralMatrix (v := v) A) (hB : IsIntegralMatrix (v := v) B) :
    IsIntegralMatrix (v := v) (A * B) := by
  intro i j
  simp only [mul_apply, Fin.sum_univ_three]
  exact val_add_nonneg (val_add_nonneg (val_mul_nonneg (hA i 0) (hB 0 j)) (val_mul_nonneg (hA i 1) (hB 1 j)))
    (val_mul_nonneg (hA i 2) (hB 2 j))

end Val

theorem eq_zero_of_unit_smul_nilpotent_diff {R : Type*} [CommRing R] (A B Z : Matrix (Fin 3) (Fin 3) R)
    (c : R) (hc : IsUnit c) (hA : A ^ 3 = 0) (hB : B ^ 3 = 0)
    (h : c • Z = A * Z - Z * B) : Z = 0 := by
  obtain ⟨u, rfl⟩ := hc
  open Polynomial in
  set p : R[X] := X + C (u : R)
  set q : R[X] := C (↑u⁻¹ : R) - C (↑u⁻¹ : R) ^ 2 * X + C (↑u⁻¹ : R) ^ 3 * X ^ 2
  have hp : aeval B p = B + (u : R) • 1 := by
    simp [p, Algebra.algebraMap_eq_smul_one]
  have h1 : A * Z = Z * aeval B p := by
    rw [hp, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, h]; abel
  have h3 : A ^ 3 * Z = Z * aeval B (p ^ 3) := by
    rw [map_pow, pow_succ, pow_succ, pow_one, pow_succ, pow_succ, pow_one]
    simp only [Matrix.mul_assoc, h1]
    rw [← Matrix.mul_assoc A Z, h1, Matrix.mul_assoc, ← Matrix.mul_assoc A Z, h1, Matrix.mul_assoc]
  have huv : C (u : R) * C (↑u⁻¹ : R) = 1 := by rw [← map_mul, Units.mul_inv, map_one]
  have hpq : p * q = 1 + C (↑u⁻¹ : R) ^ 3 * X ^ 3 := by
    simp only [p, q]
    linear_combination (1 - X * C (↑u⁻¹ : R) + X ^ 2 * C (↑u⁻¹ : R) ^ 2) * huv
  have hAevalProdCubeEqOne : aeval B ((p * q) ^ 3) = 1 := by
    rw [hpq]; simp only [map_pow, map_add, map_mul, map_one, aeval_X, hB, mul_zero, add_zero, one_pow]
  calc Z = Z * aeval B ((p * q) ^ 3) := by rw [hAevalProdCubeEqOne, Matrix.mul_one]
    _ = (A ^ 3 * Z) * aeval B (q ^ 3) := by
      rw [h3, mul_pow, map_mul, Matrix.mul_assoc]
    _ = 0 := by rw [hA, Matrix.zero_mul, Matrix.zero_mul]

end CyclicIsogenyBounds.M.LegendreTransportValuations

namespace CyclicIsogenyBounds.M.LegendreTransportValuations

open Matrix

section IsDerivationAlong2

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] {v : AddValuation K (WithTop ℤ)}

theorem reduce_matrix_add {A B : Matrix (Fin 3) (Fin 3) K} (hA : IsIntegralMatrix (v := v) A) (hB : IsIntegralMatrix (v := v) B) :
    (A + B).map (reduce2 v) = A.map (reduce2 v) + B.map (reduce2 v) := by
  ext i j; simp only [map_apply, Matrix.add_apply]; exact reduction_add3 (hA i j) (hB i j)

theorem reduce_matrix_sub {A B : Matrix (Fin 3) (Fin 3) K} (hA : IsIntegralMatrix (v := v) A) (hB : IsIntegralMatrix (v := v) B) :
    (A - B).map (reduce2 v) = A.map (reduce2 v) - B.map (reduce2 v) := by
  ext i j; simp only [map_apply, Matrix.sub_apply]
  rw [sub_eq_add_neg, reduction_add3 (hA i j) (valuation_neg_nonneg (hB i j)), reduction_neg (hB i j), ← sub_eq_add_neg]

theorem reduce_matrix_smul {c : K} (hc : 0 ≤ v c) {A : Matrix (Fin 3) (Fin 3) K} (hA : IsIntegralMatrix (v := v) A) :
    (c • A).map (reduce2 v) = reduce2 v c • A.map (reduce2 v) := by
  ext i j; simp only [map_apply, Matrix.smul_apply, smul_eq_mul]; exact reduction_mul5 hc (hA i j)

theorem integral_matrix_add {A B : Matrix (Fin 3) (Fin 3) K} (hA : IsIntegralMatrix (v := v) A) (hB : IsIntegralMatrix (v := v) B) :
    IsIntegralMatrix (v := v) (A + B) := fun i j => val_add_nonneg (hA i j) (hB i j)

theorem integral_matrix_sub {A B : Matrix (Fin 3) (Fin 3) K} (hA : IsIntegralMatrix (v := v) A) (hB : IsIntegralMatrix (v := v) B) :
    IsIntegralMatrix (v := v) (A - B) := fun i j => by
  simp only [Matrix.sub_apply, sub_eq_add_neg]; exact val_add_nonneg (hA i j) (valuation_neg_nonneg (hB i j))

theorem integral_matrix_smul {c : K} (hc : 0 ≤ v c) {A : Matrix (Fin 3) (Fin 3) K} (hA : IsIntegralMatrix (v := v) A) :
    IsIntegralMatrix (v := v) (c • A) := fun i j => val_mul_nonneg hc (hA i j)

variable (θ : Derivation R K K)

theorem map_deriv_mul (A B : Matrix (Fin 3) (Fin 3) K) :
    (A * B).map θ = A.map θ * B + A * B.map θ := by
  ext i j
  simp only [map_apply, mul_apply, Matrix.add_apply, map_sum, Derivation.leibniz, smul_eq_mul,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

variable {π : K}

theorem ne_zero_of_val_eq_one (hValOne21 : v π = 1) : π ≠ 0 := by
  rintro rfl; simp at hValOne21

theorem val_theta_div_nonneg (hπ : θ π = π) (hValOne21 : v π = 1) (hO : ∀ g, 0 ≤ v g → 1 ≤ v (θ g)) {y : K}
    (hy : y ≠ 0) : 0 ≤ v (θ y / y) := by
  have hPiNe7 := ne_zero_of_val_eq_one hValOne21
  have key : ∀ m : ℕ, ∀ y : K, v y = ((m : ℤ) : WithTop ℤ) → 0 ≤ v (θ y / y) := by
    intro m
    induction m with
    | zero =>
      intro y hy
      rw [AddValuation.map_div, hy]
      simp only [Nat.cast_zero, WithTop.coe_zero, sub_zero]
      exact le_trans zero_le_one (hO y (by rw [hy]; simp))
    | succ m ih =>
      intro y hy
      have hy0 : y ≠ 0 := by
        rintro rfl; rw [AddValuation.map_zero] at hy; exact WithTop.top_ne_coe hy
      have h1 : v (y / π) = ((m : ℤ) : WithTop ℤ) := by
        rw [AddValuation.map_div, hy, hValOne21, ← WithTop.coe_one, ← WithTop.LinearOrderedAddCommGroup.coe_sub]
        congr 1; push_cast; ring
      have h2 := ih (y / π) h1
      have : θ y / y = θ (y / π) / (y / π) + 1 := by
        rw [Derivation.leibniz_div, hπ]
        simp only [smul_eq_mul]
        field_simp
        ring
      rw [this]
      exact val_add_nonneg h2 (by simp)
  have hValYNeTop : v y ≠ ⊤ := fun h => hy ((AddValuation.top_iff v).1 h)
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 hValYNeTop
  rcases le_or_gt 0 n with h | h
  · exact key n.toNat y (by rw [← hn]; congr 1; omega)
  · have hi : v y⁻¹ = (((-n).toNat : ℤ) : WithTop ℤ) := by
      rw [AddValuation.map_inv, ← hn, ← WithTop.LinearOrderedAddCommGroup.coe_neg]
      congr 1; omega
    have := key _ _ hi
    have e : θ y⁻¹ / y⁻¹ = -(θ y / y) := by
      rw [Derivation.leibniz_inv]; simp only [smul_eq_mul]; field_simp
    rwa [e, AddValuation.map_neg] at this

theorem integral_of_nilpotent_reductions (hπ : θ π = π) (hValOne21 : v π = 1) (hO : ∀ g, 0 ≤ v g → 1 ≤ v (θ g))
    (hn : ∀ n : ℕ, n ≠ 0 → v (n : K) = 0)
    (A B Y : Matrix (Fin 3) (Fin 3) K) (hA : IsIntegralMatrix (v := v) A) (hB : IsIntegralMatrix (v := v) B)
    (hNilpotentA : (A.map (reduce2 v)) ^ 3 = 0) (hNilpotentB : (B.map (reduce2 v)) ^ 3 = 0)
    (hY : Y.map θ = A * Y - Y * B) : IsIntegralMatrix (v := v) Y := by
  have hPiNe7 := ne_zero_of_val_eq_one hValOne21
  have hValPow4 : ∀ k : ℕ, v (π ^ k) = ((k : ℤ) : WithTop ℤ) := by
    intro k; rw [AddValuation.map_pow, hValOne21]; simp
  have step : ∀ k : ℕ, IsIntegralMatrix (v := v) (π ^ (k + 1) • Y) → IsIntegralMatrix (v := v) (π ^ k • Y) := by
    intro k hInduction
    set Z := π ^ (k + 1) • Y with hZEq15
    have hc : v ((k + 1 : ℕ) : K) = 0 := hn _ (by omega)
    have hc' : v ((k + 1 : ℕ) : K)⁻¹ = 0 := by rw [AddValuation.map_inv, hc]; simp
    have hAZSubZBEq : A * Z - Z * B = π ^ (k + 1) • Y.map θ := by
      rw [hY, hZEq15, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
    have hZTheta : Z.map θ = ((k + 1 : ℕ) : K) • Z + (A * Z - Z * B) := by
      rw [hAZSubZBEq]
      ext i j
      simp only [hZEq15, map_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Derivation.leibniz,
        Derivation.leibniz_pow, hπ]
      simp only [smul_eq_mul, nsmul_eq_mul]
      push_cast
      ring
    have hc0 : (0 : WithTop ℤ) ≤ v ((k + 1 : ℕ) : K) := hc.symm.le
    have hReducedZZero : ((Z.map θ).map (reduce2 v)) = 0 := by
      ext i j; exact reduce_eq_zero_of_one_le (hO _ (hInduction i j))
    rw [hZTheta, reduce_matrix_add (integral_matrix_smul hc0 hInduction) (integral_matrix_sub (integral_matrix_mul hA hInduction) (integral_matrix_mul hInduction hB)),
      reduce_matrix_sub (integral_matrix_mul hA hInduction) (integral_matrix_mul hInduction hB), reduce_matrix_mul2 hA hInduction, reduce_matrix_mul2 hInduction hB,
      reduce_matrix_smul hc0 hInduction] at hReducedZZero
    have hu : IsUnit (reduce2 v ((k + 1 : ℕ) : K)) := by
      refine IsUnit.of_mul_eq_one (reduce2 v ((k + 1 : ℕ) : K)⁻¹) ?_
      rw [← reduction_mul5 hc0 hc'.symm.le, mul_inv_cancel₀ (by intro h; rw [h, AddValuation.map_zero] at hc; exact absurd hc WithTop.top_ne_zero),
        reduction_one3]
    have h0 := eq_zero_of_unit_smul_nilpotent_diff (A.map (reduce2 v)) (B.map (reduce2 v)) (Z.map (reduce2 v))
      (-reduce2 v ((k + 1 : ℕ) : K)) hu.neg hNilpotentA hNilpotentB (by rw [neg_smul]; exact (neg_eq_of_add_eq_zero_left hReducedZZero).symm ▸ by abel)
    intro i j
    have h1 : 1 ≤ v (Z i j) := by
      have := congrFun (congrFun h0 i) j
      simp only [map_apply, Matrix.zero_apply] at this
      exact (reduce_eq_zero_iff (hInduction i j)).1 this
    have h2 : Z i j = π * (π ^ k • Y) i j := by simp [hZEq15, pow_succ]; ring
    rw [h2, AddValuation.map_mul, hValOne21] at h1
    have : (1 : WithTop ℤ) + 0 ≤ 1 + v ((π ^ k • Y) i j) := by simpa using h1
    exact (WithTop.add_le_add_iff_left WithTop.one_ne_top).1 this
  have desc : ∀ j k : ℕ, IsIntegralMatrix (v := v) (π ^ (k + j) • Y) → IsIntegralMatrix (v := v) (π ^ k • Y) := by
    intro j
    induction j with
    | zero => intro k h; simpa using h
    | succ j ih => intro k h; exact ih k (step (k + j) (by rwa [← add_assoc] at h))
  have hEventuallyValNonneg : ∀ i j, ∀ᶠ k in Filter.atTop, 0 ≤ v ((π ^ k • Y) i j) := by
    intro i j
    by_cases hy : Y i j = 0
    · exact Filter.Eventually.of_forall fun k => by simp [hy]
    · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 fun h => hy ((AddValuation.top_iff v).1 h)
      refine Filter.eventually_atTop.2 ⟨n.natAbs, fun k hk => ?_⟩
      rw [Matrix.smul_apply, smul_eq_mul, AddValuation.map_mul, hValPow4, ← hn, ← WithTop.coe_add]
      exact WithTop.coe_nonneg.2 (by omega)
  have ev : ∀ᶠ k in Filter.atTop, IsIntegralMatrix (v := v) (π ^ k • Y) := by
    simp only [IsIntegralMatrix]
    rw [Filter.eventually_all]; intro i; rw [Filter.eventually_all]; exact hEventuallyValNonneg i
  obtain ⟨k, hk⟩ := ev.exists
  have := desc k 0 (by simpa using hk)
  simpa using this

end IsDerivationAlong2

end CyclicIsogenyBounds.M.LegendreTransportValuations

namespace CyclicIsogenyBounds.M.LegendreTransportValuations

open Matrix

section Conj

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] (v : AddValuation K (WithTop ℤ))
  (θ : Derivation R K K)

noncomputable def indicatorWeight (x : K) : Fin 3 → K := if v x < 0 then ![x, 1, x⁻¹] else ![1, 1, 1]

noncomputable def gaugedLegendreConnection (x : K) : Matrix (Fin 3) (Fin 3) K :=
  θ x • (diagonal (indicatorWeight v x) * legendreConnectionMatrix x * diagonal (fun i => (indicatorWeight v x i)⁻¹)) +
    diagonal (fun i => θ (indicatorWeight v x i) / indicatorWeight v x i)

variable {v}

theorem gauge_entry_ne_zero {x : K} (hx : x ≠ 0) (i : Fin 3) : indicatorWeight v x i ≠ 0 := by
  unfold indicatorWeight; split_ifs <;> fin_cases i <;> simp [hx]

theorem diagonal_conj_transport_eq (g' g : Fin 3 → K) (hg' : ∀ i, g' i ≠ 0) (hg : ∀ i, g i ≠ 0)
    (Ψ B' B : Matrix (Fin 3) (Fin 3) K) (c' c : K)
    (hΨ : Ψ.map θ = c' • (B' * Ψ) - c • (Ψ * B)) :
    (diagonal g' * Ψ * diagonal (fun i => (g i)⁻¹)).map θ =
      (c' • (diagonal g' * B' * diagonal (fun i => (g' i)⁻¹)) +
          diagonal (fun i => θ (g' i) / g' i)) * (diagonal g' * Ψ * diagonal (fun i => (g i)⁻¹)) -
        (diagonal g' * Ψ * diagonal (fun i => (g i)⁻¹)) *
          (c • (diagonal g * B * diagonal (fun i => (g i)⁻¹)) +
            diagonal (fun i => θ (g i) / g i)) := by
  have e : ∀ i j, θ (Ψ i j) = c' * ∑ k, B' i k * Ψ k j - c * ∑ k, Ψ i k * B k j := by
    intro i j
    have := congrFun (congrFun hΨ i) j
    simpa [Matrix.mul_apply] using this
  have hGPrimeZero := hg' 0
  have hGPrimeOne := hg' 1
  have hGPrimeTwo := hg' 2
  have hg0 := hg 0
  have hg1 := hg 1
  have hg2 := hg 2
  ext i j
  simp only [map_apply, diagonal_mul, mul_diagonal, Matrix.sub_apply, Matrix.mul_apply,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_three, diagonal_apply,
    Derivation.leibniz, Derivation.leibniz_inv, e]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three, e, Derivation.leibniz_inv] <;> field_simp <;> ring

end Conj

end CyclicIsogenyBounds.M.LegendreTransportValuations

namespace CyclicIsogenyBounds.M.LegendreTransportValuations

open Matrix

section IsNoetherNormal

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] {v : AddValuation K (WithTop ℤ)}
  (θ : Derivation R K K) {π : K}

theorem reduction_zero2 : reduce2 v (0 : K) = 0 := reduce_eq_zero_of_one_le (by simp)

theorem reduce_two : reduce2 v (2 : K) = 2 := by
  rw [show (2 : K) = 1 + 1 by norm_num, reduction_add3 (by simp) (by simp), reduction_one3]; norm_num

theorem gauged_connection_integral (hπ : θ π = π) (hValOne21 : v π = 1) (hO : ∀ g, 0 ≤ v g → 1 ≤ v (θ g))
    (h2 : v (2 : K) = 0) {x : K} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    IsIntegralMatrix (v := v) (gaugedLegendreConnection v θ x) ∧ ((gaugedLegendreConnection v θ x).map (reduce2 v)) ^ 3 = 0 := by
  have hXSubOneNeZero : x - 1 ≠ 0 := sub_ne_zero.2 hx1
  have h2' : (0 : WithTop ℤ) ≤ v (2 : K) := h2.symm.le
  have hTwoNeZero : (2 : K) ≠ 0 := by
    intro h; rw [h, AddValuation.map_zero] at h2; exact WithTop.top_ne_zero h2
  have hValInvTwoNonneg : 0 ≤ v (2 : K)⁻¹ := by rw [AddValuation.map_inv, h2]; simp
  have hsub : θ (x - 1) = θ x := by simp
  have lx := val_theta_div_nonneg θ hπ hValOne21 hO hx0
  have hValTheta := val_theta_div_nonneg θ hπ hValOne21 hO hXSubOneNeZero
  by_cases hx : v x < 0
  · set lm := θ x / x with hlm
    set mu := θ x / (x - 1) with hMuEq5
    have hN : gaugedLegendreConnection v θ x = !![lm, mu, 0; -(lm * 2⁻¹), 0, mu * 2⁻¹; 0, -lm, -lm] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [gaugedLegendreConnection, indicatorWeight, hx, legendreConnectionMatrix, connectionMatrix, CyclicIsogenyBounds.a, Matrix.mul_apply, Fin.sum_univ_three,
          Derivation.leibniz_inv, hlm, hMuEq5] <;> field_simp <;> ring
    have hValLmNonneg : 0 ≤ v lm := lx
    have hValMuNonneg : 0 ≤ v mu := by rw [hMuEq5, ← hsub]; exact hValTheta
    have hinv : 1 ≤ v (x - 1)⁻¹ := by
      rw [AddValuation.map_inv, v.map_sub_eq_of_lt_left (by rw [v.map_one]; exact hx)]
      obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt hx)
      rw [← hn] at hx ⊢
      rw [← WithTop.LinearOrderedAddCommGroup.coe_neg, ← WithTop.coe_one, WithTop.coe_le_coe]
      have : n < 0 := by exact_mod_cast hx
      omega
    have hdiff : 1 ≤ v (lm - mu) := by
      have e : lm - mu = -(lm * (x - 1)⁻¹) := by
        rw [hlm, hMuEq5]; field_simp; ring
      rw [e, AddValuation.map_neg, AddValuation.map_mul]
      calc (1 : WithTop ℤ) = 0 + 1 := by simp
        _ ≤ _ := add_le_add hValLmNonneg hinv
    set h := reduce2 v (lm * 2⁻¹) with hh
    have hl : reduce2 v lm = 2 * h := by
      rw [hh, show lm = 2 * (lm * 2⁻¹) by field_simp, reduction_mul5 h2' (val_mul_nonneg hValLmNonneg hValInvTwoNonneg), reduce_two]
      congr 1
      rw [show 2 * (lm * 2⁻¹) * 2⁻¹ = lm * 2⁻¹ by field_simp]
    have hDecompEq3 : reduce2 v lm = reduce2 v mu := reduce_eq_of_sub_valuation_ge_one hValLmNonneg hValMuNonneg hdiff
    have hm : reduce2 v mu = 2 * h := hDecompEq3 ▸ hl
    have hReduceMuHalfEqH : reduce2 v (mu * 2⁻¹) = h := by
      rw [reduction_mul5 hValMuNonneg hValInvTwoNonneg, hh, reduction_mul5 hValLmNonneg hValInvTwoNonneg, hDecompEq3]
    have e1 : reduce2 v (-(lm * 2⁻¹)) = -h := reduction_neg (val_mul_nonneg hValLmNonneg hValInvTwoNonneg)
    have e2 : reduce2 v (-lm) = -(2 * h) := by rw [reduction_neg hValLmNonneg, hl]
    have hR : (gaugedLegendreConnection v θ x).map (reduce2 v) = !![2 * h, 2 * h, 0; -h, 0, h; 0, -(2 * h), -(2 * h)] := by
      rw [hN]; ext i j
      fin_cases i <;> fin_cases j <;> simp [hl, hm, hReduceMuHalfEqH, e1, e2, reduction_zero2]
    refine ⟨?_, ?_⟩
    · intro i j
      rw [hN]
      fin_cases i <;> fin_cases j <;>
        first | exact hValLmNonneg | exact hValMuNonneg | exact valuation_neg_nonneg (val_mul_nonneg hValLmNonneg hValInvTwoNonneg) | exact val_mul_nonneg hValMuNonneg hValInvTwoNonneg | exact valuation_neg_nonneg hValLmNonneg | simp
    · rw [hR]; ext i j
      fin_cases i <;> fin_cases j <;> simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  · set nu := θ x * CyclicIsogenyBounds.a x with hUnit
    have hN : gaugedLegendreConnection v θ x = !![0, 2 * nu, 0; -(θ x * 2⁻¹), 0, nu; 0, -θ x, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [gaugedLegendreConnection, indicatorWeight, hx, legendreConnectionMatrix, connectionMatrix, Matrix.mul_apply, Fin.sum_univ_three, hUnit] <;>
        first | ring1 | simp [hTwoNeZero]
    have hOneLeThetaVal : 1 ≤ v (θ x) := hO x (not_lt.1 hx)
    have hValThetaNonneg : 0 ≤ v (θ x) := le_trans zero_le_one hOneLeThetaVal
    have hNuValNonneg : 0 ≤ v nu := by
      have e : nu = 2⁻¹ * (θ (x - 1) / (x - 1) - θ x / x) := by
        rw [hsub, hUnit]; unfold CyclicIsogenyBounds.a; field_simp; ring
      rw [e, sub_eq_add_neg]
      exact val_mul_nonneg hValInvTwoNonneg (val_add_nonneg hValTheta (valuation_neg_nonneg lx))
    have e1 : reduce2 v (-(θ x * 2⁻¹)) = 0 := by
      refine reduce_eq_zero_of_one_le ?_
      rw [AddValuation.map_neg, AddValuation.map_mul]
      calc (1 : WithTop ℤ) = 1 + 0 := by simp
        _ ≤ _ := add_le_add hOneLeThetaVal hValInvTwoNonneg
    have e2 : reduce2 v (-θ x) = 0 := reduce_eq_zero_of_one_le (by rwa [AddValuation.map_neg])
    have hTwoMulNu : reduce2 v (2 * nu) = 2 * reduce2 v nu := by rw [reduction_mul5 h2' hNuValNonneg, reduce_two]
    have hR : (gaugedLegendreConnection v θ x).map (reduce2 v) = !![0, 2 * reduce2 v nu, 0; 0, 0, reduce2 v nu; 0, 0, 0] := by
      rw [hN]; ext i j
      fin_cases i <;> fin_cases j <;> simp [e1, e2, hTwoMulNu, reduction_zero2]
    refine ⟨?_, ?_⟩
    · intro i j
      rw [hN]
      fin_cases i <;> fin_cases j <;>
        first | exact hNuValNonneg | exact val_mul_nonneg h2' hNuValNonneg | exact valuation_neg_nonneg hValThetaNonneg | exact valuation_neg_nonneg (val_mul_nonneg hValThetaNonneg hValInvTwoNonneg) | simp
    · rw [hR]; ext i j
      fin_cases i <;> fin_cases j <;> simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_three]

end IsNoetherNormal

end CyclicIsogenyBounds.M.LegendreTransportValuations

namespace CyclicIsogenyBounds.M.LegendreTransportValuations

open Matrix

section Loc

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] {v : AddValuation K (WithTop ℤ)}
  (θ : Derivation R K K) {π : K}

theorem gauged_transport_entry_integral (hπ : θ π = π) (hValOne21 : v π = 1) (hO : ∀ g, 0 ≤ v g → 1 ≤ v (θ g))
    (hn : ∀ n : ℕ, n ≠ 0 → v (n : K) = 0) {l l' : K} (hNe19 : l ≠ 0) (hNeZero33 : l ≠ 1)
    (hNeZero42 : l' ≠ 0) (hLPrimeNeOne : l' ≠ 1) (Ψ : Matrix (Fin 3) (Fin 3) K)
    (hΨ : Ψ.map θ = θ l' • (legendreConnectionMatrix l' * Ψ) - θ l • (Ψ * legendreConnectionMatrix l)) :
    0 ≤ v (indicatorWeight v l' 0 * Ψ 0 2 * (indicatorWeight v l 2)⁻¹) := by
  have h2 : v (2 : K) = 0 := by simpa using hn 2 (by norm_num)
  obtain ⟨hA, hNilpotentA⟩ := gauged_connection_integral θ hπ hValOne21 hO h2 hNeZero42 hLPrimeNeOne
  obtain ⟨hB, hNilpotentB⟩ := gauged_connection_integral θ hπ hValOne21 hO h2 hNe19 hNeZero33
  have heq := diagonal_conj_transport_eq θ (indicatorWeight v l') (indicatorWeight v l) (gauge_entry_ne_zero hNeZero42) (gauge_entry_ne_zero hNe19) Ψ (legendreConnectionMatrix l') (legendreConnectionMatrix l)
    (θ l') (θ l) hΨ
  have hY := integral_of_nilpotent_reductions θ hπ hValOne21 hO hn _ _ _ hA hB hNilpotentA hNilpotentB
    (show _ = gaugedLegendreConnection v θ l' * _ - _ * gaugedLegendreConnection v θ l from heq) 0 2
  simpa [diagonal_mul, mul_diagonal] using hY

end Loc

end CyclicIsogenyBounds.M.LegendreTransportValuations
