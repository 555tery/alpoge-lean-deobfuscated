/- Reading edition
Proves existence and uniqueness of zero-constant fixed points for maps improving
coefficient agreement and applies the criterion to a polynomial power series operator.
-/

import Mathlib

noncomputable section

open PowerSeries Finset

namespace ArithmeticCore.MilnorWood2.Genus2.HasUniversalTranslatedEvaluator.PowerSeriesFixedPoints

variable {R : Type} [CommRing R]

private def AgreeBelow (n : ℕ) (p q : PowerSeries R) : Prop := ∀ i < n, coeff i p = coeff i q

private theorem AgreeBelow.mono {n m : ℕ} {p q : PowerSeries R} (h : AgreeBelow n p q) (hm : m ≤ n) :
    AgreeBelow m p q := fun i hi => h i (by omega)

private theorem AgreeBelow.trans {n : ℕ} {p q u : PowerSeries R} (h : AgreeBelow n p q) (h' : AgreeBelow n q u) :
    AgreeBelow n p u := fun i hi => (h i hi).trans (h' i hi)

private theorem AgreeBelow.add {n : ℕ} {p p' q q' : PowerSeries R} (hp : AgreeBelow n p p') (hq : AgreeBelow n q q') :
    AgreeBelow n (p + q) (p' + q') := fun i hi => by simp [hp i hi, hq i hi]

private theorem AgreeBelow.sub2 {n : ℕ} {p p' q q' : PowerSeries R} (hp : AgreeBelow n p p') (hq : AgreeBelow n q q') :
    AgreeBelow n (p - q) (p' - q') := fun i hi => by simp [hp i hi, hq i hi]

private theorem AgreeBelow.mul {n : ℕ} {p p' q q' : PowerSeries R} (hp : AgreeBelow n p p') (hq : AgreeBelow n q q') :
    AgreeBelow n (p * q) (p' * q') := fun i hi => by
  rw [coeff_mul, coeff_mul]
  refine sum_congr rfl fun x hx => ?_
  have hx' := mem_antidiagonal.mp hx
  rw [hp x.1 (by omega), hq x.2 (by omega)]

private theorem AgreeBelow.pow {n : ℕ} {p p' : PowerSeries R} (hp : AgreeBelow n p p') (k : ℕ) :
    AgreeBelow n (p ^ k) (p' ^ k) := by
  induction k with
  | zero => exact fun _ _ => rfl
  | succ k ih => rw [pow_succ, pow_succ]; exact ih.mul hp

private theorem AgreeBelow.sum2 {n : ℕ} {ι : Type} (L : Finset ι) {p p' : ι → PowerSeries R}
    (h : ∀ i ∈ L, AgreeBelow n (p i) (p' i)) : AgreeBelow n (∑ i ∈ L, p i) (∑ i ∈ L, p' i) := fun k hk => by
  rw [map_sum, map_sum]
  exact sum_congr rfl fun i hi => h i hi k hk

private theorem AgreeBelow.mul_succ_of_constant_zero {n : ℕ} {p p' q q' : PowerSeries R} (hp0 : constantCoeff p = 0)
    (hSign2 : constantCoeff p' = 0) (hqPos2 : constantCoeff q = 0) (hqPos : constantCoeff q' = 0) (hp : AgreeBelow n p p')
    (hq : AgreeBelow n q q') : AgreeBelow (n + 1) (p * q) (p' * q') := fun i hi => by
  rw [coeff_mul, coeff_mul]
  refine sum_congr rfl fun x hx => ?_
  have hx' := mem_antidiagonal.mp hx
  rcases Nat.eq_zero_or_pos x.1 with h1 | h1
  · rw [h1, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, hp0, hSign2, zero_mul, zero_mul]
  rcases Nat.eq_zero_or_pos x.2 with h2 | h2
  · rw [h2, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, hqPos2, hqPos, mul_zero, mul_zero]
  rw [hp x.1 (by omega), hq x.2 (by omega)]

private theorem AgreeBelow.X_pow_mul_succ {n e : ℕ} (he : 1 ≤ e) {p p' : PowerSeries R} (hp : AgreeBelow n p p') :
    AgreeBelow (n + 1) (X ^ e * p) (X ^ e * p') := fun i hi => by
  rw [coeff_X_pow_mul', coeff_X_pow_mul']
  split_ifs with h
  · exact hp _ (by omega)
  · rfl

theorem exists_unique_contracting_fixed_point (Ψ : PowerSeries R → PowerSeries R)
    (h0 : ∀ p, constantCoeff p = 0 → constantCoeff (Ψ p) = 0)
    (h : ∀ (n : ℕ) (p q : PowerSeries R), constantCoeff p = 0 → constantCoeff q = 0 →
      (∀ i < n, coeff i p = coeff i q) → ∀ i < n + 1, coeff i (Ψ p) = coeff i (Ψ q)) :
    ∃! p, constantCoeff p = 0 ∧ Ψ p = p := by
  set u : ℕ → PowerSeries R := fun k => Ψ^[k] 0 with hu
  have hsucc : ∀ k, u (k + 1) = Ψ (u k) := fun k => Function.iterate_succ_apply' Ψ k 0
  have hu0 : ∀ k, constantCoeff (u k) = 0 := by
    intro k
    induction k with
    | zero => simp [hu]
    | succ k ih => rw [hsucc]; exact h0 _ ih
  have hStep17 : ∀ k, AgreeBelow k (u (k + 1)) (u k) := by
    intro k
    induction k with
    | zero => exact fun _ hi => absurd hi (Nat.not_lt_zero _)
    | succ k ih =>
      have := h k _ _ (hu0 (k + 1)) (hu0 k) ih
      intro i hi
      rw [hsucc (k + 1), this i hi, ← hsucc k]
  have hStable5 : ∀ k m, k ≤ m → AgreeBelow k (u m) (u k) := by
    intro k m hkm2
    induction m, hkm2 using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ m hkm2 ih => exact ((hStep17 m).mono hkm2).trans ih
  set p := PowerSeries.mk fun i => coeff i (u (i + 1)) with hp
  have hpu : ∀ n, AgreeBelow n p (u n) := by
    intro n i hi
    rw [hp, coeff_mk]
    exact (hStable5 (i + 1) n hi i (Nat.lt_succ_self i)).symm
  have hp0 : constantCoeff p = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hp, coeff_mk, coeff_zero_eq_constantCoeff_apply]
    exact hu0 1
  refine ⟨p, ⟨hp0, ?_⟩, ?_⟩
  · ext i
    rw [h i p (u i) hp0 (hu0 i) (hpu i) i (Nat.lt_succ_self i), ← hsucc, hp, coeff_mk]
  · rintro q ⟨hqPos2, hq⟩
    have hAgree : ∀ n, AgreeBelow n q p := by
      intro n
      induction n with
      | zero => exact fun _ hi => absurd hi (Nat.not_lt_zero _)
      | succ n ih =>
        have := h n q p hqPos2 hp0 ih
        intro i hi
        have hpf : Ψ p = p := by
          ext j
          rw [h j p (u j) hp0 (hu0 j) (hpu j) j (Nat.lt_succ_self j), ← hsucc, hp, coeff_mk]
        rw [← hq, ← hpf]
        exact this i hi
    ext i
    exact hAgree (i + 1) i (Nat.lt_succ_self i)

def rootCorrectionOperator (a b : ℕ) (t : R) (Y : PowerSeries R) {ι : Type} (L : Finset ι) (c : ι → R) (e f g : ι → ℕ)
    (P : PowerSeries R) : PowerSeries R :=
  C t * ((Y ^ b - 1) - P * ∑ j ∈ range a, ((1 + P) ^ j - 1) -
    ∑ i ∈ L, C (c i) * X ^ e i * Y ^ f i * (1 + P) ^ g i)

private theorem constant_coeff_power_sum_sub_one_zero {P : PowerSeries R} (hP : constantCoeff P = 0) (a : ℕ) :
    constantCoeff (∑ j ∈ range a, ((1 + P) ^ j - 1)) = 0 := by
  simp [hP]

theorem exists_unique_root_correction (a b : ℕ) (t : R) {Y : PowerSeries R} (hY : constantCoeff Y = 1) {ι : Type}
    (L : Finset ι) (c : ι → R) (e f g : ι → ℕ) (he : ∀ i ∈ L, 1 ≤ e i) :
    ∃! P, constantCoeff P = 0 ∧ rootCorrectionOperator a b t Y L c e f g P = P := by
  have hPointwise : ∀ (P : PowerSeries R), ∀ i ∈ L, C (c i) * X ^ e i * Y ^ f i * (1 + P) ^ g i =
      X ^ e i * (C (c i) * Y ^ f i * (1 + P) ^ g i) := fun _ _ _ => by ring
  apply exists_unique_contracting_fixed_point
  · intro P hP
    have hsum : constantCoeff (∑ i ∈ L, C (c i) * X ^ e i * Y ^ f i * (1 + P) ^ g i) = 0 := by
      rw [sum_congr rfl (hPointwise P), map_sum]
      refine sum_eq_zero fun i hi => ?_
      rw [map_mul, map_pow, constantCoeff_X, zero_pow (by have := he i hi; omega), zero_mul]
    simp only [rootCorrectionOperator, map_mul, map_sub, hsum, map_pow, hY, hP, constant_coeff_power_sum_sub_one_zero hP]
    simp
  · intro n P Q hP hQ hPQ
    have hPQ' : AgreeBelow n P Q := hPQ
    have h1 : AgreeBelow n (1 + P) (1 + Q) := AgreeBelow.add (fun _ _ => rfl) hPQ'
    have hT : AgreeBelow n (∑ j ∈ range a, ((1 + P) ^ j - 1)) (∑ j ∈ range a, ((1 + Q) ^ j - 1)) :=
      AgreeBelow.sum2 _ fun j _ => (h1.pow j).sub2 fun _ _ => rfl
    have hMainBound : AgreeBelow (n + 1) (P * ∑ j ∈ range a, ((1 + P) ^ j - 1)) (Q * ∑ j ∈ range a, ((1 + Q) ^ j - 1)) :=
      AgreeBelow.mul_succ_of_constant_zero hP hQ (constant_coeff_power_sum_sub_one_zero hP a) (constant_coeff_power_sum_sub_one_zero hQ a) hPQ' hT
    have hsum : AgreeBelow (n + 1) (∑ i ∈ L, C (c i) * X ^ e i * Y ^ f i * (1 + P) ^ g i)
        (∑ i ∈ L, C (c i) * X ^ e i * Y ^ f i * (1 + Q) ^ g i) := by
      rw [sum_congr rfl (hPointwise P), sum_congr rfl (hPointwise Q)]
      exact AgreeBelow.sum2 _ fun i hi =>
        AgreeBelow.X_pow_mul_succ (he i hi) (AgreeBelow.mul (fun _ _ => rfl) (h1.pow _))
    have imported_bound_spec : AgreeBelow (n + 1) (rootCorrectionOperator a b t Y L c e f g P) (rootCorrectionOperator a b t Y L c e f g Q) :=
      AgreeBelow.mul (fun _ _ => rfl) (AgreeBelow.sub2 (AgreeBelow.sub2 (fun _ _ => rfl) hMainBound) hsum)
    exact imported_bound_spec

end ArithmeticCore.MilnorWood2.Genus2.HasUniversalTranslatedEvaluator.PowerSeriesFixedPoints
