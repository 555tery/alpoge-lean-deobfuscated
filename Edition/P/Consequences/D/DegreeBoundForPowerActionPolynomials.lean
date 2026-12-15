/- Reading edition
Combines degree bounds for sums and integer multiples to bound polynomial coordinate
representations of integer polynomials evaluated at a coordinate power endomorphism.
-/

module
public import P.Consequences.P.PolynomialRepresentabilityCalculus

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.PowerActionAnnihilatorStatement
open MvPolynomial nonzeroAnnihilatorOfDegreeBound

variable {κ : Type} [Field κ] {r n : ℕ}
  {law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) κ}
  {V : Type} [AddCommGroup V]
  (c : ProjectiveGroupCoords law V)

variable {c}

private theorem sub_map_bound {α β : V → V} {D : ℕ} (hα : polyRepresentable c α D)
    (hβ : polyRepresentable c β D) :
    polyRepresentable c (fun v => α v - β v) ((lawDegree law + 2) * D) := by
  simpa using hα.sub2 hβ

private theorem zero_map_bound {P : V → V} {d : ℕ} (hP : polyRepresentable c P d) :
    polyRepresentable c (fun _ => 0) ((lawDegree law + 2) * d) := by
  simpa using sub_map_bound hP hP

private theorem nsmul_map_bound_of_lt_two_pow {P : V → V} {d : ℕ} (hP : polyRepresentable c P d) :
    ∀ t m : ℕ, m < 2 ^ t →
      polyRepresentable c (fun v => m • P v) ((lawDegree law + 2) ^ (4 * t + 1) * d) := by
  set E := lawDegree law + 2
  have hEPos13 : 0 < E := by omega
  intro t
  induction t with
  | zero =>
    intro m hm
    obtain rfl : m = 0 := by simpa using hm
    simpa using zero_map_bound hP
  | succ t ih =>
    intro m hm
    set A := E ^ (4 * t + 1) * d with hA
    have hdBound : d ≤ A := Nat.le_mul_of_pos_left d (by positivity)
    have hEA : E * d ≤ A :=
      Nat.mul_le_mul_right d (by simpa using Nat.pow_le_pow_right hEPos13 (show 1 ≤ 4 * t + 1 by omega))
    have hAE : A ≤ E * A := Nat.le_mul_of_pos_left A hEPos13
    have hPowSplit11 : E ^ (4 * (t + 1) + 1) * d = E ^ 4 * A := by
      rw [hA, show 4 * (t + 1) + 1 = 4 + (4 * t + 1) by ring, pow_add, mul_assoc]
    obtain ⟨k, hm'⟩ := Nat.even_or_odd' m
    have hk : k < 2 ^ t := by rcases hm' with rfl | rfl <;> (rw [pow_succ] at hm; omega)
    have hK := ih k hk
    have hDataZ := (zero_map_bound hP).mono hEA
    have hneg : polyRepresentable c (fun v => -(k • P v)) (E * A) := by
      simpa using sub_map_bound hDataZ hK
    have heven : polyRepresentable c (fun v => (2 * k) • P v) (E * (E * A)) := by
      have h := sub_map_bound (hK.mono hAE) hneg
      have hf : (fun v => (2 * k) • P v) = fun v => k • P v - -(k • P v) := by
        funext v; rw [sub_neg_eq_add, two_mul, add_nsmul]
      rw [hf]; exact h
    have hTwentyFour : E * (E * A) ≤ E ^ 4 * A := by
      calc E * (E * A) = E ^ 2 * A := by ring
        _ ≤ E ^ 4 * A := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hEPos13 (by norm_num))
    rcases hm' with rfl | rfl
    · rw [hPowSplit11]; exact heven.mono hTwentyFour
    · have hNegBound2 : polyRepresentable c (fun v => -P v) (E * A) := by
        simpa using sub_map_bound hDataZ (hP.mono hdBound)
      have h := sub_map_bound heven (hNegBound2.mono (Nat.le_mul_of_pos_left _ hEPos13))
      have hf : (fun v => (2 * k + 1) • P v) = fun v => (2 * k) • P v - -P v := by
        funext v; rw [sub_neg_eq_add, add_nsmul, one_nsmul]
      rw [hf, hPowSplit11]
      refine h.mono ?_
      calc E * (E * (E * A)) = E ^ 3 * A := by ring
        _ ≤ E ^ 4 * A := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hEPos13 (by norm_num))

private theorem zsmul_map_bound_of_abs_lt_two_pow {P : V → V} {d : ℕ} (hP : polyRepresentable c P d) {s : ℕ}
    {a : ℤ} (ha : |a| < 2 ^ s) :
    polyRepresentable c (fun v => a • P v) ((lawDegree law + 2) ^ (4 * s + 2) * d) := by
  have hEPos13 : 0 < lawDegree law + 2 := by omega
  have hPowSplit11 : (lawDegree law + 2) ^ (4 * s + 2) * d =
      (lawDegree law + 2) * ((lawDegree law + 2) ^ (4 * s + 1) * d) := by
    ring
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg a
  · have hm : m < 2 ^ s := by
      have h0 : (m : ℤ) < 2 ^ s := by simpa using ha
      exact_mod_cast h0
    have h := nsmul_map_bound_of_lt_two_pow hP s m hm
    simp only [natCast_zsmul]
    rw [hPowSplit11]
    exact h.mono (Nat.le_mul_of_pos_left _ hEPos13)
  · have hm : m < 2 ^ s := by
      have h0 : (m : ℤ) < 2 ^ s := by simpa using ha
      exact_mod_cast h0
    have h := nsmul_map_bound_of_lt_two_pow hP s m hm
    have hDataZ := (zero_map_bound hP).mono (Nat.mul_le_mul_right d
      (show lawDegree law + 2 ≤ (lawDegree law + 2) ^ (4 * s + 1) by
        simpa using Nat.pow_le_pow_right hEPos13 (show 1 ≤ 4 * s + 1 by omega)))
    rw [hPowSplit11]
    simpa using sub_map_bound hDataZ h

private theorem sum_range_map_bound {f : ℕ → V → V} {D : ℕ} :
    ∀ n, (∀ i ≤ n, polyRepresentable c (f i) D) →
      polyRepresentable c (fun v => ∑ i ∈ Finset.range (n + 1), f i v)
        ((lawDegree law + 2) ^ (3 * n) * D) := by
  set E := lawDegree law + 2
  have hEPos13 : 0 < E := by omega
  intro n
  induction n with
  | zero => intro hf; simpa using hf 0 le_rfl
  | succ n ih =>
    intro hf
    have hS := ih fun i hi => hf i (by omega)
    have hDataZ := zero_map_bound (hf 0 (by omega))
    have hneg : polyRepresentable c (fun v => -f (n + 1) v) (E * (E * D)) := by
      simpa using
        sub_map_bound hDataZ ((hf (n + 1) le_rfl).mono (Nat.le_mul_of_pos_left D hEPos13))
    have hB1 : E ^ (3 * n) * D ≤ E ^ (3 * n + 2) * D :=
      Nat.mul_le_mul_right D (Nat.pow_le_pow_right hEPos13 (by omega))
    have hTwoLe : E * (E * D) ≤ E ^ (3 * n + 2) * D := by
      calc E * (E * D) = E ^ 2 * D := by ring
        _ ≤ E ^ (3 * n + 2) * D := Nat.mul_le_mul_right D (Nat.pow_le_pow_right hEPos13 (by omega))
    have h := sub_map_bound (hS.mono hB1) (hneg.mono hTwoLe)
    have hf' : (fun v => ∑ i ∈ Finset.range (n + 1 + 1), f i v) =
        fun v => ∑ i ∈ Finset.range (n + 1), f i v - -f (n + 1) v := by
      funext v; rw [Finset.sum_range_succ, sub_neg_eq_add]
    rw [hf']
    refine h.mono (le_of_eq ?_)
    rw [show 3 * (n + 1) = 3 * n + 2 + 1 by ring, pow_succ]
    ring

variable (c)

theorem polynomial_map_aeval_power_action {q : ℕ} (hq : 1 ≤ q) (π : Module.End ℤ V)
    (hπ : ∀ v x, c.Has v x → c.Has (π v) fun l => x l ^ q) (K s : ℕ) (φ : Polynomial ℤ)
    (hK : φ.natDegree ≤ K)
    (hCoeffLt3 : ∀ i, |φ.coeff i| < 2 ^ s) :
    polyRepresentable c ⇑(Polynomial.aeval π φ)
      ((lawDegree law + 2) ^ (3 * K + 2) * q ^ K * ((lawDegree law + 2) ^ 4) ^ s) := by
  have hQ : 0 < q := hq
  have hPointwise : ∀ i ≤ K, polyRepresentable c (fun v => φ.coeff i • (π ^ i) v)
      ((lawDegree law + 2) ^ (4 * s + 2) * q ^ K) := fun i hi =>
    zsmul_map_bound_of_abs_lt_two_pow ((polyRepresentable_pow c π hπ i).mono (Nat.pow_le_pow_right hQ hi))
      (hCoeffLt3 i)
  have hsum := sum_range_map_bound (f := fun i v => φ.coeff i • (π ^ i) v) K hPointwise
  have hFun : ⇑(Polynomial.aeval π φ) =
      fun v => ∑ i ∈ Finset.range (K + 1), φ.coeff i • (π ^ i) v := by
    funext v
    rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hK)]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  rw [hFun]
  refine hsum.mono (le_of_eq ?_)
  generalize lawDegree law + 2 = E
  rw [← pow_mul]
  ring

end ArithmeticResults.LogCotangent2.PowerActionAnnihilatorStatement
