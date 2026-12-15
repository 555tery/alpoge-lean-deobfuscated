/- Reading edition
Extracts prescribed weighted degrees from sufficiently large exponent vectors to prove
coefficient ideal product and power identities and a differential power bound.
-/

import Mathlib
import R.AdditionalResults.D.DerivativeIdealsOfCommutativeAlgebras
import R.AdditionalResults.W.WeightedCoefficientIdeals

namespace SchemeGeometry

theorem weightedDegree_sub (m : ℕ) (c c' : ℕ → ℕ) (h : ∀ j, c' j ≤ c j) :
    weightedDegree3 m (fun j => c j - c' j) = weightedDegree3 m c - weightedDegree3 m c' := by
  have h2 : (fun j => (c j - c' j) + c' j) = c := funext fun j => Nat.sub_add_cancel (h j)
  have key : weightedDegree3 m (fun j => c j - c' j) + weightedDegree3 m c' = weightedDegree3 m c := by
    rw [← weightedDegree_add_fun m (fun j => c j - c' j) c', h2]
  omega

private theorem weightedDegree_single2 (m j q : ℕ) (hj : j ∈ Finset.range m) :
    weightedDegree3 m (fun i => if i = j then q else 0) = (m - j) * q := by
  simp only [weightedDegree_def]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    simp [hb]
  · intro hcon
    exact absurd hj hcon

theorem exists_subweight_of_large_degree (m L r : ℕ) (hL : 0 < L)
    (hdvd : ∀ w : ℕ, 1 ≤ w → w ≤ m → w ∣ L) (c : ℕ → ℕ)
    (hc : r * L + (m - 1) * L ≤ weightedDegree3 m c) :
    ∃ c' : ℕ → ℕ, (∀ j, c' j ≤ c j) ∧ weightedDegree3 m c' = r * L := by
  induction r generalizing c with
  | zero =>
      refine ⟨fun _ => 0, fun i => Nat.zero_le _, ?_⟩
      simp [weightedDegree_def]
  | succ r ih =>
      have hWPos : 0 < weightedDegree3 m c :=
        lt_of_lt_of_le (mul_pos (Nat.succ_pos r) hL) (le_trans (Nat.le_add_right _ _) hc)
      have hm : 0 < m := by
        rcases Nat.eq_zero_or_pos m with h0 | h0
        · rw [h0] at hWPos
          simp [weightedDegree_def] at hWPos
        · exact h0
      have hStrict3 : ∀ a b : ℕ, a < b → a ≤ b - 1 := by
        intro a b h
        omega
      have hex : ∃ j ∈ Finset.range m, L ≤ (m - j) * c j := by
        by_contra hcon
        push Not at hcon
        have h1 : weightedDegree3 m c ≤ ∑ _x ∈ Finset.range m, (L - 1) := by
          rw [weightedDegree_def]
          refine Finset.sum_le_sum ?_
          intro i hi
          exact hStrict3 _ _ (hcon i hi)
        have h2 : ∑ _x ∈ Finset.range m, (L - 1) = m * (L - 1) := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
        rw [h2] at h1
        have hA : m * (L - 1) + m = m * L := by
          have h' : L - 1 + 1 = L := Nat.sub_add_cancel hL
          calc m * (L - 1) + m = m * (L - 1 + 1) := by ring
            _ = m * L := by rw [h']
        have hB : (m - 1) * L + L = m * L := by
          have h' : m - 1 + 1 = m := Nat.sub_add_cancel hm
          calc (m - 1) * L + L = (m - 1 + 1) * L := by ring
            _ = m * L := by rw [h']
        have hC : L ≤ (r + 1) * L := by
          calc L = 1 * L := (one_mul L).symm
            _ ≤ (r + 1) * L := Nat.mul_le_mul (by omega) (le_refl L)
        have key : ∀ X Y Z W mm lower3 : ℕ,
            X + Y ≤ Z → Z + mm = W → Y + lower3 = W → lower3 ≤ X → 1 ≤ mm → False := by
          intro X Y Z W mm lower3 k1_2 k2 hLower8 hFirstTerm hMulLe18
          omega
        exact key ((r + 1) * L) ((m - 1) * L) (m * (L - 1)) (m * L) m L
          (le_trans hc h1) hA hB hC hm
      obtain ⟨j, hjMem5, hjSpec⟩ := hex
      have hjm : j < m := Finset.mem_range.mp hjMem5
      have hw0 : 0 < m - j := Nat.sub_pos_of_lt hjm
      have hw1 : 1 ≤ m - j := hw0
      obtain ⟨q, hq⟩ := hdvd (m - j) hw1 (Nat.sub_le m j)
      have hqc : q ≤ c j := by
        refine Nat.le_of_mul_le_mul_left ?_ hw0
        rw [← hq]
        exact hjSpec
      have hPointwiseLe2 : ∀ i, (if i = j then q else 0) ≤ c i := by
        intro i
        by_cases hij : i = j
        · rw [if_pos hij, hij]
          exact hqc
        · rw [if_neg hij]
          exact Nat.zero_le _
      have hu : weightedDegree3 m (fun i => if i = j then q else 0) = L := by
        rw [weightedDegree_single2 m j q hjMem5]
        exact hq.symm
      have hd : weightedDegree3 m (fun i => c i - (if i = j then q else 0)) = weightedDegree3 m c - L := by
        have h := weightedDegree_sub m c (fun i => if i = j then q else 0) hPointwiseLe2
        rw [hu] at h
        exact h
      have hDegreeLe17 : r * L + L + (m - 1) * L ≤ weightedDegree3 m c := by
        calc r * L + L + (m - 1) * L = (r + 1) * L + (m - 1) * L := by ring
          _ ≤ weightedDegree3 m c := hc
      have hc' : r * L + (m - 1) * L
          ≤ weightedDegree3 m (fun i => c i - (if i = j then q else 0)) := by
        rw [hd]
        have hSubLe9 : ∀ A B C W : ℕ, A + C + B ≤ W → A + B ≤ W - C := by
          intro A B C W h
          omega
        exact hSubLe9 _ _ _ _ hDegreeLe17
      obtain ⟨e, he1, hESq⟩ := ih (fun i => c i - (if i = j then q else 0)) hc'
      refine ⟨fun i => e i + (if i = j then q else 0), ?_, ?_⟩
      · intro i
        have h1 : e i ≤ c i - (if i = j then q else 0) := he1 i
        have h2 : (if i = j then q else 0) ≤ c i := hPointwiseLe2 i
        show e i + (if i = j then q else 0) ≤ c i
        by_cases hij : i = j
        · rw [if_pos hij] at h1 h2 ⊢
          omega
        · rw [if_neg hij] at h1 h2 ⊢
          omega
      · have hsplit : weightedDegree3 m (fun i => e i + (if i = j then q else 0))
            = weightedDegree3 m e + weightedDegree3 m (fun i => if i = j then q else 0) :=
          weightedDegree_add_fun m e (fun i => if i = j then q else 0)
        rw [hsplit, hESq, hu]
        ring

section Balanced

variable (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]

theorem coefficientIdeal_pow_le (J : Ideal S) (m a n : ℕ) :
    problemCoefficientIdeal k J m a ^ n ≤ problemCoefficientIdeal k J m (n * a) := by
  induction n with
  | zero => simp [coefficientIdeal_zero]
  | succ n ih =>
      calc problemCoefficientIdeal k J m a ^ (n + 1)
          = problemCoefficientIdeal k J m a ^ n * problemCoefficientIdeal k J m a := pow_succ _ _
        _ ≤ problemCoefficientIdeal k J m (n * a) * problemCoefficientIdeal k J m a := Ideal.mul_mono ih le_rfl
        _ ≤ problemCoefficientIdeal k J m (n * a + a) := coefficientIdeal_mul_le k J m _ _
        _ = problemCoefficientIdeal k J m ((n + 1) * a) := by
            rw [(by ring : n * a + a = (n + 1) * a)]

theorem coefficientIdeal_mul_eq_of_large (J : Ideal S) (m L : ℕ) (hL : 0 < L)
    (hdvd : ∀ w : ℕ, 1 ≤ w → w ≤ m → w ∣ L) (r t : ℕ) (ht : (m - 1) * L ≤ t) :
    problemCoefficientIdeal k J m (r * L) * problemCoefficientIdeal k J m t = problemCoefficientIdeal k J m (r * L + t) := by
  refine le_antisymm (coefficientIdeal_mul_le k J m _ _) ?_
  rw [coefficientIdeal_le_iff]
  intro c hc
  have hDegreeLe17 : r * L + (m - 1) * L ≤ weightedDegree3 m c :=
    le_trans (Nat.add_le_add_left ht (r * L)) hc
  obtain ⟨c', hcPrimeBound, hcPrimeLeOne⟩ := exists_subweight_of_large_degree m L r hL hdvd c hDegreeLe17
  have h2 : (fun j => c' j + (c j - c' j)) = c := funext fun j => Nat.add_sub_cancel' (hcPrimeBound j)
  have hsplit : monomialIdeal k J m c' * monomialIdeal k J m (fun j => c j - c' j)
      = monomialIdeal k J m c := by
    rw [monomialIdeal_mul_fun k J m c' (fun j => c j - c' j), h2]
  rw [← hsplit]
  refine Ideal.mul_mono ?_ ?_
  · exact monomialIdeal_le_coefficientIdeal k J m (r * L) c' (le_of_eq hcPrimeLeOne.symm)
  · refine monomialIdeal_le_coefficientIdeal k J m t _ ?_
    rw [weightedDegree_sub m c c' hcPrimeBound, hcPrimeLeOne]
    have hSubLe9 : ∀ A B W : ℕ, A + B ≤ W → B ≤ W - A := by
      intro A B W h
      omega
    exact hSubLe9 (r * L) t (weightedDegree3 m c) hc

theorem coefficientIdeal_pow_eq_of_large (J : Ideal S) (m L : ℕ) (hL : 0 < L)
    (hdvd : ∀ w : ℕ, 1 ≤ w → w ≤ m → w ∣ L) (r : ℕ) (hr : m - 1 ≤ r) (j : ℕ) (hj : 1 ≤ j) :
    problemCoefficientIdeal k J m (r * L) ^ j = problemCoefficientIdeal k J m (j * (r * L)) := by
  induction j with
  | zero => exact absurd hj (by omega)
  | succ n ih =>
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn
        simp
      · have hn1 : 1 ≤ n := hn
        have ihn := ih hn1
        have hmt : (m - 1) * L ≤ n * (r * L) := by
          calc (m - 1) * L ≤ r * L := Nat.mul_le_mul hr (le_refl L)
            _ = 1 * (r * L) := (one_mul _).symm
            _ ≤ n * (r * L) := Nat.mul_le_mul hn1 (le_refl (r * L))
        calc problemCoefficientIdeal k J m (r * L) ^ (n + 1)
            = problemCoefficientIdeal k J m (r * L) ^ n * problemCoefficientIdeal k J m (r * L) := pow_succ _ _
          _ = problemCoefficientIdeal k J m (n * (r * L)) * problemCoefficientIdeal k J m (r * L) := by rw [ihn]
          _ = problemCoefficientIdeal k J m (r * L) * problemCoefficientIdeal k J m (n * (r * L)) := mul_comm _ _
          _ = problemCoefficientIdeal k J m (r * L + n * (r * L)) :=
              coefficientIdeal_mul_eq_of_large k J m L hL hdvd r (n * (r * L)) hmt
          _ = problemCoefficientIdeal k J m ((n + 1) * (r * L)) := by
              rw [(by ring : r * L + n * (r * L) = (n + 1) * (r * L))]

theorem coefficientIdeal_deriv_pow_le (J : Ideal S) (m L : ℕ) (hL : 0 < L)
    (hdvd : ∀ w : ℕ, 1 ≤ w → w ≤ m → w ∣ L) (r : ℕ) (hr : m - 1 ≤ r) (i : ℕ) (hi : i < r * L) :
    iteratedDerivIdeal k i (problemCoefficientIdeal k J m (r * L)) ^ (r * L) ≤
      problemCoefficientIdeal k J m (r * L) ^ (r * L - i) := by
  have hi' : 1 ≤ r * L - i := Nat.one_le_iff_ne_zero.mpr (Nat.sub_ne_zero_of_lt hi)
  calc iteratedDerivIdeal k i (problemCoefficientIdeal k J m (r * L)) ^ (r * L)
      ≤ problemCoefficientIdeal k J m (r * L - i) ^ (r * L) :=
        Ideal.pow_right_mono (iteratedDeriv_coefficientIdeal_le k J m (r * L) i) (r * L)
    _ ≤ problemCoefficientIdeal k J m (r * L * (r * L - i)) := coefficientIdeal_pow_le k J m (r * L - i) (r * L)
    _ = problemCoefficientIdeal k J m ((r * L - i) * (r * L)) := by
        rw [Nat.mul_comm (r * L) (r * L - i)]
    _ = problemCoefficientIdeal k J m (r * L) ^ (r * L - i) :=
        (coefficientIdeal_pow_eq_of_large k J m L hL hdvd r hr (r * L - i) hi').symm

end Balanced

end SchemeGeometry
