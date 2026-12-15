/- Reading edition
Defines weighted monomials in iterated derivative ideals and the coefficient ideal as
their supremum above a weight threshold, then proves derivative bounds and, given a
hypersurface coordinate, exact iterated derivative identities.
-/

import Mathlib
import R.AdditionalResults.D.DerivativeIdealsOfCommutativeAlgebras

namespace SchemeGeometry

def weightedDegree3 (m : ℕ) (c : ℕ → ℕ) : ℕ := ∑ j ∈ Finset.range m, (m - j) * c j

theorem weightedDegree_def (m : ℕ) (c : ℕ → ℕ) :
    weightedDegree3 m c = ∑ j ∈ Finset.range m, (m - j) * c j := rfl

theorem weightedDegree_add_fun (m : ℕ) (c d : ℕ → ℕ) :
    weightedDegree3 m (fun j => c j + d j) = weightedDegree3 m c + weightedDegree3 m d := by
  simp [weightedDegree3, Nat.mul_add, Finset.sum_add_distrib]

theorem weightedDegree_add (m : ℕ) (c d : ℕ → ℕ) :
    weightedDegree3 m (c + d) = weightedDegree3 m c + weightedDegree3 m d :=
  weightedDegree_add_fun m c d

theorem weightedDegree_mul_fun (m n : ℕ) (c : ℕ → ℕ) :
    weightedDegree3 m (fun j => n * c j) = n * weightedDegree3 m c := by
  simp [weightedDegree3, Finset.mul_sum, Nat.mul_left_comm]

theorem weightedDegree_smul (m n : ℕ) (c : ℕ → ℕ) :
    weightedDegree3 m (n • c) = n * weightedDegree3 m c := by
  have : (n • c) = fun j => n * c j := by
    funext j
    simp [Pi.smul_apply, smul_eq_mul]
  rw [this, weightedDegree_mul_fun]

theorem weightedDegree_single (m i : ℕ) (hi : i ∈ Finset.range m) :
    weightedDegree3 m (Pi.single i 1) = m - i := by
  rw [weightedDegree_def, Finset.sum_eq_single i]
  · simp
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · intro hni
    exact absurd hi hni

theorem list_prod_map_range {M : Type*} [CommMonoid M] (f : ℕ → M) (m : ℕ) :
    (List.map f (List.range m)).prod = ∏ j ∈ Finset.range m, f j := by
  induction m with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ, List.map_append, List.prod_append, ih, Finset.prod_range_succ]
      simp

section MonomialProducts

variable (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]

def monomialIdeal (J : Ideal S) (m : ℕ) (c : ℕ → ℕ) : Ideal S :=
  ∏ j ∈ Finset.range m, iteratedDerivIdeal k j J ^ c j

theorem monomialIdeal_def (J : Ideal S) (m : ℕ) (c : ℕ → ℕ) :
    monomialIdeal k J m c = ∏ j ∈ Finset.range m, iteratedDerivIdeal k j J ^ c j := rfl

theorem monomialIdeal_zero (J : Ideal S) (m : ℕ) :
    monomialIdeal k J m (fun _ => 0) = ⊤ := by
  simp [monomialIdeal_def, Ideal.one_eq_top]

theorem monomialIdeal_mul_fun (J : Ideal S) (m : ℕ) (c d : ℕ → ℕ) :
    monomialIdeal k J m c * monomialIdeal k J m d = monomialIdeal k J m (fun j => c j + d j) := by
  rw [monomialIdeal_def, monomialIdeal_def, monomialIdeal_def, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => (pow_add _ _ _).symm

theorem monomialIdeal_mul (J : Ideal S) (m : ℕ) (c d : ℕ → ℕ) :
    monomialIdeal k J m c * monomialIdeal k J m d = monomialIdeal k J m (c + d) :=
  monomialIdeal_mul_fun k J m c d

private theorem prod_pow_pow (J : Ideal S) (m n : ℕ) (c : ℕ → ℕ) :
    (∏ j ∈ Finset.range m, iteratedDerivIdeal k j J ^ c j) ^ n
      = ∏ j ∈ Finset.range m, iteratedDerivIdeal k j J ^ (n * c j) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.prod_range_succ, mul_pow, ih, Finset.prod_range_succ, ← pow_mul,
        Nat.mul_comm (c m) n]

theorem monomialIdeal_pow_fun (J : Ideal S) (m n : ℕ) (c : ℕ → ℕ) :
    monomialIdeal k J m c ^ n = monomialIdeal k J m (fun j => n * c j) := by
  rw [monomialIdeal_def, monomialIdeal_def]
  exact prod_pow_pow k J m n c

theorem monomialIdeal_pow (J : Ideal S) (m n : ℕ) (c : ℕ → ℕ) :
    monomialIdeal k J m c ^ n = monomialIdeal k J m (n • c) := by
  have h : (n • c) = fun j => n * c j := by
    funext j
    simp [Pi.smul_apply, smul_eq_mul]
  rw [h, monomialIdeal_pow_fun]

theorem monomialIdeal_single (J : Ideal S) (m i : ℕ) (hi : i ∈ Finset.range m) :
    monomialIdeal k J m (Pi.single i 1) = iteratedDerivIdeal k i J := by
  rw [monomialIdeal_def, Finset.prod_eq_single i]
  · simp
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · intro hni
    exact absurd hi hni

def problemCoefficientIdeal (J : Ideal S) (m s : ℕ) : Ideal S :=
  ⨆ c : ℕ → ℕ, ⨆ _ : s ≤ weightedDegree3 m c, monomialIdeal k J m c

theorem coefficientIdeal_def (J : Ideal S) (m s : ℕ) :
    problemCoefficientIdeal k J m s = ⨆ c : ℕ → ℕ, ⨆ _ : s ≤ weightedDegree3 m c, monomialIdeal k J m c := rfl

theorem monomialIdeal_le_coefficientIdeal (J : Ideal S) (m s : ℕ) (c : ℕ → ℕ)
    (hc : s ≤ weightedDegree3 m c) : monomialIdeal k J m c ≤ problemCoefficientIdeal k J m s :=
  le_iSup_of_le c (le_iSup_of_le hc le_rfl)

theorem coefficientIdeal_le_iff (J : Ideal S) (m s : ℕ) (K : Ideal S) :
    problemCoefficientIdeal k J m s ≤ K ↔ ∀ c : ℕ → ℕ, s ≤ weightedDegree3 m c → monomialIdeal k J m c ≤ K := by
  constructor
  · intro h c hc
    exact le_trans (monomialIdeal_le_coefficientIdeal k J m s c hc) h
  · intro h
    exact iSup_le fun c => iSup_le fun hc => h c hc

theorem coefficientIdeal_zero (J : Ideal S) (m : ℕ) : problemCoefficientIdeal k J m 0 = ⊤ := by
  refine eq_top_iff.mpr ?_
  rw [← monomialIdeal_zero k J m]
  exact monomialIdeal_le_coefficientIdeal k J m 0 (fun _ => 0) (Nat.zero_le _)

theorem coefficientIdeal_antitone (J : Ideal S) (m : ℕ) {s t : ℕ} (h : s ≤ t) :
    problemCoefficientIdeal k J m t ≤ problemCoefficientIdeal k J m s := by
  rw [coefficientIdeal_le_iff]
  intro c hc
  exact monomialIdeal_le_coefficientIdeal k J m s c (le_trans h hc)

theorem coefficientIdeal_mul_le (J : Ideal S) (m s t : ℕ) :
    problemCoefficientIdeal k J m s * problemCoefficientIdeal k J m t ≤ problemCoefficientIdeal k J m (s + t) := by
  rw [coefficientIdeal_def, coefficientIdeal_def, Submodule.iSup_mul]
  refine iSup_le fun c => ?_
  rw [Submodule.iSup_mul]
  refine iSup_le fun hc => ?_
  rw [Submodule.mul_iSup]
  refine iSup_le fun d => ?_
  rw [Submodule.mul_iSup]
  refine iSup_le fun hd => ?_
  rw [monomialIdeal_mul_fun]
  refine monomialIdeal_le_coefficientIdeal k J m _ _ ?_
  rw [weightedDegree_add_fun]
  exact Nat.add_le_add hc hd

private theorem mul_sup_le {R : Type*} [CommRing R] (B X Y T : Ideal R)
    (hX : B * X ≤ T) (hY : B * Y ≤ T) : B * (X ⊔ Y) ≤ T := by
  refine Ideal.mul_le.mpr ?_
  intro b hb z hz
  rcases Submodule.mem_sup.mp hz with ⟨x, hx, y, hy, rfl⟩
  rw [mul_add]
  exact Submodule.add_mem T (hX (Ideal.mul_mem_mul hb hx)) (hY (Ideal.mul_mem_mul hb hy))

private theorem derivIdeal_one {A : Type*} [CommRing A] {R : Type*} [CommRing R]
    [Algebra A R] : derivIdeal A (1 : Ideal R) = 1 := by
  rw [Ideal.one_eq_top]
  exact derivIdeal_top A

private theorem weightedDegree_eq_of_decrement (m i : ℕ) (hi : i < m) (c d : ℕ → ℕ)
    (hNonzero : ∀ j, j ≠ i → d j = c j) (hdi : d i + 1 = c i) :
    weightedDegree3 m c = weightedDegree3 m d + (m - i) := by
  have hmem : i ∈ Finset.range m := Finset.mem_range.mpr hi
  have hFactorC : weightedDegree3 m c
      = (m - i) * c i + ∑ j ∈ (Finset.range m).erase i, (m - j) * c j := by
    rw [weightedDegree_def]
    exact (Finset.add_sum_erase (Finset.range m) (fun j => (m - j) * c j) hmem).symm
  have hFactorD2 : weightedDegree3 m d
      = (m - i) * d i + ∑ j ∈ (Finset.range m).erase i, (m - j) * d j := by
    rw [weightedDegree_def]
    exact (Finset.add_sum_erase (Finset.range m) (fun j => (m - j) * d j) hmem).symm
  have h3 : ∑ j ∈ (Finset.range m).erase i, (m - j) * d j
      = ∑ j ∈ (Finset.range m).erase i, (m - j) * c j :=
    Finset.sum_congr rfl fun j hj => by rw [hNonzero j (Finset.ne_of_mem_erase hj)]
  rw [hFactorC, hFactorD2, h3, ← hdi]
  ring

private theorem monomialIdeal_eq_of_increment {A : Type*} [CommRing A] {R : Type*} [CommRing R]
    [Algebra A R] (J : Ideal R) (m i : ℕ) (hi : i < m) (c d : ℕ → ℕ)
    (hNonzero : ∀ j, j ≠ i → d j = c j) (hdi : d i = c i + 1) :
    monomialIdeal A J m d = iteratedDerivIdeal A i J * monomialIdeal A J m c := by
  have hmem : i ∈ Finset.range m := Finset.mem_range.mpr hi
  have hFactorD2 : monomialIdeal A J m d
      = iteratedDerivIdeal A i J ^ d i *
        ∏ j ∈ (Finset.range m).erase i, iteratedDerivIdeal A j J ^ d j := by
    rw [monomialIdeal_def]
    exact (Finset.mul_prod_erase (Finset.range m) (fun j => iteratedDerivIdeal A j J ^ d j) hmem).symm
  have hFactorC : monomialIdeal A J m c
      = iteratedDerivIdeal A i J ^ c i *
        ∏ j ∈ (Finset.range m).erase i, iteratedDerivIdeal A j J ^ c j := by
    rw [monomialIdeal_def]
    exact (Finset.mul_prod_erase (Finset.range m) (fun j => iteratedDerivIdeal A j J ^ c j) hmem).symm
  have h3 : ∏ j ∈ (Finset.range m).erase i, iteratedDerivIdeal A j J ^ d j
      = ∏ j ∈ (Finset.range m).erase i, iteratedDerivIdeal A j J ^ c j :=
    Finset.prod_congr rfl fun j hj => by rw [hNonzero j (Finset.ne_of_mem_erase hj)]
  rw [hFactorD2, hFactorC, h3, hdi, pow_succ]
  simp only [mul_comm, mul_assoc]

private theorem deriv_mul_monomial_le {A : Type*} [CommRing A] {R : Type*}
    [CommRing R] [Algebra A R] (J : Ideal R) (m s i : ℕ) (hi : i < m) (c d : ℕ → ℕ)
    (hNonzero : ∀ j, j ≠ i → d j = c j) (hdi : d i + 1 = c i) (hc : s + 1 ≤ weightedDegree3 m c) :
    iteratedDerivIdeal A (i + 1) J * monomialIdeal A J m d ≤ problemCoefficientIdeal A J m s := by
  have hw : weightedDegree3 m c = weightedDegree3 m d + (m - i) :=
    weightedDegree_eq_of_decrement m i hi c d hNonzero hdi
  rcases Nat.lt_or_ge (i + 1) m with hlt | hControl4
  · have hmono : monomialIdeal A J m (fun j => if j = i + 1 then d j + 1 else d j)
        = iteratedDerivIdeal A (i + 1) J * monomialIdeal A J m d :=
      monomialIdeal_eq_of_increment J m (i + 1) hlt d (fun j => if j = i + 1 then d j + 1 else d j)
        (fun j hj => by simp [hj]) (by simp)
    have hw' : weightedDegree3 m (fun j => if j = i + 1 then d j + 1 else d j)
        = weightedDegree3 m d + (m - (i + 1)) :=
      weightedDegree_eq_of_decrement m (i + 1) hlt (fun j => if j = i + 1 then d j + 1 else d j) d
        (fun j hj => by simp [hj]) (by simp)
    refine le_trans (le_of_eq hmono.symm)
      (monomialIdeal_le_coefficientIdeal A J m s (fun j => if j = i + 1 then d j + 1 else d j) ?_)
    omega
  · have hle : iteratedDerivIdeal A (i + 1) J * monomialIdeal A J m d ≤ monomialIdeal A J m d :=
      Ideal.mul_le.mpr fun r _ t ht => Ideal.mul_mem_left _ r ht
    refine le_trans hle (monomialIdeal_le_coefficientIdeal A J m s d ?_)
    omega

private theorem mul_derivIdeal_prod_le {A : Type*} [CommRing A] {R : Type*} [CommRing R]
    [Algebra A R] (J T : Ideal R) (c : ℕ → ℕ) :
    ∀ (n : ℕ) (B : Ideal R),
      B * (∏ j ∈ Finset.range n, iteratedDerivIdeal A j J ^ c j) ≤ T →
      (∀ i, i < n → ∀ d : ℕ → ℕ, (∀ j, j ≠ i → d j = c j) → d i + 1 = c i →
        B * (iteratedDerivIdeal A (i + 1) J *
          ∏ j ∈ Finset.range n, iteratedDerivIdeal A j J ^ d j) ≤ T) →
      B * derivIdeal A (∏ j ∈ Finset.range n, iteratedDerivIdeal A j J ^ c j) ≤ T := by
  intro n
  induction n with
  | zero =>
      intro B h1 _
      rw [Finset.range_zero, Finset.prod_empty, derivIdeal_one, mul_one]
      rw [Finset.range_zero, Finset.prod_empty, mul_one] at h1
      exact h1
  | succ n ih =>
      intro B h1 h2
      rw [Finset.prod_range_succ] at h1
      rw [Finset.prod_range_succ]
      refine le_trans (Ideal.mul_mono le_rfl (derivIdeal_mul_le A _ _)) ?_
      refine mul_sup_le B _ _ T ?_ ?_
      · rcases Nat.eq_zero_or_pos (c n) with h0 | hpos
        · rw [h0, pow_zero, mul_one] at h1
          rw [h0, pow_zero, derivIdeal_one, mul_one]
          exact h1
        · obtain ⟨e, he⟩ : ∃ e, c n = e + 1 := ⟨c n - 1, by omega⟩
          have hProdLow : (∏ j ∈ Finset.range n, iteratedDerivIdeal A j J ^ (if j = n then e else c j))
              = ∏ j ∈ Finset.range n, iteratedDerivIdeal A j J ^ c j :=
            Finset.prod_congr rfl fun j hj => by
              rw [if_neg (Nat.ne_of_lt (Finset.mem_range.mp hj))]
          have hPowSimp : iteratedDerivIdeal A n J ^ (if n = n then e else c n)
              = iteratedDerivIdeal A n J ^ e := by simp
          have hProdSucc : (∏ j ∈ Finset.range (n + 1),
                iteratedDerivIdeal A j J ^ (if j = n then e else c j))
              = (∏ j ∈ Finset.range n, iteratedDerivIdeal A j J ^ c j) *
                iteratedDerivIdeal A n J ^ e := by
            rw [Finset.prod_range_succ, hProdLow, hPowSimp]
          have hd : B * (iteratedDerivIdeal A (n + 1) J *
              ((∏ j ∈ Finset.range n, iteratedDerivIdeal A j J ^ c j) *
                iteratedDerivIdeal A n J ^ e)) ≤ T := by
            rw [← hProdSucc]
            exact h2 n (Nat.lt_succ_self n) (fun j => if j = n then e else c j)
              (fun j hj => by simp [hj]) (by simp [he])
          have hDerivLe : derivIdeal A (iteratedDerivIdeal A n J ^ c n)
              ≤ iteratedDerivIdeal A n J ^ e * iteratedDerivIdeal A (n + 1) J := by
            rw [he, iteratedDerivIdeal_succ]
            exact derivIdeal_pow_succ_le_mul A (iteratedDerivIdeal A n J) e
          refine le_trans (Ideal.mul_mono le_rfl (Ideal.mul_mono le_rfl hDerivLe)) ?_
          refine le_trans (le_of_eq ?_) hd
          simp only [mul_comm, mul_left_comm, mul_assoc]
      · have heq : B * (iteratedDerivIdeal A n J ^ c n *
            derivIdeal A (∏ j ∈ Finset.range n, iteratedDerivIdeal A j J ^ c j))
            = (B * iteratedDerivIdeal A n J ^ c n) *
              derivIdeal A (∏ j ∈ Finset.range n, iteratedDerivIdeal A j J ^ c j) :=
          (mul_assoc _ _ _).symm
        rw [heq]
        refine ih (B * iteratedDerivIdeal A n J ^ c n) ?_ ?_
        · refine le_trans (le_of_eq ?_) h1
          simp only [mul_comm, mul_assoc]
        · intro i hi d hNonzero hdi
          have hd := h2 i (Nat.lt_succ_of_lt hi) d hNonzero hdi
          rw [Finset.prod_range_succ, hNonzero n (by omega : n ≠ i)] at hd
          refine le_trans (le_of_eq ?_) hd
          simp only [mul_comm, mul_left_comm, mul_assoc]

theorem derivIdeal_coefficientIdeal_succ_le (J : Ideal S) (m s : ℕ) :
    derivIdeal k (problemCoefficientIdeal k J m (s + 1)) ≤ problemCoefficientIdeal k J m s := by
  rw [coefficientIdeal_def k J m (s + 1)]
  refine (derivIdeal_iSup_le k _).trans (iSup_le ?_)
  intro c
  refine (derivIdeal_iSup_le k _).trans (iSup_le ?_)
  intro hc
  rw [monomialIdeal_def]
  refine le_trans (le_of_eq (one_mul _).symm) ?_
  refine mul_derivIdeal_prod_le J (problemCoefficientIdeal k J m s) c m 1 ?_ ?_
  · rw [one_mul]
    exact monomialIdeal_le_coefficientIdeal k J m s c (by omega)
  · intro i hi d hNonzero hdi
    rw [one_mul]
    exact deriv_mul_monomial_le J m s i hi c d hNonzero hdi hc

theorem iteratedDeriv_coefficientIdeal_le (J : Ideal S) (m s j : ℕ) :
    iteratedDerivIdeal k j (problemCoefficientIdeal k J m s) ≤ problemCoefficientIdeal k J m (s - j) := by
  induction j with
  | zero =>
      simp only [iteratedDerivIdeal_zero, Nat.sub_zero]
      exact le_rfl
  | succ j ih =>
      rw [iteratedDerivIdeal_succ]
      refine le_trans (derivIdeal_monotone k ih) ?_
      rcases Nat.eq_zero_or_pos (s - j) with h | h
      · have hsj : s - (j + 1) = 0 := by omega
        rw [hsj, coefficientIdeal_zero]
        exact le_top
      · obtain ⟨t, ht⟩ : ∃ t, s - j = t + 1 := ⟨s - j - 1, by omega⟩
        have hsj : s - (j + 1) = t := by omega
        rw [ht, hsj]
        exact derivIdeal_coefficientIdeal_succ_le k J m t

theorem iteratedDeriv_mul_deriv_le (J : Ideal S) (m s : ℕ) (hs : 1 ≤ s) :
    iteratedDerivIdeal k (s - 1) (problemCoefficientIdeal k J m s) * derivIdeal k (problemCoefficientIdeal k J m s) ≤
      problemCoefficientIdeal k J m s := by
  have hss : s - (s - 1) = 1 := by omega
  have hsum : 1 + (s - 1) = s := by omega
  have h1 : iteratedDerivIdeal k (s - 1) (problemCoefficientIdeal k J m s) ≤ problemCoefficientIdeal k J m 1 := by
    have h := iteratedDeriv_coefficientIdeal_le k J m s (s - 1)
    rwa [hss] at h
  have h2 : derivIdeal k (problemCoefficientIdeal k J m s) ≤ problemCoefficientIdeal k J m (s - 1) := by
    have h := iteratedDeriv_coefficientIdeal_le k J m s 1
    rwa [iteratedDerivIdeal_one] at h
  refine le_trans (Ideal.mul_mono h1 h2) ?_
  have h3 := coefficientIdeal_mul_le k J m 1 (s - 1)
  rwa [hsum] at h3

private theorem exists_ne_zero_of_weightedDegree_pos {m : ℕ} {c : ℕ → ℕ}
    (hc : 1 ≤ weightedDegree3 m c) : ∃ j ∈ Finset.range m, c j ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hz : weightedDegree3 m c = 0 := by
    rw [weightedDegree_def]
    exact Finset.sum_eq_zero fun j hj => by rw [hcon j hj, Nat.mul_zero]
  rw [hz] at hc
  exact Nat.not_succ_le_zero 0 hc

theorem coefficientIdeal_one_le (J : Ideal S) (m : ℕ) (_hm : 1 ≤ m) :
    problemCoefficientIdeal k J m 1 ≤ iteratedDerivIdeal k (m - 1) J := by
  rw [coefficientIdeal_le_iff]
  intro c hc
  obtain ⟨j, hj, hcj⟩ := exists_ne_zero_of_weightedDegree_pos hc
  have hjm : j ≤ m - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hj)
  refine le_trans ?_ (iteratedDerivIdeal_mono_order k hjm J)
  have hsplit : iteratedDerivIdeal k j J ^ c j *
      ∏ x ∈ (Finset.range m).erase j, iteratedDerivIdeal k x J ^ c x =
      ∏ x ∈ Finset.range m, iteratedDerivIdeal k x J ^ c x :=
    Finset.mul_prod_erase (Finset.range m) (fun x => iteratedDerivIdeal k x J ^ c x) hj
  rw [monomialIdeal_def, ← hsplit]
  exact le_trans Ideal.mul_le_left (Ideal.pow_le_self hcj)

theorem mul_coefficientIdeal_le_iff (I J : Ideal S) (m s : ℕ) (K : Ideal S) :
    I * problemCoefficientIdeal k J m s ≤ K ↔
      ∀ c : ℕ → ℕ, s ≤ weightedDegree3 m c → I * monomialIdeal k J m c ≤ K := by
  constructor
  · intro h c hc
    exact le_trans (Ideal.mul_mono le_rfl (monomialIdeal_le_coefficientIdeal k J m s c hc)) h
  · intro h
    rw [coefficientIdeal_def, Submodule.mul_iSup]
    refine iSup_le fun c => ?_
    rw [Submodule.mul_iSup]
    exact iSup_le fun hc => h c hc

theorem span_pow_mul_monomial_le (J : Ideal S) (m : ℕ) (hm : 1 ≤ m) {x : S}
    (hx : x ∈ iteratedDerivIdeal k (m - 1) J) (n : ℕ) (c : ℕ → ℕ) :
    Ideal.span {x ^ n} * monomialIdeal k J m c ≤ problemCoefficientIdeal k J m (weightedDegree3 m c + n) := by
  have hmem : (m - 1) ∈ Finset.range m := Finset.mem_range.mpr (by omega)
  have hSpanLe : Ideal.span {x ^ n} ≤ monomialIdeal k J m (n • Pi.single (m - 1) 1) := by
    rw [← monomialIdeal_pow, monomialIdeal_single k J m (m - 1) hmem,
      Ideal.span_singleton_le_iff_mem]
    exact Ideal.pow_mem_pow hx n
  refine le_trans (Ideal.mul_mono hSpanLe le_rfl) ?_
  rw [monomialIdeal_mul]
  refine monomialIdeal_le_coefficientIdeal k J m _ _ ?_
  rw [weightedDegree_add, weightedDegree_smul, weightedDegree_single m (m - 1) hmem]
  have hmm : m - (m - 1) = 1 := by omega
  rw [hmm]
  omega

theorem span_pow_mul_coefficientIdeal_le (J : Ideal S) (m : ℕ) (hm : 1 ≤ m) {x : S}
    (hx : x ∈ iteratedDerivIdeal k (m - 1) J) (n t : ℕ) :
    Ideal.span {x ^ n} * problemCoefficientIdeal k J m t ≤ problemCoefficientIdeal k J m (t + n) := by
  rw [mul_coefficientIdeal_le_iff]
  intro c hc
  refine le_trans (span_pow_mul_monomial_le k J m hm hx n c) ?_
  exact coefficientIdeal_antitone k J m (Nat.add_le_add_right hc n)

private theorem iteratedDeriv_le_coefficientIdeal (J : Ideal S) (m i : ℕ) :
    iteratedDerivIdeal k i J ≤ problemCoefficientIdeal k J m (m - i) := by
  rcases Nat.lt_or_ge i m with h | h
  · have hi : i ∈ Finset.range m := Finset.mem_range.mpr h
    have hle := monomialIdeal_le_coefficientIdeal k J m (m - i) (Pi.single i 1)
      (weightedDegree_single m i hi).ge
    rwa [monomialIdeal_single k J m i hi] at hle
  · have hmi : m - i = 0 := by omega
    rw [hmi, coefficientIdeal_zero]
    exact le_top

private theorem derivIdeal_monomialIdeal_base (J : Ideal S) (m : ℕ) (c : ℕ → ℕ)
    (hCoeffZero37 : ∀ j ∈ Finset.range m, c j = 0) :
    derivIdeal k (monomialIdeal k J m c) ≤ problemCoefficientIdeal k J m (weightedDegree3 m c - 1) := by
  have hw : weightedDegree3 m c = 0 := by
    rw [weightedDegree_def]
    exact Finset.sum_eq_zero fun j hj => by simp [hCoeffZero37 j hj]
  have hSubZero : weightedDegree3 m c - 1 = 0 := by omega
  rw [hSubZero, coefficientIdeal_zero]
  exact le_top

private theorem monomialIdeal_split (J : Ideal S) (m i n : ℕ) (c : ℕ → ℕ)
    (hi : i ∈ Finset.range m) (hn : c i = n + 1) :
    monomialIdeal k J m c
      = iteratedDerivIdeal k i J * monomialIdeal k J m (fun j => if j = i then n else c j) := by
  have hInvPowSucc : iteratedDerivIdeal k i J ^ c i
      * ∏ x ∈ (Finset.range m).erase i, iteratedDerivIdeal k x J ^ c x
      = ∏ x ∈ Finset.range m, iteratedDerivIdeal k x J ^ c x :=
    Finset.mul_prod_erase (Finset.range m) (fun x => iteratedDerivIdeal k x J ^ c x) hi
  have hDivAdd : iteratedDerivIdeal k i J ^ (if i = i then n else c i)
      * ∏ x ∈ (Finset.range m).erase i, iteratedDerivIdeal k x J ^ (if x = i then n else c x)
      = ∏ x ∈ Finset.range m, iteratedDerivIdeal k x J ^ (if x = i then n else c x) :=
    Finset.mul_prod_erase (Finset.range m)
      (fun x => iteratedDerivIdeal k x J ^ (if x = i then n else c x)) hi
  have hProdEq32 : ∏ x ∈ (Finset.range m).erase i,
        iteratedDerivIdeal k x J ^ (if x = i then n else c x)
      = ∏ x ∈ (Finset.range m).erase i, iteratedDerivIdeal k x J ^ c x :=
    Finset.prod_congr rfl fun x hx => by simp [Finset.ne_of_mem_erase hx]
  have hif : (if i = i then n else c i) = n := by simp
  rw [monomialIdeal_def, monomialIdeal_def, ← hInvPowSucc, ← hDivAdd, hProdEq32, hif, hn, pow_succ,
    mul_assoc, mul_left_comm]

private theorem weightedDegree_split (m i n : ℕ) (c : ℕ → ℕ) (hi : i ∈ Finset.range m)
    (hn : c i = n + 1) :
    weightedDegree3 m c = (m - i) + weightedDegree3 m (fun j => if j = i then n else c j) := by
  have hInvPowSucc : (m - i) * c i + ∑ x ∈ (Finset.range m).erase i, (m - x) * c x
      = ∑ x ∈ Finset.range m, (m - x) * c x :=
    Finset.add_sum_erase (Finset.range m) (fun x => (m - x) * c x) hi
  have hDivAdd : (m - i) * (if i = i then n else c i)
      + ∑ x ∈ (Finset.range m).erase i, (m - x) * (if x = i then n else c x)
      = ∑ x ∈ Finset.range m, (m - x) * (if x = i then n else c x) :=
    Finset.add_sum_erase (Finset.range m)
      (fun x => (m - x) * (if x = i then n else c x)) hi
  have hProdEq32 : ∑ x ∈ (Finset.range m).erase i, (m - x) * (if x = i then n else c x)
      = ∑ x ∈ (Finset.range m).erase i, (m - x) * c x :=
    Finset.sum_congr rfl fun x hx => by simp [Finset.ne_of_mem_erase hx]
  have hif : (if i = i then n else c i) = n := by simp
  rw [weightedDegree_def, weightedDegree_def, ← hInvPowSucc, ← hDivAdd, hProdEq32, hif, hn]
  generalize m - i = a
  ring

private theorem sum_range_split (m i n : ℕ) (c : ℕ → ℕ) (hi : i ∈ Finset.range m)
    (hn : c i = n + 1) :
    ∑ j ∈ Finset.range m, c j
      = (∑ j ∈ Finset.range m, (if j = i then n else c j)) + 1 := by
  have hInvPowSucc : c i + ∑ x ∈ (Finset.range m).erase i, c x
      = ∑ x ∈ Finset.range m, c x :=
    Finset.add_sum_erase (Finset.range m) (fun x => c x) hi
  have hDivAdd : (if i = i then n else c i)
      + ∑ x ∈ (Finset.range m).erase i, (if x = i then n else c x)
      = ∑ x ∈ Finset.range m, (if x = i then n else c x) :=
    Finset.add_sum_erase (Finset.range m) (fun x => if x = i then n else c x) hi
  have hProdEq32 : ∑ x ∈ (Finset.range m).erase i, (if x = i then n else c x)
      = ∑ x ∈ (Finset.range m).erase i, c x :=
    Finset.sum_congr rfl fun x hx => by simp [Finset.ne_of_mem_erase hx]
  have hif : (if i = i then n else c i) = n := by simp
  rw [← hInvPowSucc, ← hDivAdd, hProdEq32, hif, hn]
  exact add_right_comm n 1 _

private theorem derivIdeal_monomialIdeal_step (J : Ideal S) (m i : ℕ) (c d : ℕ → ℕ)
    (hi : i ∈ Finset.range m)
    (hM : monomialIdeal k J m c = iteratedDerivIdeal k i J * monomialIdeal k J m d)
    (hW : weightedDegree3 m c = (m - i) + weightedDegree3 m d)
    (hd : derivIdeal k (monomialIdeal k J m d) ≤ problemCoefficientIdeal k J m (weightedDegree3 m d - 1)) :
    derivIdeal k (monomialIdeal k J m c) ≤ problemCoefficientIdeal k J m (weightedDegree3 m c - 1) := by
  have him : i < m := Finset.mem_range.mp hi
  rw [hM]
  refine le_trans
    (derivIdeal_mul_le k (iteratedDerivIdeal k i J) (monomialIdeal k J m d)) ?_
  refine sup_le ?_ ?_
  · refine le_trans (Ideal.mul_mono (iteratedDeriv_le_coefficientIdeal k J m i) hd) ?_
    refine le_trans (coefficientIdeal_mul_le k J m (m - i) (weightedDegree3 m d - 1)) ?_
    exact coefficientIdeal_antitone k J m (by omega)
  · rw [← iteratedDerivIdeal_succ k i J]
    refine le_trans (Ideal.mul_mono
      (monomialIdeal_le_coefficientIdeal k J m (weightedDegree3 m d) d le_rfl)
      (iteratedDeriv_le_coefficientIdeal k J m (i + 1))) ?_
    refine le_trans (coefficientIdeal_mul_le k J m (weightedDegree3 m d) (m - (i + 1))) ?_
    exact coefficientIdeal_antitone k J m (by omega)

private theorem derivIdeal_monomialIdeal_le_aux (J : Ideal S) (m N : ℕ) :
    ∀ c : ℕ → ℕ, (∑ j ∈ Finset.range m, c j) ≤ N →
      derivIdeal k (monomialIdeal k J m c) ≤ problemCoefficientIdeal k J m (weightedDegree3 m c - 1) := by
  induction N with
  | zero =>
      intro c hc
      refine derivIdeal_monomialIdeal_base k J m c fun j hj => ?_
      exact Nat.le_zero.mp
        (le_trans (Finset.single_le_sum (fun x _ => Nat.zero_le (c x)) hj) hc)
  | succ N ih =>
      intro c hc
      by_cases hCoeffZero37 : ∀ j ∈ Finset.range m, c j = 0
      · exact derivIdeal_monomialIdeal_base k J m c hCoeffZero37
      · push Not at hCoeffZero37
        obtain ⟨i, hi, hci⟩ := hCoeffZero37
        obtain ⟨n, hn⟩ : ∃ n, c i = n + 1 := ⟨c i - 1, by omega⟩
        have hsub : (∑ j ∈ Finset.range m, (if j = i then n else c j)) ≤ N := by
          have hs := sum_range_split m i n c hi hn
          omega
        exact derivIdeal_monomialIdeal_step k J m i c (fun j => if j = i then n else c j) hi
          (monomialIdeal_split k J m i n c hi hn)
          (weightedDegree_split m i n c hi hn)
          (ih (fun j => if j = i then n else c j) hsub)

theorem derivIdeal_monomialIdeal_le (J : Ideal S) (m : ℕ) (c : ℕ → ℕ) :
    derivIdeal k (monomialIdeal k J m c) ≤ problemCoefficientIdeal k J m (weightedDegree3 m c - 1) := by
  exact derivIdeal_monomialIdeal_le_aux k J m (∑ j ∈ Finset.range m, c j) c le_rfl

section CharZero

variable [Algebra ℚ S]

private theorem mem_of_succ_mul_mem {A : Type*} [CommRing A] [Algebra ℚ A] (n : ℕ)
    (I : Ideal A) (y : A) (h : ((n : A) + 1) * y ∈ I) : y ∈ I := by
  have hpos : (0 : ℚ) < (n : ℚ) + 1 := by positivity
  have hq : ((n : ℚ) + 1) ≠ 0 := hpos.ne'
  have hCastSucc : algebraMap ℚ A ((n : ℚ) + 1) = (n : A) + 1 := by
    rw [map_add, map_one, map_natCast]
  have h1 : algebraMap ℚ A ((n : ℚ) + 1)⁻¹ * (((n : A) + 1) * y) ∈ I :=
    Ideal.mul_mem_left I _ h
  rw [← hCastSucc, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hq, map_one, one_mul] at h1
  exact h1

private theorem pow_mul_mem_coefficientIdeal (R : Type*) [CommRing R] {A : Type*} [CommRing A]
    [Algebra R A] (J : Ideal A) (m : ℕ) (hm : 1 ≤ m) {x : A}
    (hx : x ∈ iteratedDerivIdeal R (m - 1) J) (s n p : ℕ) {g : A}
    (hg : g ∈ iteratedDerivIdeal R n (problemCoefficientIdeal R J m s)) :
    x ^ p * g ∈ problemCoefficientIdeal R J m ((s - n) + p) := by
  have hg' : g ∈ problemCoefficientIdeal R J m (s - n) := iteratedDeriv_coefficientIdeal_le R J m s n hg
  exact span_pow_mul_coefficientIdeal_le R J m hm hx p (s - n)
    (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self (x ^ p)) hg')

private theorem pow_mul_mem_derivIdeal_coefficient (R : Type*) [CommRing R] {A : Type*}
    [CommRing A] [Algebra R A] [Algebra ℚ A] (J : Ideal A) (m : ℕ) (hm : 1 ≤ m) {x : A}
    (hx : x ∈ iteratedDerivIdeal R (m - 1) J) (δ : Derivation R A A) (hδ : δ x = 1) (s : ℕ) :
    ∀ d n : ℕ, s + 1 ≤ n + d → ∀ g : A, g ∈ iteratedDerivIdeal R n (problemCoefficientIdeal R J m s) →
      x ^ n * g ∈ derivIdeal R (problemCoefficientIdeal R J m (s + 1)) := by
  intro d
  induction d with
  | zero =>
      intro n hn g hg
      have h1 : x ^ n * g ∈ problemCoefficientIdeal R J m ((s - n) + n) :=
        pow_mul_mem_coefficientIdeal R J m hm hx s n n hg
      have h2 : s + 1 ≤ (s - n) + n := by omega
      exact le_derivIdeal R _ (coefficientIdeal_antitone R J m h2 h1)
  | succ d ih =>
      intro n hn g hg
      have h1 : x ^ (n + 1) * g ∈ problemCoefficientIdeal R J m ((s - n) + (n + 1)) :=
        pow_mul_mem_coefficientIdeal R J m hm hx s n (n + 1) hg
      have h2 : s + 1 ≤ (s - n) + (n + 1) := by omega
      have h3 : x ^ (n + 1) * g ∈ problemCoefficientIdeal R J m (s + 1) :=
        coefficientIdeal_antitone R J m h2 h1
      have h4 : δ (x ^ (n + 1) * g) ∈ derivIdeal R (problemCoefficientIdeal R J m (s + 1)) :=
        deriv_mem_derivIdeal R (problemCoefficientIdeal R J m (s + 1)) δ h3
      have h5 : δ g ∈ iteratedDerivIdeal R (n + 1) (problemCoefficientIdeal R J m s) := by
        rw [iteratedDerivIdeal_succ]
        exact deriv_mem_derivIdeal R (iteratedDerivIdeal R n (problemCoefficientIdeal R J m s)) δ hg
      have hMemDeriv : x ^ (n + 1) * δ g ∈ derivIdeal R (problemCoefficientIdeal R J m (s + 1)) :=
        ih (n + 1) (by omega) (δ g) h5
      have hDerivPow : δ (x ^ (n + 1)) = ((n : A) + 1) * x ^ n := by
        have hLeibniz := δ.leibniz_pow x (n + 1)
        rw [hδ] at hLeibniz
        simpa using hLeibniz
      have hRearrange : ((n : A) + 1) * (x ^ n * g)
          = δ (x ^ (n + 1) * g) - x ^ (n + 1) * δ g := by
        rw [Derivation.leibniz, hDerivPow]
        simp only [smul_eq_mul]
        ring
      refine mem_of_succ_mul_mem n (derivIdeal R (problemCoefficientIdeal R J m (s + 1)))
        (x ^ n * g) ?_
      rw [hRearrange]
      exact Submodule.sub_mem _ h4 hMemDeriv

theorem coefficientIdeal_le_derivIdeal_succ (J : Ideal S) (m : ℕ) (hm : 1 ≤ m) {x : S}
    (hx : x ∈ iteratedDerivIdeal k (m - 1) J) (δ : Derivation k S S) (hδ : δ x = 1) (s : ℕ) :
    problemCoefficientIdeal k J m s ≤ derivIdeal k (problemCoefficientIdeal k J m (s + 1)) := by
  intro g hg
  have h := pow_mul_mem_derivIdeal_coefficient k J m hm hx δ hδ s (s + 1) 0 (by omega) g
    (by rw [iteratedDerivIdeal_zero]; exact hg)
  rwa [pow_zero, one_mul] at h

theorem coefficientIdeal_le_iteratedDeriv (J : Ideal S) (m : ℕ) (hm : 1 ≤ m) {x : S}
    (hx : x ∈ iteratedDerivIdeal k (m - 1) J) (δ : Derivation k S S) (hδ : δ x = 1) (t j : ℕ) :
    problemCoefficientIdeal k J m t ≤ iteratedDerivIdeal k j (problemCoefficientIdeal k J m (t + j)) := by
  induction j with
  | zero =>
      have h : iteratedDerivIdeal k 0 (problemCoefficientIdeal k J m (t + 0)) = problemCoefficientIdeal k J m t := by
        rw [Nat.add_zero, iteratedDerivIdeal_zero]
      exact h.ge
  | succ j ih =>
      have h1 : problemCoefficientIdeal k J m (t + j) ≤ derivIdeal k (problemCoefficientIdeal k J m (t + j + 1)) :=
        coefficientIdeal_le_derivIdeal_succ k J m hm hx δ hδ (t + j)
      have ht : t + (j + 1) = t + j + 1 := (Nat.add_assoc t j 1).symm
      rw [ht, iteratedDerivIdeal_add, iteratedDerivIdeal_one]
      exact le_trans ih (iteratedDerivIdeal_monotone k j h1)

theorem iteratedDeriv_coefficientIdeal_eq (J : Ideal S) (m : ℕ) (hm : 1 ≤ m) {x : S}
    (hx : x ∈ iteratedDerivIdeal k (m - 1) J) (δ : Derivation k S S) (hδ : δ x = 1) (s : ℕ)
    (hs : 1 ≤ s) :
    iteratedDerivIdeal k (s - 1) (problemCoefficientIdeal k J m s) = iteratedDerivIdeal k (m - 1) J := by
  have hmem : (m - 1) ∈ Finset.range m := Finset.mem_range.mpr (by omega)
  refine le_antisymm ?_ ?_
  · have h := iteratedDeriv_coefficientIdeal_le k J m s (s - 1)
    have hss : s - (s - 1) = 1 := by omega
    rw [hss] at h
    exact le_trans h (coefficientIdeal_one_le k J m hm)
  · have hw : (1 : ℕ) ≤ weightedDegree3 m (Pi.single (m - 1) 1) := by
      rw [weightedDegree_single m (m - 1) hmem]
      omega
    have h1 := monomialIdeal_le_coefficientIdeal k J m 1 (Pi.single (m - 1) 1) hw
    rw [monomialIdeal_single k J m (m - 1) hmem] at h1
    have h2 := coefficientIdeal_le_iteratedDeriv k J m hm hx δ hδ 1 (s - 1)
    have h3 : 1 + (s - 1) = s := by omega
    rw [h3] at h2
    exact le_trans h1 h2

end CharZero

end MonomialProducts

end SchemeGeometry
