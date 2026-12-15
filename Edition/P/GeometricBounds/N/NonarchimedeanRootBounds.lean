/- Reading edition
Develops ultrametric bounds on sums, coefficients of products of linear factors and
pairwise root differences, showing close roots force a prime divisibility and proving the
nonarchimedean bound reduction.
-/

import P.GeometricBounds.A.AbcConsequenceAssembly

noncomputable section

namespace ArithmeticCore.MilnorWood2.ArithmeticModel

open NumberField Height Module Polynomial

section RootSeparation

open Finset

variable {K : Type*} [Field K] {w : AbsoluteValue K ℝ}

lemma sub_le_max (hw : IsNonarchimedean w) (a b : K) :
    w (a - b) ≤ max (w a) (w b) := by
  simpa [sub_eq_add_neg, AbsoluteValue.map_neg] using hw a (-b)

lemma intCast_le_one2 (hw : IsNonarchimedean w) (n : ℤ) : w (n : K) ≤ 1 :=
  IsNonarchimedean.apply_intCast_le_one (f := w) (by simp) (by simp) (fun a => w.map_neg a) hw

lemma sum_le_of_le (hw : IsNonarchimedean w) {ι : Type*} (s : Finset ι) (g : ι → K)
    {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ i ∈ s, w (g i) ≤ B) : w (∑ i ∈ s, g i) ≤ B := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hw _ _).trans (max_le (h a (mem_insert_self a s))
      (ih fun i hi => h i (mem_insert_of_mem hi)))

lemma prime_dvd_of_lt_one (hw : IsNonarchimedean w) {l : ℕ} (hl : l.Prime)
    (hwl : w (l : K) < 1)
    {n : ℤ} (hn : w (n : K) < 1) : (l : ℤ) ∣ n := by
  by_contra hdvd
  obtain ⟨u, v, huv⟩ := (Nat.prime_iff_prime_int.mp hl).coprime_iff_not_dvd.mpr hdvd
  have hK : (u : K) * l + (v : K) * n = 1 := by
    have e := congrArg (Int.cast : ℤ → K) huv
    push_cast at e
    exact e
  have h1 := hw ((u : K) * l) ((v : K) * n)
  rw [hK, map_one, map_mul, map_mul] at h1
  have h2 : w (u : K) * w (l : K) < 1 :=
    (mul_le_of_le_one_left (w.nonneg _) (intCast_le_one2 hw u)).trans_lt hwl
  have h3 : w (v : K) * w (n : K) < 1 :=
    (mul_le_of_le_one_left (w.nonneg _) (intCast_le_one2 hw v)).trans_lt hn
  exact absurd h1 (not_le.mpr (max_lt h2 h3))

lemma le_of_int_dvd (hw : IsNonarchimedean w) {l : ℕ} {n : ℤ} (h : (l : ℤ) ∣ n) :
    w (n : K) ≤ w (l : K) := by
  obtain ⟨m, rfl⟩ := h
  rw [Int.cast_mul, map_mul, Int.cast_natCast]
  exact mul_le_of_le_one_right (w.nonneg _) (intCast_le_one2 hw m)

lemma coeff_mul_max_le_of_linear_factor (hw : IsNonarchimedean w) (p : K[X]) (β : K) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ k, w ((p * (X - C β)).coeff k) ≤ B) (k : ℕ) : w (p.coeff k) * max 1 (w β) ≤ B := by
  set q := p * (X - C β) with hq
  have hs : ∀ a, q.coeff (a + 1) = p.coeff a - p.coeff (a + 1) * β := fun a => coeff_mul_X_sub_C
  rcases le_or_gt (w β) 1 with hβ | hβ
  · rw [max_eq_left hβ, mul_one]
    have key : ∀ N, p.coeff k =
        ∑ j ∈ range N, β ^ j * q.coeff (k + 1 + j) + β ^ N * p.coeff (k + N) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [sum_range_succ, show k + 1 + N = k + N + 1 by omega,
          show k + (N + 1) = k + N + 1 by omega]
        linear_combination ih - β ^ N * hs (k + N)
    rw [key (p.natDegree + 1), coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, add_zero]
    refine sum_le_of_le hw _ _ hB fun j _ => ?_
    rw [map_mul, map_pow]
    exact (mul_le_of_le_one_left (w.nonneg _) (pow_le_one₀ (w.nonneg _) hβ)).trans (h _)
  · rw [max_eq_right hβ.le]
    have h0 : q.coeff 0 = -(p.coeff 0 * β) := by simp [hq, mul_coeff_zero]
    have key : ∀ k, β ^ (k + 1) * p.coeff k = -∑ j ∈ range (k + 1), β ^ j * q.coeff j := by
      intro k
      induction k with
      | zero => rw [sum_range_one, h0]; ring
      | succ k ih => rw [sum_range_succ]; linear_combination β ^ (k + 1) * hs k + ih
    have hpos : 0 < w β ^ k := pow_pos (by linarith) k
    have hb : w (β ^ (k + 1) * p.coeff k) ≤ w β ^ k * B := by
      rw [key, AbsoluteValue.map_neg]
      refine sum_le_of_le hw _ _ (mul_nonneg hpos.le hB) fun j hj => ?_
      rw [map_mul, map_pow]
      exact mul_le_mul (pow_le_pow_right₀ hβ.le (Nat.lt_succ_iff.mp (mem_range.mp hj))) (h j)
        (w.nonneg _) hpos.le
    rw [map_mul, map_pow, pow_succ] at hb
    have e : w β ^ k * (w (p.coeff k) * w β) = w β ^ k * w β * w (p.coeff k) := by ring
    exact le_of_mul_le_mul_left (by rw [e]; exact hb) hpos

lemma coeff_mul_prod_max_le (hw : IsNonarchimedean w) {ι : Type*} (α : ι → K) (s : Finset ι) :
    ∀ (q : K[X]) {B : ℝ}, 0 ≤ B → (∀ k, w ((q * ∏ i ∈ s, (X - C (α i))).coeff k) ≤ B) →
      ∀ k, w (q.coeff k) * ∏ i ∈ s, max 1 (w (α i)) ≤ B := by
  classical
  induction s using Finset.induction with
  | empty => intro q B _ h k; simpa using h k
  | insert a s ha ih =>
    intro q B hB h k
    have hP : 0 < ∏ i ∈ s, max 1 (w (α i)) :=
      prod_pos fun i _ => lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    simp_rw [prod_insert ha, ← mul_assoc] at h
    have h2 := ih (q * (X - C (α a))) hB h
    have h3 : ∀ j, w ((q * (X - C (α a))).coeff j) ≤ B / ∏ i ∈ s, max 1 (w (α i)) :=
      fun j => (le_div_iff₀ hP).mpr (h2 j)
    have h4 := coeff_mul_max_le_of_linear_factor hw q (α a) (div_nonneg hB hP.le) h3 k
    rw [prod_insert ha, ← mul_assoc]
    exact (le_div_iff₀ hP).mp h4

lemma prod_pairs_le_prod_pow :
    ∀ (m : ℕ) (y : Fin m → Fin m → ℝ) (M : Fin m → ℝ), (∀ i j, 0 ≤ y i j) →
    (∀ i, 1 ≤ M i) → (∀ i j, y i j ≤ M i * M j) →
      ∏ i, ∏ j ∈ Ioi i, y i j ≤ (∏ i, M i) ^ (m - 1)
  | 0, _, _, _, _, _ => by simp
  | m + 1, y, M, h0, hM, hy => by
    rw [Fin.prod_univ_succ (fun i => ∏ j ∈ Ioi i, y i j), Fin.prod_univ_succ M, Fin.prod_Ioi_zero]
    simp_rw [Fin.prod_Ioi_succ]
    have ih := prod_pairs_le_prod_pow m (fun i j => y i.succ j.succ) (fun i => M i.succ)
      (fun _ _ => h0 _ _) (fun _ => hM _) (fun _ _ => hy _ _)
    have hNonneg24 : ∀ i, 0 ≤ M i := fun i => zero_le_one.trans (hM i)
    have h1 : ∏ j : Fin m, y 0 j.succ ≤ ∏ j : Fin m, (M 0 * M j.succ) :=
      prod_le_prod₀ (fun _ _ => h0 _ _) fun _ _ => hy _ _
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin] at h1
    calc _ ≤ (M 0 ^ m * ∏ j : Fin m, M j.succ) * (∏ i : Fin m, M i.succ) ^ (m - 1) :=
          mul_le_mul h1 ih (prod_nonneg fun _ _ => prod_nonneg fun _ _ => h0 _ _)
            (mul_nonneg (pow_nonneg (hNonneg24 0) _) (prod_nonneg fun _ _ => hNonneg24 _))
      _ = (M 0 * ∏ i : Fin m, M i.succ) ^ (m + 1 - 1) := by
          rcases m with _ | m
          · simp
          · simp only [Nat.add_sub_cancel]; ring

lemma sq_prod_pairs_le_pow :
    ∀ (m : ℕ) (y : Fin m → Fin m → ℝ) (T : ℝ), (∀ i j, 0 ≤ y i j) →
    (∀ i j, y i j ≤ T) → (∏ i, ∏ j ∈ Ioi i, y i j) ^ 2 ≤ T ^ (m * (m - 1))
  | 0, _, _, _, _ => by simp
  | m + 1, y, T, h0, hy => by
    rw [Fin.prod_univ_succ (fun i => ∏ j ∈ Ioi i, y i j), Fin.prod_Ioi_zero]
    simp_rw [Fin.prod_Ioi_succ]
    have ih := sq_prod_pairs_le_pow m (fun i j => y i.succ j.succ) T (fun _ _ => h0 _ _)
      (fun _ _ => hy _ _)
    have hT : 0 ≤ T := (h0 0 0).trans (hy 0 0)
    have h1 : ∏ j : Fin m, y 0 j.succ ≤ T ^ m := by
      calc _ ≤ ∏ _j : Fin m, T := prod_le_prod₀ (fun _ _ => h0 _ _) fun _ _ => hy _ _
        _ = T ^ m := by simp
    have hFirst : (∏ j : Fin m, y 0 j.succ) ^ 2 ≤ (T ^ m) ^ 2 :=
      pow_le_pow_left₀ (prod_nonneg fun _ _ => h0 _ _) h1 2
    rw [mul_pow]
    calc _ ≤ (T ^ m) ^ 2 * T ^ (m * (m - 1)) := mul_le_mul hFirst ih (by positivity) (by positivity)
      _ = T ^ ((m + 1) * (m + 1 - 1)) := by
        rw [← pow_mul, ← pow_add]
        congr 1
        rcases m with _ | m
        · rfl
        · simp only [Nat.add_sub_cancel]; ring

lemma discr_bound_of_small_roots (hw : IsNonarchimedean w) (n : ℕ) (α : Fin (n + 2) → K)
    (a T : ℝ) (ha : 0 ≤ a)
    (hg : a * ∏ i, max 1 (w (α i)) ≤ 1) (hmax : ∀ i, max 1 (w (α i)) ≤ max 1 (w (α 0)))
    (hT : ∀ i j, w (α i - α j) ≤ T) :
    a ^ (2 * (n + 2) - 2) * (∏ i, ∏ j ∈ Ioi i, w (α i - α j)) ^ 2 ≤ (a * T) ^ 2 := by
  set M : Fin (n + 2) → ℝ := fun i => max 1 (w (α i)) with hM
  have hM1 : ∀ i, 1 ≤ M i := fun i => le_max_left _ _
  have hNonneg24 : ∀ i, 0 ≤ M i := fun i => zero_le_one.trans (hM1 i)
  have hT0 : 0 ≤ T := (w.nonneg _).trans (hT 0 0)
  have hNondeg : ∀ i j, w (α i - α j) ≤ M i * M j := fun i j =>
    (sub_le_max hw _ _).trans (max_le
      ((le_max_right _ _).trans (le_mul_of_one_le_right (hNonneg24 i) (hM1 j)))
      ((le_max_right _ _).trans (le_mul_of_one_le_left (hNonneg24 j) (hM1 i))))
  have hZeroTerm : ∀ j, w (α 0 - α j) ≤ M 0 := fun j =>
    (sub_le_max hw _ _).trans
      (max_le (le_max_right _ _) ((le_max_right _ _).trans (hmax j)))
  have hNonneg11 : 0 ≤ ∏ i, ∏ j ∈ Ioi i, w (α i - α j) :=
    prod_nonneg fun _ _ => prod_nonneg fun _ _ => w.nonneg _
  have hP : ∏ i, ∏ j ∈ Ioi i, w (α i - α j) ≤ T * (∏ i, M i) ^ n := by
    rw [Fin.prod_univ_succ (fun i => ∏ j ∈ Ioi i, w (α i - α j)), Fin.prod_univ_succ M,
      Fin.prod_Ioi_zero]
    simp_rw [Fin.prod_Ioi_succ]
    have h2 := prod_pairs_le_prod_pow (n + 1) (fun i j => w (α i.succ - α j.succ))
      (fun i => M i.succ)
      (fun _ _ => w.nonneg _) (fun _ => hM1 _) (fun _ _ => hNondeg _ _)
    simp only [Nat.add_sub_cancel] at h2
    have h1 : ∏ j : Fin (n + 1), w (α 0 - α j.succ) ≤ T * M 0 ^ n := by
      rw [Fin.prod_univ_succ]
      refine mul_le_mul (hT _ _) ?_ (prod_nonneg fun _ _ => w.nonneg _) hT0
      calc _ ≤ ∏ _j : Fin n, M 0 := prod_le_prod₀ (fun _ _ => w.nonneg _) fun _ _ => hZeroTerm _
        _ = M 0 ^ n := by simp
    calc _ ≤ (T * M 0 ^ n) * (∏ i : Fin (n + 1), M i.succ) ^ n :=
          mul_le_mul h1 h2 (prod_nonneg fun _ _ => prod_nonneg fun _ _ => w.nonneg _)
            (mul_nonneg hT0 (pow_nonneg (hNonneg24 0) n))
      _ = T * (M 0 * ∏ i : Fin (n + 1), M i.succ) ^ n := by ring
  have hAux8 : 0 ≤ ∏ i, M i := prod_nonneg fun _ _ => hNonneg24 _
  rw [show 2 * (n + 2) - 2 = 2 + 2 * n by omega]
  calc _ ≤ a ^ (2 + 2 * n) * (T * (∏ i, M i) ^ n) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hNonneg11 hP 2) (by positivity)
    _ = (a * T) ^ 2 * (a * ∏ i, M i) ^ (2 * n) := by ring
    _ ≤ (a * T) ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ (mul_nonneg ha hAux8) hg) (by positivity)
    _ = _ := mul_one _

lemma prod_coeff_bound_small (hw : IsNonarchimedean w) {ι : Type*} (γ : ι → K) {T : ℝ}
    (hT1 : T ≤ 1) (hγ : ∀ i, w (γ i) ≤ T) (s : Finset ι) :
    ∀ k, w ((∏ i ∈ s, (X - C (γ i))).coeff k) ≤ 1 ∧
      (k < s.card → w ((∏ i ∈ s, (X - C (γ i))).coeff k) ≤ T) := by
  classical
  induction s using Finset.induction with
  | empty =>
    intro k
    refine ⟨?_, fun h => by simp at h⟩
    rw [prod_empty, coeff_one]
    split_ifs <;> simp
  | insert a s ha ih =>
    intro k
    rw [prod_insert ha, card_insert_of_notMem ha]
    set Q := ∏ i ∈ s, (X - C (γ i))
    have hb : ∀ j, w (γ a * Q.coeff j) ≤ T := fun j => by
      rw [map_mul]; exact (mul_le_of_le_one_right (w.nonneg _) (ih j).1).trans (hγ a)
    rcases k with _ | k
    · have e : ((X - C (γ a)) * Q).coeff 0 = -(γ a * Q.coeff 0) := by simp [mul_coeff_zero]
      rw [e, AbsoluteValue.map_neg]
      exact ⟨(hb 0).trans hT1, fun _ => hb 0⟩
    · rw [coeff_X_sub_C_mul]
      have h1 := sub_le_max hw (Q.coeff k) (γ a * Q.coeff (k + 1))
      exact ⟨h1.trans (max_le (ih k).1 ((hb _).trans hT1)),
        fun hk => h1.trans (max_le ((ih k).2 (by omega)) (hb _))⟩

lemma scaleRoots_prod_X_sub_C2 {ι : Type*} (α : ι → K) (r : K) (s : Finset ι) :
    (∏ i ∈ s, (X - C (α i))).scaleRoots r = ∏ i ∈ s, (X - C (α i * r)) := by
  classical
  induction s using Finset.induction with
  | empty => simp [one_scaleRoots]
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha, mul_scaleRoots_of_noZeroDivisors, ih, X_sub_C_scaleRoots]

lemma root_diff_pow_le_prime [CharZero K] (hw : IsNonarchimedean w) {d : ℕ} (hd : 1 ≤ d)
    (f : ℤ[X])
    (α : Fin d → K)
    (hroots : f.map (Int.castRingHom K) = C (f.leadingCoeff : K) * ∏ i, (X - C (α i)))
    {l : ℕ} (hl : l.Prime) (hwl : w (l : K) < 1) (hA : w (f.leadingCoeff : K) = 1)
    (hdAux2 : w (d : K) = 1) {T : ℝ} (hT : ∀ i j, w (α i - α j) ≤ T) (hT1 : T < 1) :
    ∀ i j, w (α i - α j) ^ d ≤ w (l : K) := by
  set A : ℤ := f.leadingCoeff with hADef
  have hNonneg : (A : K) ≠ 0 := fun h => by rw [h, map_zero] at hA; exact zero_ne_one hA
  have hT0 : 0 ≤ T := (w.nonneg _).trans (hT ⟨0, hd⟩ ⟨0, hd⟩)
  set s : ℤ := d * A with hDiscrEq4
  have hDivEq2 : C A ∣ f.scaleRoots s := (C_dvd_iff_dvd_coeff _ _).mpr fun i => by
    rw [coeff_scaleRoots]
    rcases lt_trichotomy i f.natDegree with hi | hi | hi
    · exact Dvd.dvd.mul_left (dvd_pow (dvd_mul_left A (d : ℤ)) (by omega)) _
    · rw [hi, Nat.sub_self, pow_zero, mul_one]; exact dvd_rfl
    · rw [coeff_eq_zero_of_natDegree_lt hi, zero_mul]; exact dvd_zero _
  obtain ⟨h', hh'⟩ := hDivEq2
  have hMapEq12 : h'.map (Int.castRingHom K) = ∏ i, (X - C (α i * (s : K))) := by
    have e := congrArg (Polynomial.map (Int.castRingHom K)) hh'
    rw [map_scaleRoots _ _ _ (by rw [eq_intCast]; exact hNonneg), hroots,
      mul_scaleRoots_of_noZeroDivisors,
      scaleRoots_C, scaleRoots_prod_X_sub_C2, Polynomial.map_mul, map_C] at e
    simp only [eq_intCast] at e
    exact (mul_left_cancel₀ (C_ne_zero.mpr hNonneg) e).symm
  set c : ℤ := f.coeff (d - 1) with hcEq
  set γ : Fin d → K := fun i => α i * (s : K) + c with hGammaDef2
  have hnd : (∏ i : Fin d, (X - C (α i))).natDegree = d := by simp
  have hnext := prod_X_sub_C_nextCoeff (s := (univ : Finset (Fin d))) α
  rw [nextCoeff_of_natDegree_pos (by omega), hnd] at hnext
  have hc : (c : K) = -((A : K) * ∑ i, α i) := by
    have e := congrArg (fun p => p.coeff (d - 1)) hroots
    simp only [coeff_map, coeff_C_mul, hnext, eq_intCast] at e
    rw [e]; ring
  have hGammaBound18 : ∀ i, w (γ i) ≤ T := fun i => by
    have e : γ i = (A : K) * ∑ j, (α i - α j) := by
      simp only [hGammaDef2, hc, hDiscrEq4, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      push_cast; ring
    rw [e, map_mul, hA, one_mul]
    exact sum_le_of_le hw _ _ hT0 fun j _ => hT i j
  set P : K[X] := ∏ i, (X - C (γ i)) with hMonic71
  have hgAux2 : (h'.comp (X - C c)).map (Int.castRingHom K) = P := by
    rw [Polynomial.map_comp, hMapEq12, Polynomial.prod_comp]
    simp only [Polynomial.map_sub, map_X, eq_intCast, sub_comp, X_comp, C_comp, hMonic71,
      hGammaDef2, C_add]
    exact prod_congr rfl fun i _ => by
      rw [Polynomial.map_intCast, ← map_intCast (C : K →+* K[X]) c]; ring
  have hCoeffEq26 : ∀ k, P.coeff k = ((h'.comp (X - C c)).coeff k : K) := fun k => by
    rw [← hgAux2, coeff_map, eq_intCast]
  have hNatDeg7 : P.natDegree = d := by simp [hMonic71]
  have hMonic2 : P.coeff d = 1 := by
    have := (monic_prod_X_sub_C γ univ).coeff_natDegree
    change P.coeff P.natDegree = 1 at this
    rwa [hNatDeg7] at this
  have hLow4 : ∀ k < d, w (P.coeff k) ≤ w (l : K) := fun k hk => by
    have hb := (prod_coeff_bound_small hw γ hT1.le hGammaBound18 univ k).2 (by simpa using hk)
    change w (P.coeff k) ≤ T at hb
    rw [hCoeffEq26] at hb ⊢
    exact le_of_int_dvd hw (prime_dvd_of_lt_one hw hl hwl (hb.trans_lt hT1))
  have hGammaVal2 : ∀ i, w (γ i) ^ d ≤ w (l : K) := fun i => by
    have hRealization : P.eval (γ i) = 0 := by
      rw [hMonic71, eval_prod]; exact prod_eq_zero (mem_univ i) (by simp)
    rw [eval_eq_sum_range, hNatDeg7, sum_range_succ, hMonic2, one_mul] at hRealization
    rw [← map_pow, eq_neg_of_add_eq_zero_right hRealization, AbsoluteValue.map_neg]
    refine sum_le_of_le hw _ _ (w.nonneg _) fun k hk => ?_
    rw [map_mul, map_pow]
    exact (mul_le_of_le_one_right (w.nonneg _)
      (pow_le_one₀ (w.nonneg _) ((hGammaBound18 i).trans hT1.le))).trans (hLow4 k (mem_range.mp hk))
  intro i j
  have hs1 : w (s : K) = 1 := by rw [hDiscrEq4]; push_cast; rw [map_mul, hdAux2, hA, one_mul]
  have e : γ i - γ j = (α i - α j) * (s : K) := by simp only [hGammaDef2]; ring
  have hValEq21 : w (α i - α j) = w (γ i - γ j) := by rw [e, map_mul, hs1, mul_one]
  rw [hValEq21]
  calc w (γ i - γ j) ^ d ≤ (max (w (γ i)) (w (γ j))) ^ d :=
        pow_le_pow_left₀ (w.nonneg _) (sub_le_max hw _ _) d
    _ ≤ w (l : K) := by
        rcases max_cases (w (γ i)) (w (γ j)) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> exact hGammaVal2 _

end RootSeparation

theorem nonarch_bound_reduction : NonarchBoundReduction := by
  intro discr K _ _ w f d α hw hd hf hroots
  obtain ⟨hdeg, hD⟩ := discr ℤ K f d α hf hroots
  have hRoots9 := hroots
  unfold IsRootFactorization at hRoots9
  simp only [algebraMap_int_eq, eq_intCast] at hRoots9 hD
  set T := absoluteDiameter w α with hTDef
  have hT : ∀ i j, w (α i - α j) ≤ T := fun i j =>
    le_ciSup (f := fun p : Fin d × Fin d => w (α p.1 - α p.2)) (Finite.bddAbove_range _) (i, j)
  have hA1 : w (f.leadingCoeff : K) ≤ 1 := intCast_le_one2 hw _
  have hwMem : ∀ (β : Fin d → K), (f.discr : K) = (f.leadingCoeff : K) ^ (2 * d - 2) *
      ∏ i, ∏ j ∈ Finset.Ioi i, (β i - β j) ^ 2 → w (f.discr : K) =
      w (f.leadingCoeff : K) ^ (2 * d - 2) * (∏ i, ∏ j ∈ Finset.Ioi i, w (β i - β j)) ^ 2 := by
    intro β h
    rw [h, map_mul, map_pow, map_prod]
    simp only [map_prod, map_pow, ← Finset.prod_pow]
  have hTransport : w (f.leadingCoeff : K) * ∏ i, max 1 (w (α i)) ≤ 1 := by
    have := coeff_mul_prod_max_le hw α Finset.univ (C (f.leadingCoeff : K)) zero_le_one
      (fun k => by
        rw [← hRoots9, coeff_map, eq_intCast]; exact intCast_le_one2 hw _) 0
    simpa using this
  refine ⟨?_, ?_, ?_⟩
  · rw [hwMem α hD]
    calc _ ≤ 1 * T ^ (d * (d - 1)) := mul_le_mul (pow_le_one₀ (w.nonneg _) hA1)
          (sq_prod_pairs_le_pow d _ T (fun _ _ => w.nonneg _) hT) (by positivity)
          zero_le_one
      _ = _ := one_mul _
  · obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
    obtain ⟨i0, -, hiBound3⟩ := Finset.exists_max_image Finset.univ (fun i => max 1 (w (α i)))
      Finset.univ_nonempty
    set σ := Equiv.swap 0 i0 with hσ
    have hr : IsRootFactorization f (fun i => α (σ i)) := by
      unfold IsRootFactorization at hroots ⊢
      rw [hroots, Equiv.prod_comp σ (fun i => X - C (α i))]
    obtain ⟨-, hD'⟩ := discr ℤ K f (n + 2) _ hf hr
    simp only [algebraMap_int_eq, eq_intCast] at hD'
    rw [hwMem (fun i => α (σ i)) hD']
    refine discr_bound_of_small_roots hw n (fun i => α (σ i)) _ T (w.nonneg _) ?_ ?_
      fun i j => hT _ _
    · rw [Equiv.prod_comp σ (fun i => max 1 (w (α i)))]; exact hTransport
    · intro i
      rw [show σ 0 = i0 from Equiv.swap_apply_left 0 i0]
      exact hiBound3 _ (Finset.mem_univ _)
  · intro l hl hwl hdBound hT1
    have hdAux2 : w (d : K) ≤ 1 := by exact_mod_cast intCast_le_one2 hw (d : ℤ)
    rw [map_mul] at hdBound
    have h1 := mul_le_mul_of_nonneg_right hdAux2 (w.nonneg (f.leadingCoeff : K))
    have h2 := mul_le_mul_of_nonneg_left hA1 (w.nonneg (d : K))
    have hA : w (f.leadingCoeff : K) = 1 := by linarith
    have hBasicBound : w (d : K) = 1 := by linarith
    have key := root_diff_pow_le_prime hw (by omega) f α hRoots9 hl hwl hA hBasicBound hT hT1
    rw [hwMem α hD, hA, one_pow, one_mul]
    have h := sq_prod_pairs_le_pow d (fun i j => w (α i - α j) ^ d) (w (l : K))
      (fun _ _ => pow_nonneg (w.nonneg _) _) key
    simp only [Finset.prod_pow] at h
    rw [← pow_le_pow_iff_left₀ (by positivity) (pow_nonneg (w.nonneg _) _) (by omega : d ≠ 0)]
    calc ((∏ i, ∏ j ∈ Finset.Ioi i, w (α i - α j)) ^ 2) ^ d
        = ((∏ i, ∏ j ∈ Finset.Ioi i, w (α i - α j)) ^ d) ^ 2 := by ring
      _ ≤ w (l : K) ^ (d * (d - 1)) := h
      _ = (w (l : K) ^ (d - 1)) ^ d := by rw [← pow_mul, mul_comm]

end ArithmeticCore.MilnorWood2.ArithmeticModel
