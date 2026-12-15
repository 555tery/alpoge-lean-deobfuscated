/- Reading edition
Tracks degrees and coefficient heights through polynomial operations and a derivative
recurrence to bound a factorial-normalized evaluation by 99 iterations of a growth
function.
-/

module
public import P.Consequences.T.TraceDualBasisDerivationFormulas
public import P.Consequences.N.NormalizedHeightsAndPrimeSupport

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open NumberField Module Polynomial ArithmeticCore.V ArithmeticCore.V.Vojta StatementData

section requiredDegreeBounds
variable {F : Type} [Field F] [NumberField F]

private theorem log_two_le_one : Real.log 2 ≤ 1 := by
  have := Real.log_two_lt_d9
  norm_num at this
  linarith

private theorem ht_sum_le_sum_add_log_two {ι : Type} (s : Finset ι) (f : ι → F) :
    ht (∑ i ∈ s, f i) ≤ ∑ i ∈ s, (ht (f i) + Real.log 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    linarith [ht_add_le (f a) (∑ i ∈ s, f i)]

private theorem ht_natCast_le2 (n : ℕ) : ht (n : F) ≤ n := by
  have h := ht_intCast2 (F := F) (n : ℤ)
  rw [Int.cast_natCast] at h
  rw [h]
  have h1 : (0 : ℝ) < max |((n : ℤ) : ℝ)| 1 := lt_max_of_lt_right one_pos
  refine (Real.log_le_sub_one_of_pos h1).trans ?_
  push_cast
  rw [abs_of_nonneg (Nat.cast_nonneg n)]
  rcases le_total (n : ℝ) 1 with h2 | h2
  · rw [max_eq_right h2]; simp
  · rw [max_eq_left h2]; linarith

private def PolynomialSizeBound (H : ℝ) (p : F[X]) (s : ℕ) : Prop :=
  p.natDegree ≤ s ∧ ∀ j, ht (p.coeff j) ≤ s * (1 + H)

private theorem PolynomialSizeBound.mono {H : ℝ} (hH : 0 ≤ H) {p : F[X]} {s s' : ℕ} (h : PolynomialSizeBound H p s)
    (hs : s ≤ s') : PolynomialSizeBound H p s' :=
  ⟨h.1.trans hs, fun j => (h.2 j).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by linarith))⟩

private theorem PolynomialSizeBound.C {H : ℝ} {x : F} {s : ℕ} (hx : ht x ≤ s * (1 + H)) :
    PolynomialSizeBound H (Polynomial.C x) s := by
  refine ⟨by simp, fun j => ?_⟩
  rw [coeff_C]
  split_ifs
  · exact hx
  · rw [ht_zero]; exact (ht_nonneg x).trans hx

private theorem PolynomialSizeBound.neg2 {H : ℝ} {p : F[X]} {s : ℕ} (h : PolynomialSizeBound H p s) : PolynomialSizeBound H (-p) s :=
  ⟨by rw [natDegree_neg]; exact h.1, fun j => by rw [coeff_neg, ht_neg]; exact h.2 j⟩

private theorem PolynomialSizeBound.add {H : ℝ} (hH : 0 ≤ H) {p q : F[X]} {a b : ℕ} (hp : PolynomialSizeBound H p a)
    (hq : PolynomialSizeBound H q b) : PolynomialSizeBound H (p + q) (a + b + 1) := by
  refine ⟨(natDegree_add_le _ _).trans (max_le (by have := hp.1; omega) (by have := hq.1; omega)),
    fun j => ?_⟩
  rw [coeff_add]
  have h1 := ht_add_le (p.coeff j) (q.coeff j)
  have h2 := log_two_le_one
  have h3 := hp.2 j
  have h4 := hq.2 j
  push_cast
  nlinarith

private theorem PolynomialSizeBound.sub2 {H : ℝ} (hH : 0 ≤ H) {p q : F[X]} {a b : ℕ} (hp : PolynomialSizeBound H p a)
    (hq : PolynomialSizeBound H q b) : PolynomialSizeBound H (p - q) (a + b + 1) := by
  rw [sub_eq_add_neg]
  exact hp.add hH hq.neg2

private theorem PolynomialSizeBound.mul {H : ℝ} (hH : 0 ≤ H) {p q : F[X]} {a b : ℕ} (hp : PolynomialSizeBound H p a)
    (hq : PolynomialSizeBound H q b) : PolynomialSizeBound H (p * q) ((a + b + 1) ^ 2) := by
  have hpd := hp.1
  have hQFirst := hq.1
  refine ⟨?_, fun j => ?_⟩
  · calc (p * q).natDegree ≤ p.natDegree + q.natDegree := natDegree_mul_le
      _ ≤ a + b := by omega
      _ ≤ (a + b + 1) ^ 2 := by nlinarith
  · rcases le_or_gt j (a + b) with hj | hj
    · rw [coeff_mul]
      refine (ht_sum_le_sum_add_log_two _ _).trans ?_
      have hcard : ((Finset.HasAntidiagonal.antidiagonal j).card : ℝ) ≤ a + b + 1 := by
        rw [Finset.Nat.card_antidiagonal]
        exact_mod_cast (by omega : j + 1 ≤ a + b + 1)
      have hValLe7 : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal j,
          ht (p.coeff x.1 * q.coeff x.2) + Real.log 2 ≤ (a + b + 1 : ℝ) * (1 + H) := by
        intro x _
        have h1 := ht_mul_le (p.coeff x.1) (q.coeff x.2)
        have h2 := hp.2 x.1
        have h3 := hq.2 x.2
        have h4 := log_two_le_one
        nlinarith
      have hpos : (0 : ℝ) ≤ (a + b + 1 : ℝ) * (1 + H) := by positivity
      calc _ ≤ ∑ x ∈ Finset.HasAntidiagonal.antidiagonal j, ((a + b + 1 : ℝ) * (1 + H)) :=
            Finset.sum_le_sum hValLe7
        _ = (Finset.HasAntidiagonal.antidiagonal j).card * ((a + b + 1 : ℝ) * (1 + H)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (a + b + 1 : ℝ) * ((a + b + 1 : ℝ) * (1 + H)) :=
          mul_le_mul_of_nonneg_right hcard hpos
        _ = (((a + b + 1) ^ 2 : ℕ) : ℝ) * (1 + H) := by push_cast; ring
    · rw [coeff_eq_zero_of_natDegree_lt (by
        calc (p * q).natDegree ≤ p.natDegree + q.natDegree := natDegree_mul_le
          _ < j := by omega), ht_zero]
      positivity

private theorem PolynomialSizeBound.derivative2 {H : ℝ} (hH : 0 ≤ H) {p : F[X]} {a : ℕ} (hp : PolynomialSizeBound H p a) :
    PolynomialSizeBound H (Polynomial.derivative p) (2 * a) := by
  have hpd := hp.1
  refine ⟨(natDegree_derivative_le p).trans (by omega), fun j => ?_⟩
  rw [coeff_derivative]
  rcases le_or_gt (j + 1) a with hj | hj
  · have h1 := ht_mul_le (p.coeff (j + 1)) ((j : F) + 1)
    have h2 : ht ((j : F) + 1) ≤ a := by
      have := ht_natCast_le2 (F := F) (j + 1)
      push_cast at this
      exact this.trans (by exact_mod_cast hj)
    have h3 := hp.2 (j + 1)
    have h4 : (a : ℝ) ≤ a * (1 + H) := by nlinarith
    push_cast
    linarith
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul, ht_zero]
    positivity

private theorem PolynomialSizeBound.sum2 {H : ℝ} (hH : 0 ≤ H) {ι : Type} (s : Finset ι) (f : ι → F[X]) {a : ℕ}
    (hf : ∀ i ∈ s, PolynomialSizeBound H (f i) a) : PolynomialSizeBound H (∑ i ∈ s, f i) (s.card * (a + 1)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, fun j => by simp⟩
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.card_insert_of_notMem hx]
    have h1 := hf x (Finset.mem_insert_self _ _)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact (h1.add hH h2).mono hH (by nlinarith)

private theorem PolynomialSizeBound.prod8 {H : ℝ} (hH : 0 ≤ H) {ι : Type} (s : Finset ι) (f : ι → F[X]) {a : ℕ}
    (hf : ∀ i ∈ s, PolynomialSizeBound H (f i) a) : PolynomialSizeBound H (∏ i ∈ s, f i) ((a + 4) ^ (3 ^ s.card)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, pow_zero, pow_one]
    rw [← Polynomial.C_1]
    exact PolynomialSizeBound.C (by rw [ht_one]; positivity)
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.card_insert_of_notMem hx]
    have h1 := hf x (Finset.mem_insert_self _ _)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    refine (h1.mul hH h2).mono hH ?_
    set X := (a + 4) ^ (3 ^ s.card) with hLiftEq
    have hX : a + 4 ≤ X := Nat.le_self_pow (by positivity) _
    have hPowEq : (a + 4) ^ (3 ^ (s.card + 1)) = X ^ 3 := by
      rw [hLiftEq, ← pow_mul, pow_succ]
    rw [hPowEq]
    have h5 : a + X + 1 ≤ 2 * X := by omega
    calc (a + X + 1) ^ 2 ≤ (2 * X) ^ 2 := Nat.pow_le_pow_left h5 2
      _ = 4 * X ^ 2 := by ring
      _ ≤ X * X ^ 2 := Nat.mul_le_mul_right _ (by omega)
      _ = X ^ 3 := by ring

private theorem PolynomialSizeBound.det {H : ℝ} (hH : 0 ≤ H) {n : ℕ} (M : Matrix (Fin n) (Fin n) F[X]) {a : ℕ}
    (hM : ∀ i j, PolynomialSizeBound H (M i j) a) :
    PolynomialSizeBound H M.det (n.factorial * ((a + 4) ^ (3 ^ n) + 1)) := by
  rw [Matrix.det_apply]
  have h := PolynomialSizeBound.sum2 hH Finset.univ
    (fun σ : Equiv.Perm (Fin n) => Equiv.Perm.sign σ • ∏ i, M (σ i) i) (a := (a + 4) ^ (3 ^ n))
    (fun σ _ => by
      have hp := PolynomialSizeBound.prod8 hH Finset.univ (fun i => M (σ i) i) (fun i _ => hM _ _)
      rw [Finset.card_univ, Fintype.card_fin] at hp
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
      · rw [h, one_smul]; exact hp
      · rw [h, Units.neg_smul, one_smul]; exact hp.neg2)
  rwa [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at h

private theorem PolynomialSizeBound.adjugate_entry {H : ℝ} (hH : 0 ≤ H) {n : ℕ} (M : Matrix (Fin n) (Fin n) F[X])
    {a : ℕ} (hM : ∀ i j, PolynomialSizeBound H (M i j) a) (i j : Fin n) :
    PolynomialSizeBound H (M.adjugate i j) (n.factorial * ((a + 4) ^ (3 ^ n) + 1)) := by
  classical
  rw [Matrix.adjugate_apply]
  refine PolynomialSizeBound.det hH _ (fun i' j' => ?_)
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · rw [← Polynomial.C_1]; exact PolynomialSizeBound.C (by rw [ht_one]; positivity)
    · rw [← Polynomial.C_0]; exact PolynomialSizeBound.C (by rw [ht_zero]; positivity)
  · exact hM i' j'

private theorem PolynomialSizeBound.ht_eval_le {H : ℝ} (hH : 0 ≤ H) {p : F[X]} {s : ℕ} (hp : PolynomialSizeBound H p s) {c : F}
    (hc : ht c ≤ H) : ht (p.eval c) ≤ (((s + 1) * (2 * s + 1) : ℕ) : ℝ) * (1 + H) := by
  rw [eval_eq_sum_range' (n := s + 1) (by have := hp.1; omega)]
  refine (ht_sum_le_sum_add_log_two _ _).trans ?_
  have hValLe7 : ∀ i ∈ Finset.range (s + 1),
      ht (p.coeff i * c ^ i) + Real.log 2 ≤ (2 * s + 1 : ℝ) * (1 + H) := by
    intro i hi
    have hi' : (i : ℝ) ≤ s := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h1 := ht_mul_le (p.coeff i) (c ^ i)
    rw [ht_pow] at h1
    have h2 := hp.2 i
    have h0 := ht_nonneg c
    have h3 : (i : ℝ) * ht c ≤ s * (1 + H) := by nlinarith
    have := log_two_le_one
    nlinarith
  calc _ ≤ ∑ i ∈ Finset.range (s + 1), ((2 * s + 1 : ℝ) * (1 + H)) := Finset.sum_le_sum hValLe7
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

end requiredDegreeBounds

section SumProduct4
variable {F : Type} [Field F] [NumberField F]

private def derivativeSizeBound (A n s₀ : ℕ) : ℕ → ℕ
  | 0 => s₀
  | k + 1 => ((2 * derivativeSizeBound A n s₀ k + A + 1) ^ 2 +
      ((k + 1 + derivativeSizeBound A n s₀ k + 1) ^ 2 + 2 * A + 1) ^ 2 + 1) +
      n * ((derivativeSizeBound A n s₀ k + A + 1) ^ 2 + 1) + 1

private theorem derivative_numerator_size_bound {H : ℝ} (hH : 0 ≤ H) (m : ℕ)
    (T : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → F[X]) (A s₀ : ℕ) (l : Fin (m + 1))
    (hΔ : PolynomialSizeBound H (traceTableDet m T) A) (hQ : ∀ b a, PolynomialSizeBound H (basisDerivPolyMatrix m T b a) A)
    (h0 : ∀ a, PolynomialSizeBound H (dualBasisPolyMatrix m T l a) s₀) (k : ℕ) :
    ∀ a, PolynomialSizeBound H (dualDerivPolyCoeff m T l k a) (derivativeSizeBound A (m + 1) s₀ k) := by
  induction k with
  | zero => intro a; simpa [dualDerivPolyCoeff, derivativeSizeBound] using h0 a
  | succ k ih =>
    intro a
    simp only [dualDerivPolyCoeff, derivativeSizeBound]
    have hcast : ((k + 1 : ℕ) : F[X]) = Polynomial.C ((k + 1 : ℕ) : F) :=
      (map_natCast Polynomial.C (k + 1)).symm
    have hk : PolynomialSizeBound H (((k + 1 : ℕ) : F[X])) (k + 1) := by
      rw [hcast]
      refine PolynomialSizeBound.C ((ht_natCast_le2 _).trans ?_)
      have : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by positivity
      nlinarith
    have t1 := ((ih a).derivative2 hH).mul hH hΔ
    have t2 := (hk.mul hH (ih a)).mul hH (hΔ.derivative2 hH)
    have hSumApply := PolynomialSizeBound.sum2 hH Finset.univ
      (fun b => dualDerivPolyCoeff m T l k b * basisDerivPolyMatrix m T b a)
      (fun b _ => (ih b).mul hH (hQ b a))
    rw [Finset.card_univ, Fintype.card_fin] at hSumApply
    exact (t1.sub2 hH t2).add hH hSumApply

private theorem derivative_size_bound_le_pow (A n s₀ K W : ℕ) (hn : n ≤ A) (hA : A + K + 2 ≤ W) (hs : s₀ ≤ W)
    (hW : 32768 ≤ W) : ∀ k ≤ K, derivativeSizeBound A n s₀ k ≤ W ^ (6 ^ k) := by
  intro k
  induction k with
  | zero => intro _; simpa [derivativeSizeBound] using hs
  | succ k ih =>
    intro hk
    have hs' := ih (by omega)
    have hX : W ≤ W ^ (6 ^ k) := Nat.le_self_pow (by positivity) _
    have hPowSucc : W ^ (6 ^ (k + 1)) = (W ^ (6 ^ k)) ^ 6 := by rw [← pow_mul, pow_succ]
    rw [derivativeSizeBound, hPowSucc]
    generalize W ^ (6 ^ k) = X at hs' hX
    generalize derivativeSizeBound A n s₀ k = s at hs'
    have e1 : 2 * s + A + 1 ≤ 8 * X := by omega
    have e2 : k + 1 + s + 1 ≤ 8 * X := by omega
    have e3 : 2 * A ≤ 8 * X := by omega
    have hEstimate12 : n ≤ 8 * X := by omega
    have hRelBound : s + A + 1 ≤ 8 * X := by omega
    have hSix2 : 1 ≤ 8 * X := by omega
    have hU : 32768 ≤ 8 * X := by omega
    generalize hUAux3 : 8 * X = U at e1 e2 e3 hEstimate12 hRelBound hSix2 hU
    have step : ((2 * s + A + 1) ^ 2 + ((k + 1 + s + 1) ^ 2 + 2 * A + 1) ^ 2 + 1) +
        n * ((s + A + 1) ^ 2 + 1) + 1 ≤
          (U ^ 2 + (U ^ 2 + U + U) ^ 2 + 1) + U * (U ^ 2 + 1) + 1 := by
      gcongr
    have a1 : U ≤ U ^ 2 := Nat.le_self_pow (by norm_num) U
    have a2 : U ^ 2 ≤ U ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have a3 : U ^ 3 ≤ U ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have hMulLeftLe : 32 * U ^ 4 ≤ U ^ 5 := by
      calc 32 * U ^ 4 ≤ U * U ^ 4 := Nat.mul_le_mul_right _ (by omega)
        _ = U ^ 5 := by ring
    have p1 : (U ^ 2 + U + U) ^ 2 ≤ 4 * U ^ 4 := by
      have h : U ^ 2 + U + U ≤ 2 * U ^ 2 := by
        have : 2 * U ≤ U ^ 2 := by
          calc 2 * U ≤ U * U := Nat.mul_le_mul_right _ (by omega)
            _ = U ^ 2 := by ring
        omega
      calc (U ^ 2 + U + U) ^ 2 ≤ (2 * U ^ 2) ^ 2 := Nat.pow_le_pow_left h 2
        _ = 4 * U ^ 4 := by ring
    have p2 : U * (U ^ 2 + 1) = U ^ 3 + U := by ring
    have hPolyBound4 : (U ^ 2 + (U ^ 2 + U + U) ^ 2 + 1) + U * (U ^ 2 + 1) + 1 ≤ U ^ 5 := by
      rw [p2]
      have : 1 ≤ U ^ 4 := le_trans (by omega) (a1.trans (a2.trans a3))
      linarith
    have hfin : U ^ 5 ≤ X ^ 6 := by
      rw [← hUAux3]
      have : 8 ^ 5 * X ^ 5 ≤ X * X ^ 5 := Nat.mul_le_mul_right _ (by norm_num; omega)
      calc (8 * X) ^ 5 = 8 ^ 5 * X ^ 5 := by ring
        _ ≤ X * X ^ 5 := this
        _ = X ^ 6 := by ring
    exact le_trans step (le_trans hPolyBound4 hfin)

private theorem growth_iterate_le_succ {G : ℕ → ℕ} (hG : Good G) (i b : ℕ) : G^[i] b ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  refine le_trans ?_ (hG.2 _)
  set Y := G^[i] b
  calc Y ≤ Y + 2 := by omega
    _ = (Y + 2) ^ 1 := (pow_one _).symm
    _ ≤ (Y + 2) ^ (Y + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem growth_iterate_mono2 {G : ℕ → ℕ} (hG : Good G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  induction j with
  | zero => rw [Nat.le_zero.mp h]
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with h' | h'
    · exact (ih (by omega)).trans (growth_iterate_le_succ hG j b)
    · rw [le_antisymm h h']

private theorem le_growth_iterate_of_le2 {G : ℕ → ℕ} (hG : Good G) {x i j b : ℕ} (hx : x ≤ G^[i] b) (h : i ≤ j) :
    x ≤ G^[j] b :=
  hx.trans (growth_iterate_mono2 hG h b)

private theorem pow_le_growth_iterate {G : ℕ → ℕ} (hG : Good G) {x y i j b : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) : x ^ y ≤ G^[max i j + 1] b := by
  rw [Function.iterate_succ_apply']
  refine le_trans ?_ (hG.2 _)
  have hx' := le_growth_iterate_of_le2 hG hx (le_max_left i j)
  have hy' := le_growth_iterate_of_le2 hG hy (le_max_right i j)
  set Y := G^[max i j] b
  calc x ^ y ≤ (Y + 2) ^ y := Nat.pow_le_pow_left (by omega) _
    _ ≤ (Y + 2) ^ (Y + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem mul_le_growth_iterate {G : ℕ → ℕ} (hG : Good G) {x y i j b : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) : x * y ≤ G^[max i j + 1] b := by
  rw [Function.iterate_succ_apply']
  refine le_trans ?_ (hG.2 _)
  have hx' := le_growth_iterate_of_le2 hG hx (le_max_left i j)
  have hy' := le_growth_iterate_of_le2 hG hy (le_max_right i j)
  set Y := G^[max i j] b
  calc x * y ≤ (Y + 2) * (Y + 2) := Nat.mul_le_mul (by omega) (by omega)
    _ = (Y + 2) ^ 2 := by ring
    _ ≤ (Y + 2) ^ (Y + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem add_le_growth_iterate {G : ℕ → ℕ} (hG : Good G) {x y i j b : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) : x + y ≤ G^[max i j + 1] b := by
  rw [Function.iterate_succ_apply']
  refine le_trans ?_ (hG.2 _)
  have hx' := le_growth_iterate_of_le2 hG hx (le_max_left i j)
  have hy' := le_growth_iterate_of_le2 hG hy (le_max_right i j)
  set Y := G^[max i j] b
  calc x + y ≤ (Y + 2) * (Y + 2) := by nlinarith
    _ = (Y + 2) ^ 2 := by ring
    _ ≤ (Y + 2) ^ (Y + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem small_const_le_growth_iterate_two {G : ℕ → ℕ} (hG : Good G) {c : ℕ} (hc : c ≤ 46656) (b : ℕ) :
    c ≤ G^[2] b := by
  have h1 : 4 ≤ G^[1] b := by
    rw [Function.iterate_one]
    refine le_trans ?_ (hG.2 b)
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ (b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) _
      _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [Function.iterate_succ_apply']
  refine le_trans ?_ (hG.2 _)
  calc c ≤ 6 ^ 6 := hc.trans (by norm_num)
    _ ≤ (G^[1] b + 2) ^ 6 := Nat.pow_le_pow_left (by omega) _
    _ ≤ (G^[1] b + 2) ^ (G^[1] b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

end SumProduct4

section NumberField4
variable {F : Type} [Field F] [NumberField F]

theorem ht_normalized_derivative_eval_le {G : ℕ → ℕ} (hG : Good G) (m : ℕ)
    (T : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → F[X]) (g : ℕ) (H : ℝ) (c : F)
    (w : Fin (m + 1) → F) (hm : m + 1 ≤ g) (hd : ∀ l l' a, (T l l' a).natDegree ≤ 2 * g)
    (hT : ∀ l l' a j, ht ((T l l' a).coeff j) ≤ H) (hc : ht c ≤ H) (hw : ∀ a, ht (w a) ≤ H)
    (l : Fin (m + 1)) (k : ℕ) :
    ht ((∑ a, (dualDerivPolyCoeff m T l k a).eval c * w a) / (traceTableDet m T).eval c ^ (k + 1) /
      k.factorial) ≤ (G^[99] (g + k) : ℝ) * (1 + H) := by
  classical
  have hH : 0 ≤ H := (ht_nonneg c).trans hc
  have hg1 : 1 ≤ g := by omega
  have hgAux : (1 : ℝ) ≤ g := by exact_mod_cast hg1
  have hTs : ∀ l l' a, PolynomialSizeBound H (T l l' a) (2 * g) := fun l l' a =>
    ⟨(hd l l' a), fun j => (hT l l' a j).trans (by push_cast; nlinarith)⟩
  have hTLower : ∀ i j, PolynomialSizeBound H (traceTableMatrix m T i j) (2 * g) := fun i j => hTs i j 0
  have hΔ : PolynomialSizeBound H (traceTableDet m T) ((m + 1).factorial * ((2 * g + 4) ^ (3 ^ (m + 1)) + 1)) :=
    PolynomialSizeBound.det hH _ hTLower
  have hadj : ∀ i j, PolynomialSizeBound H ((traceTableMatrix m T).adjugate i j)
      ((m + 1).factorial * ((2 * g + 4) ^ (3 ^ (m + 1)) + 1)) := PolynomialSizeBound.adjugate_entry hH _ hTLower
  generalize hDNe : (m + 1).factorial * ((2 * g + 4) ^ (3 ^ (m + 1)) + 1) = Datum2 at hΔ hadj
  have hc0 : PolynomialSizeBound H (Polynomial.C ((m + 1 : F)⁻¹)) g := PolynomialSizeBound.C (by
    rw [ht_inv]
    have h1 := ht_natCast_le2 (F := F) (m + 1)
    push_cast at h1
    have h2 : ((m : ℝ) + 1) ≤ g := by exact_mod_cast hm
    nlinarith)
  have hDual : ∀ a, PolynomialSizeBound H (dualBasisPolyMatrix m T l a) ((g + Datum2 + 1) ^ 2) := fun a => by
    simp only [dualBasisPolyMatrix, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul]
    exact hc0.mul hH (hadj a l)
  have hN : ∀ l j, PolynomialSizeBound H (∑ a, ∑ b, Polynomial.derivative (T l a b) * T j b a)
      ((m + 1) * ((m + 1) * ((2 * (2 * g) + 2 * g + 1) ^ 2 + 1) + 1)) := fun l j => by
    have h := PolynomialSizeBound.sum2 hH Finset.univ (fun a => ∑ b, Polynomial.derivative (T l a b) * T j b a)
      (a := (m + 1) * ((2 * (2 * g) + 2 * g + 1) ^ 2 + 1)) (fun a _ => by
        have h' := PolynomialSizeBound.sum2 hH Finset.univ (fun b => Polynomial.derivative (T l a b) * T j b a)
          (fun b _ => ((hTs l a b).derivative2 hH).mul hH (hTs j b a))
        rwa [Finset.card_univ, Fintype.card_fin] at h')
    rwa [Finset.card_univ, Fintype.card_fin] at h
  generalize hSn : (m + 1) * ((m + 1) * ((2 * (2 * g) + 2 * g + 1) ^ 2 + 1) + 1) = DerivativeStableCoordinates at hN
  have hQ : ∀ b a, PolynomialSizeBound H (basisDerivPolyMatrix m T b a)
      ((g + (m + 1) * ((DerivativeStableCoordinates + Datum2 + 1) ^ 2 + 1) + 1) ^ 2) :=
    fun b a => by
      simp only [basisDerivPolyMatrix, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.of_apply]
      refine hc0.mul hH ?_
      have h := PolynomialSizeBound.sum2 hH Finset.univ (fun j => (∑ a', ∑ b',
        Polynomial.derivative (T b a' b') * T j b' a') * (traceTableMatrix m T).adjugate j a)
        (fun j _ => (hN b j).mul hH (hadj j a))
      rwa [Finset.card_univ, Fintype.card_fin] at h
  generalize hSBound2 : (g + (m + 1) * ((DerivativeStableCoordinates + Datum2 + 1) ^ 2 + 1) + 1) ^ 2 = SubmoduleSequence at hQ
  have hIterate := derivative_numerator_size_bound hH m T (Datum2 + SubmoduleSequence + (m + 1) + 16) ((g + Datum2 + 1) ^ 2) l
    (hΔ.mono hH (by omega)) (fun b a => (hQ b a).mono hH (by omega)) hDual k
  have hsAux3 := derivative_size_bound_le_pow (Datum2 + SubmoduleSequence + (m + 1) + 16) (m + 1) ((g + Datum2 + 1) ^ 2) k
    ((Datum2 + SubmoduleSequence + (m + 1) + 16) + (g + Datum2 + 1) ^ 2 + k + 32768) (by omega) (by omega) (by omega)
    (by omega) k le_rfl
  generalize derivativeSizeBound (Datum2 + SubmoduleSequence + (m + 1) + 16) (m + 1) ((g + Datum2 + 1) ^ 2) k = s at hIterate hsAux3
  have hnum : ht (∑ a, (dualDerivPolyCoeff m T l k a).eval c * w a) ≤
      (((m + 1) * ((s + 1) * (2 * s + 1) + 2) : ℕ) : ℝ) * (1 + H) := by
    refine (ht_sum_le_sum_add_log_two _ _).trans ?_
    calc _ ≤ ∑ _a : Fin (m + 1), ((((s + 1) * (2 * s + 1) + 2 : ℕ) : ℝ) * (1 + H)) :=
          Finset.sum_le_sum fun a _ => by
            have h1 := ht_mul_le ((dualDerivPolyCoeff m T l k a).eval c) (w a)
            have h2 := (hIterate a).ht_eval_le hH hc
            have h3 := hw a
            have h4 := log_two_le_one
            push_cast at h2 ⊢
            nlinarith
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring
  have hden : ht ((traceTableDet m T).eval c ^ (k + 1)) ≤
      (((k + 1) * ((Datum2 + 1) * (2 * Datum2 + 1)) : ℕ) : ℝ) * (1 + H) := by
    rw [ht_pow]
    have h1 := hΔ.ht_eval_le hH hc
    have h2 : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by positivity
    have h3 := mul_le_mul_of_nonneg_left h1 h2
    calc _ ≤ _ := h3
      _ = _ := by push_cast; ring
  have hfac : ht ((k.factorial : ℕ) : F) ≤ ((k.factorial : ℕ) : ℝ) * (1 + H) :=
    (ht_natCast_le2 _).trans (by
      have : (0 : ℝ) ≤ ((k.factorial : ℕ) : ℝ) := by positivity
      nlinarith)
  have hsum : ht ((∑ a, (dualDerivPolyCoeff m T l k a).eval c * w a) /
      (traceTableDet m T).eval c ^ (k + 1) /
      k.factorial) ≤ (((m + 1) * ((s + 1) * (2 * s + 1) + 2) + (k + 1) * ((Datum2 + 1) * (2 * Datum2 + 1)) +
        k.factorial : ℕ) : ℝ) * (1 + H) := by
    have h1 := ht_div_le ((∑ a, (dualDerivPolyCoeff m T l k a).eval c * w a) /
      (traceTableDet m T).eval c ^ (k + 1)) (k.factorial : F)
    have h2 := ht_div_le (∑ a, (dualDerivPolyCoeff m T l k a).eval c * w a)
      ((traceTableDet m T).eval c ^ (k + 1))
    push_cast at hnum hden hfac ⊢
    nlinarith
  refine hsum.trans (mul_le_mul_of_nonneg_right ?_ (by linarith))
  have hb : ∀ x, x ≤ g + k → x ≤ G^[0] (g + k) := fun x hx => by
    rw [Function.iterate_zero_apply]; exact hx
  have hnNonneg := hb (m + 1) (by omega)
  have hg0 := hb g (by omega)
  have hkReal := hb k (by omega)
  have c1 := small_const_le_growth_iterate_two hG (c := 1) (by norm_num) (g + k)
  have c2 := small_const_le_growth_iterate_two hG (c := 2) (by norm_num) (g + k)
  have finiteness_branch_of_auxiliary_results := small_const_le_growth_iterate_two hG (c := 3) (by norm_num) (g + k)
  have slotLabels := small_const_le_growth_iterate_two hG (c := 4) (by norm_num) (g + k)
  have hPowerLower2 := small_const_le_growth_iterate_two hG (c := 6) (by norm_num) (g + k)
  have hSmallConst := small_const_le_growth_iterate_two hG (c := 16) (by norm_num) (g + k)
  have hLargeConst := small_const_le_growth_iterate_two hG (c := 32768) (by norm_num) (g + k)
  have hFactor2 := (Nat.factorial_le_pow (m + 1)).trans (pow_le_growth_iterate hG hnNonneg hnNonneg)
  have hProductGrowth : Datum2 ≤ _ := hDNe ▸ mul_le_growth_iterate hG hFactor2
    (add_le_growth_iterate hG (pow_le_growth_iterate hG (add_le_growth_iterate hG (mul_le_growth_iterate hG c2 hg0) slotLabels) (pow_le_growth_iterate hG finiteness_branch_of_auxiliary_results hnNonneg)) c1)
  have hSnBound : DerivativeStableCoordinates ≤ _ := hSn ▸ mul_le_growth_iterate hG hnNonneg (add_le_growth_iterate hG (mul_le_growth_iterate hG hnNonneg (add_le_growth_iterate hG
    (pow_le_growth_iterate hG (add_le_growth_iterate hG (add_le_growth_iterate hG (mul_le_growth_iterate hG c2 (mul_le_growth_iterate hG c2 hg0)) (mul_le_growth_iterate hG c2 hg0)) c1)
      c2) c1)) c1)
  have hPowerGrowth2 : SubmoduleSequence ≤ _ := hSBound2 ▸ pow_le_growth_iterate hG (add_le_growth_iterate hG (add_le_growth_iterate hG hg0 (mul_le_growth_iterate hG hnNonneg (add_le_growth_iterate hG
    (pow_le_growth_iterate hG (add_le_growth_iterate hG (add_le_growth_iterate hG hSnBound hProductGrowth) c1) c2) c1))) c1) c2
  have hlBound := add_le_growth_iterate hG (add_le_growth_iterate hG (add_le_growth_iterate hG hProductGrowth hPowerGrowth2) hnNonneg) hSmallConst
  have hPowStep2 := pow_le_growth_iterate hG (add_le_growth_iterate hG (add_le_growth_iterate hG hg0 hProductGrowth) c1) c2
  have hWl := add_le_growth_iterate hG (add_le_growth_iterate hG (add_le_growth_iterate hG hlBound hPowStep2) hkReal) hLargeConst
  have hsAux7 := hsAux3.trans (pow_le_growth_iterate hG hWl (pow_le_growth_iterate hG hPowerLower2 hkReal))
  have hELocal := add_le_growth_iterate hG (add_le_growth_iterate hG (mul_le_growth_iterate hG hnNonneg (add_le_growth_iterate hG (mul_le_growth_iterate hG (add_le_growth_iterate hG hsAux7 c1)
    (add_le_growth_iterate hG (mul_le_growth_iterate hG c2 hsAux7) c1)) c2)) (mul_le_growth_iterate hG (add_le_growth_iterate hG hkReal c1)
      (mul_le_growth_iterate hG (add_le_growth_iterate hG hProductGrowth c1) (add_le_growth_iterate hG (mul_le_growth_iterate hG c2 hProductGrowth) c1))))
    ((Nat.factorial_le_pow k).trans (pow_le_growth_iterate hG hkReal hkReal))
  exact_mod_cast le_growth_iterate_of_le2 hG hELocal (by norm_num)

end NumberField4

end ArithmeticResults.Curves2
