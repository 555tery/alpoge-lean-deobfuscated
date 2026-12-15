/- Reading edition
Reduces polynomial basis expansions to coefficient equations and uses a linear system
height bound to obtain expansions with controlled polynomial degrees and coefficient
heights.
-/

module
public import P.Consequences.L.LocalAuxiliaryFunctionBoundStatements
import P.Consequences.N.NormalizedHeightsAndPrimeSupport

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2.DifferentialBasisExpansions
open NumberField Module Polynomial IntermediateField ArithmeticCore.V ArithmeticCore.V.Vojta StatementData
    ArithmeticResults.RelativeHeightBounds

section ForGenericSequence
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

def PolynomialBound2 (n : ℕ) (h : ℝ) (p : F[X]) : Prop := p.natDegree ≤ n ∧ ∀ j, ht (p.coeff j) ≤ h

def BoundedBasisExpansion (F : Type) [Field F] [NumberField F] [Algebra F K] (x : K) {M : ℕ}
    (b : Fin M → K) (n : ℕ) (h : ℝ) {ι : Type} [Fintype ι] (v : ι → K) (f : K) : Prop :=
  ∃ c : Fin M → ι → F[X], (∀ l i, (c l i).natDegree ≤ n ∧ ∀ j, ht ((c l i).coeff j) ≤ h) ∧
    f = ∑ l, ∑ i, aeval x (c l i) * b l * v i

theorem PolynomialBound2.mono {n n' : ℕ} {h h' : ℝ} {p : F[X]} (hp : PolynomialBound2 n h p)
    (hn : n ≤ n') (hh : h ≤ h') : PolynomialBound2 n' h' p :=
  ⟨hp.1.trans hn, fun j => (hp.2 j).trans hh⟩

theorem polynomial_bound_zero3 {n : ℕ} {h : ℝ} (hh : 0 ≤ h) : PolynomialBound2 n h (0 : F[X]) :=
  ⟨by simp, fun j => by simpa using hh⟩

theorem polynomial_bound_C2 {n : ℕ} {h : ℝ} {a : F} (ha : ht a ≤ h) (hh : 0 ≤ h) :
    PolynomialBound2 n h (C a) := by
  refine ⟨by simp, fun j => ?_⟩
  rw [coeff_C]
  split_ifs
  · exact ha
  · simpa using hh

theorem polynomial_bound_neg {n : ℕ} {h : ℝ} {p : F[X]} (hp : PolynomialBound2 n h p) :
    PolynomialBound2 n h (-p) :=
  ⟨by rw [natDegree_neg]; exact hp.1, fun j => by rw [coeff_neg, ht_neg]; exact hp.2 j⟩

theorem ht_sum_le_sum_add_log_two7 {ι : Type} (s : Finset ι) (y : ι → F) :
    ht (∑ i ∈ s, y i) ≤ ∑ i ∈ s, (ht (y i) + Real.log 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    linarith [ht_add_le (y a) (∑ i ∈ s, y i)]

theorem ht_sum_le_card_mul_succ {ι : Type} (s : Finset ι) (y : ι → F) {c : ℕ} {A : ℝ}
    (hA : 1 ≤ A) (hy : ∀ i ∈ s, ht (y i) ≤ c * A) :
    ht (∑ i ∈ s, y i) ≤ ((s.card * (c + 1) : ℕ) : ℝ) * A := by
  have hLogBound28 : Real.log 2 ≤ A := (Real.log_two_lt_d9.le.trans (by norm_num)).trans hA
  refine (ht_sum_le_sum_add_log_two7 s y).trans ?_
  calc ∑ i ∈ s, (ht (y i) + Real.log 2) ≤ ∑ _i ∈ s, ((c : ℝ) * A + A) :=
        Finset.sum_le_sum fun i hi => by linarith [hy i hi]
    _ = ((s.card * (c + 1) : ℕ) : ℝ) * A := by
        rw [Finset.sum_const, nsmul_eq_mul]; push_cast; ring

theorem polynomial_bound_sum2 {ι : Type} (s : Finset ι) (p : ι → F[X]) {n c : ℕ} {A : ℝ}
    (hA : 1 ≤ A) (hp : ∀ i ∈ s, PolynomialBound2 n (c * A) (p i)) :
    PolynomialBound2 n (((s.card * (c + 1) : ℕ) : ℝ) * A) (∑ i ∈ s, p i) := by
  refine ⟨natDegree_sum_le_of_forall_le s p fun i hi => (hp i hi).1, fun j => ?_⟩
  rw [finsetSum_coeff]
  exact ht_sum_le_card_mul_succ s _ hA fun i hi => (hp i hi).2 j

theorem polynomial_bound_sub2 {p p' : F[X]} {n c : ℕ} {A : ℝ} (hA : 1 ≤ A)
    (hp : PolynomialBound2 n (c * A) p) (hp' : PolynomialBound2 n (c * A) p') :
    PolynomialBound2 n (((2 * (c + 1) : ℕ) : ℝ) * A) (p - p') := by
  have hLogBound28 : Real.log 2 ≤ A := (Real.log_two_lt_d9.le.trans (by norm_num)).trans hA
  refine ⟨(natDegree_sub_le p p').trans (max_le hp.1 hp'.1), fun j => ?_⟩
  rw [coeff_sub]
  have := ht_sub_le (p.coeff j) (p'.coeff j)
  have h1 := hp.2 j
  have h2 := hp'.2 j
  push_cast
  nlinarith

theorem polynomial_bound_mul4 {p p' : F[X]} {n n' c c' : ℕ} {A : ℝ} (hA : 1 ≤ A)
    (hp : PolynomialBound2 n (c * A) p) (hp' : PolynomialBound2 n' (c' * A) p') :
    PolynomialBound2 (n + n') ((((n + n' + 1) * (c + c' + 1) : ℕ) : ℝ) * A) (p * p') := by
  have hNonneg : (0 : ℝ) ≤ A := by linarith
  refine ⟨natDegree_mul_le.trans (Nat.add_le_add hp.1 hp'.1), fun j => ?_⟩
  by_cases hj : n + n' < j
  · rw [coeff_eq_zero_of_natDegree_lt
      (natDegree_mul_le.trans (Nat.add_le_add hp.1 hp'.1) |>.trans_lt hj), ht_zero]
    positivity
  rw [not_lt] at hj
  rw [coeff_mul]
  refine (ht_sum_le_card_mul_succ _ _ (c := c + c') hA fun x _ => ?_).trans ?_
  · refine (ht_mul_le _ _).trans ?_
    have := hp.2 x.1
    have := hp'.2 x.2
    push_cast
    linarith
  · rw [Finset.Nat.card_antidiagonal]
    gcongr

theorem polynomial_bound_derivative {p : F[X]} {n c : ℕ} {A : ℝ} (hA : 1 ≤ A)
    (hp : PolynomialBound2 n (c * A) p) : PolynomialBound2 n (((n * (c + 1) : ℕ) : ℝ) * A) (derivative p) := by
  have hNonneg : (0 : ℝ) ≤ A := by linarith
  refine ⟨natDegree_derivative_le p |>.trans (Nat.sub_le _ _ |>.trans hp.1), fun j => ?_⟩
  rw [coeff_derivative]
  by_cases hj : n < j + 1
  · rw [coeff_eq_zero_of_natDegree_lt (hp.1.trans_lt hj), zero_mul, ht_zero]
    positivity
  rw [not_lt] at hj
  have hsum : p.coeff (j + 1) * ((j : F) + 1) = ∑ _i ∈ Finset.range (j + 1), p.coeff (j + 1) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  rw [hsum]
  refine (ht_sum_le_card_mul_succ _ _ hA fun _ _ => hp.2 (j + 1)).trans ?_
  rw [Finset.card_range]
  gcongr



omit [NumberField F] in
theorem aeval_ne_zero_of_basis_independent (x : K) {M : ℕ} (b : Fin M → K)
    (hb : ∀ p : Fin M → F[X], ∑ a, aeval x (p a) * b a = 0 → ∀ a, p a = 0) (hM : 0 < M)
    {Q : F[X]} (hQ : Q ≠ 0) : aeval x Q ≠ 0 := by
  classical
  intro h
  have := hb (fun a => if a = ⟨0, hM⟩ then Q else 0) (by simp [apply_ite (aeval x), h])
    ⟨0, hM⟩
  simp only [↓reduceIte] at this
  exact hQ this

omit [NumberField F] in
theorem expand_scaled_basis_sum (x : K) {M : ℕ} (b : Fin M → K) {ι : Type} [Fintype ι]
    (v : ι → K) (Q : F[X]) (E : ι → Fin M → Fin M → F[X])
    (hExpandEq : ∀ i l, aeval x Q * (b l * v i) = ∑ a, aeval x (E i l a) * b a)
    (C' : Fin M → ι → F[X]) :
    aeval x Q * ∑ l, ∑ i, aeval x (C' l i) * b l * v i =
      ∑ a, aeval x (∑ l, ∑ i, C' l i * E i l a) * b a := by
  have h1 : ∀ l i, aeval x Q * (aeval x (C' l i) * b l * v i) =
      ∑ a, aeval x (C' l i * E i l a) * b a := by
    intro l i
    rw [show aeval x Q * (aeval x (C' l i) * b l * v i) =
      aeval x (C' l i) * (aeval x Q * (b l * v i)) by ring, hExpandEq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul]
    ring
  simp_rw [Finset.mul_sum, h1, map_sum, Finset.sum_mul]
  calc ∑ l, ∑ i, ∑ a, aeval x (C' l i * E i l a) * b a
      = ∑ l, ∑ a, ∑ i, aeval x (C' l i * E i l a) * b a :=
        Finset.sum_congr rfl fun l _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

omit [NumberField F] in
theorem expansion_iff_coeff_system (x : K) {M : ℕ} (b : Fin M → K)
    (hb : ∀ p : Fin M → F[X], ∑ a, aeval x (p a) * b a = 0 → ∀ a, p a = 0)
    {ι : Type} [Fintype ι] (v : ι → K) (f : K) (Q : F[X]) (hQx : aeval x Q ≠ 0)
    (E : ι → Fin M → Fin M → F[X]) (R : Fin M → F[X])
    (hExpandEq : ∀ i l, aeval x Q * (b l * v i) = ∑ a, aeval x (E i l a) * b a)
    (hMapEvalEq : aeval x Q * f = ∑ a, aeval x (R a) * b a) (C' : Fin M → ι → F[X]) :
    f = ∑ l, ∑ i, aeval x (C' l i) * b l * v i ↔ ∀ a, ∑ l, ∑ i, C' l i * E i l a = R a := by
  rw [← mul_right_inj' hQx, hMapEvalEq, expand_scaled_basis_sum x b v Q E hExpandEq C']
  constructor
  · intro h a
    have h0 : ∑ a, aeval x (R a - ∑ l, ∑ i, C' l i * E i l a) * b a = 0 := by
      simp only [map_sub, sub_mul, Finset.sum_sub_distrib, h, sub_self]
    exact (sub_eq_zero.mp (hb _ h0 a)).symm
  · intro h
    simp only [h]

omit [NumberField F] in
theorem exists_expansion_degree_le_twice (x : K) {M : ℕ} (b : Fin M → K)
    (hb : ∀ p : Fin M → F[X], ∑ a, aeval x (p a) * b a = 0 → ∀ a, p a = 0) (hM : 0 < M)
    {ι : Type} [Fintype ι] (v : ι → K) (i₀ : ι) (hWitness : v i₀ = 1) (f : K)
    (Q : F[X]) (hQNonneg : Q ≠ 0) (E : ι → Fin M → Fin M → F[X]) (R : Fin M → F[X]) (n : ℕ)
    (hQ : Q.natDegree ≤ n) (hE : ∀ i l a, (E i l a).natDegree ≤ n)
    (hR : ∀ a, (R a).natDegree ≤ n)
    (hExpandEq : ∀ i l, aeval x Q * (b l * v i) = ∑ a, aeval x (E i l a) * b a)
    (hMapEvalEq : aeval x Q * f = ∑ a, aeval x (R a) * b a)
    (hf : ∃ C' : Fin M → ι → F[X], f = ∑ l, ∑ i, aeval x (C' l i) * b l * v i) :
    ∃ C' : Fin M → ι → F[X], (∀ l i, (C' l i).natDegree ≤ 2 * n) ∧
      f = ∑ l, ∑ i, aeval x (C' l i) * b l * v i := by
  classical
  classical
  obtain ⟨C0, hCNonneg⟩ := hf
  have hQx := aeval_ne_zero_of_basis_independent x b hb hM hQNonneg
  set U : Fin M → ι → F[X] := fun l i => C0 l i / Q with hU
  set inWidth : Fin M → ι → F[X] := fun l i => C0 l i % Q with hSize
  set W : Fin M → F[X] := fun a => ∑ l, ∑ i, U l i * E i l a with hW
  set C' : Fin M → ι → F[X] := fun l i => inWidth l i + if i = i₀ then W l else 0 with hC'
  have h1 : ∑ l, ∑ i, aeval x (C0 l i) * b l * v i = ∑ l, ∑ i, aeval x (inWidth l i) * b l * v i +
      aeval x Q * ∑ l, ∑ i, aeval x (U l i) * b l * v i := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [← EuclideanDomain.div_add_mod (C0 l i) Q]
    simp only [hU, hSize, map_add, map_mul]
    ring
  rw [expand_scaled_basis_sum x b v Q E hExpandEq U] at h1
  have h2 : ∑ l, ∑ i, aeval x (C' l i) * b l * v i =
      ∑ l, ∑ i, aeval x (inWidth l i) * b l * v i + ∑ a, aeval x (W a) * b a := by
    simp only [hC', map_add, add_mul, Finset.sum_add_distrib, apply_ite (aeval x), map_zero,
      ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hWitness, mul_one]
  have hfExpansion3 : f = ∑ l, ∑ i, aeval x (C' l i) * b l * v i := by
    rw [h2, hCNonneg, h1]
  refine ⟨C', fun l i => ?_, hfExpansion3⟩
  have hCoeffDegreeLe2 : ∀ l i, (inWidth l i).natDegree ≤ n := by
    intro l i
    by_cases hQAux : Q.natDegree = 0
    · have hunit : IsUnit Q := by
        rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree hQNonneg, hQAux]
        rfl
      simp only [hSize, EuclideanDomain.mod_eq_zero.mpr (hunit.dvd), natDegree_zero, zero_le]
    · exact (Polynomial.natDegree_mod_lt _ hQAux).le.trans hQ
  by_cases hi : i = i₀
  swap
  · simp only [hC', hi, ite_false, add_zero]
    exact (hCoeffDegreeLe2 l i).trans (by omega)
  subst hi
  have hPolyBound4 := (expansion_iff_coeff_system x b hb v f Q hQx E R hExpandEq hMapEvalEq C').1 hfExpansion3 l
  have hENonneg : ∀ l' a, E i l' a = if a = l' then Q else 0 := by
    intro l' a
    have h0 : ∑ a, aeval x (E i l' a - if a = l' then Q else 0) * b a = 0 := by
      have := hExpandEq i l'
      rw [hWitness, mul_one] at this
      simp only [map_sub, sub_mul, Finset.sum_sub_distrib, ← this, apply_ite (aeval x), ite_mul,
        zero_mul, map_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_self]
    exact sub_eq_zero.mp (hb _ h0 a)
  have hsplit : ∀ l', ∑ i', C' l' i' * E i' l' l =
      C' l' i * E i l' l + ∑ i' ∈ Finset.univ.erase i, C' l' i' * E i' l' l := by
    intro l'
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [hsplit, Finset.sum_add_distrib, hENonneg, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true] at hPolyBound4
  have hMulDet := eq_sub_of_add_eq hPolyBound4
  have hdvd : C' l i ∣ R l - ∑ l', ∑ i' ∈ Finset.univ.erase i, C' l' i' * E i' l' l :=
    ⟨Q, hMulDet.symm⟩
  by_cases hz : R l - ∑ l', ∑ i' ∈ Finset.univ.erase i, C' l' i' * E i' l' l = 0
  · rw [hz] at hMulDet
    rcases mul_eq_zero.mp hMulDet with h | h
    · rw [h, natDegree_zero]; exact Nat.zero_le _
    · exact absurd h hQNonneg
  refine (Polynomial.natDegree_le_of_dvd hdvd hz).trans ?_
  refine (natDegree_sub_le _ _).trans (max_le ((hR l).trans (by omega)) ?_)
  refine natDegree_sum_le_of_forall_le _ _ fun l' _ => natDegree_sum_le_of_forall_le _ _
    fun i' hi' => ?_
  have hi'' : i' ≠ i := Finset.ne_of_mem_erase hi'
  refine (natDegree_mul_le).trans ?_
  simp only [hC', hi'', ite_false, add_zero]
  have := hCoeffDegreeLe2 l' i'
  have := hE i' l' l
  omega

omit [NumberField F] in
theorem coeff_sum_mul_eq_sum_coeff_mul {M N : ℕ} {ι : Type} [Fintype ι]
    (E : ι → Fin M → Fin M → F[X]) (z : Fin M × ι × Fin N → F) (a : Fin M) (e : ℕ) :
    (∑ l, ∑ i, (∑ j : Fin N, C (z (l, i, j)) * X ^ (j : ℕ)) * E i l a).coeff e =
      ∑ s : Fin M × ι × Fin N, (X ^ (s.2.2 : ℕ) * E s.2.1 s.1 a).coeff e * z s := by
  simp only [Finset.sum_mul, finsetSum_coeff, Fintype.sum_prod_type, mul_assoc, coeff_C_mul]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => mul_comm _ _

omit [NumberField F] in
theorem eq_fin_sum_C_mul_X_pow {N : ℕ} (p : F[X]) (hp : p.natDegree < N) :
    p = ∑ j : Fin N, C (p.coeff j) * X ^ (j : ℕ) := by
  conv_lhs => rw [p.as_sum_range' N hp]
  rw [Fin.sum_univ_eq_sum_range (fun j => C (p.coeff j) * X ^ j) N]
  simp only [C_mul_X_pow_eq_monomial]

omit [NumberField F] in
theorem nat_degree_fin_sum_C_mul_X_pow_le {N : ℕ} (w : Fin N → F) :
    (∑ j : Fin N, C (w j) * X ^ (j : ℕ)).natDegree ≤ N - 1 :=
  natDegree_sum_le_of_forall_le _ _ fun j _ =>
    (natDegree_C_mul_X_pow_le _ _).trans (by have := j.2; omega)

theorem ht_coeff_fin_sum_C_mul_X_pow_le {N : ℕ} (w : Fin N → F) {B : ℝ} (hB : 0 ≤ B)
    (hw : ∀ j, ht (w j) ≤ B) (k : ℕ) :
    ht ((∑ j : Fin N, C (w j) * X ^ (j : ℕ)).coeff k) ≤ B := by
  classical
  simp only [finsetSum_coeff, coeff_C_mul_X_pow]
  by_cases hk : k < N
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simpa using hw _
    · intro j _ hj
      rw [ite_eq_right_iff]
      intro h
      exact absurd (Fin.ext h.symm) hj
    · simp
  · rw [Finset.sum_eq_zero]
    · simpa using hB
    · intro j _
      rw [ite_eq_right_iff]
      intro h
      have := j.2
      omega

theorem expression_bound_of_basis_expansions (hS : LinearSystemSolutionHeightBound) (x : K) {M : ℕ} (b : Fin M → K)
    (hb : ∀ p : Fin M → F[X], ∑ a, aeval x (p a) * b a = 0 → ∀ a, p a = 0) (hM : 0 < M)
    {ι : Type} [Fintype ι] (v : ι → K) (i₀ : ι) (hWitness : v i₀ = 1) (f : K)
    (Q : F[X]) (hQNonneg : Q ≠ 0) (E : ι → Fin M → Fin M → F[X]) (R : Fin M → F[X]) (n c : ℕ) (A : ℝ)
    (hA : 1 ≤ A) (hQ : PolynomialBound2 n (c * A) Q) (hE : ∀ i l a, PolynomialBound2 n (c * A) (E i l a))
    (hR : ∀ a, PolynomialBound2 n (c * A) (R a))
    (hExpandEq : ∀ i l, aeval x Q * (b l * v i) = ∑ a, aeval x (E i l a) * b a)
    (hMapEvalEq : aeval x Q * f = ∑ a, aeval x (R a) * b a)
    (hf : ∃ C' : Fin M → ι → F[X], f = ∑ l, ∑ i, aeval x (C' l i) * b l * v i) :
    BoundedBasisExpansion F x b (2 * n)
      ((((M * (3 * n + 1) + M * Fintype.card ι * (2 * n + 1) + 2) ^
        (M * (3 * n + 1) + M * Fintype.card ι * (2 * n + 1) + 2) : ℕ) : ℝ) * (1 + c * A)) v f := by
  classical
  have hQx := aeval_ne_zero_of_basis_independent x b hb hM hQNonneg
  obtain ⟨C', hdeg, hC'⟩ := exists_expansion_degree_le_twice x b hb hM v i₀ hWitness f Q hQNonneg E R n hQ.1
    (fun i l a => (hE i l a).1) (fun a => (hR a).1) hExpandEq hMapEvalEq hf
  have hPolyBound4 := (expansion_iff_coeff_system x b hb v f Q hQx E R hExpandEq hMapEvalEq C').1 hC'
  have hIAux : Fintype.card (Fin M × Fin (3 * n + 1)) = M * (3 * n + 1) := by simp
  have hCoeffBound3 : Fintype.card (Fin M × ι × Fin (2 * n + 1)) = M * Fintype.card ι * (2 * n + 1) := by
    simp [mul_assoc]
  set rowEquiv := Fintype.equivFinOfCardEq hIAux
  set hRewrite6 := Fintype.equivFinOfCardEq hCoeffBound3
  let coeffMatrix9 : Matrix (Fin (M * (3 * n + 1))) (Fin (M * Fintype.card ι * (2 * n + 1))) F :=
    Matrix.of fun r s => (X ^ ((hRewrite6.symm s).2.2 : ℕ) *
      E (hRewrite6.symm s).2.1 (hRewrite6.symm s).1 (rowEquiv.symm r).1).coeff (rowEquiv.symm r).2
  let rhsVec : Fin (M * (3 * n + 1)) → F := fun r => (R (rowEquiv.symm r).1).coeff (rowEquiv.symm r).2
  have hmul : ∀ (w : Fin M × ι × Fin (2 * n + 1) → F) r,
      coeffMatrix9.mulVec (fun s => w (hRewrite6.symm s)) r = (∑ l, ∑ i, (∑ j : Fin (2 * n + 1),
        C (w (l, i, j)) * X ^ (j : ℕ)) * E i l (rowEquiv.symm r).1).coeff (rowEquiv.symm r).2 := by
    intro w r
    rw [coeff_sum_mul_eq_sum_coeff_mul]
    simp only [Matrix.mulVec, dotProduct, coeffMatrix9, Matrix.of_apply]
    exact Equiv.sum_comp hRewrite6.symm
      (fun s => (X ^ (s.2.2 : ℕ) * E s.2.1 s.1 (rowEquiv.symm r).1).coeff (rowEquiv.symm r).2 * w s)
  have hCoeffReconstruct : ∀ l i, ∑ j : Fin (2 * n + 1), C ((C' l i).coeff j) * X ^ (j : ℕ) = C' l i :=
    fun l i => (eq_fin_sum_C_mul_X_pow _ (by have := hdeg l i; omega)).symm
  have hSolvable : ∃ w, coeffMatrix9.mulVec w = rhsVec := by
    refine ⟨fun s => (C' (hRewrite6.symm s).1 (hRewrite6.symm s).2.1).coeff (hRewrite6.symm s).2.2, funext fun r => ?_⟩
    have := hmul (fun s => (C' s.1 s.2.1).coeff s.2.2) r
    simp only [hCoeffReconstruct, hPolyBound4] at this
    exact this
  have hEntryBound : ∀ r s, ht (coeffMatrix9 r s) ≤ c * A := by
    intro r s
    simp only [coeffMatrix9, Matrix.of_apply, coeff_X_pow_mul']
    split_ifs
    · exact (hE _ _ _).2 _
    · rw [ht_zero]; positivity
  have hRhsHeight : ∀ r, ht (rhsVec r) ≤ c * A := fun r => (hR _).2 _
  obtain ⟨w, hw, hHtBound⟩ := hS F _ _ coeffMatrix9 rhsVec (c * A) (by positivity) hEntryBound hRhsHeight hSolvable
  set z : Fin M × ι × Fin (2 * n + 1) → F := fun s => w (hRewrite6 s) with hz
  have hzw : (fun s => z (hRewrite6.symm s)) = w := funext fun s => by simp [z]
  have hPdeg : ∀ l i, (∑ j : Fin (2 * n + 1), C (z (l, i, j)) * X ^ (j : ℕ)).natDegree ≤ 2 * n :=
    fun l i => (nat_degree_fin_sum_C_mul_X_pow_le _).trans (by omega)
  refine ⟨fun l i => ∑ j : Fin (2 * n + 1), C (z (l, i, j)) * X ^ (j : ℕ),
    fun l i => ⟨hPdeg l i, fun k => ?_⟩, ?_⟩
  · refine ht_coeff_fin_sum_C_mul_X_pow_le _ (by positivity) (fun j => ?_) k
    refine (hHtBound _).trans (le_of_eq ?_)
    push_cast
    ring
  · rw [expansion_iff_coeff_system x b hb v f Q hQx E R hExpandEq hMapEvalEq]
    intro a
    ext k
    by_cases hk : k < 3 * n + 1
    · have := congrFun hw (rowEquiv (a, ⟨k, hk⟩))
      rw [← hzw, hmul] at this
      simpa [rhsVec] using this
    · rw [coeff_eq_zero_of_natDegree_lt, coeff_eq_zero_of_natDegree_lt]
      · have := (hR a).1
        omega
      · refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ fun l _ =>
          natDegree_sum_le_of_forall_le _ _ fun i _ => natDegree_mul_le.trans
            (add_le_add (hPdeg l i) (hE i l a).1)) ?_
        omega

end ForGenericSequence

end ArithmeticResults.Curves2.DifferentialBasisExpansions
