/- Reading edition
Defines a degree and coefficient-size bound for univariate polynomials with multivariate
integer coefficients and shows it is preserved by ring operations, derivative,
composition, division by monic polynomials and evaluation.
-/

module
public import P.AbelianHeights.C.CoefficientSizeBoundsForMvPolynomials

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Polynomial

section DiscriminantBounds2

variable {σ : Type*}

def polyCoeffAbsSum (P : (MvPolynomial σ ℤ)[X]) : ℕ := ∑ n ∈ P.support, coeffNorm10 (P.coeff n)

def PolyBound (D B : ℕ) (P : (MvPolynomial σ ℤ)[X]) : Prop :=
  P.natDegree ≤ D ∧ (∀ n, (P.coeff n).totalDegree ≤ D) ∧ polyCoeffAbsSum P ≤ B

private theorem polyCoeffAbsSum_eq_sum_of_subset {P : (MvPolynomial σ ℤ)[X]} {s : Finset ℕ}
    (h : P.support ⊆ s) : polyCoeffAbsSum P = ∑ n ∈ s, coeffNorm10 (P.coeff n) := by
  unfold polyCoeffAbsSum
  refine Finset.sum_subset h fun n _ hn => ?_
  rw [notMem_support_iff.mp hn, coeffAbsSum_zero2]

theorem coeffAbsSum_coeff_le (P : (MvPolynomial σ ℤ)[X]) (n : ℕ) :
    coeffNorm10 (P.coeff n) ≤ polyCoeffAbsSum P := by
  by_cases hn : n ∈ P.support
  · exact Finset.single_le_sum (f := fun n => coeffNorm10 (P.coeff n)) (fun _ _ => Nat.zero_le _) hn
  · rw [notMem_support_iff.mp hn, coeffAbsSum_zero2]
    exact Nat.zero_le _

theorem polyCoeffAbsSum_add_le (P Q : (MvPolynomial σ ℤ)[X]) :
    polyCoeffAbsSum (P + Q) ≤ polyCoeffAbsSum P + polyCoeffAbsSum Q := by
  classical
  rw [polyCoeffAbsSum_eq_sum_of_subset (s := P.support ∪ Q.support) support_add,
    polyCoeffAbsSum_eq_sum_of_subset (s := P.support ∪ Q.support) Finset.subset_union_left,
    polyCoeffAbsSum_eq_sum_of_subset (s := P.support ∪ Q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun n _ => by rw [coeff_add]; exact coeff_norm_add_le12 _ _

@[simp] theorem polyCoeffAbsSum_neg (P : (MvPolynomial σ ℤ)[X]) : polyCoeffAbsSum (-P) = polyCoeffAbsSum P := by
  simp [polyCoeffAbsSum, support_neg]

theorem polyCoeffAbsSum_sum_le {ι : Type*} (s : Finset ι) (f : ι → (MvPolynomial σ ℤ)[X]) :
    polyCoeffAbsSum (∑ i ∈ s, f i) ≤ ∑ i ∈ s, polyCoeffAbsSum (f i) := by
  classical
  refine Finset.induction_on s (by simp [polyCoeffAbsSum]) fun a s ha ih => ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (polyCoeffAbsSum_add_le _ _).trans (Nat.add_le_add_left ih _)

theorem polyCoeffAbsSum_C_mul_X_pow (p : MvPolynomial σ ℤ) (n : ℕ) :
    polyCoeffAbsSum (C p * X ^ n) = coeffNorm10 p := by
  rw [polyCoeffAbsSum_eq_sum_of_subset (support_C_mul_X_pow_subset n p), Finset.sum_singleton,
    coeff_C_mul_X_pow]
  simp

theorem polyCoeffAbsSum_mul_le (P Q : (MvPolynomial σ ℤ)[X]) :
    polyCoeffAbsSum (P * Q) ≤ polyCoeffAbsSum P * polyCoeffAbsSum Q := by
  classical
  have hP := P.as_sum_support_C_mul_X_pow
  have hQ := Q.as_sum_support_C_mul_X_pow
  calc polyCoeffAbsSum (P * Q)
      = polyCoeffAbsSum ((∑ i ∈ P.support, C (P.coeff i) * X ^ i) *
          ∑ j ∈ Q.support, C (Q.coeff j) * X ^ j) := by rw [← hP, ← hQ]
    _ ≤ ∑ i ∈ P.support, ∑ j ∈ Q.support,
          polyCoeffAbsSum (C (P.coeff i) * X ^ i * (C (Q.coeff j) * X ^ j)) := by
        rw [Finset.sum_mul_sum]
        exact (polyCoeffAbsSum_sum_le _ _).trans (Finset.sum_le_sum fun i _ => polyCoeffAbsSum_sum_le _ _)
    _ = ∑ i ∈ P.support, ∑ j ∈ Q.support, coeffNorm10 (P.coeff i * Q.coeff j) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [show C (P.coeff i) * X ^ i * (C (Q.coeff j) * X ^ j) =
          C (P.coeff i * Q.coeff j) * X ^ (i + j) by rw [C_mul, pow_add]; ring,
          polyCoeffAbsSum_C_mul_X_pow]
    _ ≤ ∑ i ∈ P.support, ∑ j ∈ Q.support, coeffNorm10 (P.coeff i) * coeffNorm10 (Q.coeff j) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => coeffAbsSum_mul_le6 _ _
    _ = polyCoeffAbsSum P * polyCoeffAbsSum Q := by rw [polyCoeffAbsSum, polyCoeffAbsSum, Finset.sum_mul_sum]

end DiscriminantBounds2

namespace PolyBound

variable {σ : Type*} {D D' B B' : ℕ} {P Q : (MvPolynomial σ ℤ)[X]}

theorem mono (h : PolyBound D B P) (hD : D ≤ D') (hB : B ≤ B') : PolyBound D' B' P :=
  ⟨h.1.trans hD, fun n => (h.2.1 n).trans hD, h.2.2.trans hB⟩

theorem coeff (h : PolyBound D B P) (n : ℕ) : CoeffBounded D B (P.coeff n) := by
  exact ⟨h.2.1 n, (coeffAbsSum_coeff_le P n).trans h.2.2⟩

private theorem c_mul_X_pow_aux {p : MvPolynomial σ ℤ} (h : CoeffBounded D B p) (n : ℕ) :
    PolyBound (max D n) B (Polynomial.C p * Polynomial.X ^ n) := by
  refine ⟨(natDegree_C_mul_X_pow_le p n).trans (le_max_right _ _), fun m => ?_, ?_⟩
  · rw [coeff_C_mul_X_pow]
    split_ifs
    · exact h.1.trans (le_max_left _ _)
    · simp
  · rw [polyCoeffAbsSum_C_mul_X_pow]
    exact h.2

theorem topPath (D B : ℕ) : PolyBound D B (0 : (MvPolynomial σ ℤ)[X]) := by
  exact ⟨by simp, fun n => by simp, by simp [polyCoeffAbsSum]⟩

theorem one2 (D : ℕ) : PolyBound D 1 (1 : (MvPolynomial σ ℤ)[X]) := by
  simpa using c_mul_X_pow_aux (CoeffBounded.one2 (σ := σ) D) 0

theorem C {p : MvPolynomial σ ℤ} (h : CoeffBounded D B p) : PolyBound D B (Polynomial.C p) := by
  simpa using c_mul_X_pow_aux h 0

theorem intCast2 (D : ℕ) (c : ℤ) : PolyBound D c.natAbs (c : (MvPolynomial σ ℤ)[X]) := by
  rw [← map_intCast (Polynomial.C (R := MvPolynomial σ ℤ)) c]
  simpa using c_mul_X_pow_aux (CoeffBounded.intCast2 (σ := σ) D c) 0

theorem X : PolyBound 1 1 (Polynomial.X : (MvPolynomial σ ℤ)[X]) := by
  simpa using c_mul_X_pow_aux (CoeffBounded.one2 (σ := σ) 1) 1

theorem c_mul_X_pow {p : MvPolynomial σ ℤ} (h : CoeffBounded D B p) (n : ℕ) :
    PolyBound (max D n) B (Polynomial.C p * Polynomial.X ^ n) := by
  exact c_mul_X_pow_aux h n

theorem add (hP : PolyBound D B P) (hQ : PolyBound D' B' Q) :
    PolyBound (max D D') (B + B') (P + Q) := by
  refine ⟨(natDegree_add_le _ _).trans (max_le_max hP.1 hQ.1), fun n => ?_,
    (polyCoeffAbsSum_add_le _ _).trans (Nat.add_le_add hP.2.2 hQ.2.2)⟩
  rw [coeff_add]
  exact (MvPolynomial.totalDegree_add _ _).trans (max_le_max (hP.2.1 n) (hQ.2.1 n))

theorem neg2 (hP : PolyBound D B P) : PolyBound D B (-P) := by
  refine ⟨by rw [natDegree_neg]; exact hP.1, fun n => ?_, by rw [polyCoeffAbsSum_neg]; exact hP.2.2⟩
  rw [coeff_neg, MvPolynomial.totalDegree_neg]
  exact hP.2.1 n

theorem sub2 (hP : PolyBound D B P) (hQ : PolyBound D' B' Q) :
    PolyBound (max D D') (B + B') (P - Q) := by
  rw [sub_eq_add_neg]
  exact hP.add hQ.neg2

theorem mul (hP : PolyBound D B P) (hQ : PolyBound D' B' Q) :
    PolyBound (D + D') (B * B') (P * Q) := by
  refine ⟨natDegree_mul_le.trans (Nat.add_le_add hP.1 hQ.1), fun n => ?_,
    (polyCoeffAbsSum_mul_le _ _).trans (Nat.mul_le_mul hP.2.2 hQ.2.2)⟩
  rw [coeff_mul]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun x _ => ?_)
  exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hP.2.1 _) (hQ.2.1 _))

theorem pow (hP : PolyBound D B P) (n : ℕ) : PolyBound (n * D) (B ^ n) (P ^ n) := by
  induction n with
  | zero => simpa using one2 (σ := σ) 0
  | succ n ih =>
    rw [pow_succ, pow_succ, add_mul, one_mul]
    exact ih.mul hP

theorem sum2 {ι : Type*} (s : Finset ι) (f : ι → (MvPolynomial σ ℤ)[X])
    (h : ∀ i ∈ s, PolyBound D B (f i)) : PolyBound D (s.card * B) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using topPath (σ := σ) D 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h' := (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact h'.mono (by simp) (by rw [add_mul, one_mul, add_comm])

theorem abelianProd {ι : Type*} (s : Finset ι) (f : ι → (MvPolynomial σ ℤ)[X])
    (h : ∀ i ∈ s, PolyBound D B (f i)) :
    PolyBound (s.card * D) (B ^ s.card) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one2 (σ := σ) 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have h' := (h a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact h'.mono (by rw [add_mul, one_mul, add_comm]) (by rw [pow_succ, mul_comm])

private theorem sum_of_bounds {ι : Type*} (s : Finset ι) (f : ι → (MvPolynomial σ ℤ)[X]) (b : ι → ℕ)
    (h : ∀ i ∈ s, PolyBound D (b i) (f i)) : PolyBound D (∑ i ∈ s, b i) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using topPath (σ := σ) D 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    exact (h1.add h2).mono (by simp) le_rfl

private theorem prod_of_bounds {ι : Type*} (s : Finset ι) (f : ι → (MvPolynomial σ ℤ)[X])
    (d b : ι → ℕ) (h : ∀ i ∈ s, PolyBound (d i) (b i) (f i)) :
    PolyBound (∑ i ∈ s, d i) (∏ i ∈ s, b i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one2 (σ := σ) 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem coeff_exact (hP : PolyBound D B P) (n : ℕ) :
    CoeffBounded D (coeffNorm10 (P.coeff n)) (P.coeff n) :=
  ⟨hP.2.1 n, le_rfl⟩

theorem coefficientBound_derivative (hP : PolyBound D B P) : PolyBound D (D * B) (Polynomial.derivative P) := by
  have hValLe7 : ∀ n ∈ P.support, PolyBound D (D * coeffNorm10 (P.coeff n))
      (Polynomial.C (P.coeff n * (n : MvPolynomial σ ℤ)) * Polynomial.X ^ (n - 1)) := by
    intro n hn
    have hNLeD : n ≤ D := (le_natDegree_of_mem_supp n hn).trans hP.1
    have hcast : CoeffBounded 0 n ((n : ℤ) : MvPolynomial σ ℤ) := by
      simpa using CoeffBounded.intCast2 (σ := σ) 0 (n : ℤ)
    have hm : CoeffBounded D (coeffNorm10 (P.coeff n) * n) (P.coeff n * (n : MvPolynomial σ ℤ)) := by
      have := (coeff_exact hP n).mul hcast
      simpa using this
    refine (c_mul_X_pow hm (n - 1)).mono (by omega) ?_
    rw [mul_comm]
    exact Nat.mul_le_mul_right _ hNLeD
  have hs := sum_of_bounds _ _ _ hValLe7
  rw [Polynomial.derivative_apply, Polynomial.sum_def]
  refine hs.mono le_rfl ?_
  rw [← Finset.mul_sum]
  exact Nat.mul_le_mul_left _ hP.2.2

theorem comp (hP : PolyBound D B P) (hQ : PolyBound D' B' Q) :
    PolyBound (D + D * D') (B * (B' + 1) ^ D) (P.comp Q) := by
  have hValLe7 : ∀ e ∈ P.support, PolyBound (D + D * D') (coeffNorm10 (P.coeff e) * (B' + 1) ^ D)
      (Polynomial.C (P.coeff e) * Q ^ e) := by
    intro e he
    have hELeD : e ≤ D := (le_natDegree_of_mem_supp e he).trans hP.1
    refine ((C (coeff_exact hP e)).mul (hQ.pow e)).mono ?_ ?_
    · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hELeD) _
    · exact Nat.mul_le_mul_left _
        ((Nat.pow_le_pow_left (Nat.le_succ B') e).trans
          (Nat.pow_le_pow_right (Nat.succ_pos B') hELeD))
  have hs := sum_of_bounds _ _ _ hValLe7
  rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def]
  refine hs.mono le_rfl ?_
  rw [← Finset.sum_mul]
  exact Nat.mul_le_mul_right _ hP.2.2

private theorem modByMonic_eq_of_natDegree_le {c q : (MvPolynomial σ ℤ)[X]} (hc : c.Monic)
    (hq : q.natDegree ≤ c.natDegree) :
    q %ₘ c = q - Polynomial.C (q.coeff c.natDegree) * c := by
  refine (Polynomial.div_modByMonic_unique (Polynomial.C (q.coeff c.natDegree)) _ hc
    ⟨by ring, ?_⟩).2
  rw [Polynomial.degree_eq_natDegree hc.ne_zero, Polynomial.degree_lt_iff_coeff_zero]
  intro m hm
  rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
  rcases hm.eq_or_lt with h | h
  · subst h; rw [hc.coeff_natDegree, mul_one, sub_self]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hq.trans_lt h),
      Polynomial.coeff_eq_zero_of_natDegree_lt h, mul_zero, sub_zero]

private theorem X_pow_modByMonic_bound {c : (MvPolynomial σ ℤ)[X]} (hc : c.Monic) (hc1 : c ≠ 1)
    (hcs : PolyBound D' B' c) (n : ℕ) :
    (Polynomial.X ^ n %ₘ c).natDegree ≤ D' ∧
      (∀ k, ((Polynomial.X ^ n %ₘ c).coeff k).totalDegree ≤ n * D') ∧
      polyCoeffAbsSum (Polynomial.X ^ n %ₘ c) ≤ (B' + 1) ^ n := by
  have hIndexWeightEq : ∀ p : (MvPolynomial σ ℤ)[X], (p %ₘ c).natDegree ≤ D' :=
    fun p => (Polynomial.natDegree_modByMonic_le p hc).trans hcs.1
  induction n with
  | zero =>
    have hpos : 0 < c.natDegree := by
      rcases Nat.eq_zero_or_pos c.natDegree with h | h
      · exact absurd (Polynomial.eq_one_of_monic_natDegree_zero hc h) hc1
      · exact h
    have h1 : (1 : (MvPolynomial σ ℤ)[X]) %ₘ c = 1 := by
      rw [Polynomial.modByMonic_eq_self_iff hc, Polynomial.degree_one,
        Polynomial.degree_eq_natDegree hc.ne_zero]
      exact_mod_cast hpos
    rw [pow_zero, h1]
    refine ⟨by simp, fun k => ?_, by simpa using (one2 (σ := σ) 0).2.2⟩
    rw [Polynomial.coeff_one]
    split_ifs <;> simp
  | succ n ih =>
    obtain ⟨_, hInduction, hInductionStep4⟩ := ih
    set r := Polynomial.X ^ n %ₘ c with hr
    have hlt : r.natDegree < c.natDegree := Polynomial.natDegree_modByMonic_lt _ hc hc1
    have hxr : (Polynomial.X * r).natDegree ≤ c.natDegree := by
      refine (Polynomial.natDegree_mul_le).trans ?_
      have : (Polynomial.X : (MvPolynomial σ ℤ)[X]).natDegree ≤ 1 := Polynomial.natDegree_X_le
      omega
    have hStep17 : Polynomial.X ^ (n + 1) %ₘ c = (Polynomial.X * r) %ₘ c := by
      have hDivEq2 := Polynomial.modByMonic_add_div (Polynomial.X ^ n) c
      rw [← hr] at hDivEq2
      have hx : Polynomial.X ^ (n + 1) =
          Polynomial.X * r + c * (Polynomial.X * (Polynomial.X ^ n /ₘ c)) := by
        linear_combination (-Polynomial.X : (MvPolynomial σ ℤ)[X]) * hDivEq2
      rw [hx, Polynomial.add_modByMonic,
        (Polynomial.modByMonic_eq_zero_iff_dvd hc).2 (dvd_mul_right _ _), add_zero]
    have hxc : ∀ k, ((Polynomial.X * r).coeff k).totalDegree ≤ n * D' := by
      intro k
      rcases k with _ | k
      · simp
      · rw [Polynomial.coeff_X_mul]; exact hInduction k
    have hxs : polyCoeffAbsSum (Polynomial.X * r) ≤ (B' + 1) ^ n := by
      refine (polyCoeffAbsSum_mul_le _ _).trans ?_
      have := (X (σ := σ)).2.2
      calc polyCoeffAbsSum Polynomial.X * polyCoeffAbsSum r ≤ 1 * polyCoeffAbsSum r := Nat.mul_le_mul_right _ this
        _ ≤ (B' + 1) ^ n := by rw [one_mul]; exact hInductionStep4
    have hq := modByMonic_eq_of_natDegree_le hc hxr
    set q := Polynomial.X * r
    set a := q.coeff c.natDegree
    have ha : coeffNorm10 a ≤ (B' + 1) ^ n := (coeffAbsSum_coeff_le q _).trans hxs
    refine ⟨hIndexWeightEq _, fun k => ?_, ?_⟩
    · rw [hStep17, hq, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
      · exact (hxc k).trans (Nat.mul_le_mul_right _ (Nat.le_succ n))
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        have h1 := hcs.2.1 k
        have h2 : a.totalDegree ≤ n * D' := hxc _
        rw [Nat.succ_mul]; omega
    · rw [hStep17, hq]
      refine (polyCoeffAbsSum_add_le _ _).trans ?_
      rw [sub_eq_add_neg] at *
      rw [polyCoeffAbsSum_neg]
      have hCSpec : polyCoeffAbsSum (Polynomial.C a) ≤ coeffNorm10 a :=
        (C (σ := σ) (D := a.totalDegree) ⟨le_rfl, le_rfl⟩).2.2
      have hmul := (polyCoeffAbsSum_mul_le (Polynomial.C a) c).trans
        (Nat.mul_le_mul (hCSpec.trans ha) hcs.2.2)
      calc polyCoeffAbsSum q + polyCoeffAbsSum (Polynomial.C a * c)
          ≤ (B' + 1) ^ n + (B' + 1) ^ n * B' := Nat.add_le_add hxs hmul
        _ = (B' + 1) ^ (n + 1) := by ring

theorem coefficientBound_modByMonic {c : (MvPolynomial σ ℤ)[X]} (hc : c.Monic) (hcs : PolyBound D' B' c)
    (hP : PolyBound D B P) :
    PolyBound ((D + 1) * (D' + 1)) (B * (B' + 1) ^ D) (P %ₘ c) := by
  by_cases hc1 : c = 1
  · subst hc1; rw [Polynomial.modByMonic_one]; exact topPath _ _
  have hValLe7 : ∀ n ∈ P.support, PolyBound ((D + 1) * (D' + 1))
      (coeffNorm10 (P.coeff n) * (B' + 1) ^ D)
      (Polynomial.C (P.coeff n) * (Polynomial.X ^ n %ₘ c)) := by
    intro n hn
    have hNLeD : n ≤ D := (le_natDegree_of_mem_supp n hn).trans hP.1
    obtain ⟨h1, h2, h3⟩ := X_pow_modByMonic_bound hc hc1 hcs n
    have hr : PolyBound (max D' (n * D')) ((B' + 1) ^ n) (Polynomial.X ^ n %ₘ c) :=
      ⟨h1.trans (le_max_left _ _), fun k => (h2 k).trans (le_max_right _ _), h3⟩
    refine ((C (coeff_exact hP n)).mul hr).mono ?_ ?_
    · have : n * D' ≤ D * D' := Nat.mul_le_mul_right _ hNLeD
      have : max D' (n * D') ≤ D * D' + D' := max_le (by omega) (by omega)
      nlinarith
    · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos B') hNLeD)
  have hs := sum_of_bounds _ _ _ hValLe7
  have hsum : P %ₘ c = ∑ n ∈ P.support, Polynomial.C (P.coeff n) * (Polynomial.X ^ n %ₘ c) := by
    conv_lhs => rw [Polynomial.as_sum_support_C_mul_X_pow P]
    induction P.support using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.add_modByMonic, ih,
        Polynomial.C_mul', Polynomial.C_mul', Polynomial.smul_modByMonic]
  rw [hsum]
  refine hs.mono le_rfl ?_
  rw [← Finset.sum_mul]
  exact Nat.mul_le_mul_right _ hP.2.2

theorem aeval {τ : Type*} [Finite τ] (G : MvPolynomial τ ℤ) (x : τ → (MvPolynomial σ ℤ)[X])
    (hx : ∀ v, PolyBound D B (x v)) :
    PolyBound (G.totalDegree * D) (coeffNorm10 G * (B + 1) ^ G.totalDegree)
      (MvPolynomial.aeval x G) := by
  classical
  have := Fintype.ofFinite τ
  have hValLe7 : ∀ m ∈ G.support, PolyBound (G.totalDegree * D)
      ((G.coeff m).natAbs * (B + 1) ^ G.totalDegree)
      (algebraMap ℤ (MvPolynomial σ ℤ)[X] (G.coeff m) * ∏ v, x v ^ m v) := by
    intro m hm
    have hIndexWeightEq : (∑ v, m v) ≤ G.totalDegree := by
      have := MvPolynomial.le_totalDegree hm
      rwa [Finsupp.sum_fintype _ _ (by simp)] at this
    have hProdBound := prod_of_bounds Finset.univ (fun v => x v ^ m v) (fun v => m v * D)
      (fun v => B ^ m v) (fun v _ => (hx v).pow (m v))
    rw [← Finset.sum_mul, Finset.prod_pow_eq_pow_sum] at hProdBound
    have hc : PolyBound 0 (G.coeff m).natAbs
        (algebraMap ℤ (MvPolynomial σ ℤ)[X] (G.coeff m)) := by
      rw [eq_intCast]; exact intCast2 0 _
    refine (hc.mul hProdBound).mono ?_ ?_
    · simpa using Nat.mul_le_mul_right D hIndexWeightEq
    · exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (Nat.le_succ B) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos B) hIndexWeightEq))
  have hs := sum_of_bounds _ _ _ hValLe7
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine hs.mono le_rfl ?_
  rw [← Finset.sum_mul]
  exact le_rfl

end PolyBound

end ArithmeticCore.AbelianHeights2
