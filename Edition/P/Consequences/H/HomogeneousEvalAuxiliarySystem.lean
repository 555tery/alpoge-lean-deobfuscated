/- Reading edition
Defines a three-polynomial system for homogeneous evaluation of a binary form, bounds
degree and coefficient sums, relates partial derivative sums to homogeneous evaluations,
and verifies the system condition at integer points.
-/

module
public import P.Consequences.Q.QuantitativeIntegralAndThueStatements

@[expose] public section

noncomputable section
namespace ArithmeticResults.Integral
open NumberField Height Module Polynomial StatementData ArithmeticCore.V.Vojta ArithmeticResults.RelativeHeightBounds
    ArithmeticResults.Curves2

def homogeneousSystemPolys (n : ℕ) : Fin 3 → MvPolynomial ((Fin (n + 1) ⊕ Fin 2) ⊕ Unit ⊕ Fin 3) ℤ :=
  ![∑ i : Fin (n + 1), MvPolynomial.X (.inl (.inl i)) * MvPolynomial.X (.inr (.inl ())) ^ (i : ℕ) *
        MvPolynomial.X (.inr (.inr 0)) ^ (n - i) - MvPolynomial.X (.inl (.inr 0)),
    MvPolynomial.X (.inr (.inr 1)) - MvPolynomial.X (.inr (.inl ())) - 1,
    MvPolynomial.X (.inr (.inr 2)) - MvPolynomial.X (.inr (.inr 0)) - 1]

def homogeneousParamValues (n : ℕ) (φ : ℤ[X]) (m : ℤ) : Fin (n + 1) ⊕ Fin 2 → ℚ :=
  Sum.elim (fun i => (φ.coeff i : ℚ)) ![(m : ℚ), (n : ℚ)]

def homogeneousPointValues (x y : ℤ) : Unit ⊕ Fin 3 → ℚ :=
  Sum.elim (fun _ => (x : ℚ)) ![(y : ℚ), (x : ℚ) + 1, (y : ℚ) + 1]

def homogeneousDerivationValues (n : ℕ) (φ : ℤ[X]) (x y : ℤ) : Unit → Unit ⊕ Fin 3 → ℚ := fun _ =>
  Sum.elim (fun _ => 1) ![-((homogeneousEval (n - 1) (derivative φ) x y : ℤ) : ℚ) / ((homogeneousEval (n - 1)
      (n • φ - X * derivative φ) x y : ℤ) : ℚ), 1,
    -((homogeneousEval (n - 1) (derivative φ) x y : ℤ) : ℚ) / ((homogeneousEval (n - 1) (n • φ - X * derivative φ) x y : ℤ) : ℚ)]


private theorem sum_nat_abs_coeff_eq_of_support_subset {σ : Type} (p : MvPolynomial σ ℤ) {s : Finset (σ →₀ ℕ)}
    (hs : p.support ⊆ s) : ∑ a ∈ p.support, (p.coeff a).natAbs = ∑ a ∈ s, (p.coeff a).natAbs :=
  Finset.sum_subset hs fun a _ ha => by
    rw [MvPolynomial.mem_support_iff, not_not] at ha
    rw [ha, Int.natAbs_zero]

private theorem sum_nat_abs_coeff_add_le4 {σ : Type} (p q : MvPolynomial σ ℤ) :
    ∑ a ∈ (p + q).support, ((p + q).coeff a).natAbs ≤
      ∑ a ∈ p.support, (p.coeff a).natAbs + ∑ a ∈ q.support, (q.coeff a).natAbs := by
  classical
  rw [sum_nat_abs_coeff_eq_of_support_subset (p + q) MvPolynomial.support_add,
    sum_nat_abs_coeff_eq_of_support_subset p Finset.subset_union_left,
    sum_nat_abs_coeff_eq_of_support_subset q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by
    exact Int.natAbs_add_le (p.coeff a) (q.coeff a)

private theorem sum_nat_abs_coeff_sub_le {σ : Type} (p q : MvPolynomial σ ℤ) :
    ∑ a ∈ (p - q).support, ((p - q).coeff a).natAbs ≤
      ∑ a ∈ p.support, (p.coeff a).natAbs + ∑ a ∈ q.support, (q.coeff a).natAbs := by
  rw [sub_eq_add_neg]
  refine (sum_nat_abs_coeff_add_le4 p (-q)).trans_eq ?_
  simp only [MvPolynomial.support_neg, MvPolynomial.coeff_neg, Int.natAbs_neg]

private theorem sum_nat_abs_coeff_sum_le3 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    ∑ a ∈ (∑ i ∈ s, f i).support, ((∑ i ∈ s, f i).coeff a).natAbs ≤
      ∑ i ∈ s, ∑ a ∈ (f i).support, ((f i).coeff a).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (sum_nat_abs_coeff_add_le4 _ _).trans (Nat.add_le_add_left ih _)

private theorem sum_nat_abs_coeff_monomial_le {σ : Type} (d : σ →₀ ℕ) (c : ℤ) :
    ∑ a ∈ (MvPolynomial.monomial d c).support, ((MvPolynomial.monomial d c).coeff a).natAbs ≤ c.natAbs := by
  classical
  rw [sum_nat_abs_coeff_eq_of_support_subset _ MvPolynomial.support_monomial_subset, Finset.sum_singleton,
    MvPolynomial.coeff_monomial]
  simp

private theorem coeff_abs_sum_X_mul_pow_le_one {σ : Type} (a b c : σ) (i j : ℕ) :
    ∑ d ∈ (MvPolynomial.X a * MvPolynomial.X b ^ i * MvPolynomial.X c ^ j : MvPolynomial σ ℤ).support,
      ((MvPolynomial.X a * MvPolynomial.X b ^ i * MvPolynomial.X c ^ j : MvPolynomial σ ℤ).coeff d).natAbs ≤ 1 := by
  rw [← pow_one (MvPolynomial.X a), MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial]
  exact (sum_nat_abs_coeff_monomial_le _ _).trans_eq (by norm_num)

private theorem coeff_abs_sum_X_le_one {σ : Type} (a : σ) :
    ∑ d ∈ (MvPolynomial.X a : MvPolynomial σ ℤ).support, ((MvPolynomial.X a : MvPolynomial σ ℤ).coeff d).natAbs ≤ 1 := by
  rw [← pow_one (MvPolynomial.X a), MvPolynomial.X_pow_eq_monomial]
  exact sum_nat_abs_coeff_monomial_le _ _

private theorem coeff_abs_sum_one_le_one {σ : Type} :
    ∑ d ∈ (1 : MvPolynomial σ ℤ).support, ((1 : MvPolynomial σ ℤ).coeff d).natAbs ≤ 1 := by
  rw [← MvPolynomial.C_1, MvPolynomial.C_apply]
  exact sum_nat_abs_coeff_monomial_le _ _

private theorem bounded_X_sub_X_sub_one {σ : Type} (g : ℕ) (hg : 2 ≤ g) (a b : σ) :
    Bounded2 g (MvPolynomial.X a - MvPolynomial.X b - 1 : MvPolynomial σ ℤ) := by
  refine ⟨?_, ?_⟩
  · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ((MvPolynomial.totalDegree_sub _ _).trans ?_) ?_)
    · rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]
      omega
    · rw [MvPolynomial.totalDegree_one]
      omega
  · have h4 : 2 ^ 2 ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) hg
    refine (sum_nat_abs_coeff_sub_le _ _).trans ?_
    have := (sum_nat_abs_coeff_sub_le (MvPolynomial.X a : MvPolynomial σ ℤ) (MvPolynomial.X b))
    have := coeff_abs_sum_X_le_one (σ := σ) a
    have := coeff_abs_sum_X_le_one (σ := σ) b
    have := coeff_abs_sum_one_le_one (σ := σ)
    omega

private theorem bounded_homogeneous_sum (n : ℕ) :
    Bounded2 (2 * n + 3) (∑ i : Fin (n + 1), MvPolynomial.X (.inl (.inl i)) * MvPolynomial.X (.inr (.inl ())) ^ (i : ℕ) *
        MvPolynomial.X (.inr (.inr 0)) ^ (n - i) - MvPolynomial.X (.inl (.inr 0)) :
      MvPolynomial ((Fin (n + 1) ⊕ Fin 2) ⊕ Unit ⊕ Fin 3) ℤ) := by
  refine ⟨?_, ?_⟩
  · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine MvPolynomial.totalDegree_finsetSum_le fun i _ => ?_
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      refine (Nat.add_le_add_right (MvPolynomial.totalDegree_mul _ _) _).trans ?_
      rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X_pow, MvPolynomial.totalDegree_X_pow]
      omega
    · rw [MvPolynomial.totalDegree_X]
      omega
  · refine (sum_nat_abs_coeff_sub_le _ _).trans ?_
    have h1 := (sum_nat_abs_coeff_sum_le3 Finset.univ _).trans
      (Finset.sum_le_sum fun (i : Fin (n + 1)) _ => coeff_abs_sum_X_mul_pow_le_one (σ := (Fin (n + 1) ⊕ Fin 2) ⊕ Unit ⊕ Fin 3)
        (.inl (.inl i)) (.inr (.inl ())) (.inr (.inr 0)) i (n - i))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1
    have h2 := coeff_abs_sum_X_le_one (σ := (Fin (n + 1) ⊕ Fin 2) ⊕ Unit ⊕ Fin 3) (.inl (.inr 0))
    have h3 : 2 * n + 3 < 2 ^ (2 * n + 3) := Nat.lt_two_pow_self
    omega


private theorem coeff_smul_sub_X_mul_derivative (n : ℕ) (φ : ℤ[X]) (j : ℕ) :
    (n • φ - X * derivative φ).coeff j = ((n : ℤ) - j) * φ.coeff j := by
  rcases j with _ | j
  · rw [coeff_sub, coeff_smul, coeff_X_mul_zero, nsmul_eq_mul]
    simp
  · rw [coeff_sub, coeff_smul, coeff_X_mul, coeff_derivative, nsmul_eq_mul]
    push_cast
    ring

private theorem homogeneousEval_cast_eq_sum (k : ℕ) (ψ : ℤ[X]) (x y : ℤ) :
    ((homogeneousEval k ψ x y : ℤ) : ℚ) =
      ∑ i : Fin (k + 1), (ψ.coeff i : ℚ) * (x : ℚ) ^ (i : ℕ) * (y : ℚ) ^ (k - i) := by
  rw [homogeneousEval, Fin.sum_univ_eq_sum_range (fun i => (ψ.coeff i : ℚ) * (x : ℚ) ^ i * (y : ℚ) ^ (k - i))]
  push_cast
  rfl

private theorem sum_partial_y_eq_homogeneousEval (k : ℕ) (φ : ℤ[X]) (x y : ℤ) :
    ∑ i : Fin (k + 1 + 1), (φ.coeff i : ℚ) * (x : ℚ) ^ (i : ℕ) * (((k + 1 - i : ℕ) : ℚ) * (y : ℚ) ^ (k + 1 - i - 1)) =
      ((homogeneousEval k ((k + 1) • φ - X * derivative φ) x y : ℤ) : ℚ) := by
  rw [Fin.sum_univ_castSucc, homogeneousEval_cast_eq_sum]
  simp only [Fin.val_castSucc, Fin.val_last, Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_smul_sub_X_mul_derivative]
  have hi : (i : ℕ) ≤ k := Nat.lt_succ_iff.mp i.isLt
  rw [Nat.cast_sub (by omega), show k + 1 - (i : ℕ) - 1 = k - i by omega]
  push_cast
  ring

private theorem sum_partial_x_eq_homogeneousEval (k : ℕ) (φ : ℤ[X]) (x y : ℤ) :
    ∑ i : Fin (k + 1 + 1), (y : ℚ) ^ (k + 1 - i) * ((φ.coeff i : ℚ) * (((i : ℕ) : ℚ) * (x : ℚ) ^ ((i : ℕ) - 1))) =
      ((homogeneousEval k (derivative φ) x y : ℤ) : ℚ) := by
  rw [Fin.sum_univ_succ, homogeneousEval_cast_eq_sum]
  simp only [Fin.val_zero, Fin.val_succ, Nat.cast_zero, zero_mul, mul_zero, zero_add, coeff_derivative]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.add_sub_cancel, Nat.add_sub_add_right]
  push_cast
  ring

theorem homogeneousSystemPolys_bounded (n : ℕ) (i : Fin 3) : Bounded2 (2 * n + 3) (homogeneousSystemPolys n i) := by
  fin_cases i
  · exact bounded_homogeneous_sum n
  · exact bounded_X_sub_X_sub_one _ (by omega) _ _
  · exact bounded_X_sub_X_sub_one _ (by omega) _ _

theorem homogeneous_system_holds {n : ℕ} (hn : 1 ≤ n) {φ : ℤ[X]} {m x y : ℤ} (heq : homogeneousEval n φ x y = m)
    (hImageY : homogeneousEval (n - 1) (n • φ - X * derivative φ) x y ≠ 0) :
    IsRegularPointWithTangentBasis (homogeneousSystemPolys n) (homogeneousParamValues n φ m) (homogeneousPointValues x y)
        (homogeneousDerivationValues n φ x y) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hImageY
  have hEvalSmulNeZero : ((homogeneousEval k ((k + 1) • φ - X * derivative φ) x y : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hImageY
  have hEvalMulNeZero : ((homogeneousEval k (((k : ℤ[X]) + 1) * φ - X * derivative φ) x y : ℤ) : ℚ) ≠ 0 := by
    simpa [nsmul_eq_mul] using hEvalSmulNeZero
  have h0 : ∑ i : Fin (k + 1 + 1), (φ.coeff i : ℚ) * (x : ℚ) ^ (i : ℕ) * (y : ℚ) ^ (k + 1 - i) = m := by
    rw [← homogeneousEval_cast_eq_sum, heq]
  have hY := sum_partial_y_eq_homogeneousEval k φ x y
  have hX := sum_partial_x_eq_homogeneousEval k φ x y
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [homogeneousSystemPolys, homogeneousParamValues, homogeneousPointValues, h0]
  · rw [Matrix.det_fin_three]
    simpa [homogeneousSystemPolys, homogeneousParamValues, homogeneousPointValues, Derivation.leibniz,
        Derivation.leibniz_pow, hY] using hEvalMulNeZero
  · intro s t
    simp [homogeneousDerivationValues]
  · intro s i
    fin_cases i <;> simp [Fintype.sum_sum_type, Fin.sum_univ_three, homogeneousDerivationValues, homogeneousSystemPolys,
        homogeneousParamValues, homogeneousPointValues,
      Derivation.leibniz, Derivation.leibniz_pow, hY, hX, neg_div, hEvalMulNeZero]

end ArithmeticResults.Integral
