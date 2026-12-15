/- Reading edition
Develops coefficient norm and degree estimates for polynomial operations and combines them
to bound scaled Taylor tails and elimination polynomials.
-/

import Mathlib
import P.AdditionalResults.P.PolynomialEliminationAndCoreReduction
import P.AdditionalResults.T.TaylorTailAndEliminationAdicEstimates
import P.AdditionalResults.P.PolynomialCoefficientNormAndDegreeBounds
import P.AdditionalResults.I.IteratedPolynomialDerivationEstimates

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.X.KernelTestConstruction

open MvPolynomial NumberField IsDedekindDomain CyclicIsogenyBounds.G CyclicIsogenyBounds.E

noncomputable section

def dominanceTransferBound (P : Polynomial TenVarPoly) : ℕ := ∑ i ∈ P.support, mvPolynomialCoeffNorm (P.coeff i)

theorem coeffNorm_zero : mvPolynomialCoeffNorm (0 : TenVarPoly) = 0 := by simp [mvPolynomialCoeffNorm]

theorem coeff_norm_sum_eq_of_support_subset (P : Polynomial TenVarPoly) (S : Finset ℕ) (h : P.support ⊆ S) :
    dominanceTransferBound P = ∑ i ∈ S, mvPolynomialCoeffNorm (P.coeff i) := by
  unfold dominanceTransferBound
  apply Finset.sum_subset h
  intro i _ hi
  rw [Polynomial.notMem_support_iff.1 hi, coeffNorm_zero]

theorem coeffNorm_add_le9 (a b : TenVarPoly) : mvPolynomialCoeffNorm (a + b) ≤ mvPolynomialCoeffNorm a + mvPolynomialCoeffNorm b := by
  have := (polynomial_sum_bounds (Fin 10) (Fin 2) Finset.univ ![a, b]).1
  simpa [Fin.sum_univ_two] using this

theorem coeff_norm_mul_le4 (a b : TenVarPoly) : mvPolynomialCoeffNorm (a * b) ≤ mvPolynomialCoeffNorm a * mvPolynomialCoeffNorm b := (polynomial_product_bounds _ a b).1

theorem poly_coeff_norm_add_le (P Q : Polynomial TenVarPoly) : dominanceTransferBound (P + Q) ≤ dominanceTransferBound P + dominanceTransferBound Q := by
  classical
  rw [coeff_norm_sum_eq_of_support_subset (P + Q) (P.support ∪ Q.support) Polynomial.support_add,
    coeff_norm_sum_eq_of_support_subset P (P.support ∪ Q.support) Finset.subset_union_left,
    coeff_norm_sum_eq_of_support_subset Q _ Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by rw [Polynomial.coeff_add]; exact coeffNorm_add_le9 _ _

theorem poly_coeff_norm_sum_le {ι : Type*} (s : Finset ι) (f : ι → Polynomial TenVarPoly) :
    dominanceTransferBound (∑ i ∈ s, f i) ≤ ∑ i ∈ s, dominanceTransferBound (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dominanceTransferBound]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (poly_coeff_norm_add_le _ _).trans (Nat.add_le_add_left ih _)

theorem poly_coeff_norm_monomial_le (n : ℕ) (a : TenVarPoly) : dominanceTransferBound (Polynomial.monomial n a) ≤ mvPolynomialCoeffNorm a := by
  classical
  rw [coeff_norm_sum_eq_of_support_subset _ {n} (Polynomial.support_monomial_subset n a)]
  simp

theorem poly_coeff_norm_mul_le (P Q : Polynomial TenVarPoly) : dominanceTransferBound (P * Q) ≤ dominanceTransferBound P * dominanceTransferBound Q := by
  rw [Polynomial.mul_eq_sum_sum]
  calc _ ≤ ∑ i ∈ P.support, dominanceTransferBound (Q.sum fun j a => Polynomial.monomial (i + j) (P.coeff i * a)) :=
        poly_coeff_norm_sum_le _ _
    _ ≤ ∑ i ∈ P.support, ∑ j ∈ Q.support, mvPolynomialCoeffNorm (P.coeff i) * mvPolynomialCoeffNorm (Q.coeff j) :=
        Finset.sum_le_sum fun i _ => by
          simp only [Polynomial.sum]
          exact (poly_coeff_norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
            (poly_coeff_norm_monomial_le _ _).trans (coeff_norm_mul_le4 _ _))
    _ = dominanceTransferBound P * dominanceTransferBound Q := by rw [dominanceTransferBound, dominanceTransferBound, Finset.sum_mul_sum]

theorem mv_coeff_norm_one : mvPolynomialCoeffNorm (1 : TenVarPoly) = 1 := by simp [mvPolynomialCoeffNorm]

theorem poly_coeff_norm_C_le (a : TenVarPoly) : dominanceTransferBound (Polynomial.C a) ≤ mvPolynomialCoeffNorm a := by
  rw [← Polynomial.monomial_zero_left]; exact poly_coeff_norm_monomial_le _ _

theorem poly_coeff_norm_X_le : dominanceTransferBound (Polynomial.X : Polynomial TenVarPoly) ≤ 1 := by
  rw [← Polynomial.monomial_one_one_eq_X]
  exact (poly_coeff_norm_monomial_le _ _).trans mv_coeff_norm_one.le

theorem poly_coeff_norm_pow_le (P : Polynomial TenVarPoly) (i : ℕ) : dominanceTransferBound (P ^ i) ≤ dominanceTransferBound P ^ i := by
  induction i with
  | zero => simpa using (poly_coeff_norm_C_le 1).trans mv_coeff_norm_one.le
  | succ i ih => rw [pow_succ, pow_succ]; exact (poly_coeff_norm_mul_le _ _).trans (Nat.mul_le_mul ih le_rfl)

theorem poly_coeff_norm_map_le (f : TenVarPoly →+* TenVarPoly) (P : Polynomial TenVarPoly) (d Mf : ℕ)
    (hf : ∀ a : TenVarPoly, a.totalDegree ≤ d → mvPolynomialCoeffNorm (f a) ≤ mvPolynomialCoeffNorm a * Mf)
    (hd : ∀ n, (P.coeff n).totalDegree ≤ d) : dominanceTransferBound (P.map f) ≤ dominanceTransferBound P * Mf := by
  rw [coeff_norm_sum_eq_of_support_subset _ P.support (Polynomial.support_map_subset f P), dominanceTransferBound, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => by rw [Polynomial.coeff_map]; exact hf _ (hd i)

def LatticeExpression (P : Polynomial TenVarPoly) (a b : ℕ) : Prop := ∀ n, (P.coeff n).totalDegree ≤ a + b * n

theorem coeff_degree_bound_mono {P : Polynomial TenVarPoly} {a b a' b' : ℕ} (h : LatticeExpression P a b) (ha : a ≤ a') (hb : b ≤ b') :
    LatticeExpression P a' b' := fun n => (h n).trans (Nat.add_le_add ha (Nat.mul_le_mul_right n hb))

theorem coeff_degree_bound_add {P Q : Polynomial TenVarPoly} {a b : ℕ} (hP : LatticeExpression P a b) (hQ : LatticeExpression Q a b) : LatticeExpression (P + Q) a b :=
  fun n => by
    rw [Polynomial.coeff_add]
    exact (totalDegree_add _ _).trans (max_le (hP n) (hQ n))

theorem coeff_degree_bound_zero (a b : ℕ) : LatticeExpression 0 a b := fun n => by simp

theorem coeff_degree_bound_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial TenVarPoly) {a b : ℕ}
    (h : ∀ i ∈ s, LatticeExpression (f i) a b) : LatticeExpression (∑ i ∈ s, f i) a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using coeff_degree_bound_zero a b
  | insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact coeff_degree_bound_add (h x (Finset.mem_insert_self x s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem coeff_degree_bound_mul2 {P Q : Polynomial TenVarPoly} {a a' b : ℕ} (hP : LatticeExpression P a b) (hQ : LatticeExpression Q a' b) :
    LatticeExpression (P * Q) (a + a') b := fun n => by
  rw [Polynomial.coeff_mul]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun x hx => ?_)
  have hx := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  refine (totalDegree_mul _ _).trans ?_
  calc _ ≤ (a + b * x.1) + (a' + b * x.2) := Nat.add_le_add (hP x.1) (hQ x.2)
    _ = a + a' + b * n := by rw [← hx]; ring

theorem coeff_degree_bound_C (p : TenVarPoly) (a b : ℕ) (h : p.totalDegree ≤ a) : LatticeExpression (Polynomial.C p) a b := fun n => by
  rw [Polynomial.coeff_C]
  split_ifs
  · exact h.trans (Nat.le_add_right _ _)
  · simp

theorem coeff_degree_bound_C_mul_X_pow (p : TenVarPoly) (m a b : ℕ) (h : p.totalDegree ≤ a + b * m) :
    LatticeExpression (Polynomial.C p * Polynomial.X ^ m) a b := fun n => by
  rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with hn
  · rw [hn]; exact h
  · simp

theorem coeff_degree_bound_X (b : ℕ) : LatticeExpression (Polynomial.X : Polynomial TenVarPoly) 0 b := fun n => by
  rw [Polynomial.coeff_X]
  split_ifs <;> simp

theorem coeff_degree_bound_one (a b : ℕ) : LatticeExpression (1 : Polynomial TenVarPoly) a b := by
  simpa using coeff_degree_bound_C 1 a b (by simp)

theorem coeff_degree_bound_pow {P : Polynomial TenVarPoly} {a b : ℕ} (h : LatticeExpression P a b) (i : ℕ) : LatticeExpression (P ^ i) (i * a) b := by
  induction i with
  | zero => simpa using coeff_degree_bound_one 0 b
  | succ i ih => rw [pow_succ, Nat.succ_mul]; exact coeff_degree_bound_mul2 ih h

theorem coeff_degree_bound_of_zero_const {P : Polynomial TenVarPoly} {a b : ℕ} (h : LatticeExpression P a b) (h0 : P.coeff 0 = 0) :
    LatticeExpression P 0 (a + b) := fun n => by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [h0]
  · calc _ ≤ a + b * n := h n
      _ ≤ 0 + (a + b) * n := by nlinarith

theorem coeff_degree_bound_map (f : TenVarPoly →+* TenVarPoly) {P : Polynomial TenVarPoly} {a b : ℕ}
    (hf : ∀ p : TenVarPoly, (f p).totalDegree ≤ p.totalDegree) (h : LatticeExpression P a b) : LatticeExpression (P.map f) a b :=
  fun n => by rw [Polynomial.coeff_map]; exact (hf _).trans (h n)

theorem coeffNorm_C_le (a : ℤ) : mvPolynomialCoeffNorm (C a : TenVarPoly) ≤ a.natAbs := by
  classical
  by_cases ha : a = 0
  · simp [ha, mvPolynomialCoeffNorm]
  · rw [MvPolynomial.C_apply, mvPolynomialCoeffNorm, MvPolynomial.support_monomial, if_neg ha,
      Finset.sum_singleton, MvPolynomial.coeff_monomial, if_pos rfl]

theorem coeffNorm_X (i : Fin 10) : mvPolynomialCoeffNorm (X i : TenVarPoly) = 1 := by
  classical
  simp [mvPolynomialCoeffNorm, MvPolynomial.support_X]

theorem lift_first_coordinates_bounds (b : Y) : (liftFirstCoordinates b).totalDegree ≤ b.totalDegree ∧ mvPolynomialCoeffNorm (liftFirstCoordinates b) ≤ mvPolynomialCoeffNorm b := by
  have h := polynomial_substitution_bounds (Fin 5) (Fin 10) b firstBlockVariable
  refine ⟨h.2 fun i => by simp [firstBlockVariable], ?_⟩
  have := h.1 1 le_rfl fun i => by simp [firstBlockVariable, coeffNorm_X]
  simpa [liftFirstCoordinates] using this

theorem lift_iterated_derivative_bounds (j : ℕ) (i : Fin 5) : (liftFirstCoordinates ((D ℤ)^[j] (X i))).totalDegree ≤ 1 + 2 * j ∧
    mvPolynomialCoeffNorm (liftFirstCoordinates ((D ℤ)^[j] (X i))) ≤ (100 * (j + 1)) ^ j := by
  have h := iterated_derivation_bounds j i
  have h2 := lift_first_coordinates_bounds ((D ℤ)^[j] (X i))
  exact ⟨h2.1.trans h.1, h2.2.trans h.2⟩

theorem total_degree_nat_cast_mul_le (n : ℕ) (p : TenVarPoly) : (C ((n : ℕ) : ℤ) * p).totalDegree ≤ p.totalDegree := by
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]

theorem scaled_tail_affine_degree_bound (μ T c : ℕ) : LatticeExpression (scaledTaylorTail μ T c) (2 * μ + 3) 2 := by
  unfold scaledTaylorTail
  refine coeff_degree_bound_add (coeff_degree_bound_C _ _ _ (by rw [totalDegree_C]; exact Nat.zero_le _)) (coeff_degree_bound_sum _ _ fun i _ => coeff_degree_bound_sum _ _ fun j hj => ?_)
  refine coeff_degree_bound_C_mul_X_pow _ _ _ _ ((total_degree_nat_cast_mul_le _ _).trans ((lift_iterated_derivative_bounds j _).1.trans ?_))
  have := (Finset.mem_Ioo.1 hj).1
  omega

theorem scaled_tail_uniform_degree_bound (μ T c : ℕ) : LatticeExpression (scaledTaylorTail μ T c) (2 * T) 0 := by
  unfold scaledTaylorTail
  refine coeff_degree_bound_add (coeff_degree_bound_C _ _ _ (by rw [totalDegree_C]; exact Nat.zero_le _)) (coeff_degree_bound_sum _ _ fun i _ => coeff_degree_bound_sum _ _ fun j hj => ?_)
  refine coeff_degree_bound_C_mul_X_pow _ _ _ _ ((total_degree_nat_cast_mul_le _ _).trans ((lift_iterated_derivative_bounds j _).1.trans ?_))
  have := (Finset.mem_Ioo.1 hj).2
  omega

theorem poly_coeff_norm_C_mul_X_pow_le (p : TenVarPoly) (m : ℕ) : dominanceTransferBound (Polynomial.C p * Polynomial.X ^ m) ≤ mvPolynomialCoeffNorm p := by
  rw [Polynomial.C_mul_X_pow_eq_monomial]
  exact poly_coeff_norm_monomial_le _ _

theorem scaled_tail_coeff_norm_le (μ T c : ℕ) :
    dominanceTransferBound (scaledTaylorTail μ T c) ≤ (3 * T + 1) * ((c + 1) ^ 3 * μ.factorial * T.factorial * (100 * T) ^ T) := by
  unfold scaledTaylorTail
  set bigConst := (c + 1) ^ 3 * μ.factorial * T.factorial * (100 * T) ^ T
  have hT : 1 ≤ (100 * T) ^ T := by
    rcases Nat.eq_zero_or_pos T with h | h
    · simp [h]
    · exact Nat.one_le_pow _ _ (by omega)
  have hc0 : mvPolynomialCoeffNorm (C ((μ.factorial * T.factorial : ℕ) : ℤ) : TenVarPoly) ≤ bigConst := by
    refine (coeffNorm_C_le _).trans ?_
    simp only [Int.natAbs_natCast, bigConst]
    have : 1 ≤ (c + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    calc μ.factorial * T.factorial = 1 * μ.factorial * T.factorial * 1 := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul this le_rfl) le_rfl) hT
  have hCoeffDiv : ∀ i : Fin 3, ∀ j ∈ Finset.Ioo μ T,
      dominanceTransferBound (Polynomial.C (C ((c ^ (i.val + 1) * μ.factorial * (T.factorial / j.factorial) : ℕ) : ℤ) *
        liftFirstCoordinates ((D ℤ)^[j] (X (CyclicIsogenyBounds.M.parameterIndex3 i)))) * Polynomial.X ^ (j - μ - 1)) ≤ bigConst := by
    intro i j hj
    have hjLtT : j < T := (Finset.mem_Ioo.1 hj).2
    refine (poly_coeff_norm_C_mul_X_pow_le _ _).trans ((coeff_norm_mul_le4 _ _).trans ?_)
    refine Nat.mul_le_mul ((coeffNorm_C_le _).trans ?_) ((lift_iterated_derivative_bounds j _).2.trans ?_)
    · simp only [Int.natAbs_natCast]
      refine Nat.mul_le_mul (Nat.mul_le_mul ?_ le_rfl) (Nat.div_le_self _ _)
      calc c ^ (i.val + 1) ≤ (c + 1) ^ (i.val + 1) := Nat.pow_le_pow_left (by omega) _
        _ ≤ (c + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
    · calc (100 * (j + 1)) ^ j ≤ (100 * T) ^ j := Nat.pow_le_pow_left (by omega) _
        _ ≤ (100 * T) ^ T := Nat.pow_le_pow_right (by omega) hjLtT.le
  refine (poly_coeff_norm_add_le _ _).trans ?_
  refine (Nat.add_le_add ((poly_coeff_norm_C_le _).trans hc0) ((poly_coeff_norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
    (poly_coeff_norm_sum_le _ _).trans (Finset.sum_le_sum (hCoeffDiv i))))).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.card_Ioo, smul_eq_mul]
  have : T - μ - 1 ≤ T := by omega
  nlinarith

theorem total_degree_mul_nat_cast_le (p : TenVarPoly) (n : ℕ) : (p * C ((n : ℕ) : ℤ)).totalDegree ≤ p.totalDegree := by
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, add_zero]

theorem coeff_norm_mul_nat_cast_le (p : TenVarPoly) (n : ℕ) : mvPolynomialCoeffNorm (p * C ((n : ℕ) : ℤ)) ≤ mvPolynomialCoeffNorm p * n :=
  (coeff_norm_mul_le4 _ _).trans (Nat.mul_le_mul le_rfl ((coeffNorm_C_le _).trans (by simp)))

theorem coeff_norm_nat_cast_mul_le (p : TenVarPoly) (n : ℕ) : mvPolynomialCoeffNorm (C ((n : ℕ) : ℤ) * p) ≤ n * mvPolynomialCoeffNorm p :=
  (coeff_norm_mul_le4 _ _).trans (Nat.mul_le_mul ((coeffNorm_C_le _).trans (by simp)) le_rfl)

theorem elimination_coeff_degree_bound (lam : Fin 10 → TenVarPoly) (μ T' c : ℕ) (N weightAt : Polynomial TenVarPoly) (α β' : TenVarPoly)
    (a1 b dα degDen diagScale hCofWeight : ℕ)
    (hX : LatticeExpression (Polynomial.X * (scaledTaylorTail μ (T' + μ) c).map (bind₁ lam)) a1 b)
    (hα : α.totalDegree ≤ dα) (hβ : β'.totalDegree ≤ degDen) (hN : LatticeExpression N diagScale 0)
    (hP : ∀ n, (weightAt.coeff n).totalDegree ≤ hCofWeight) :
    LatticeExpression (combinedEliminationPolynomial lam μ T' c N weightAt α β') (dα + diagScale + (degDen + (hCofWeight + weightAt.natDegree * a1))) b := by
  unfold combinedEliminationPolynomial
  refine coeff_degree_bound_add (coeff_degree_bound_mono (a' := dα + diagScale + (degDen + (hCofWeight + weightAt.natDegree * a1)))
    (coeff_degree_bound_mul2 (coeff_degree_bound_C _ dα b ((total_degree_nat_cast_mul_le _ _).trans hα)) (coeff_degree_bound_mono hN le_rfl (Nat.zero_le b)))
    (by omega) le_rfl) (coeff_degree_bound_mono (a' := dα + diagScale + (degDen + (hCofWeight + weightAt.natDegree * a1)))
    (coeff_degree_bound_mul2 (coeff_degree_bound_C _ degDen b hβ) (coeff_degree_bound_sum (a := hCofWeight + weightAt.natDegree * a1) _ _ fun i hi => ?_)) (by omega) le_rfl)
  have hi : i ≤ weightAt.natDegree := by simpa [Nat.lt_succ_iff] using hi
  exact coeff_degree_bound_mono (coeff_degree_bound_mul2 (coeff_degree_bound_C _ hCofWeight b ((total_degree_mul_nat_cast_le _ _).trans (hP _))) (coeff_degree_bound_pow hX i))
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _) le_rfl

theorem elimination_coeff_norm_le (lam : Fin 10 → TenVarPoly) (μ T' c : ℕ) (N weightAt : Polynomial TenVarPoly) (α β' : TenVarPoly) (P : ℕ)
    (hP1 : 1 ≤ P) (hSMemP : dominanceTransferBound (Polynomial.X * (scaledTaylorTail μ (T' + μ) c).map (bind₁ lam)) ≤ P) :
    dominanceTransferBound (combinedEliminationPolynomial lam μ T' c N weightAt α β') ≤ (T' + μ).factorial ^ weightAt.natDegree * mvPolynomialCoeffNorm α * dominanceTransferBound N +
      mvPolynomialCoeffNorm β' * ((∑ n ∈ Finset.range (weightAt.natDegree + 1), mvPolynomialCoeffNorm (weightAt.coeff n)) *
        (T' + μ).factorial ^ weightAt.natDegree * P ^ weightAt.natDegree) := by
  unfold combinedEliminationPolynomial
  set k := weightAt.natDegree
  set factTMu := (T' + μ).factorial
  refine (poly_coeff_norm_add_le _ _).trans (Nat.add_le_add ((poly_coeff_norm_mul_le _ _).trans (Nat.mul_le_mul
    ((poly_coeff_norm_C_le _).trans ((coeff_norm_mul_le4 _ _).trans (Nat.mul_le_mul ((coeffNorm_C_le _).trans (by simp)) le_rfl)))
    le_rfl)) ((poly_coeff_norm_mul_le _ _).trans (Nat.mul_le_mul (poly_coeff_norm_C_le _) ?_)))
  refine (poly_coeff_norm_sum_le _ _).trans ?_
  have hPowLe : ∀ i ∈ Finset.range (k + 1), factTMu ^ (k - i) ≤ factTMu ^ k := fun i _ =>
    Nat.pow_le_pow_right (Nat.factorial_pos _) (Nat.sub_le _ _)
  calc _ ≤ ∑ i ∈ Finset.range (k + 1), mvPolynomialCoeffNorm (weightAt.coeff (k - i)) * factTMu ^ k * P ^ k :=
        Finset.sum_le_sum fun i hi => by
          have hi' : i ≤ k := by simpa [Nat.lt_succ_iff] using hi
          refine (poly_coeff_norm_mul_le _ _).trans (Nat.mul_le_mul ((poly_coeff_norm_C_le _).trans ((coeff_norm_mul_nat_cast_le _ _).trans
            (Nat.mul_le_mul le_rfl (hPowLe i hi)))) ((poly_coeff_norm_pow_le _ _).trans ?_))
          exact (Nat.pow_le_pow_left hSMemP i).trans (Nat.pow_le_pow_right hP1 hi')
    _ = _ := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      congr 2
      exact Finset.sum_range_reflect (fun n => mvPolynomialCoeffNorm (weightAt.coeff n)) (k + 1)

theorem shifted_mapped_tail_norm_le (lam : Fin 10 → TenVarPoly) (M : ℕ) (hM : 1 ≤ M) (hLamLe6 : ∀ i, mvPolynomialCoeffNorm (lam i) ≤ M)
    (μ T c : ℕ) :
    dominanceTransferBound (Polynomial.X * (scaledTaylorTail μ T c).map (bind₁ lam)) ≤ dominanceTransferBound (scaledTaylorTail μ T c) * M ^ (2 * T) := by
  refine (poly_coeff_norm_mul_le _ _).trans ?_
  refine (Nat.mul_le_mul poly_coeff_norm_X_le le_rfl).trans ?_
  rw [one_mul]
  refine poly_coeff_norm_map_le _ _ (2 * T) _ (fun a ha => ?_) (fun n => by simpa using scaled_tail_uniform_degree_bound μ T c n)
  refine ((polynomial_substitution_bounds (Fin 10) (Fin 10) a lam).1 M hM hLamLe6).trans (Nat.mul_le_mul le_rfl ?_)
  exact Nat.pow_le_pow_right hM ha

end
end CyclicIsogenyBounds.X.KernelTestConstruction
