/- Reading edition
Combines degree estimates for recursive monomial reduction, matrix entries and
determinants to bound the degree of the torus elimination polynomial.
-/

import P.Roth.T.TorusMinimumEliminationPolynomial

noncomputable section

namespace ArithmeticCore.Roth2.Positivity2

open ArithmeticCore.Roth2.Subspace2 Polynomial

variable {S : Type} [CommRing S]

private theorem nat_degree_coeff_mul_le_add {p q : S[X][X]} {a b : ℕ}
    (hp : ∀ i, (p.coeff i).natDegree ≤ a) (hq : ∀ j, (q.coeff j).natDegree ≤ b) (l : ℕ) :
    ((p * q).coeff l).natDegree ≤ a + b := by
  rw [coeff_mul]
  exact natDegree_sum_le_of_forall_le _ _ fun x _ =>
    natDegree_mul_le.trans (Nat.add_le_add (hp _) (hq _))

private theorem nat_degree_coeff_coeff_mul_le {p q : S[X][X][X]} {a b : ℕ}
    (hp : ∀ i j, ((p.coeff i).coeff j).natDegree ≤ a)
    (hq : ∀ i j, ((q.coeff i).coeff j).natDegree ≤ b) (i j : ℕ) :
    (((p * q).coeff i).coeff j).natDegree ≤ a + b := by
  rw [coeff_mul, finset_sum_coeff]
  exact natDegree_sum_le_of_forall_le _ _ fun x _ => nat_degree_coeff_mul_le_add (hp x.1) (hq x.2) j

private theorem nat_degree_coeff_coeff_prod_le {ι : Type} (t : Finset ι) (f : ι → S[X][X][X])
    {D : ℕ} (hf : ∀ k ∈ t, ∀ i j, (((f k).coeff i).coeff j).natDegree ≤ D) (i j : ℕ) :
    (((∏ k ∈ t, f k).coeff i).coeff j).natDegree ≤ t.card * D := by
  classical
  induction t using Finset.induction_on generalizing i j with
  | empty =>
    rw [Finset.prod_empty, Finset.card_empty, zero_mul, Nat.le_zero, coeff_one]
    split_ifs
    · rw [coeff_one]
      split_ifs <;> simp
    · simp
  | insert k t hk ih =>
    rw [Finset.prod_insert hk, Finset.card_insert_of_notMem hk]
    have h := nat_degree_coeff_coeff_mul_le (hf k (Finset.mem_insert_self k t))
      (ih fun k' hk' => hf k' (Finset.mem_insert_of_mem hk')) i j
    calc _ ≤ D + t.card * D := h
      _ = (t.card + 1) * D := by ring

private theorem nat_degree_coeff_coeff_det_le {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι S[X][X][X]) {D : ℕ}
    (hM : ∀ a b i j, (((M a b).coeff i).coeff j).natDegree ≤ D) (i j : ℕ) :
    (((M.det).coeff i).coeff j).natDegree ≤ Fintype.card ι * D := by
  rw [Matrix.det_apply, finset_sum_coeff, finset_sum_coeff]
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  rw [Units.smul_def, coeff_smul, coeff_smul]
  refine (natDegree_smul_le _ _).trans ?_
  have h := nat_degree_coeff_coeff_prod_le Finset.univ (fun a => M (σ a) a)
    (fun a _ => hM (σ a) a) i j
  rwa [Finset.card_univ] at h

private theorem char_matrix_coeff_coeff_degree_le {ι : Type} [DecidableEq ι]
    (A : Matrix ι ι S[X][X]) {D : ℕ} (hA : ∀ a b i, ((A a b).coeff i).natDegree ≤ D)
    (a b : ι) (i j : ℕ) :
    ((((if a = b then (C X : S[X][X][X]) else 0) - (A a b).map C).coeff i).coeff j).natDegree ≤
      D := by
  rw [coeff_sub, coeff_sub, coeff_map]
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · split_ifs
    · rw [coeff_C]
      split_ifs
      · rw [coeff_X]
        split_ifs <;> simp
      · simp
    · simp
  · rw [coeff_C]
    split_ifs
    · exact hA a b i
    · simp

private theorem reduction_step_coeff_degree_le {m : ℕ} (n E : ℕ) (P : S[X][X]) (Q : Fin m → S[X][X])
    (a : Fin m → S[X]) (ha : ∀ i, (a i).natDegree ≤ E) (hP : ∀ l, (P.coeff l).natDegree ≤ n * E)
    (hQ : ∀ i l, ((Q i).coeff l).natDegree ≤ n * E) (l : ℕ) :
    ((P + ∑ i, C (a i) * X * Q i).coeff l).natDegree ≤ (n + 1) * E := by
  rw [coeff_add, finset_sum_coeff]
  refine (natDegree_add_le _ _).trans (max_le ((hP l).trans (Nat.mul_le_mul_right E
    (Nat.le_succ n))) (natDegree_sum_le_of_forall_le _ _ fun i _ => ?_))
  rcases l with _ | l
  · rw [mul_assoc, coeff_C_mul, coeff_X_mul_zero, mul_zero, natDegree_zero]
    exact Nat.zero_le _
  · rw [mul_assoc, coeff_C_mul, coeff_X_mul]
    calc _ ≤ (a i).natDegree + ((Q i).coeff l).natDegree := natDegree_mul_le
      _ ≤ E + n * E := Nat.add_le_add (ha i) (hQ i l)
      _ = (n + 1) * E := by ring

private theorem monomial_reduction_coeff_degree_le {s m : ℕ} (D : ℕ) (c : Fin m → S[X])
    (e : Fin m → Fin s → ℤ) {E : ℕ} (hc : ∀ i, (c i).natDegree ≤ E) :
    ∀ (n : ℕ) (v : Fin s → ℤ) (b : Fin s → Fin (2 * D)) (l : ℕ),
      ((monomialReduction D c e n v b).coeff l).natDegree ≤ n * E := by
  intro n
  induction n with
  | zero => intro v b l; simp [monomialReduction]
  | succ n ih =>
    intro v b l
    rw [monomialReduction]
    split_ifs with hBounds2 hu hd
    · rw [Pi.single_apply]
      split_ifs
      · rw [coeff_one]
        split_ifs <;> simp
      · simp
    · exact reduction_step_coeff_degree_le n E _ _ _
        (fun i => natDegree_mul_le.trans (by rw [natDegree_neg, natDegree_intCast]; simpa using hc i))
        (ih _ _) (fun i => ih _ _) l
    · exact reduction_step_coeff_degree_le n E _ _ _
        (fun i => natDegree_mul_le.trans (by rw [natDegree_intCast]; simpa using hc i))
        (ih _ _) (fun i => ih _ _) l
    · simp

theorem reduction_matrix_coeff_degree_le {s m : ℕ} (D₀ E : ℕ) (c : Fin m → S[X])
    (e : Fin m → Fin s → ℤ) (hc : ∀ i, (c i).natDegree ≤ E)
    (a b : Fin s → Fin (2 * exponentRange s D₀)) (l : ℕ) :
    ((laurentReductionMatrix D₀ c e a b).coeff l).natDegree ≤ (monomialCountBound s D₀ + 1) * E := by
  rw [laurentReductionMatrix, finset_sum_coeff]
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  rw [coeff_C_mul]
  calc _ ≤ (c i).natDegree + ((monomialReduction (exponentRange s D₀) c e (monomialCountBound s D₀)
        (centeredIntegerVector (exponentRange s D₀) a + e i) b).coeff l).natDegree := natDegree_mul_le
    _ ≤ E + monomialCountBound s D₀ * E :=
        Nat.add_le_add (hc i) (monomial_reduction_coeff_degree_le _ c e hc _ _ _ l)
    _ = (monomialCountBound s D₀ + 1) * E := by ring

theorem torus_eliminant_nat_degree_le {s m : ℕ} (D₀ E : ℕ) (c : Fin m → S[X])
    (e : Fin m → Fin s → ℤ) (hc : ∀ i, (c i).natDegree ≤ E) :
    (torusEliminationPolynomial D₀ c e).natDegree ≤
      (2 * exponentRange s D₀) ^ s * ((monomialCountBound s D₀ + 1) * E) := by
  have hDetAux4 : polyCharPoly (laurentReductionMatrix D₀ c e) = (Matrix.of fun a b =>
      (if a = b then (C X : S[X][X][X]) else 0) - (laurentReductionMatrix D₀ c e a b).map C).det := rfl
  rw [torusEliminationPolynomial, trailingCoeff, leadingCoeff, hDetAux4]
  refine (nat_degree_coeff_coeff_det_le _ (D := (monomialCountBound s D₀ + 1) * E)
    (fun a b i j => ?_) _ _).trans (le_of_eq ?_)
  · rw [Matrix.of_apply]
    exact char_matrix_coeff_coeff_degree_le (laurentReductionMatrix D₀ c e)
      (reduction_matrix_coeff_degree_le D₀ E c e hc) a b i j
  · simp

end ArithmeticCore.Roth2.Positivity2
