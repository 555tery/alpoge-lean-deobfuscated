/- Reading edition
Develops coefficient degree bounds for polynomial operations, matrix powers and
characteristic polynomials, then derives factorial degree estimates for families
associated with generic monic polynomials.
-/

module
public import P.Arithmetic.R.RecursiveRootInvariantsAndFactorization

@[expose] public section

noncomputable section
namespace ArithmeticCore.One
open Polynomial

namespace DegreeBounds7

variable {σ : Type}

def CoeffDegreeBound2 (e : ℕ) (p : (MvPolynomial σ ℚ)[X]) : Prop := ∀ i, (p.coeff i).totalDegree ≤ e

theorem CoeffDegreeBound2.mono {e e' : ℕ} {p : (MvPolynomial σ ℚ)[X]} (h : CoeffDegreeBound2 e p) (he : e ≤ e') :
    CoeffDegreeBound2 e' p := fun i => (h i).trans he

theorem coeff_degree_bound_C2 {e : ℕ} {a : MvPolynomial σ ℚ} (ha : a.totalDegree ≤ e) : CoeffDegreeBound2 e (C a) := by
  intro i
  rw [coeff_C]
  split_ifs
  · exact ha
  · simp

theorem coeff_degree_bound_X_pow (k : ℕ) : CoeffDegreeBound2 0 ((X : (MvPolynomial σ ℚ)[X]) ^ k) := by
  intro i
  rw [coeff_X_pow]
  split_ifs <;> simp

theorem CoeffDegreeBound2.add {e : ℕ} {p q : (MvPolynomial σ ℚ)[X]} (hp : CoeffDegreeBound2 e p) (hq : CoeffDegreeBound2 e q) :
    CoeffDegreeBound2 e (p + q) := fun i => by
  rw [coeff_add]
  exact (MvPolynomial.totalDegree_add _ _).trans (max_le (hp i) (hq i))

theorem CoeffDegreeBound2.neg2 {e : ℕ} {p : (MvPolynomial σ ℚ)[X]} (hp : CoeffDegreeBound2 e p) : CoeffDegreeBound2 e (-p) :=
  fun i => by rw [coeff_neg, MvPolynomial.totalDegree_neg]; exact hp i

theorem CoeffDegreeBound2.sub2 {e : ℕ} {p q : (MvPolynomial σ ℚ)[X]} (hp : CoeffDegreeBound2 e p) (hq : CoeffDegreeBound2 e q) :
    CoeffDegreeBound2 e (p - q) := by
  rw [sub_eq_add_neg]; exact hp.add hq.neg2

theorem CoeffDegreeBound2.mul {e f : ℕ} {p q : (MvPolynomial σ ℚ)[X]} (hp : CoeffDegreeBound2 e p) (hq : CoeffDegreeBound2 f q) :
    CoeffDegreeBound2 (e + f) (p * q) := fun i => by
  rw [coeff_mul]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun x _ => ?_)
  exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hp _) (hq _))

theorem coeff_degree_bound_sum2 {ι : Type} (s : Finset ι) {e : ℕ} (f : ι → (MvPolynomial σ ℚ)[X])
    (h : ∀ i ∈ s, CoeffDegreeBound2 e (f i)) : CoeffDegreeBound2 e (∑ i ∈ s, f i) := fun k => by
  rw [finsetSum_coeff]
  exact (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => h i hi k)

theorem coeff_degree_bound_prod {ι : Type} (s : Finset ι) {e : ℕ} (f : ι → (MvPolynomial σ ℚ)[X])
    (h : ∀ i ∈ s, CoeffDegreeBound2 e (f i)) : CoeffDegreeBound2 (s.card * e) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using coeff_degree_bound_C2 (σ := σ) (a := 1) (by simp)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.succ_mul, Nat.add_comm]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem CoeffDegreeBound2.pow {e : ℕ} {p : (MvPolynomial σ ℚ)[X]} (hp : CoeffDegreeBound2 e p) (k : ℕ) :
    CoeffDegreeBound2 (k * e) (p ^ k) := by
  simpa using coeff_degree_bound_prod (Finset.range k) (fun _ => p) (fun _ _ => hp)


theorem total_degree_matrix_mul_entry_le {n : ℕ} {e f : ℕ} (A B : Matrix (Fin n) (Fin n) (MvPolynomial σ ℚ))
    (hA : ∀ i j, (A i j).totalDegree ≤ e) (hB : ∀ i j, (B i j).totalDegree ≤ f) (i j : Fin n) :
    ((A * B) i j).totalDegree ≤ e + f := by
  rw [Matrix.mul_apply]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun l _ => ?_)
  exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hA i l) (hB l j))

theorem total_degree_matrix_pow_entry_le {n : ℕ} {e : ℕ} (A : Matrix (Fin n) (Fin n) (MvPolynomial σ ℚ))
    (hA : ∀ i j, (A i j).totalDegree ≤ e) (m : ℕ) (i j : Fin n) : ((A ^ m) i j).totalDegree ≤ m * e := by
  induction m generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> simp
  | succ m ih =>
    rw [pow_succ, Nat.succ_mul]
    exact total_degree_matrix_mul_entry_le _ _ ih hA i j

theorem coeff_degree_bound_charpoly {n : ℕ} {e : ℕ} (A : Matrix (Fin n) (Fin n) (MvPolynomial σ ℚ))
    (hA : ∀ i j, (A i j).totalDegree ≤ e) : CoeffDegreeBound2 (n * e) A.charpoly := by
  have hCharEntry : ∀ i j, CoeffDegreeBound2 e (A.charmatrix i j) := fun i j => by
    rw [Matrix.charmatrix_apply]
    refine CoeffDegreeBound2.sub2 ?_ (coeff_degree_bound_C2 (hA i j))
    rw [Matrix.diagonal_apply]
    split_ifs
    · have h1 := (coeff_degree_bound_X_pow (σ := σ) 1).mono (Nat.zero_le e)
      rwa [pow_one] at h1
    · exact fun i => by simp
  rw [Matrix.charpoly, Matrix.det_apply]
  refine coeff_degree_bound_sum2 _ _ fun p _ => ?_
  have hp : CoeffDegreeBound2 (n * e) (∏ i, A.charmatrix (p i) i) := by
    simpa using coeff_degree_bound_prod Finset.univ _ fun i _ => hCharEntry (p i) i
  rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h | h <;> rw [h]
  · simpa using hp
  · simpa using hp.neg2

theorem nat_degree_charpoly_le {n : ℕ} (A : Matrix (Fin n) (Fin n) (MvPolynomial σ ℚ)) :
    A.charpoly.natDegree ≤ n := by
  rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

theorem normalized_derivative_degree_bounds {n δ : ℕ} {g : (MvPolynomial σ ℚ)[X]} (hg : g.natDegree ≤ n + 1)
    (hc : CoeffDegreeBound2 δ g) : (normalizedDerivative n g).natDegree ≤ n ∧ CoeffDegreeBound2 δ (normalizedDerivative n g) := by
  refine ⟨(natDegree_smul_le _ _).trans ((natDegree_derivative_le g).trans (by omega)), fun i => ?_⟩
  rw [normalizedDerivative, coeff_smul, coeff_derivative]
  refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have h1 : ((↑i + 1 : MvPolynomial σ ℚ)).totalDegree = 0 := by
    rw [show (↑i + 1 : MvPolynomial σ ℚ) = MvPolynomial.C ((i : ℚ) + 1) by simp]
    exact MvPolynomial.totalDegree_C _
  rw [h1, Nat.add_zero]
  exact hc _

theorem total_degree_aux_matrix_entry_le {n δ : ℕ} {g : (MvPolynomial σ ℚ)[X]} (hc : CoeffDegreeBound2 δ g) (i j : Fin n) :
    (companionMatrix n g i j).totalDegree ≤ δ := by
  simp only [companionMatrix, Matrix.of_apply]
  split_ifs
  · rw [MvPolynomial.totalDegree_neg]; exact hc _
  · simp
  · simp

theorem coeff_degree_bound_hasse_deriv {δ : ℕ} {g : (MvPolynomial σ ℚ)[X]} (hc : CoeffDegreeBound2 δ g) (k : ℕ) :
    CoeffDegreeBound2 δ (hasseDeriv k g) := fun i => by
  rw [hasseDeriv_coeff]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have h1 : ((((i + k).choose k : ℕ) : MvPolynomial σ ℚ)).totalDegree = 0 := by
    rw [← map_natCast (MvPolynomial.C (σ := σ) (R := ℚ))]
    exact MvPolynomial.totalDegree_C _
  rw [h1, Nat.zero_add]
  exact hc _

theorem aux_charpoly_degree_bounds {n δ : ℕ} {g : (MvPolynomial σ ℚ)[X]} (hg : g.natDegree ≤ n + 1)
    (hc : CoeffDegreeBound2 δ g) (k : ℕ) :
    (hasseDerivativeCompanionCharpoly n k g).natDegree ≤ n ∧ CoeffDegreeBound2 (n * ((n + 2) * δ)) (hasseDerivativeCompanionCharpoly n k g) := by
  refine ⟨nat_degree_charpoly_le _, coeff_degree_bound_charpoly _ fun i j => ?_⟩
  set M := companionMatrix n (normalizedDerivative n g)
  have hM : ∀ i j, (M i j).totalDegree ≤ δ :=
    total_degree_aux_matrix_entry_le (normalized_derivative_degree_bounds hg hc).2
  have hh := coeff_degree_bound_hasse_deriv hc k
  have hHasseDegLe : (hasseDeriv k g).natDegree ≤ n + 1 := (natDegree_hasseDeriv_le g k).trans (by omega)
  rw [aeval_eq_sum_range, Matrix.sum_apply]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [Matrix.smul_apply, smul_eq_mul]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have hm' : m ≤ n + 1 := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)).trans hHasseDegLe
  have := total_degree_matrix_pow_entry_le M hM m i j
  calc _ ≤ δ + m * δ := Nat.add_le_add (hh m) this
    _ ≤ δ + (n + 1) * δ := Nat.add_le_add_left (Nat.mul_le_mul_right _ hm') _
    _ = (n + 2) * δ := by ring

theorem total_degree_recursive_coeff_le (n δ : ℕ) (g : (MvPolynomial σ ℚ)[X]) (hg : g.natDegree ≤ n)
    (hc : ∀ i, (g.coeff i).totalDegree ≤ δ) : ∀ s ∈ rootInvariants2 n g, s.totalDegree ≤ n.factorial ^ 2 * δ := by
  induction n generalizing δ g with
  | zero => simp [rootInvariants2]
  | succ n ih =>
    intro s hs
    simp only [rootInvariants2, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at hs
    have hf : n.factorial ^ 2 ≤ (n + 1).factorial ^ 2 :=
      Nat.pow_le_pow_left (Nat.factorial_le (Nat.le_succ n)) 2
    rcases hs with (⟨i, -, rfl⟩ | hs) | ⟨k, -, hs⟩
    · exact (hc i).trans (Nat.le_mul_of_pos_left _ (pow_pos (Nat.factorial_pos _) _))
    · obtain ⟨h1, h2⟩ := normalized_derivative_degree_bounds hg hc
      exact (ih δ _ h1 h2 s hs).trans (Nat.mul_le_mul_right _ hf)
    · obtain ⟨h1, h2⟩ := aux_charpoly_degree_bounds hg hc k
      refine (ih _ _ h1 h2 s hs).trans ?_
      rw [Nat.factorial_succ]
      have hn : n * (n + 2) ≤ (n + 1) ^ 2 := by nlinarith
      calc n.factorial ^ 2 * (n * ((n + 2) * δ)) = n.factorial ^ 2 * δ * (n * (n + 2)) := by ring
        _ ≤ n.factorial ^ 2 * δ * (n + 1) ^ 2 := Nat.mul_le_mul_left _ hn
        _ = ((n + 1) * n.factorial) ^ 2 * δ := by ring

theorem generic_monic_poly_degree_bounds (d : ℕ) :
    (monicOfCoeffs (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)).natDegree ≤ d ∧
      CoeffDegreeBound2 1 (monicOfCoeffs (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)) := by
  refine ⟨natDegree_add_le_of_degree_le (natDegree_X_pow_le d)
    (natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_X_pow_le _ _).trans i.2.le), ?_⟩
  refine ((coeff_degree_bound_X_pow d).mono (Nat.zero_le 1)).add (coeff_degree_bound_sum2 _ _ fun i _ => ?_)
  simpa using (coeff_degree_bound_C2 (MvPolynomial.totalDegree_X (R := ℚ) i).le).mul (coeff_degree_bound_X_pow (σ := Fin d) i)

theorem reflected_monic_poly_degree_bounds (d : ℕ) :
    ((-1) ^ d * (monicOfCoeffs (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)).comp (1 - X)).natDegree ≤ d ∧
      CoeffDegreeBound2 1 ((-1) ^ d * (monicOfCoeffs (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)).comp (1 - X)) := by
  have hX : CoeffDegreeBound2 0 (1 - X : (MvPolynomial (Fin d) ℚ)[X]) := by
    have h0 := coeff_degree_bound_X_pow (σ := Fin d) 0
    have h1 := coeff_degree_bound_X_pow (σ := Fin d) 1
    rw [pow_zero] at h0
    rw [pow_one] at h1
    exact h0.sub2 h1
  have hs : CoeffDegreeBound2 0 ((-1) ^ d : (MvPolynomial (Fin d) ℚ)[X]) := by
    have h0 := coeff_degree_bound_X_pow (σ := Fin d) 0
    rw [pow_zero] at h0
    simpa using h0.neg2.pow d
  have hDegOneSubX : (1 - X : (MvPolynomial (Fin d) ℚ)[X]).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (by simp)
  refine ⟨(natDegree_mul_le).trans ?_, ?_⟩
  · have ha : ((-1) ^ d : (MvPolynomial (Fin d) ℚ)[X]).natDegree = 0 := by
      rw [← C_1, ← C_neg, ← C_pow, natDegree_C]
    rw [ha, Nat.zero_add]
    refine (natDegree_comp_le).trans ?_
    calc _ ≤ d * 1 := Nat.mul_le_mul (generic_monic_poly_degree_bounds d).1 hDegOneSubX
      _ = d := Nat.mul_one d
  · rw [show (1 : ℕ) = 0 + 1 from rfl]
    refine hs.mul ?_
    rw [monicOfCoeffs, add_comp, sum_comp, X_pow_comp]
    refine ((hX.pow d).mono (Nat.zero_le 1)).add (coeff_degree_bound_sum2 _ _ fun i _ => ?_)
    rw [mul_comp, C_comp, X_pow_comp]
    simpa using (coeff_degree_bound_C2 (MvPolynomial.totalDegree_X (R := ℚ) i).le).mul (hX.pow i)

theorem total_degree_generic_symbol_le (d : ℕ) :
    ∀ f ∈ reflectedAuxiliaryList (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ), f.totalDegree ≤ d.factorial ^ 2 := by
  intro f hf
  rw [reflectedAuxiliaryList, List.mem_append] at hf
  rw [← Nat.mul_one (d.factorial ^ 2)]
  rcases hf with hf | hf
  · exact total_degree_recursive_coeff_le d 1 _ (generic_monic_poly_degree_bounds d).1 (generic_monic_poly_degree_bounds d).2 f hf
  · exact total_degree_recursive_coeff_le d 1 _ (reflected_monic_poly_degree_bounds d).1 (reflected_monic_poly_degree_bounds d).2 f hf

end DegreeBounds7
end ArithmeticCore.One
