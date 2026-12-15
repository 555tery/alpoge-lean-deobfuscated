/- Reading edition
Eliminates selected variables modulo relations δXᵢ − hᵢ by clearing powers of δ and
controlling degrees through sums and products of monomials.
-/

module
public import P.AbelianHeights.P.PolynomialEliminationInputs

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial

variable {ι : Type} {R : Type} [CommRing R] {X' : Finset ι}
  {δ : MvPolynomial ι R} {h : ι → MvPolynomial ι R} {s : ℕ}

private def hasBoundedLinearReduction (X' : Finset ι) (δ : MvPolynomial ι R) (h : ι → MvPolynomial ι R)
    (s k : ℕ) (p : MvPolynomial ι R) : Prop :=
  p.totalDegree ≤ k ∧ ∃ (q₁ : MvPolynomial ι R) (e : ι → MvPolynomial ι R),
    (∀ v ∈ q₁.vars, v ∉ X') ∧ q₁.totalDegree ≤ k * (s + 1) ∧
      (∀ x, (e x).totalDegree ≤ k * (s + 1)) ∧
      δ ^ k * p - q₁ = ∑ x ∈ X', e x * (δ * X x - h x)

private lemma total_degree_x_le_one2 (i : ι) : (X i : MvPolynomial ι R).totalDegree ≤ 1 :=
  calc (X i : MvPolynomial ι R).totalDegree
      = (monomial (Finsupp.single i 1) (1 : R)).totalDegree := rfl
    _ ≤ (Finsupp.single i 1).sum fun _ e => e := totalDegree_monomial_le _ _
    _ = 1 := by simp [Finsupp.sum_single_index]

private lemma eq_of_mem_vars_X {i v : ι} (hWitness : v ∈ (X i : MvPolynomial ι R).vars) : v = i := by
  classical
  rw [vars_def, Multiset.mem_toFinset] at hWitness
  exact Multiset.mem_singleton.mp (Multiset.mem_of_le (degrees_X' i) hWitness)

private lemma bounded_linear_reduction_const (hδ : ∀ v ∈ δ.vars, v ∉ X') (hDegLe58 : δ.totalDegree ≤ s) (c : R)
    (k : ℕ) : hasBoundedLinearReduction X' δ h s k (C c) := by
  classical
  refine ⟨by simp [totalDegree_C], δ ^ k * C c, 0, ?_, ?_, fun x => by simp, by simp⟩
  · intro v hWitness
    have hv' := vars_mul (δ ^ k) (C c) hWitness
    rw [vars_C, Finset.union_empty] at hv'
    exact hδ v (vars_pow δ k hv')
  · calc (δ ^ k * C c).totalDegree ≤ (δ ^ k).totalDegree + (C c).totalDegree :=
          totalDegree_mul _ _
      _ ≤ k * s + 0 := by
          rw [totalDegree_C]
          exact Nat.add_le_add_right ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hDegLe58)) _
      _ ≤ k * (s + 1) := by nlinarith

private lemma bounded_linear_reduction_X (hδ : ∀ v ∈ δ.vars, v ∉ X')
    (hh : ∀ x ∈ X', ∀ v ∈ (h x).vars, v ∉ X') (hDegLeAll : ∀ x ∈ X', (h x).totalDegree ≤ s)
    (hDegLe58 : δ.totalDegree ≤ s) (i : ι) : hasBoundedLinearReduction X' δ h s 1 (X i) := by
  classical
  refine ⟨total_degree_x_le_one2 i, ?_⟩
  by_cases hi : i ∈ X'
  · refine ⟨h i, fun x => if x = i then 1 else 0, hh i hi, by linarith [hDegLeAll i hi], ?_, ?_⟩
    · intro x
      beta_reduce
      split_ifs <;> simp
    · simp [Finset.sum_ite_eq', hi]
  · refine ⟨δ * X i, 0, ?_, ?_, fun x => by simp, by simp⟩
    · intro v hWitness
      rcases Finset.mem_union.mp (vars_mul _ _ hWitness) with hWitness | hWitness
      · exact hδ v hWitness
      · rw [eq_of_mem_vars_X hWitness]
        exact hi
    · calc (δ * X i).totalDegree ≤ δ.totalDegree + (X i).totalDegree := totalDegree_mul _ _
        _ ≤ 1 * (s + 1) := by linarith [total_degree_x_le_one2 (R := R) i]

private lemma bounded_linear_reduction_zero (k : ℕ) : hasBoundedLinearReduction X' δ h s k 0 :=
  ⟨by simp, 0, 0, by simp, by simp, fun x => by simp, by simp⟩

private lemma bounded_linear_reduction_add {k : ℕ} {p p' : MvPolynomial ι R}
    (hp : hasBoundedLinearReduction X' δ h s k p) (hp' : hasBoundedLinearReduction X' δ h s k p') :
    hasBoundedLinearReduction X' δ h s k (p + p') := by
  classical
  obtain ⟨hpk, q₁, e, hWitness, hq, he, heq⟩ := hp
  obtain ⟨hpBound2, q₁', e', hv', hq', hOneLeE4, heq'⟩ := hp'
  refine ⟨(totalDegree_add p p').trans (max_le hpk hpBound2), q₁ + q₁', fun x => e x + e' x, ?_,
    (totalDegree_add _ _).trans (max_le hq hq'),
    fun x => (totalDegree_add _ _).trans (max_le (he x) (hOneLeE4 x)), ?_⟩
  · intro v hv''
    rcases Finset.mem_union.mp (vars_add_subset _ _ hv'') with hv'' | hv''
    exacts [hWitness v hv'', hv' v hv'']
  · beta_reduce
    simp only [add_mul, Finset.sum_add_distrib, ← heq, ← heq']
    ring

private lemma bounded_linear_reduction_mul (hDegLe58 : δ.totalDegree ≤ s) {k l : ℕ} {p p' : MvPolynomial ι R}
    (hp : hasBoundedLinearReduction X' δ h s k p) (hp' : hasBoundedLinearReduction X' δ h s l p') :
    hasBoundedLinearReduction X' δ h s (k + l) (p * p') := by
  classical
  obtain ⟨hpk, q₁, e, hWitness, hq, he, heq⟩ := hp
  obtain ⟨hLabelBound, q₁', e', hv', hq', hOneLeE4, heq'⟩ := hp'
  have hB : (δ ^ l * p').totalDegree ≤ l * s + l :=
    (totalDegree_mul _ _).trans
      (add_le_add ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hDegLe58)) hLabelBound)
  refine ⟨(totalDegree_mul p p').trans (add_le_add hpk hLabelBound), q₁ * q₁',
    fun x => e x * (δ ^ l * p') + q₁ * e' x, ?_, ?_, ?_, ?_⟩
  · intro v hv''
    rcases Finset.mem_union.mp (vars_mul _ _ hv'') with hv'' | hv''
    exacts [hWitness v hv'', hv' v hv'']
  · calc (q₁ * q₁').totalDegree ≤ q₁.totalDegree + q₁'.totalDegree := totalDegree_mul _ _
      _ ≤ (k + l) * (s + 1) := by nlinarith
  · intro x
    beta_reduce
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · calc (e x * (δ ^ l * p')).totalDegree
          ≤ (e x).totalDegree + (δ ^ l * p').totalDegree := totalDegree_mul _ _
        _ ≤ (k + l) * (s + 1) := by nlinarith [he x]
    · calc (q₁ * e' x).totalDegree ≤ q₁.totalDegree + (e' x).totalDegree := totalDegree_mul _ _
        _ ≤ (k + l) * (s + 1) := by nlinarith [hOneLeE4 x]
  · beta_reduce
    have hsplit : ∑ x ∈ X', (e x * (δ ^ l * p') + q₁ * e' x) * (δ * X x - h x) =
        (∑ x ∈ X', e x * (δ * X x - h x)) * (δ ^ l * p') +
          q₁ * ∑ x ∈ X', e' x * (δ * X x - h x) := by
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [hsplit, ← heq, ← heq']
    ring

private lemma bounded_linear_reduction_X_pow (hδ : ∀ v ∈ δ.vars, v ∉ X')
    (hh : ∀ x ∈ X', ∀ v ∈ (h x).vars, v ∉ X') (hDegLeAll : ∀ x ∈ X', (h x).totalDegree ≤ s)
    (hDegLe58 : δ.totalDegree ≤ s) (i : ι) (n : ℕ) : hasBoundedLinearReduction X' δ h s n (X i ^ n) := by
  induction n with
  | zero => simpa using bounded_linear_reduction_const (h := h) hδ hDegLe58 (1 : R) 0
  | succ n ih =>
    rw [pow_succ]
    exact bounded_linear_reduction_mul hDegLe58 ih (bounded_linear_reduction_X hδ hh hDegLeAll hDegLe58 i)

private lemma bounded_linear_reduction_prod_pow (hδ : ∀ v ∈ δ.vars, v ∉ X')
    (hh : ∀ x ∈ X', ∀ v ∈ (h x).vars, v ∉ X') (hDegLeAll : ∀ x ∈ X', (h x).totalDegree ≤ s)
    (hDegLe58 : δ.totalDegree ≤ s) (n : ι → ℕ) (S : Finset ι) :
    hasBoundedLinearReduction X' δ h s (∑ i ∈ S, n i) (∏ i ∈ S, X i ^ n i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using bounded_linear_reduction_const (h := h) hδ hDegLe58 (1 : R) 0
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact bounded_linear_reduction_mul hDegLe58 (bounded_linear_reduction_X_pow hδ hh hDegLeAll hDegLe58 i (n i)) ih

private lemma bounded_linear_reduction_monomial (hδ : ∀ v ∈ δ.vars, v ∉ X')
    (hh : ∀ x ∈ X', ∀ v ∈ (h x).vars, v ∉ X') (hDegLeAll : ∀ x ∈ X', (h x).totalDegree ≤ s)
    (hDegLe58 : δ.totalDegree ≤ s) {m : ℕ} (a : ι →₀ ℕ) (c : R)
    (ha : (a.sum fun _ e => e) ≤ m) : hasBoundedLinearReduction X' δ h s m (monomial a c) := by
  have hD : ∑ i ∈ a.support, a i ≤ m := ha
  have hmul := bounded_linear_reduction_mul hDegLe58 (bounded_linear_reduction_const hδ hDegLe58 c (m - ∑ i ∈ a.support, a i))
    (bounded_linear_reduction_prod_pow hδ hh hDegLeAll hDegLe58 a a.support)
  rw [Nat.sub_add_cancel hD] at hmul
  rw [monomial_eq]
  exact hmul

theorem bounded_linear_variable_elimination : substitutionEliminationBound := by
  intro ι _ R _ X' δ h s hδ hh hDegLe58 hDegLeAll q
  have key : hasBoundedLinearReduction X' δ h s q.totalDegree (∑ v ∈ q.support, monomial v (q.coeff v)) :=
    Finset.sum_induction _ (hasBoundedLinearReduction X' δ h s q.totalDegree)
      (fun _ _ => bounded_linear_reduction_add) (bounded_linear_reduction_zero _)
      fun v hWitness => bounded_linear_reduction_monomial hδ hh hDegLeAll hDegLe58 v _ (le_totalDegree hWitness)
  rw [← q.as_sum] at key
  obtain ⟨-, q₁, e, hWitness, hq, he, heq⟩ := key
  exact ⟨q₁, e, hWitness, hq, fun x => (he x).trans (Nat.mul_le_mul_right _ (Nat.le_succ _)), heq⟩

end ArithmeticCore.AbelianHeights2
