/- Reading edition
Bounds the degree and coefficients of a Sylvester resultant to obtain an elimination
estimate for two multivariate polynomials with no common nonconstant rational factor.
-/

module
public import P.Consequences.E.EffectivePolynomialSieveStatements
public import P.Consequences.C.CoprimeFamilyVariableElimination

@[expose] public section

noncomputable section

namespace ArithmeticResults.PolynomialSieveBounds

open Polynomial

private theorem degree_height_bound_mono {σ : Type*} {e e' H H' : ℕ} {P : MvPolynomial σ ℤ}
    (he : e ≤ e') (hH : H ≤ H') (h : DegreeHeightBound e H P) : DegreeHeightBound e' H' P :=
  ⟨h.1.trans he, fun s => (h.2 s).trans (by exact_mod_cast hH)⟩

private theorem size_bound_zero2 {σ : Type*} (e H : ℕ) : DegreeHeightBound e H (0 : MvPolynomial σ ℤ) :=
  ⟨by simp, fun s => by simp⟩

private theorem size_bound_one {σ : Type*} : DegreeHeightBound 0 1 (1 : MvPolynomial σ ℤ) := by
  classical
  refine ⟨by simp, fun s => ?_⟩
  rw [MvPolynomial.coeff_one]
  split_ifs <;> simp

private theorem one_le_height_of_size_bound {σ : Type*} {e H : ℕ} {P : MvPolynomial σ ℤ} (hP : P ≠ 0)
    (h : DegreeHeightBound e H P) : 1 ≤ H := by
  obtain ⟨s, hs⟩ := MvPolynomial.ne_zero_iff.mp hP
  have : (1 : ℤ) ≤ H := (Int.one_le_abs hs).trans (h.2 s)
  exact_mod_cast this

private theorem degree_height_bound_unit_smul {σ : Type*} {e H : ℕ} {P : MvPolynomial σ ℤ} (u : ℤˣ)
    (h : DegreeHeightBound e H P) : DegreeHeightBound e H (u • P) := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simpa using h
  · simp only [Units.neg_smul, one_smul]
    exact ⟨by rw [MvPolynomial.totalDegree_neg]; exact h.1,
      fun s => by rw [MvPolynomial.coeff_neg, abs_neg]; exact h.2 s⟩

private theorem degree_height_bound_sum {σ ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) {e H : ℕ}
    (h : ∀ i ∈ s, DegreeHeightBound e H (f i)) : DegreeHeightBound e (s.card * H) (∑ i ∈ s, f i) := by
  refine ⟨(MvPolynomial.totalDegree_finsetSum _ _).trans
    (Finset.sup_le fun i hi => (h i hi).1), fun m => ?_⟩
  rw [MvPolynomial.coeff_sum]
  calc |∑ i ∈ s, (f i).coeff m| ≤ ∑ i ∈ s, |(f i).coeff m| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ s, (H : ℤ) := Finset.sum_le_sum fun i hi => (h i hi).2 m
    _ = ((s.card * H : ℕ) : ℤ) := by simp

private theorem degree_height_bound_prod (hProductSqBound : PolynomialProductSizeBound) {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin n) ℤ) {e H : ℕ} (h : ∀ i ∈ s, DegreeHeightBound e H (f i)) :
    DegreeHeightBound (s.card * e) (((e + 1) ^ n * H) ^ s.card) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (size_bound_one : DegreeHeightBound 0 1 (1 : MvPolynomial (Fin n) ℤ))
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have hs := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have := hProductSqBound n (f a) _ e (s.card * e) H _ (h a (Finset.mem_insert_self a s)) hs
    exact degree_height_bound_mono (le_of_eq (by ring)) (le_of_eq (by ring)) this

private theorem degree_height_bound_fin_succ_equiv_coeff2 {n e H : ℕ} {A : MvPolynomial (Fin (n + 1)) ℤ}
    (h : DegreeHeightBound e H A) (k : ℕ) :
    DegreeHeightBound e H ((MvPolynomial.finSuccEquiv ℤ n A).coeff k) := by
  refine ⟨?_, fun m => ?_⟩
  · by_cases hk : (MvPolynomial.finSuccEquiv ℤ n A).coeff k = 0
    · simp [hk]
    · exact (Nat.le_add_right _ _).trans
        ((MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le A k hk).trans h.1)
  · rw [MvPolynomial.finSuccEquiv_coeff_coeff]
    exact h.2 _

private theorem degree_height_bound_sylvester_entry {n e H : ℕ} {f g : (MvPolynomial (Fin n) ℤ)[X]}
    (hf : ∀ k, DegreeHeightBound e H (f.coeff k)) (hg : ∀ k, DegreeHeightBound e H (g.coeff k)) (a b : ℕ)
    (i j : Fin (a + b)) : DegreeHeightBound e H (Polynomial.sylvester f g a b i j) := by
  refine Fin.addCases (fun j₁ => ?_) (fun j₁ => ?_) j
  · simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
    split_ifs
    · exact hg _
    · exact size_bound_zero2 e H
  · simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
    split_ifs
    · exact hf _
    · exact size_bound_zero2 e H

private theorem size_bound_resultant (hProductSqBound : PolynomialProductSizeBound) {n e H : ℕ}
    {f g : (MvPolynomial (Fin n) ℤ)[X]} (hf : ∀ k, DegreeHeightBound e H (f.coeff k))
    (hg : ∀ k, DegreeHeightBound e H (g.coeff k)) (a b : ℕ) :
    DegreeHeightBound ((a + b) * e) ((a + b).factorial * ((e + 1) ^ n * H) ^ (a + b))
      (Polynomial.resultant f g a b) := by
  rw [Polynomial.resultant, Matrix.det_apply]
  have key := degree_height_bound_sum (Finset.univ : Finset (Equiv.Perm (Fin (a + b))))
    (fun σ => Equiv.Perm.sign σ • ∏ i, Polynomial.sylvester f g a b (σ i) i)
    (e := (a + b) * e) (H := ((e + 1) ^ n * H) ^ (a + b)) fun σ _ => by
      have := degree_height_bound_prod hProductSqBound Finset.univ (fun i => Polynomial.sylvester f g a b (σ i) i)
        fun i _ => degree_height_bound_sylvester_entry hf hg a b (σ i) i
      rw [Finset.card_univ, Fintype.card_fin] at this
      exact degree_height_bound_unit_smul _ this
  rwa [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at key

private theorem le_resultant_height_bound {n e H : ℕ} : H ≤ pairEliminationHeight n e H := by
  unfold pairEliminationHeight
  have h1 : 0 < (2 * e + 1) * (2 * e * e + 1) ^ n * (e + 1) := by positivity
  calc H ≤ (2 * e + 1) * (2 * e * e + 1) ^ n * (e + 1) * H := Nat.le_mul_of_pos_left H h1
    _ ≤ _ := Nat.le_self_pow (by omega) _

private theorem det_bound_le_resultant_height_bound {n e H N : ℕ} (hN : N ≤ 2 * e) (hH : 1 ≤ H) :
    N.factorial * ((e + 1) ^ n * H) ^ N ≤ pairEliminationHeight n e H := by
  unfold pairEliminationHeight
  have h1 : (e + 1) ^ n ≤ (2 * e * e + 1) ^ n * (e + 1) :=
    (Nat.pow_le_pow_left (by nlinarith [Nat.le_mul_self e]) n).trans
      (Nat.le_mul_of_pos_right _ (by omega))
  have hX : 1 ≤ (2 * e + 1) * (2 * e * e + 1) ^ n * (e + 1) * H :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (pow_pos (by omega) n)) (by omega)) hH
  calc N.factorial * ((e + 1) ^ n * H) ^ N
      ≤ (2 * e + 1) ^ N * ((e + 1) ^ n * H) ^ N := by
        gcongr
        exact (Nat.factorial_le_pow N).trans (Nat.pow_le_pow_left (by omega) N)
    _ = ((2 * e + 1) * ((e + 1) ^ n * H)) ^ N := (mul_pow _ _ _).symm
    _ ≤ ((2 * e + 1) * (2 * e * e + 1) ^ n * (e + 1) * H) ^ N := by
        apply Nat.pow_le_pow_left
        calc (2 * e + 1) * ((e + 1) ^ n * H)
            ≤ (2 * e + 1) * (((2 * e * e + 1) ^ n * (e + 1)) * H) := by gcongr
          _ = _ := by ring
    _ ≤ _ := Nat.pow_le_pow_right hX (by omega)

private theorem finSuccEquiv_rename_succ2 {n : ℕ} (r : MvPolynomial (Fin n) ℤ) :
    MvPolynomial.finSuccEquiv ℤ n (MvPolynomial.rename Fin.succ r) = Polynomial.C r := by
  induction r using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp => simp [hp, MvPolynomial.finSuccEquiv_X_succ]

theorem pair_elimination_of_mul_bound : PairEliminationFromProductBound := by
  intro hProductSqBound n A B e H hG hA hB
  classical
  set φ := MvPolynomial.finSuccEquiv ℤ n with hφ
  have hAB : A ≠ 0 ∨ B ≠ 0 := by
    by_contra h
    rw [not_or, not_not, not_not] at h
    exact not_isUnit_zero (hG 0 fun i => by fin_cases i <;> simp [h.1, h.2])
  have hH : 1 ≤ H := by
    rcases hAB with h | h
    · exact one_le_height_of_size_bound h hA
    · exact one_le_height_of_size_bound h hB
  have hVanish : ∀ P : MvPolynomial (Fin (n + 1)) ℤ, (φ P).natDegree = 0 →
      P = MvPolynomial.rename Fin.succ ((φ P).coeff 0) := fun P hP => by
    apply φ.injective
    rw [hφ, finSuccEquiv_rename_succ2, ← hφ]
    exact Polynomial.eq_C_of_natDegree_eq_zero hP
  have hSize12 : ∀ P : MvPolynomial (Fin (n + 1)) ℤ, DegreeHeightBound e H P →
      DegreeHeightBound (pairEliminationDegree e) (pairEliminationHeight n e H) ((φ P).coeff 0) := fun P hP =>
    degree_height_bound_mono (by unfold pairEliminationDegree; omega) le_resultant_height_bound
      (degree_height_bound_fin_succ_equiv_coeff2 hP 0)
  have hNeZero : ∀ P : MvPolynomial (Fin (n + 1)) ℤ, (φ P).natDegree = 0 → P ≠ 0 →
      (φ P).coeff 0 ≠ 0 := fun P hP hP0 h0 => hP0 (by rw [hVanish P hP, h0, map_zero])
  by_cases hNonneg : (φ A).natDegree = 0 ∧ A ≠ 0
  · refine ⟨1, 0, (φ A).coeff 0, hNeZero A hNonneg.1 hNonneg.2, ?_, hSize12 A hA⟩
    rw [one_mul, zero_mul, add_zero, ← hVanish A hNonneg.1]
  by_cases hB0 : (φ B).natDegree = 0 ∧ B ≠ 0
  · refine ⟨0, 1, (φ B).coeff 0, hNeZero B hB0.1 hB0.2, ?_, hSize12 B hB⟩
    rw [one_mul, zero_mul, zero_add, ← hVanish B hB0.1]
  have hmn : (φ A).natDegree ≠ 0 ∨ (φ B).natDegree ≠ 0 := by
    by_contra h
    rw [not_or, not_not, not_not] at h
    rcases hAB with h' | h'
    · exact hNonneg ⟨h.1, h'⟩
    · exact hB0 ⟨h.2, h'⟩
  obtain ⟨p, q, -, -, hpq⟩ :=
    Polynomial.exists_mul_add_mul_eq_C_resultant (φ A) (φ B) le_rfl le_rfl hmn
  refine ⟨φ.symm p, φ.symm q, Polynomial.resultant (φ A) (φ B), ?_, ?_, ?_⟩
  · obtain ⟨u, R₀, hR₀, hsum⟩ := coprime_family_elimination n 2 ![A, B] hG
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hsum
    have hsum' : φ (u 0) * φ A + φ (u 1) * φ B = Polynomial.C R₀ := by
      rw [← map_mul, ← map_mul, ← map_add, hsum, hφ, finSuccEquiv_rename_succ2]
    set K := FractionRing (MvPolynomial (Fin n) ℤ)
    have hinj : Function.Injective (algebraMap (MvPolynomial (Fin n) ℤ) K) :=
      IsFractionRing.injective _ _
    have hr : algebraMap _ K R₀ ≠ 0 := (map_ne_zero_iff _ hinj).mpr hR₀
    have hcop : IsCoprime ((φ A).map (algebraMap _ K)) ((φ B).map (algebraMap _ K)) := by
      refine ⟨Polynomial.C (algebraMap _ K R₀)⁻¹ * (φ (u 0)).map (algebraMap _ K),
        Polynomial.C (algebraMap _ K R₀)⁻¹ * (φ (u 1)).map (algebraMap _ K), ?_⟩
      have := congrArg (Polynomial.map (algebraMap (MvPolynomial (Fin n) ℤ) K)) hsum'
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C] at this
      rw [mul_assoc, mul_assoc, ← mul_add, this, ← Polynomial.C_mul, inv_mul_cancel₀ hr,
        Polynomial.C_1]
    have hres := mt Polynomial.resultant_eq_zero_iff.mp (fun h => h.2 hcop)
    rw [Polynomial.natDegree_map_eq_of_injective hinj,
      Polynomial.natDegree_map_eq_of_injective hinj, Polynomial.resultant_map_map] at hres
    intro h0
    exact hres (by rw [h0, map_zero])
  · apply φ.injective
    rw [map_add, map_mul, map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, hφ,
      finSuccEquiv_rename_succ2, ← hφ, ← hpq]
    ring
  · have hdeg : ∀ P : MvPolynomial (Fin (n + 1)) ℤ, DegreeHeightBound e H P → (φ P).natDegree ≤ e :=
      fun P hP => by
        rw [hφ, MvPolynomial.natDegree_finSuccEquiv]
        exact (MvPolynomial.degreeOf_le_totalDegree P 0).trans hP.1
    have ha := hdeg A hA
    have hb := hdeg B hB
    refine degree_height_bound_mono ?_ (det_bound_le_resultant_height_bound (by omega) hH)
      (size_bound_resultant hProductSqBound (degree_height_bound_fin_succ_equiv_coeff2 hA) (degree_height_bound_fin_succ_equiv_coeff2 hB)
        (φ A).natDegree (φ B).natDegree)
    unfold pairEliminationDegree
    have : ((φ A).natDegree + (φ B).natDegree) * e ≤ (e + e) * e :=
      Nat.mul_le_mul_right e (by omega)
    nlinarith

end ArithmeticResults.PolynomialSieveBounds
