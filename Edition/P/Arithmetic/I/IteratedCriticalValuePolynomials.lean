/- Reading edition
Builds characteristic polynomials of critical values and iterated critical polynomials,
proving monicity, degree r!, compatibility with ring maps, root properties, and universal
rational expressions in the coefficients.
-/

module
public import P.Arithmetic.P.PlaneChartsAndHomogeneousEvaluation

@[expose] public section

noncomputable section

open coordinateData.V FunctionFields Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]

private lemma scaled_derivative_monic_natDegree [Nontrivial R] {r : ℕ} {B : R[X]} (hB : B.Monic)
    (hr : B.natDegree = r + 1) :
    (C (algebraMap ℚ R ((r + 1 : ℚ)⁻¹)) * derivative B).Monic ∧
      (C (algebraMap ℚ R ((r + 1 : ℚ)⁻¹)) * derivative B).natDegree = r := by
  have hle : (C (algebraMap ℚ R ((r + 1 : ℚ)⁻¹)) * derivative B).natDegree ≤ r :=
    (natDegree_C_mul_le _ _).trans ((natDegree_derivative_le B).trans (by omega))
  have hc : (C (algebraMap ℚ R ((r + 1 : ℚ)⁻¹)) * derivative B).coeff r = 1 := by
    rw [coeff_C_mul, coeff_derivative, show B.coeff (r + 1) = 1 by rw [← hr]; exact hB,
      one_mul, show ((r : R) + 1) = algebraMap ℚ R (r + 1) by simp, ← map_mul,
      inv_mul_cancel₀ (by positivity), map_one]
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one r hle hc,
    natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [hc]; exact one_ne_zero)⟩

theorem criticalValueCharPoly_monic (r : ℕ) (B : R[X]) : (criticalValueCharPoly r B).Monic :=
  Matrix.charpoly_monic _

theorem criticalValueCharPoly_natDegree [Nontrivial R] (r : ℕ) (B : R[X]) : (criticalValueCharPoly r B).natDegree = r := by
  rw [criticalValueCharPoly, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

theorem iteratedCriticalPolynomial_monic_natDegree [Nontrivial R] {r : ℕ} {B : R[X]} (hB : B.Monic)
    (hr : B.natDegree = r) : (iteratedCriticalPolynomial r B).Monic ∧ (iteratedCriticalPolynomial r B).natDegree = r.factorial := by
  induction r generalizing B with
  | zero => simp [iteratedCriticalPolynomial]
  | succ r ih =>
    obtain ⟨h1, h2⟩ := ih (criticalValueCharPoly_monic r B) (criticalValueCharPoly_natDegree r B)
    rw [iteratedCriticalPolynomial]
    refine ⟨h1.comp hB (by omega), ?_⟩
    rw [natDegree_comp_eq_of_mul_ne_zero (by simp [h1.leadingCoeff, hB.leadingCoeff]), h2, hr,
      Nat.factorial_succ, mul_comm]

theorem criticalValueCharPoly_map [Nontrivial R] {r : ℕ} {B : R[X]} (hB : B.Monic) (hr : B.natDegree = r + 1)
    (f : R →+* S) : criticalValueCharPoly r (B.map f) = (criticalValueCharPoly r B).map f := by
  rw [criticalValueCharPoly, criticalValueCharPoly, ← Matrix.charpoly_map]
  congr 1
  ext i j
  rw [Matrix.map_apply, Matrix.of_apply, Matrix.of_apply, ← coeff_map,
    map_modByMonic f (scaled_derivative_monic_natDegree hB hr).1, Polynomial.map_mul,
    Polynomial.map_pow, map_X, Polynomial.map_mul, map_C, derivative_map,
    RingHom.map_rat_algebraMap f]

theorem iteratedCriticalPolynomial_map [Nontrivial R] [Nontrivial S] {r : ℕ} {B : R[X]} (hB : B.Monic)
    (hr : B.natDegree = r) (f : R →+* S) : iteratedCriticalPolynomial r (B.map f) = (iteratedCriticalPolynomial r B).map f := by
  induction r generalizing B with
  | zero => simp [iteratedCriticalPolynomial]
  | succ r ih =>
    rw [iteratedCriticalPolynomial, iteratedCriticalPolynomial, criticalValueCharPoly_map hB hr,
      ih (criticalValueCharPoly_monic r B) (criticalValueCharPoly_natDegree r B), Polynomial.map_comp]

theorem iteratedCriticalValues_map [Nontrivial R] [Nontrivial S] {r : ℕ} {B : R[X]} (hB : B.Monic)
    (hr : B.natDegree = r) (f : R →+* S) (i : Fin r) :
    iteratedCriticalValues r (B.map f) i = f (iteratedCriticalValues r B i) := by
  induction r generalizing B with
  | zero => exact i.elim0
  | succ r ih =>
    induction i using Fin.cases with
    | zero =>
      simp only [iteratedCriticalValues, Fin.cons_zero]
      rw [criticalValueCharPoly_map hB hr, iteratedCriticalPolynomial_map (criticalValueCharPoly_monic r B)
          (criticalValueCharPoly_natDegree r B),
        eval_zero_map]
    | succ i =>
      simp only [iteratedCriticalValues, Fin.cons_succ]
      rw [criticalValueCharPoly_map hB hr]
      exact ih (criticalValueCharPoly_monic r B) (criticalValueCharPoly_natDegree r B) i

end

private lemma criticalValueCharPoly_eval_critical {k : Type} [Field k] [CharZero k] {r : ℕ} {B : k[X]}
    (hB : B.Monic) (hr : B.natDegree = r + 1) {b : k} (hb : (derivative B).eval b = 0) :
    (criticalValueCharPoly r B).eval (B.eval b) = 0 := by
  obtain ⟨hD, hDAux5⟩ := scaled_derivative_monic_natDegree hB hr
  rw [criticalValueCharPoly, Matrix.eval_charpoly, ← Matrix.exists_vecMul_eq_zero_iff]
  set D := C (algebraMap ℚ k ((r + 1 : ℚ)⁻¹)) * derivative B with hDDef2
  have hDBound6 : D.eval b = 0 := by simp [hDDef2, hb]
  have hD1 : D ≠ 1 := fun h => by simp [h] at hDBound6
  have hr0 : 0 < r := Nat.pos_of_ne_zero fun h =>
    hD1 (eq_one_of_monic_natDegree_zero hD (hDAux5.trans h))
  refine ⟨fun i => b ^ (i : ℕ), fun h => by simpa using congr_fun h ⟨0, hr0⟩, ?_⟩
  ext j
  have hDiff3 : ((B * X ^ (j : ℕ)) %ₘ D).eval b = B.eval b * b ^ (j : ℕ) := by
    have h := congr_arg (eval b) (modByMonic_add_div (B * X ^ (j : ℕ)) D)
    rwa [eval_add, eval_mul, hDBound6, zero_mul, add_zero, eval_mul, eval_pow, eval_X] at h
  have hsum : ∑ i : Fin r, b ^ (i : ℕ) * ((B * X ^ (j : ℕ)) %ₘ D).coeff i =
      B.eval b * b ^ (j : ℕ) := by
    rw [← hDiff3, eval_eq_sum_range' ((natDegree_modByMonic_lt _ hD hD1).trans_eq hDAux5),
      ← Fin.sum_univ_eq_sum_range (fun i => ((B * X ^ (j : ℕ)) %ₘ D).coeff i * b ^ i)]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  simp only [Matrix.vecMul_sub, Pi.sub_apply, Matrix.scalar_apply, Matrix.vecMul_diagonal,
    Pi.zero_apply]
  rw [sub_eq_zero, mul_comm]
  exact hsum.symm

theorem exists_iteratedCriticalValue_eq {k : Type} [Field k] [CharZero k] {r : ℕ} {B : k[X]} (hB : B.Monic)
    (hr : B.natDegree = r) (b : k)
    (hb : B.eval b = 0 ∨ (derivative (iteratedCriticalPolynomial r B)).eval b = 0) :
    ∃ i, (iteratedCriticalPolynomial r B).eval b = iteratedCriticalValues r B i := by
  induction r generalizing B b with
  | zero => simp [eq_one_of_monic_natDegree_zero hB hr, iteratedCriticalPolynomial] at hb
  | succ r ih =>
    have hS := criticalValueCharPoly_monic r B
    have hSAux4 := criticalValueCharPoly_natDegree r B
    rw [iteratedCriticalPolynomial, derivative_comp, eval_mul, eval_comp, mul_eq_zero] at hb
    rw [iteratedCriticalPolynomial, eval_comp]
    rcases hb with hb | hb | hb
    · exact ⟨0, by simp [iteratedCriticalValues, hb]⟩
    · obtain ⟨i, hi⟩ := ih hS hSAux4 (B.eval b) (Or.inl (criticalValueCharPoly_eval_critical hB hr hb))
      exact ⟨i.succ, by simp [iteratedCriticalValues, hi]⟩
    · obtain ⟨i, hi⟩ := ih hS hSAux4 (B.eval b) (Or.inr hb)
      exact ⟨i.succ, by simp [iteratedCriticalValues, hi]⟩

theorem exists_universal_rational_formulas (r : ℕ) :
    ∃ (p : ℕ → MvPolynomial (Fin r) ℚ) (a : Fin r → MvPolynomial (Fin r) ℚ),
      ∀ (F : Type) [Field F] [CharZero F] (B : F[X]), B.Monic → B.natDegree = r →
        (∀ j, (iteratedCriticalPolynomial r B).coeff j = MvPolynomial.aeval (fun i : Fin r => B.coeff i) (p j)) ∧
          ∀ i, iteratedCriticalValues r B i = MvPolynomial.aeval (fun i : Fin r => B.coeff i) (a i) := by
  set U : (MvPolynomial (Fin r) ℚ)[X] :=
    X ^ r + ∑ i : Fin r, C (MvPolynomial.X i) * X ^ (i : ℕ) with hU
  have hdeg := degree_sum_fin_lt (fun i : Fin r => (MvPolynomial.X i : MvPolynomial (Fin r) ℚ))
  have hMon : U.Monic := monic_X_pow_add hdeg
  have hEstimate20 : U.natDegree = r := by
    rw [hU, natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]
  refine ⟨fun j => (iteratedCriticalPolynomial r U).coeff j, iteratedCriticalValues r U, fun F _ _ B hB hr => ?_⟩
  set f : MvPolynomial (Fin r) ℚ →+* F := (MvPolynomial.aeval (R := ℚ) fun i : Fin r => B.coeff i).toRingHom with hf
  have hMapEq12 : U.map f = B := by
    conv_rhs => rw [hB.as_sum, hr]
    simp [hU, hf, Polynomial.map_sum, ← Fin.sum_univ_eq_sum_range (fun i => C (B.coeff i) * X ^ i)]
  refine ⟨fun j => ?_, fun i => ?_⟩
  · conv_lhs => rw [← hMapEq12]
    rw [iteratedCriticalPolynomial_map hMon hEstimate20 f, coeff_map]
    rfl
  · conv_lhs => rw [← hMapEq12]
    rw [iteratedCriticalValues_map hMon hEstimate20 f]
    rfl

end ArithmeticCore.FrobeniusProjectiveFiltration
