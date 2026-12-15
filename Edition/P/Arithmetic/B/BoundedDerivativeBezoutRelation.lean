/- Reading edition
Uses determinant estimates to construct bounded polynomials B and nonzero Δ satisfying B
times the derivative of a monic separable polynomial congruent to Δ modulo that
polynomial.
-/

import P.Arithmetic.S.ShiftedReciprocalMonicModel
import P.Arithmetic.B.BivariatePolynomialHouseNorm
import Mathlib.RingTheory.Polynomial.Resultant.Basic

noncomputable section
namespace ArithmeticCore.PlaneModel2
open NumberField Polynomial IntermediateField Module D

variable {K : Type} [Field K] [NumberField K]

private theorem house_sum_zero : houseSum (0 : (𝓞 K)[X][X]) = 0 := by
  simp [houseSum]

private theorem bivariate_house_norm_one_le : houseSum (1 : (𝓞 K)[X][X]) ≤ 1 := by
  simpa using house_sum_pow_le (1 : (𝓞 K)[X][X]) 0

private theorem house_sum_neg (P : (𝓞 K)[X][X]) : houseSum (-P) = houseSum P := by
  simp [houseSum, house]

private theorem house_sum_C_coeff_le (P : (𝓞 K)[X][X]) (i : ℕ) : houseSum (C (P.coeff i)) ≤ houseSum P := by
  rw [house_sum_C]
  by_cases hi : i ∈ P.support
  · exact Finset.single_le_sum (f := fun k => ∑ j ∈ (P.coeff k).support, house (((P.coeff k).coeff j : 𝓞 K) : K))
      (fun k _ => Finset.sum_nonneg fun _ _ => house_nonneg _) hi
  · rw [notMem_support_iff.mp hi]
    simpa using house_sum_nonneg P

private theorem house_sum_C_prod_le {ι : Type*} (s : Finset ι) (f : ι → (𝓞 K)[X]) :
    houseSum (C (∏ i ∈ s, f i)) ≤ ∏ i ∈ s, houseSum (C (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bivariate_house_norm_one_le
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, map_mul]
    exact (house_sum_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (house_sum_nonneg _))

private theorem det_nat_degree_and_house_sum_le {n : ℕ} (M : Matrix (Fin n) (Fin n) (𝓞 K)[X]) (d : ℕ) (H : ℝ)
    (hd : ∀ i j, (M i j).natDegree ≤ d) (hh : ∀ i j, houseSum (C (M i j)) ≤ H) :
    M.det.natDegree ≤ n * d ∧ houseSum (C M.det) ≤ (Nat.factorial n : ℝ) * H ^ n := by
  have hUnitSmul : ∀ (u : ℤˣ) (p : (𝓞 K)[X]), u • p = p ∨ u • p = -p := fun u p => by
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  rw [Matrix.det_apply]
  refine ⟨natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_, ?_⟩
  · have hp : (∏ i, M (σ i) i).natDegree ≤ n * d :=
      (natDegree_prod_le _ _).trans ((Finset.sum_le_sum fun i _ => hd (σ i) i).trans (by simp))
    rcases hUnitSmul (Equiv.Perm.sign σ) (∏ i, M (σ i) i) with h | h <;> rw [h]
    · exact hp
    · rwa [natDegree_neg]
  · rw [map_sum]
    refine (Finset.le_sum_of_subadditive houseSum house_sum_zero.le house_sum_add_le _ _).trans ?_
    calc ∑ σ : Equiv.Perm (Fin n), houseSum (C (Equiv.Perm.sign σ • ∏ i, M (σ i) i))
        ≤ ∑ _σ : Equiv.Perm (Fin n), H ^ n := Finset.sum_le_sum fun σ _ => by
          have hp : houseSum (C (∏ i, M (σ i) i)) ≤ H ^ n :=
            (house_sum_C_prod_le _ _).trans ((Finset.prod_le_prod₀ (fun i _ => house_sum_nonneg _)
              fun i _ => hh (σ i) i).trans (by simp))
          rcases hUnitSmul (Equiv.Perm.sign σ) (∏ i, M (σ i) i) with h | h <;> rw [h]
          · exact hp
          · rwa [map_neg, house_sum_neg]
      _ = (Nat.factorial n : ℝ) * H ^ n := by simp [Fintype.card_perm]

private theorem factorial_mul_pow_le_exp2 (δ n : ℕ) (Λ : ℝ) (hδ : 1 ≤ δ) (hΛ : 0 ≤ Λ) (hn : n ≤ 2 * δ) :
    (Nat.factorial n : ℝ) * ((δ : ℝ) * ((δ : ℝ) ^ 2 + 1) ^ 2 * Real.exp Λ) ^ n ≤
      Real.exp ((δ + 2) ^ 3 * (Λ + 1)) := by
  have hOneLeDeltaReal : (1 : ℝ) ≤ δ := by exact_mod_cast hδ
  have he : 1 ≤ Real.exp Λ := Real.one_le_exp hΛ
  have hDeltaPoly : 2 * (δ : ℝ) * (1 + 3 * (δ + 2)) ≤ ((δ : ℝ) + 2) ^ 3 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ δ) (sq_nonneg ((δ : ℝ) - 1)), sq_nonneg ((δ : ℝ) - 1)]
  have hTwoDeltaLe : 2 * (δ : ℝ) ≤ ((δ : ℝ) + 2) ^ 3 := by nlinarith
  have hLeExp : (δ : ℝ) + 2 ≤ Real.exp (((δ : ℝ) + 2) / 2) := by
    have := Real.quadratic_le_exp_of_nonneg (x := ((δ : ℝ) + 2) / 2) (by positivity)
    nlinarith [sq_nonneg ((δ : ℝ))]
  have hSixthLeExp : ((δ : ℝ) + 2) ^ 6 ≤ Real.exp (3 * ((δ : ℝ) + 2)) := by
    calc ((δ : ℝ) + 2) ^ 6 ≤ Real.exp (((δ : ℝ) + 2) / 2) ^ 6 := pow_le_pow_left₀ (by positivity) hLeExp 6
      _ = Real.exp (3 * ((δ : ℝ) + 2)) := by rw [← Real.exp_nat_mul]; ring_nf
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hq : 2 * (δ : ℝ) * ((δ : ℝ) * ((δ : ℝ) ^ 2 + 1) ^ 2) ≤ 2 * ((δ : ℝ) + 2) ^ 6 := by
    have a : (δ : ℝ) ^ 2 ≤ ((δ : ℝ) + 2) ^ 2 := by nlinarith
    have b : (δ : ℝ) ^ 2 + 1 ≤ ((δ : ℝ) + 2) ^ 2 := by nlinarith
    have c : (δ : ℝ) ^ 2 * ((δ : ℝ) ^ 2 + 1) ^ 2 ≤ ((δ : ℝ) + 2) ^ 2 * (((δ : ℝ) + 2) ^ 2) ^ 2 := by
      gcongr
    nlinarith
  set A := (δ : ℝ) * ((δ : ℝ) ^ 2 + 1) ^ 2 * Real.exp Λ with hA
  have hA1 : 1 ≤ A := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hOneLeDeltaReal (one_le_pow₀ (by nlinarith))) he
  have hOneLe : 1 ≤ 2 * (δ : ℝ) * A := by nlinarith
  have hALeExp : 2 * (δ : ℝ) * A ≤ Real.exp (1 + 3 * ((δ : ℝ) + 2) + Λ) := by
    calc 2 * (δ : ℝ) * A = 2 * (δ : ℝ) * ((δ : ℝ) * ((δ : ℝ) ^ 2 + 1) ^ 2) * Real.exp Λ := by rw [hA]; ring
      _ ≤ 2 * ((δ : ℝ) + 2) ^ 6 * Real.exp Λ := by gcongr
      _ ≤ Real.exp 1 * Real.exp (3 * ((δ : ℝ) + 2)) * Real.exp Λ := by gcongr
      _ = Real.exp (1 + 3 * ((δ : ℝ) + 2) + Λ) := by rw [← Real.exp_add, ← Real.exp_add]
  have hfac : (Nat.factorial n : ℝ) ≤ (2 * (δ : ℝ)) ^ n := by
    calc (Nat.factorial n : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
      _ ≤ (2 * (δ : ℝ)) ^ n := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hn) n
  calc (Nat.factorial n : ℝ) * A ^ n ≤ (2 * (δ : ℝ)) ^ n * A ^ n := by gcongr
    _ = (2 * (δ : ℝ) * A) ^ n := (mul_pow (2 * (δ : ℝ)) A n).symm
    _ ≤ (2 * (δ : ℝ) * A) ^ (2 * δ) := pow_le_pow_right₀ hOneLe hn
    _ ≤ Real.exp (1 + 3 * ((δ : ℝ) + 2) + Λ) ^ (2 * δ) := pow_le_pow_left₀ (by linarith) hALeExp _
    _ = Real.exp (((2 * δ : ℕ) : ℝ) * (1 + 3 * ((δ : ℝ) + 2) + Λ)) := by rw [Real.exp_nat_mul]
    _ ≤ Real.exp ((δ + 2) ^ 3 * (Λ + 1)) := by
      rw [Real.exp_le_exp]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left hTwoDeltaLe hΛ]

private theorem sized_of_coeff_house_sum_le {P : (𝓞 K)[X][X]} {n : ℕ} {Λ : ℝ} (hΛ : 0 ≤ Λ) (hdeg : P.natDegree ≤ n)
    (h : ∀ i, (P.coeff i).natDegree ≤ n ∧ houseSum (C (P.coeff i)) ≤ Real.exp Λ) : Sized2 P n Λ := by
  refine ⟨hdeg, fun i => ⟨(h i).1, fun j => ?_⟩⟩
  rw [Real.log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one (le_max_left _ _))]
  refine max_le (Real.one_le_exp hΛ) ?_
  have := house_coeff_coeff_le_house_sum (C (P.coeff i)) 0 j
  rw [coeff_C_zero] at this
  exact this.trans (h i).2

theorem exists_sized_derivative_bezout_relation (g : (𝓞 K)[X][X]) (δ : ℕ) (Λ : ℝ) (hΛ : 0 ≤ Λ) (hgMonic : g.Monic)
    (hN : 1 ≤ g.natDegree) (hDegreeLeDelta : g.natDegree ≤ δ) (hw : ∀ i, (g.coeff i).natDegree ≤ δ * (g.natDegree - i))
    (hsize : ∀ i j, Real.log (max 1 (house (((g.coeff i).coeff j : 𝓞 K) : K))) ≤ Λ)
    (hsep : ∃ (L : Type) (_ : Field L) (φ : (𝓞 K)[X] →+* L), Function.Injective φ ∧ (g.map φ).Separable) :
    ∃ (B : (𝓞 K)[X][X]) (Δ : (𝓞 K)[X]), g ∣ B * derivative g - C Δ ∧ Δ ≠ 0 ∧
      Sized2 B (2 * δ ^ 3) ((δ + 2) ^ 3 * (Λ + 1)) ∧ Sized2 (C Δ) (2 * δ ^ 3) ((δ + 2) ^ 3 * (Λ + 1)) := by
  classical
  obtain ⟨L, _, φ, hinj, hsep⟩ := hsep
  set N := g.natDegree with hNSpec
  have hδ : 1 ≤ δ := hN.trans hDegreeLeDelta
  have hOneLeDeltaReal : (1 : ℝ) ≤ δ := by exact_mod_cast hδ
  have hg' : (derivative g).natDegree ≤ N - 1 := natDegree_derivative_le g
  have hn : N + (N - 1) ≤ 2 * δ := by omega
  have hDeltaLeCube : δ ≤ δ ^ 3 := Nat.le_self_pow (by norm_num) δ
  have hnd : (N + (N - 1)) * δ ^ 2 ≤ 2 * δ ^ 3 := by
    calc (N + (N - 1)) * δ ^ 2 ≤ (2 * δ) * δ ^ 2 := Nat.mul_le_mul_right _ hn
      _ = 2 * δ ^ 3 := by ring
  have hNonnegProd : 0 ≤ ((δ : ℝ) + 2) ^ 3 * (Λ + 1) := by positivity
  have hcd : ∀ k, (g.coeff k).natDegree ≤ δ ^ 2 := fun k =>
    (hw k).trans (by rw [sq]; exact Nat.mul_le_mul_left δ ((Nat.sub_le N k).trans hDegreeLeDelta))
  have hCoeffDeg : ∀ k, ((derivative g).coeff k).natDegree ≤ δ ^ 2 := fun k => by
    rw [coeff_derivative]
    refine (natDegree_mul_le).trans ?_
    rw [show ((k : (𝓞 K)[X]) + 1) = ((k + 1 : ℕ) : (𝓞 K)[X]) by push_cast; ring, natDegree_natCast, add_zero]
    exact hcd _
  set A := (δ : ℝ) * ((δ : ℝ) ^ 2 + 1) ^ 2 * Real.exp Λ with hA
  have hQ : 0 ≤ ((δ : ℝ) ^ 2 + 1) ^ 2 * Real.exp Λ := by positivity
  have hA1 : 1 ≤ A := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hOneLeDeltaReal (one_le_pow₀ (by nlinarith))) (Real.one_le_exp hΛ)
  have hANonneg : 0 ≤ A := zero_le_one.trans hA1
  have hgs : houseSum g ≤ ((δ : ℝ) ^ 2 + 1) ^ 2 * Real.exp Λ := by
    have := house_sum_le_of_sized (P := g) (n := δ ^ 2) (Λ := Λ)
      ⟨hDegreeLeDelta.trans (Nat.le_self_pow two_ne_zero δ), fun i => ⟨hcd i, fun j => hsize i j⟩⟩
    push_cast at this
    exact this
  have hgA : houseSum g ≤ A := by
    rw [hA, mul_assoc]; nlinarith [mul_le_mul_of_nonneg_right hOneLeDeltaReal hQ]
  have hDerivBound : houseSum (derivative g) ≤ A := by
    refine (house_sum_derivative_le g).trans ?_
    rw [hA, mul_assoc]
    exact mul_le_mul (by exact_mod_cast hDegreeLeDelta) hgs (house_sum_nonneg g) (by positivity)
  set S := sylvester g (derivative g) N (N - 1) with hS
  have hZeroEntry : ((0 : (𝓞 K)[X])).natDegree ≤ δ ^ 2 ∧ houseSum (C (0 : (𝓞 K)[X])) ≤ A := by
    simp [house_sum_zero, hANonneg]
  have hG : ∀ k, (g.coeff k).natDegree ≤ δ ^ 2 ∧ houseSum (C (g.coeff k)) ≤ A := fun k =>
    ⟨hcd k, (house_sum_C_coeff_le _ _).trans hgA⟩
  have hG' : ∀ k, ((derivative g).coeff k).natDegree ≤ δ ^ 2 ∧ houseSum (C ((derivative g).coeff k)) ≤ A :=
    fun k => ⟨hCoeffDeg k, (house_sum_C_coeff_le _ _).trans hDerivBound⟩
  have hSEntryBounds : ∀ i j, (S i j).natDegree ≤ δ ^ 2 ∧ houseSum (C (S i j)) ≤ A := by
    intro i j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [hS, sylvester, Matrix.of_apply, Fin.addCases_left]
      split_ifs
      exacts [hG' _, hZeroEntry]
    · simp only [hS, sylvester, Matrix.of_apply, Fin.addCases_right]
      split_ifs
      exacts [hG _, hZeroEntry]
  have hUpdateBounds : ∀ (i j : Fin (N + (N - 1))) a b,
      ((S.updateRow j (Pi.single i 1)) a b).natDegree ≤ δ ^ 2 ∧
        houseSum (C ((S.updateRow j (Pi.single i 1)) a b)) ≤ A := by
    intro i j a b
    rw [Matrix.updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]
      split_ifs
      · exact ⟨by simp, by rw [map_one]; exact bivariate_house_norm_one_le.trans hA1⟩
      · exact hZeroEntry
    · exact hSEntryBounds a b
  have hadj : ∀ i j, (S.adjugate i j).natDegree ≤ 2 * δ ^ 3 ∧
      houseSum (C (S.adjugate i j)) ≤ Real.exp (((δ : ℝ) + 2) ^ 3 * (Λ + 1)) := by
    intro i j
    rw [Matrix.adjugate_apply]
    obtain ⟨h1, h2⟩ := det_nat_degree_and_house_sum_le (S.updateRow j (Pi.single i 1)) (δ ^ 2) A
      (fun a b => (hUpdateBounds i j a b).1) (fun a b => (hUpdateBounds i j a b).2)
    exact ⟨h1.trans hnd, h2.trans (factorial_mul_pow_le_exp2 δ _ Λ hδ hΛ hn)⟩
  set Δ := resultant g (derivative g) N (N - 1) with hΔ
  have hDeltaDet : Δ = S.det := rfl
  obtain ⟨hDeltaDeg, hFormAux⟩ := det_nat_degree_and_house_sum_le S (δ ^ 2) A (fun i j =>
      (hSEntryBounds i j).1) (fun i j => (hSEntryBounds i j).2)
  rw [← hDeltaDet] at hDeltaDeg hFormAux
  have hpos : 0 < N + (N - 1) := by omega
  have hmem : (1 : (𝓞 K)[X][X]) ∈ degreeLT (𝓞 K)[X] (N + (N - 1)) := by
    rw [mem_degreeLT]
    exact degree_one_le.trans_lt (by exact_mod_cast hpos)
  set v : degreeLT (𝓞 K)[X] (N + (N - 1)) := ⟨1, hmem⟩ with hWitness
  set Y := adjSylvester (m := N) (n := N - 1) g (derivative g) v with hY
  have hSylvFst : ((sylvesterMap g (derivative g) le_rfl hg') Y).1 = _ :=
    congr(($(sylveserMap_comp_adjSylvester g (derivative g) le_rfl hg') v).1)
  have hBezout : g * (Y.2 : (𝓞 K)[X][X]) + derivative g * Y.1 = C Δ := by
    simpa [Algebra.smul_def, hWitness] using hSylvFst
  set B : (𝓞 K)[X][X] := (Y.1 : (𝓞 K)[X][X]) with hB
  have hCoeffZero : ∀ k, N ≤ k → B.coeff k = 0 := fun k hk =>
    coeff_eq_zero_of_degree_lt ((mem_degreeLT.mp Y.1.2).trans_le (by exact_mod_cast hk))
  have hBasisEq : (((degreeLT.basis (𝓞 K)[X] N).prod (degreeLT.basis (𝓞 K)[X] (N - 1))).reindex
      finSumFinEquiv).repr Y = S.adjugate.mulVec ((degreeLT.basis (𝓞 K)[X] (N + (N - 1))).repr v) :=
    Matrix.repr_toLin _ _ S.adjugate v
  have hCoeffAdj : ∀ k (hk : k < N), ∃ i, B.coeff k = S.adjugate i ⟨0, hpos⟩ := by
    intro k hk
    refine ⟨finSumFinEquiv (Sum.inl ⟨k, hk⟩), ?_⟩
    calc B.coeff k = (degreeLT.basis (𝓞 K)[X] N).repr Y.1 ⟨k, hk⟩ := by rw [degreeLT.basis_repr]
      _ = ((degreeLT.basis (𝓞 K)[X] N).prod (degreeLT.basis (𝓞 K)[X] (N - 1))).repr Y (Sum.inl ⟨k, hk⟩) :=
          (Basis.prod_repr_inl _ _ _ _).symm
      _ = ((((degreeLT.basis (𝓞 K)[X] N).prod (degreeLT.basis (𝓞 K)[X] (N - 1))).reindex
            finSumFinEquiv).repr Y) (finSumFinEquiv (Sum.inl ⟨k, hk⟩)) := by
          rw [Basis.repr_reindex_apply, Equiv.symm_apply_apply]
      _ = ∑ j, S.adjugate (finSumFinEquiv (Sum.inl ⟨k, hk⟩)) j * (1 : (𝓞 K)[X][X]).coeff j := by
          rw [hBasisEq]; simp [Matrix.mulVec, dotProduct, hWitness]
      _ = S.adjugate (finSumFinEquiv (Sum.inl ⟨k, hk⟩)) ⟨0, hpos⟩ := by
          rw [Fintype.sum_eq_single ⟨0, hpos⟩ fun j hj => by
            have hj0 : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
            simp only [mul_eq_zero]
            exact Or.inr (by simp [coeff_one, hj0])]
          simp
  refine ⟨B, Δ, ⟨-(Y.2 : (𝓞 K)[X][X]), by rw [← hBezout]; ring⟩, ?_, ?_, ?_⟩
  ·
    intro h0
    have hfN : (g.map φ).natDegree = N := hgMonic.natDegree_map φ
    have hDerivMap : derivative (g.map φ) = (derivative g).map φ := derivative_map g φ
    have hd' : (derivative (g.map φ)).natDegree ≤ N - 1 := by rw [hDerivMap]; exact natDegree_map_le.trans hg'
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hd'
    have hres := resultant_add_right_deg (g.map φ) (derivative (g.map φ)) N
      (derivative (g.map φ)).natDegree k le_rfl
    have hc : (g.map φ).coeff N = 1 := by rw [← hfN]; exact (hgMonic.map φ).coeff_natDegree
    have hResultant : φ Δ = resultant (g.map φ) (derivative (g.map φ)) := by
      rw [hΔ, ← resultant_map_map, ← hDerivMap, hk, hres, hc, one_pow, one_mul, hfN]
    exact resultant_ne_zero _ _ hsep (by rw [← hResultant, h0, map_zero])
  · refine sized_of_coeff_house_sum_le hNonnegProd ((natDegree_le_iff_coeff_eq_zero).mpr fun k hk => hCoeffZero k (by omega))
      fun k => ?_
    by_cases hk : k < N
    · obtain ⟨i, hi⟩ := hCoeffAdj k hk
      rw [hi]
      exact hadj _ _
    · rw [hCoeffZero k (not_lt.mp hk)]
      exact ⟨by simp, by simpa [house_sum_zero] using (Real.exp_pos _).le⟩
  · refine sized_of_coeff_house_sum_le hNonnegProd (by rw [natDegree_C]; exact Nat.zero_le _) fun k => ?_
    rw [coeff_C]
    split_ifs
    · exact ⟨hDeltaDeg.trans hnd, hFormAux.trans (factorial_mul_pow_le_exp2 δ _ Λ hδ hΛ hn)⟩
    · exact ⟨by simp, by simpa [house_sum_zero] using (Real.exp_pos _).le⟩

end ArithmeticCore.PlaneModel2
