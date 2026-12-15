/- Reading edition
Constructs a monic relation for polynomial values at roots of monic equations using a
multiplication matrix and explicit bounds on its characteristic polynomial.
-/

module
public import P.Arithmetic.S.SharpInequalityTangentReduction

@[expose] public section

noncomputable section

namespace ArithmeticCore.One
open MvPolynomial ArithmeticCore.UniformSelection.PolyNorms
open scoped Matrix

namespace BoundedMonicRelationForEvaluation

variable {R : Type} [CommRing R]

def reducedPower (G : Polynomial R) : ℕ → Polynomial R
  | 0 => 1
  | m + 1 => Polynomial.X * reducedPower G m - Polynomial.C ((reducedPower G m).coeff (G.natDegree - 1)) * G

theorem eval_two_reduced_power_of_root {A : Type} [CommRing A] (φ : R →+* A) (G : Polynomial R) (y : A)
    (hy : G.eval₂ φ y = 0) (m : ℕ) : (reducedPower G m).eval₂ φ y = y ^ m := by
  induction m with
  | zero => simp [reducedPower]
  | succ m ih =>
    simp [reducedPower, Polynomial.eval₂_sub, Polynomial.eval₂_mul, ih, hy, pow_succ, mul_comm]

theorem nat_degree_reduced_power_lt {G : Polynomial R} (hG : G.Monic) (h0 : 0 < G.natDegree) (m : ℕ) :
    (reducedPower G m).natDegree < G.natDegree := by
  induction m with
  | zero => simpa [reducedPower] using h0
  | succ m ih =>
    have key : ∀ N, G.natDegree - 1 < N → (reducedPower G (m + 1)).coeff N = 0 := by
      intro N hN
      obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
      simp only [reducedPower, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
      rcases Nat.lt_or_ge G.natDegree (N + 1) with h | h
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
          Polynomial.coeff_eq_zero_of_natDegree_lt h]
        ring
      · have hN : N = G.natDegree - 1 := by omega
        have hN1 : N + 1 = G.natDegree := by omega
        rw [hN1, hG.coeff_natDegree, hN]
        ring
    have := (Polynomial.natDegree_le_iff_coeff_eq_zero).mpr key
    omega

theorem reduced_power_coeff_bounds {σ : Type} {X b : ℕ} {G : Polynomial (MvPolynomial σ ℤ)}
    (hG : ∀ k, Small2 X b (G.coeff k)) (m k : ℕ) :
    ((reducedPower G m).coeff k).totalDegree ≤ m * b ∧ coeffNatAbsSum5 ((reducedPower G m).coeff k) ≤ (1 + X ^ b) ^ m := by
  induction m generalizing k with
  | zero =>
    rw [reducedPower, Polynomial.coeff_one]
    split_ifs
    · exact ⟨by simp, by simp [coeff_l1_norm_one]⟩
    · exact ⟨by simp, by simp [coeff_l1_norm_zero]⟩
  | succ m ih =>
    set q := reducedPower G m
    have ha : ((Polynomial.X * q).coeff k).totalDegree ≤ m * b ∧
        coeffNatAbsSum5 ((Polynomial.X * q).coeff k) ≤ (1 + X ^ b) ^ m := by
      cases k with
      | zero => exact ⟨by simp, by simp [coeff_l1_norm_zero]⟩
      | succ k => rw [Polynomial.coeff_X_mul]; exact ih k
    have hc := ih (G.natDegree - 1)
    simp only [reducedPower, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    refine ⟨(totalDegree_sub _ _).trans (max_le ?_ ?_), ?_⟩
    · exact ha.1.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
    · refine (totalDegree_mul _ _).trans ?_
      have := (hG k).1
      nlinarith [hc.1]
    · rw [sub_eq_add_neg]
      refine (coeff_l1_norm_add_le _ _).trans ?_
      rw [coeff_l1_norm_neg]
      refine (Nat.add_le_add ha.2 ((coeff_l1_norm_mul_le _ _).trans (Nat.mul_le_mul hc.2 (hG k).2))).trans ?_
      rw [pow_succ]
      nlinarith

variable {s r : ℕ}

theorem sum_fin_coeff_mul_pow_eq_eval_two {C A : Type} [CommRing C] [CommRing A] (φ : C →+* A) {q : Polynomial C} {n : ℕ}
    (hq : q.natDegree < n) (y : A) : ∑ j : Fin n, φ (q.coeff j) * y ^ (j : ℕ) = q.eval₂ φ y := by
  rw [Polynomial.eval₂_eq_sum_range' φ hq, Fin.sum_univ_eq_sum_range (fun j => φ (q.coeff j) * y ^ j) n]

abbrev ReducedMonomialIndex2 (G : Fin r → Polynomial (MvPolynomial (Fin s) ℤ)) : Type := (i : Fin r) → Fin (G i).natDegree

def multiplicationMatrix3 (G : Fin r → Polynomial (MvPolynomial (Fin s) ℤ)) (P : MvPolynomial (Fin s ⊕ Fin r) ℤ) :
    Matrix (ReducedMonomialIndex2 G) (ReducedMonomialIndex2 G) (MvPolynomial (Fin s) ℤ) := fun k k' =>
  ∑ f ∈ P.support, C (P.coeff f) * (∏ j, X j ^ f (Sum.inl j)) *
    ∏ i, (reducedPower (G i) (f (Sum.inr i) + k i)).coeff (k' i)

theorem aeval_sum_elim_eq_sum_support {A : Type} [CommRing A] (P : MvPolynomial (Fin s ⊕ Fin r) ℤ) (t : Fin s → A)
    (y : Fin r → A) : aeval (Sum.elim t y) P = ∑ f ∈ P.support,
      aeval t (C (P.coeff f) * ∏ j, X j ^ f (Sum.inl j)) * ∏ i, y i ^ f (Sum.inr i) := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_sum_type]
  simp [map_prod, mul_assoc]

theorem mul_matrix_mul_vec_monomials {A : Type} [CommRing A] (G : Fin r → Polynomial (MvPolynomial (Fin s) ℤ))
    (P : MvPolynomial (Fin s ⊕ Fin r) ℤ) (hG : ∀ i, (G i).Monic) (h0 : ∀ i, 0 < (G i).natDegree)
    (t : Fin s → A) (y : Fin r → A) (hy : ∀ i, (G i).eval₂ (aeval t).toRingHom (y i) = 0) :
    (multiplicationMatrix3 G P).map (aeval t).toRingHom *ᵥ (fun k : ReducedMonomialIndex2 G => ∏ i, y i ^ (k i : ℕ)) =
      aeval (Sum.elim t y) P • (fun k : ReducedMonomialIndex2 G => ∏ i, y i ^ (k i : ℕ)) := by
  funext k
  have hsum : ∀ (f : Fin s ⊕ Fin r →₀ ℕ) (i : Fin r), ∑ j : Fin (G i).natDegree,
      (aeval t).toRingHom ((reducedPower (G i) (f (Sum.inr i) + k i)).coeff j) * y i ^ (j : ℕ) =
        y i ^ (f (Sum.inr i) + k i) := fun f i => by
    rw [sum_fin_coeff_mul_pow_eq_eval_two _ (nat_degree_reduced_power_lt (hG i) (h0 i) _), eval_two_reduced_power_of_root _ _ _ (hy i)]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul, multiplicationMatrix3]
  rw [aeval_sum_elim_eq_sum_support, Finset.sum_mul]
  simp_rw [map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  calc ∑ k' : ReducedMonomialIndex2 G, (aeval t).toRingHom (C (P.coeff f) * (∏ j, X j ^ f (Sum.inl j)) *
          ∏ i, (reducedPower (G i) (f (Sum.inr i) + k i)).coeff (k' i)) * ∏ i, y i ^ (k' i : ℕ)
      = aeval t (C (P.coeff f) * ∏ j, X j ^ f (Sum.inl j)) * ∑ k' : ReducedMonomialIndex2 G, ∏ i,
          ((aeval t).toRingHom ((reducedPower (G i) (f (Sum.inr i) + k i)).coeff (k' i)) * y i ^ (k' i : ℕ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k' _ => ?_
        rw [Finset.prod_mul_distrib, map_mul, map_prod]
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        ring
    _ = aeval t (C (P.coeff f) * ∏ j, X j ^ f (Sum.inl j)) * ∏ i, y i ^ (f (Sum.inr i) + k i) := by
        simp_rw [← hsum]
        rw [Fintype.prod_sum]
    _ = _ := by simp only [pow_add, Finset.prod_mul_distrib]; ring

theorem aeval_mul_vec_of_eigenvector {ι A : Type} [Fintype ι] [DecidableEq ι] [CommRing A] (M : Matrix ι ι A)
    (v : ι → A) (p : A) (h : M *ᵥ v = p • v) (Q : Polynomial A) :
    Polynomial.aeval M Q *ᵥ v = Q.eval p • v := by
  have hPowSmul : ∀ n : ℕ, (M ^ n) *ᵥ v = p ^ n • v := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, ih, smul_smul, pow_succ, mul_comm]
  induction Q using Polynomial.induction_on' with
  | add Q Q' hQ hQ' => simp [Matrix.add_mulVec, hQ, hQ', add_smul]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul, Matrix.smul_mulVec, hPowSmul, smul_smul]

theorem eval_two_mul_matrix_charpoly_eq_zero {A : Type} [CommRing A] (G : Fin r → Polynomial (MvPolynomial (Fin s) ℤ))
    (P : MvPolynomial (Fin s ⊕ Fin r) ℤ) (hG : ∀ i, (G i).Monic) (t : Fin s → A) (y : Fin r → A)
    (hy : ∀ i, (G i).eval₂ (aeval t).toRingHom (y i) = 0) :
    (multiplicationMatrix3 G P).charpoly.eval₂ (aeval t).toRingHom (aeval (Sum.elim t y) P) = 0 := by
  by_cases h0 : ∀ i, 0 < (G i).natDegree
  · have h := aeval_mul_vec_of_eigenvector _ _ _ (mul_matrix_mul_vec_monomials G P hG h0 t y hy)
      ((multiplicationMatrix3 G P).charpoly.map (aeval t).toRingHom)
    have hc : Polynomial.aeval ((multiplicationMatrix3 G P).map (aeval t).toRingHom)
        ((multiplicationMatrix3 G P).charpoly.map (aeval t).toRingHom) = 0 := by
      rw [← Matrix.charpoly_map]
      exact Matrix.aeval_self_charpoly _
    rw [hc, Matrix.zero_mulVec] at h
    have h' := congrFun h (fun i => ⟨0, h0 i⟩)
    rw [Pi.smul_apply, smul_eq_mul, Polynomial.eval_map] at h'
    simpa using h'.symm
  · push Not at h0
    obtain ⟨i, hi⟩ := h0
    have h1 : G i = 1 := Polynomial.eq_one_of_monic_natDegree_zero (hG i) (Nat.le_zero.mp hi)
    have h2 := hy i
    rw [h1, Polynomial.eval₂_one] at h2
    have := subsingleton_of_zero_eq_one h2.symm
    exact Subsingleton.elim _ _

theorem unit_smul_degree_and_coeff_l1_norm {σ : Type} (u : ℤˣ) (x : MvPolynomial σ ℤ) :
    (u • x).totalDegree = x.totalDegree ∧ coeffNatAbsSum5 (u • x) = coeffNatAbsSum5 x := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · simp [Units.smul_def, totalDegree_neg, coeff_l1_norm_neg]

theorem charmatrix_prod_coeff_bounds {σ ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι (MvPolynomial σ ℤ))
    {D L : ℕ} (hM : ∀ i j, (M i j).totalDegree ≤ D ∧ coeffNatAbsSum5 (M i j) ≤ L) (τ : Equiv.Perm ι) (S : Finset ι)
    (k : ℕ) : ((∏ i ∈ S, M.charmatrix (τ i) i).coeff k).totalDegree ≤ S.card * D ∧
      coeffNatAbsSum5 ((∏ i ∈ S, M.charmatrix (τ i) i).coeff k) ≤ (L + 1) ^ S.card := by
  induction S using Finset.induction_on generalizing k with
  | empty =>
    rw [Finset.prod_empty, Polynomial.coeff_one]
    split_ifs
    · exact ⟨by simp, by simp [coeff_l1_norm_one]⟩
    · exact ⟨by simp, by simp [coeff_l1_norm_zero]⟩
  | insert a S ha ih =>
    set q := ∏ i ∈ S, M.charmatrix (τ i) i
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Matrix.charmatrix_apply, sub_mul,
      Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    have hd : ((Matrix.diagonal (fun _ : ι => (Polynomial.X : Polynomial (MvPolynomial σ ℤ))) (τ a) a * q).coeff
        k).totalDegree ≤ S.card * D ∧
        coeffNatAbsSum5 ((Matrix.diagonal (fun _ : ι => (Polynomial.X : Polynomial (MvPolynomial σ ℤ))) (τ a) a * q).coeff
          k) ≤ (L + 1) ^ S.card := by
      rw [Matrix.diagonal_apply]
      split_ifs
      · cases k with
        | zero => exact ⟨by simp, by simp [coeff_l1_norm_zero]⟩
        | succ k => rw [Polynomial.coeff_X_mul]; exact ih k
      · exact ⟨by simp, by simp [coeff_l1_norm_zero]⟩
    refine ⟨(totalDegree_sub _ _).trans (max_le ?_ ?_), ?_⟩
    · exact hd.1.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
    · refine (totalDegree_mul _ _).trans ?_
      have := (hM (τ a) a).1
      have := (ih k).1
      nlinarith
    · rw [sub_eq_add_neg]
      refine (coeff_l1_norm_add_le _ _).trans ?_
      rw [coeff_l1_norm_neg]
      refine (Nat.add_le_add hd.2 ((coeff_l1_norm_mul_le _ _).trans
        (Nat.mul_le_mul (hM (τ a) a).2 (ih k).2))).trans ?_
      rw [pow_succ]
      nlinarith

theorem charpoly_coeff_bounds {σ ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι (MvPolynomial σ ℤ))
    {D L : ℕ} (hM : ∀ i j, (M i j).totalDegree ≤ D ∧ coeffNatAbsSum5 (M i j) ≤ L) (k : ℕ) :
    (M.charpoly.coeff k).totalDegree ≤ Fintype.card ι * D ∧
      coeffNatAbsSum5 (M.charpoly.coeff k) ≤ (Fintype.card ι).factorial * (L + 1) ^ Fintype.card ι := by
  rw [Matrix.charpoly, Matrix.det_apply, Polynomial.finsetSum_coeff]
  have h := fun τ : Equiv.Perm ι => charmatrix_prod_coeff_bounds M hM τ Finset.univ k
  simp only [Finset.card_univ] at h
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun τ _ => ?_), ?_⟩
  · rw [Polynomial.coeff_smul, (unit_smul_degree_and_coeff_l1_norm _ _).1]
    exact (h τ).1
  · refine (coeff_l1_norm_sum_le _ _).trans ?_
    calc ∑ τ : Equiv.Perm ι, coeffNatAbsSum5 ((Equiv.Perm.sign τ • ∏ i, M.charmatrix (τ i) i).coeff k)
        ≤ ∑ perm5 : Equiv.Perm ι, (L + 1) ^ Fintype.card ι := Finset.sum_le_sum fun τ _ => by
          rw [Polynomial.coeff_smul, (unit_smul_degree_and_coeff_l1_norm _ _).2]
          exact (h τ).2
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, smul_eq_mul]

theorem coeff_l1_norm_prod_X_pow_le_one {σ : Type} [Fintype σ] (e : σ → ℕ) :
    coeffNatAbsSum5 (∏ j, (X j : MvPolynomial σ ℤ) ^ e j) ≤ 1 := by
  refine (coeff_l1_norm_prod_le _ _).trans (Finset.prod_le_one fun j _ => ?_)
  rw [X_pow_eq_monomial, coeff_l1_norm_monomial]
  simp

theorem mul_matrix_entry_bounds {N b : ℕ} (hX : 2 ≤ N) (G : Fin r → Polynomial (MvPolynomial (Fin s) ℤ))
    (P : MvPolynomial (Fin s ⊕ Fin r) ℤ) (hG : ∀ i, SmallUnivariate N b (G i)) (hP : Small2 N b P)
    (k k' : ReducedMonomialIndex2 G) : (multiplicationMatrix3 G P k k').totalDegree ≤ 2 * (r + 1) * (b + 1) ^ 2 ∧
      coeffNatAbsSum5 (multiplicationMatrix3 G P k k') ≤ N ^ (2 * (r + 1) * (b + 1) ^ 2) := by
  have hDegLe : ∀ f ∈ P.support, ∑ j, f (Sum.inl j) + ∑ i, f (Sum.inr i) ≤ b := by
    intro f hf
    have := le_totalDegree hf
    rw [Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type] at this
    exact this.trans hP.1
  have hPowSucc : 1 + N ^ b ≤ N ^ (b + 1) := by
    have : 1 ≤ N ^ b := Nat.one_le_pow _ _ (by omega)
    rw [pow_succ]
    nlinarith
  have hq : ∀ f ∈ P.support, ∀ i, ((reducedPower (G i) (f (Sum.inr i) + k i)).coeff (k' i)).totalDegree ≤ 2 * b * b ∧
      coeffNatAbsSum5 ((reducedPower (G i) (f (Sum.inr i) + k i)).coeff (k' i)) ≤ N ^ (2 * b * (b + 1)) := by
    intro f hf i
    have hm : f (Sum.inr i) + k i ≤ 2 * b := by
      have h1 : f (Sum.inr i) ≤ ∑ i, f (Sum.inr i) :=
        Finset.single_le_sum (f := fun i => f (Sum.inr i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have h2 := (k i).isLt
      have h3 := (hG i).1
      have h4 := hDegLe f hf
      omega
    have hb := reduced_power_coeff_bounds (hG i).2 (f (Sum.inr i) + k i) (k' i)
    refine ⟨hb.1.trans (Nat.mul_le_mul_right _ hm), hb.2.trans ?_⟩
    calc (1 + N ^ b) ^ (f (Sum.inr i) + k i) ≤ (N ^ (b + 1)) ^ (2 * b) :=
          (Nat.pow_le_pow_left hPowSucc _).trans (Nat.pow_le_pow_right (by positivity) hm)
      _ = N ^ (2 * b * (b + 1)) := by rw [← pow_mul]; ring_nf
  have hTerm : ∀ f ∈ P.support, (C (P.coeff f) * (∏ j, X j ^ f (Sum.inl j)) *
      ∏ i, (reducedPower (G i) (f (Sum.inr i) + k i)).coeff (k' i)).totalDegree ≤ b + r * (2 * b * b) ∧
      coeffNatAbsSum5 (C (P.coeff f) * (∏ j, X j ^ f (Sum.inl j)) *
      ∏ i, (reducedPower (G i) (f (Sum.inr i) + k i)).coeff (k' i)) ≤
        (P.coeff f).natAbs * N ^ (r * (2 * b * (b + 1))) := by
    intro f hf
    refine ⟨(totalDegree_mul _ _).trans (Nat.add_le_add ?_ ?_), ?_⟩
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      refine (totalDegree_finsetProd _ _).trans ?_
      simp only [totalDegree_X_pow]
      have := hDegLe f hf
      omega
    · refine (totalDegree_finsetProd _ _).trans ?_
      calc ∑ i, ((reducedPower (G i) (f (Sum.inr i) + k i)).coeff (k' i)).totalDegree
          ≤ ∑ _i : Fin r, 2 * b * b := Finset.sum_le_sum fun i _ => (hq f hf i).1
        _ = r * (2 * b * b) := by simp
    · refine (coeff_l1_norm_mul_le _ _).trans (Nat.mul_le_mul ?_ ?_)
      · refine (coeff_l1_norm_mul_le _ _).trans ?_
        rw [C_apply, coeff_l1_norm_monomial]
        simpa using Nat.mul_le_mul_left (P.coeff f).natAbs (coeff_l1_norm_prod_X_pow_le_one fun j => f (Sum.inl j))
      · refine (coeff_l1_norm_prod_le _ _).trans ?_
        calc ∏ i, coeffNatAbsSum5 ((reducedPower (G i) (f (Sum.inr i) + k i)).coeff (k' i))
            ≤ ∏ _i : Fin r, N ^ (2 * b * (b + 1)) := Finset.prod_le_prod fun i _ => (hq f hf i).2
          _ = N ^ (r * (2 * b * (b + 1))) := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              ← pow_mul, mul_comm]
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun f hf => (hTerm f hf).1.trans ?_), ?_⟩
  · nlinarith
  · refine (coeff_l1_norm_sum_le _ _).trans ?_
    calc ∑ f ∈ P.support, coeffNatAbsSum5 (C (P.coeff f) * (∏ j, X j ^ f (Sum.inl j)) *
          ∏ i, (reducedPower (G i) (f (Sum.inr i) + k i)).coeff (k' i))
        ≤ ∑ f ∈ P.support, (P.coeff f).natAbs * N ^ (r * (2 * b * (b + 1))) :=
          Finset.sum_le_sum fun f hf => (hTerm f hf).2
      _ = coeffNatAbsSum5 P * N ^ (r * (2 * b * (b + 1))) := by rw [← Finset.sum_mul]; rfl
      _ ≤ N ^ b * N ^ (r * (2 * b * (b + 1))) := Nat.mul_le_mul_right _ hP.2
      _ ≤ N ^ (2 * (r + 1) * (b + 1) ^ 2) := by
          rw [← pow_add]
          exact Nat.pow_le_pow_right (by omega) (by nlinarith)


theorem charpoly_size_bounds_of_le_pow {N b r K : ℕ} (hN : 2 ≤ N) (hK : K ≤ b ^ r) :
    K ≤ (b + 2) ^ 16 ^ (r + 1) ∧ K * (2 * (r + 1) * (b + 1) ^ 2) ≤ (b + 2) ^ 16 ^ (r + 1) ∧
      K.factorial * (N ^ (2 * (r + 1) * (b + 1) ^ 2) + 1) ^ K ≤ N ^ (b + 2) ^ 16 ^ (r + 1) := by
  set E := 2 * (r + 1) * (b + 1) ^ 2 with hE
  set T := (b + 2) ^ (r + 3) with hT
  have hc : 2 ≤ b + 2 := by omega
  have hKT : K ≤ T := hK.trans ((Nat.pow_le_pow_left (by omega) r).trans (Nat.pow_le_pow_right (by omega)
    (by omega)))
  have hELe : E ≤ T := by
    have hr : r < 2 ^ r := Nat.lt_two_pow_self
    have h1 : r + 1 ≤ (b + 2) ^ r := hr.trans_le (Nat.pow_le_pow_left hc r)
    have h2 : 2 * (b + 1) ^ 2 ≤ (b + 2) ^ 3 := by nlinarith
    calc E = (r + 1) * (2 * (b + 1) ^ 2) := by rw [hE]; ring
      _ ≤ (b + 2) ^ r * (b + 2) ^ 3 := Nat.mul_le_mul h1 h2
      _ = T := by rw [hT, ← pow_add]
  have hEightLe : 8 ≤ T := (Nat.pow_le_pow_left hc 3).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hCubeLe : T ^ 3 ≤ (b + 2) ^ 16 ^ (r + 1) := by
    rw [hT, ← pow_mul]
    refine Nat.pow_le_pow_right (by omega) ?_
    have : r < 16 ^ r := Nat.lt_pow_self (by norm_num)
    rw [pow_succ]
    omega
  have hSumLe : T * T + (T + 1) * T ≤ T ^ 3 := by nlinarith
  have hN1 : 1 ≤ N := by omega
  refine ⟨hKT.trans (le_trans (by nlinarith) hCubeLe), (Nat.mul_le_mul hKT hELe).trans (le_trans (by nlinarith) hCubeLe), ?_⟩
  have hKN : K ≤ N ^ K := (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hN K)
  have hPowSuccE : N ^ E + 1 ≤ N ^ (E + 1) := by
    have : 1 ≤ N ^ E := Nat.one_le_pow _ _ (by omega)
    rw [pow_succ]
    nlinarith
  calc K.factorial * (N ^ E + 1) ^ K ≤ (N ^ K) ^ K * (N ^ (E + 1)) ^ K :=
        Nat.mul_le_mul ((Nat.factorial_le_pow K).trans (Nat.pow_le_pow_left hKN K)) (Nat.pow_le_pow_left hPowSuccE K)
    _ = N ^ (K * K + (E + 1) * K) := by rw [← pow_mul, ← pow_mul, ← pow_add]
    _ ≤ N ^ (b + 2) ^ 16 ^ (r + 1) := by
        refine Nat.pow_le_pow_right hN1 ?_
        have : K * K + (E + 1) * K ≤ T * T + (T + 1) * T :=
          Nat.add_le_add (Nat.mul_le_mul hKT hKT) (Nat.mul_le_mul (by omega) hKT)
        omega

end BoundedMonicRelationForEvaluation

theorem exists_bounded_monic_relation4 : BoundedMonicRelationForEvaluation := by
  intro X b s r G P hX hG hP
  refine ⟨(BoundedMonicRelationForEvaluation.multiplicationMatrix3 G P).charpoly, Matrix.charpoly_monic _, ?_,
    fun A _ t y hy => BoundedMonicRelationForEvaluation.eval_two_mul_matrix_charpoly_eq_zero G P (fun i => (hG i).1) t y hy⟩
  have hK : Fintype.card (BoundedMonicRelationForEvaluation.ReducedMonomialIndex2 G) ≤ b ^ r := by
    rw [Fintype.card_pi]
    simp only [Fintype.card_fin]
    calc ∏ i, (G i).natDegree ≤ ∏ _i : Fin r, b := Finset.prod_le_prod fun i _ => (hG i).2.1
      _ = b ^ r := by simp
  obtain ⟨h1, h2, h3⟩ := BoundedMonicRelationForEvaluation.charpoly_size_bounds_of_le_pow (N := X) hX hK
  have hc := BoundedMonicRelationForEvaluation.charpoly_coeff_bounds (BoundedMonicRelationForEvaluation.multiplicationMatrix3 G P)
    (BoundedMonicRelationForEvaluation.mul_matrix_entry_bounds hX G P (fun i => (hG i).2) hP)
  refine ⟨?_, fun k => ⟨(hc k).1.trans h2, (hc k).2.trans h3⟩⟩
  rw [Matrix.charpoly_natDegree_eq_dim]
  exact h1

end ArithmeticCore.One
