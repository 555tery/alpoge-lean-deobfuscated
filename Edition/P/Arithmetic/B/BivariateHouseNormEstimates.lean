/- Reading edition
Develops a house-sum norm on bivariate polynomials over algebraic integers, proving
subadditivity, submultiplicativity, matrix power and determinant bounds, and combines them
into a logarithmic coefficient bound for norms in monic extensions.
-/

import P.Arithmetic.H.HeightBoundReductionFramework

noncomputable section
namespace ArithmeticCore.D
open NumberField Polynomial

section DimensionEstimates
variable {F : Type} [Field F] [NumberField F]

theorem house_coe_nonneg (x : 𝓞 F) : 0 ≤ house (x : F) := by
  unfold house
  exact norm_nonneg _

theorem house_integral_zero : house ((0 : 𝓞 F) : F) = 0 := by
  rw [show ((0 : 𝓞 F) : F) = 0 from map_zero (algebraMap (𝓞 F) F)]
  unfold house
  simp

theorem house_one_le : house ((1 : 𝓞 F) : F) ≤ 1 := by
  rw [show ((1 : 𝓞 F) : F) = 1 from map_one (algebraMap (𝓞 F) F)]
  unfold house
  rw [map_one]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun i => ?_)
  simp

theorem house_add_le2 (x y : 𝓞 F) : house ((x + y : 𝓞 F) : F) ≤ house (x : F) + house (y : F) := by
  rw [show ((x + y : 𝓞 F) : F) = (x : F) + (y : F) from map_add (algebraMap (𝓞 F) F) x y]
  unfold house
  rw [map_add]
  exact norm_add_le _ _

theorem house_mul_le3 (x y : 𝓞 F) : house ((x * y : 𝓞 F) : F) ≤ house (x : F) * house (y : F) := by
  rw [show ((x * y : 𝓞 F) : F) = (x : F) * (y : F) from map_mul (algebraMap (𝓞 F) F) x y]
  unfold house
  rw [map_mul]
  exact norm_mul_le _ _

theorem house_neg2 (x : 𝓞 F) : house ((-x : 𝓞 F) : F) = house (x : F) := by
  rw [show ((-x : 𝓞 F) : F) = -(x : F) from map_neg (algebraMap (𝓞 F) F) x]
  unfold house
  rw [map_neg, norm_neg]

def bivariateHouseNorm (p : MvPolynomial (Fin 2) (𝓞 F)) : ℝ :=
  ∑ m ∈ p.support, house ((p.coeff m : 𝓞 F) : F)

theorem bivariate_house_norm_nonneg (p : MvPolynomial (Fin 2) (𝓞 F)) : 0 ≤ bivariateHouseNorm p :=
  Finset.sum_nonneg fun _ _ => house_coe_nonneg _

theorem house_norm_eq_sum_of_support_le (p : MvPolynomial (Fin 2) (𝓞 F)) {s : Finset (Fin 2 →₀ ℕ)} (hs : p.support ⊆ s) :
    bivariateHouseNorm p = ∑ m ∈ s, house ((p.coeff m : 𝓞 F) : F) := by
  unfold bivariateHouseNorm
  refine Finset.sum_subset hs (fun m _ hm => ?_)
  rw [MvPolynomial.mem_support_iff, not_not] at hm
  rw [hm, house_integral_zero]

theorem house_coeff_le_bivariate_house_norm (p : MvPolynomial (Fin 2) (𝓞 F)) (m : Fin 2 →₀ ℕ) :
    house ((p.coeff m : 𝓞 F) : F) ≤ bivariateHouseNorm p := by
  by_cases hm : m ∈ p.support
  · exact Finset.single_le_sum (f := fun m => house ((p.coeff m : 𝓞 F) : F))
      (fun _ _ => house_coe_nonneg _) hm
  · rw [MvPolynomial.mem_support_iff, not_not] at hm
    rw [hm, house_integral_zero]
    exact bivariate_house_norm_nonneg p

theorem bivariate_house_norm_zero : bivariateHouseNorm (0 : MvPolynomial (Fin 2) (𝓞 F)) = 0 := by
  simp [bivariateHouseNorm]

theorem bivariate_house_norm_monomial (m : Fin 2 →₀ ℕ) (c : 𝓞 F) : bivariateHouseNorm (MvPolynomial.monomial m c) = house (c : F) := by
  rw [house_norm_eq_sum_of_support_le _ MvPolynomial.support_monomial_subset, Finset.sum_singleton,
    MvPolynomial.coeff_monomial, if_pos rfl]

theorem bivariate_house_norm_one_le : bivariateHouseNorm (1 : MvPolynomial (Fin 2) (𝓞 F)) ≤ 1 := by
  rw [← MvPolynomial.C_1, MvPolynomial.C_apply, bivariate_house_norm_monomial]
  exact house_one_le

theorem bivariate_house_norm_add_le (p q : MvPolynomial (Fin 2) (𝓞 F)) : bivariateHouseNorm (p + q) ≤ bivariateHouseNorm p + bivariateHouseNorm q := by
  rw [house_norm_eq_sum_of_support_le (p + q) MvPolynomial.support_add,
    house_norm_eq_sum_of_support_le p Finset.subset_union_left, house_norm_eq_sum_of_support_le q Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by rw [MvPolynomial.coeff_add]; exact house_add_le2 _ _

theorem bivariate_house_norm_neg (p : MvPolynomial (Fin 2) (𝓞 F)) : bivariateHouseNorm (-p) = bivariateHouseNorm p := by
  unfold bivariateHouseNorm
  rw [MvPolynomial.support_neg]
  exact Finset.sum_congr rfl fun m _ => by rw [MvPolynomial.coeff_neg, house_neg2]

theorem bivariate_house_norm_sum_le {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin 2) (𝓞 F)) :
    bivariateHouseNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, bivariateHouseNorm (f i) :=
  Finset.le_sum_of_subadditive bivariateHouseNorm bivariate_house_norm_zero.le bivariate_house_norm_add_le s f

theorem bivariate_house_norm_mul_le (p q : MvPolynomial (Fin 2) (𝓞 F)) : bivariateHouseNorm (p * q) ≤ bivariateHouseNorm p * bivariateHouseNorm q := by
  have e : p * q = ∑ a ∈ p.support, ∑ b ∈ q.support,
      MvPolynomial.monomial (a + b) (p.coeff a * q.coeff b) := by
    conv_lhs => rw [p.as_sum, q.as_sum]
    rw [Finset.sum_mul_sum]
    simp only [MvPolynomial.monomial_mul]
  rw [e]
  calc bivariateHouseNorm (∑ a ∈ p.support, ∑ b ∈ q.support, MvPolynomial.monomial (a + b) (p.coeff a * q.coeff b))
      ≤ ∑ a ∈ p.support, bivariateHouseNorm (∑ b ∈ q.support, MvPolynomial.monomial (a + b) (p.coeff a * q.coeff b)) :=
        bivariate_house_norm_sum_le _ _
    _ ≤ ∑ a ∈ p.support, ∑ b ∈ q.support, house ((p.coeff a : 𝓞 F) : F) * house ((q.coeff b : 𝓞 F) : F) := by
        refine Finset.sum_le_sum fun a _ => (bivariate_house_norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
        rw [bivariate_house_norm_monomial]
        exact house_mul_le3 _ _
    _ = bivariateHouseNorm p * bivariateHouseNorm q := by
        unfold bivariateHouseNorm
        rw [Finset.sum_mul_sum]

theorem bivariate_house_norm_prod_le {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin 2) (𝓞 F)) :
    bivariateHouseNorm (∏ i ∈ s, f i) ≤ ∏ i ∈ s, bivariateHouseNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bivariate_house_norm_one_le
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (bivariate_house_norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (bivariate_house_norm_nonneg _))

theorem bivariate_house_norm_units_smul_le (u : ℤˣ) (p : MvPolynomial (Fin 2) (𝓞 F)) : bivariateHouseNorm (u • p) ≤ bivariateHouseNorm p := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact le_of_eq (by rw [one_smul])
  · exact le_of_eq (by rw [Units.neg_smul, one_smul, bivariate_house_norm_neg])

end DimensionEstimates

section OptionEquivalence
variable {F : Type} [Field F] [NumberField F]

theorem bivariate_house_norm_matrix_pow_le {n : Type} [Fintype n] [DecidableEq n]
    (M : Matrix n n (MvPolynomial (Fin 2) (𝓞 F))) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ i j, bivariateHouseNorm (M i j) ≤ B)
    (k : ℕ) (i j : n) : bivariateHouseNorm ((M ^ k) i j) ≤ (Fintype.card n * B) ^ k := by
  induction k generalizing i j with
  | zero =>
    rw [pow_zero, pow_zero, Matrix.one_apply]
    split_ifs
    · exact bivariate_house_norm_one_le
    · rw [bivariate_house_norm_zero]
      exact zero_le_one
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    have hc : 0 ≤ (Fintype.card n : ℝ) * B := mul_nonneg (Nat.cast_nonneg _) hB0
    calc bivariateHouseNorm (∑ l, (M ^ k) i l * M l j) ≤ ∑ l, bivariateHouseNorm ((M ^ k) i l * M l j) := bivariate_house_norm_sum_le _ _
      _ ≤ ∑ _l : n, (Fintype.card n * B) ^ k * B := Finset.sum_le_sum fun l _ =>
          (bivariate_house_norm_mul_le _ _).trans (mul_le_mul (ih i l) (hB l j) (bivariate_house_norm_nonneg _) (pow_nonneg hc _))
      _ = (Fintype.card n * B) ^ (k + 1) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, pow_succ]
          ring

theorem bivariate_house_norm_det_le {n : Type} [Fintype n] [DecidableEq n]
    (M : Matrix n n (MvPolynomial (Fin 2) (𝓞 F))) {B : ℝ} (hB : ∀ i j, bivariateHouseNorm (M i j) ≤ B) :
    bivariateHouseNorm M.det ≤ (Fintype.card n).factorial * B ^ Fintype.card n := by
  rw [Matrix.det_apply]
  calc bivariateHouseNorm (∑ σ : Equiv.Perm n, Equiv.Perm.sign σ • ∏ i, M (σ i) i)
      ≤ ∑ σ : Equiv.Perm n, bivariateHouseNorm (Equiv.Perm.sign σ • ∏ i, M (σ i) i) := bivariate_house_norm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm n, B ^ Fintype.card n := by
        refine Finset.sum_le_sum fun σ _ => (bivariate_house_norm_units_smul_le _ _).trans ?_
        refine (bivariate_house_norm_prod_le _ _).trans ?_
        rw [← Finset.card_univ, ← Finset.prod_const]
        exact Finset.prod_le_prod₀ (fun i _ => bivariate_house_norm_nonneg _) (fun i _ => hB _ _)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]

theorem power_basis_repr_mk_eq_coeff_mod (G : (MvPolynomial (Fin 2) (𝓞 F))[X]) (hG : G.Monic)
    (p : (MvPolynomial (Fin 2) (𝓞 F))[X]) (i : Fin (AdjoinRoot.powerBasis' hG).dim) :
    (AdjoinRoot.powerBasis' hG).basis.repr (AdjoinRoot.mk G p) i = (p %ₘ G).coeff i := by
  show (AdjoinRoot.powerBasisAux' hG).repr (AdjoinRoot.mk G p) i = _
  exact (AdjoinRoot.powerBasisAux'_repr_apply_to_fun hG (AdjoinRoot.mk G p) i).trans
    (by rw [AdjoinRoot.modByMonicHom_mk])

theorem house_norm_coeff_x_pow_mod_le (G : (MvPolynomial (Fin 2) (𝓞 F))[X]) (hG : G.Monic) {k i : ℕ}
    (hk : k ≤ G.natDegree) (hi : i < G.natDegree) :
    bivariateHouseNorm ((X ^ k %ₘ G).coeff i) ≤ 1 + ∑ l ∈ Finset.range (G.natDegree + 1), bivariateHouseNorm (G.coeff l) := by
  have hS : 0 ≤ ∑ l ∈ Finset.range (G.natDegree + 1), bivariateHouseNorm (G.coeff l) :=
    Finset.sum_nonneg fun l _ => bivariate_house_norm_nonneg _
  have hHouseCoeffLe : bivariateHouseNorm ((X ^ k : (MvPolynomial (Fin 2) (𝓞 F))[X]).coeff i) ≤ 1 := by
    rw [Polynomial.coeff_X_pow]
    split_ifs
    · exact bivariate_house_norm_one_le
    · rw [bivariate_house_norm_zero]
      exact zero_le_one
  rcases lt_or_eq_of_le hk with hk | hk
  · rw [(Polynomial.modByMonic_eq_self_iff hG).2 (by
      rw [Polynomial.degree_X_pow, Polynomial.degree_eq_natDegree hG.ne_zero]
      exact_mod_cast hk)]
    linarith
  · have hDegLt : (X ^ k - G).degree < G.degree := by
      have h := Polynomial.degree_sub_lt (p := X ^ k) (q := G)
        (by rw [Polynomial.degree_X_pow, Polynomial.degree_eq_natDegree hG.ne_zero, hk])
        (Polynomial.monic_X_pow k).ne_zero
        (by rw [(Polynomial.monic_X_pow k).leadingCoeff, hG.leadingCoeff])
      exact h.trans_eq (by rw [Polynomial.degree_X_pow, Polynomial.degree_eq_natDegree hG.ne_zero, hk])
    have hModEq : X ^ k %ₘ G = X ^ k - G :=
      (Polynomial.div_modByMonic_unique 1 (X ^ k - G) hG ⟨by ring, hDegLt⟩).2
    rw [hModEq, Polynomial.coeff_sub, sub_eq_add_neg]
    refine (bivariate_house_norm_add_le _ _).trans ?_
    rw [bivariate_house_norm_neg]
    have hCoeffLeSum : bivariateHouseNorm (G.coeff i) ≤ ∑ l ∈ Finset.range (G.natDegree + 1), bivariateHouseNorm (G.coeff l) :=
      Finset.single_le_sum (f := fun l => bivariateHouseNorm (G.coeff l)) (fun l _ => bivariate_house_norm_nonneg _)
        (Finset.mem_range.2 (by omega))
    linarith

theorem house_norm_left_mul_matrix_root_le (G : (MvPolynomial (Fin 2) (𝓞 F))[X]) (hG : G.Monic)
    (i j : Fin (AdjoinRoot.powerBasis' hG).dim) :
    bivariateHouseNorm (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.root G) i j) ≤
      1 + ∑ k ∈ Finset.range (G.natDegree + 1), bivariateHouseNorm (G.coeff k) := by
  have hj : (j : ℕ) + 1 ≤ G.natDegree := j.isLt
  have hi : (i : ℕ) < G.natDegree := i.isLt
  rw [Algebra.leftMulMatrix_eq_repr_mul, PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis'_gen, ← pow_succ',
    ← AdjoinRoot.mk_X, ← map_pow, power_basis_repr_mk_eq_coeff_mod]
  exact house_norm_coeff_x_pow_mod_le G hG hj hi

end OptionEquivalence

section Size

theorem HomogeneousMonicForm.coeff_total_degree_le {R : Type} [CommRing R] {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : HomogeneousMonicForm a N G) (i : ℕ) : (G.coeff i).totalDegree ≤ a * N := by
  by_cases hi : i ≤ N
  · exact ((hG.hom i hi).totalDegree_le).trans (Nat.mul_le_mul_left a (Nat.sub_le N i))
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega), MvPolynomial.totalDegree_zero]
    exact Nat.zero_le _

variable {F : Type} [Field F] [NumberField F]

theorem bivariate_support_card_le_of_total_degree_le (p : MvPolynomial (Fin 2) (𝓞 F)) {D : ℕ} (hp : p.totalDegree ≤ D) :
    p.support.card ≤ (D + 1) ^ 2 := by
  have h : p.support.card ≤ (Finset.range (D + 1) ×ˢ Finset.range (D + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun m => (m 0, m 1)) (by
      intro m hm
      have h1 := (MvPolynomial.le_totalDegree hm).trans hp
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h1
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range]
      omega) (by
      intro m _ m' _ h
      obtain ⟨h0, h1⟩ := Prod.mk.inj h
      ext i
      fin_cases i
      exacts [h0, h1])
  rw [Finset.card_product, Finset.card_range, sq] at *
  exact h

theorem le_exp_of_log_max_le {x L : ℝ} (h : Real.log (max 1 x) ≤ L) : x ≤ Real.exp L :=
  (le_max_right 1 x).trans ((Real.log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one (le_max_left 1 x))).1 h)

theorem bivariate_house_norm_le_of_log_bound (p : MvPolynomial (Fin 2) (𝓞 F)) {D : ℕ} {L : ℝ} (hp : p.totalDegree ≤ D)
    (hL : ∀ m, Real.log (max 1 (house ((p.coeff m : 𝓞 F) : F))) ≤ L) :
    bivariateHouseNorm p ≤ ((D + 1) ^ 2 : ℕ) * Real.exp L := by
  unfold bivariateHouseNorm
  calc ∑ m ∈ p.support, house ((p.coeff m : 𝓞 F) : F) ≤ ∑ _m ∈ p.support, Real.exp L :=
        Finset.sum_le_sum fun m _ => le_exp_of_log_max_le (hL m)
    _ = p.support.card * Real.exp L := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast bivariate_support_card_le_of_total_degree_le p hp)
        (Real.exp_pos L).le

end Size

theorem bound_le_aux (N : ℕ) {s E B : ℝ} (hs : 1 ≤ s) (hE : 1 ≤ E) (hB0 : 0 ≤ B)
    (hB : B ≤ 1 + (N + 1) * (s * E)) :
    ∑ k ∈ Finset.range (N + 1), s * E * (N * B) ^ k ≤ ((N + 1) * (N + 2) * s * E) ^ (N + 1) := by
  have hOneLeSE : 1 ≤ s * E := one_le_mul_of_one_le_of_one_le hs hE
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hc1 : (1 : ℝ) ≤ (N + 1) * (N + 2) := by nlinarith
  have hOneLeProd : 1 ≤ (N + 1) * (N + 2) * s * E := by
    rw [show ((N : ℝ) + 1) * (N + 2) * s * E = ((N + 1) * (N + 2)) * (s * E) by ring]
    exact one_le_mul_of_one_le_of_one_le hc1 hOneLeSE
  have hNB : N * B ≤ (N + 1) * (N + 2) * s * E := by
    have h1 : N * B ≤ N * (1 + (N + 1) * (s * E)) := mul_le_mul_of_nonneg_left hB hN
    have h2 : 2 * ((N : ℝ) + 1) * 1 ≤ 2 * ((N : ℝ) + 1) * (s * E) :=
      mul_le_mul_of_nonneg_left hOneLeSE (by linarith)
    nlinarith
  have hPowLe : ∀ k ∈ Finset.range (N + 1),
      s * E * (N * B) ^ k ≤ s * E * ((N + 1) * (N + 2) * s * E) ^ N := by
    intro k hk
    have hk' : k ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    calc (N * B) ^ k ≤ ((N + 1) * (N + 2) * s * E) ^ k := pow_le_pow_left₀ (mul_nonneg hN hB0) hNB k
      _ ≤ _ := pow_le_pow_right₀ hOneLeProd hk'
  calc _ ≤ ∑ _k ∈ Finset.range (N + 1), s * E * ((N + 1) * (N + 2) * s * E) ^ N := Finset.sum_le_sum hPowLe
    _ = (N + 1) * (s * E) * ((N + 1) * (N + 2) * s * E) ^ N := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ ((N + 1) * (N + 2) * s * E) * ((N + 1) * (N + 2) * s * E) ^ N := by
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by linarith) _)
        nlinarith
    _ = _ := by ring

theorem log_max_le_of_le_exp_pow {x L : ℝ} (K e : ℕ) (hK : 1 ≤ K) (hL : 0 ≤ L) (hx : x ≤ K * Real.exp L ^ e) :
    Real.log (max 1 x) ≤ ((K + e : ℕ) : ℝ) * (1 + L) := by
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hE : 1 ≤ Real.exp L ^ e := one_le_pow₀ (Real.one_le_exp hL)
  have h1 : max 1 x ≤ K * Real.exp L ^ e := max_le (one_le_mul_of_one_le_of_one_le hK1 hE) hx
  have h2 : Real.log (max 1 x) ≤ Real.log K + e * L := by
    calc Real.log (max 1 x) ≤ Real.log (K * Real.exp L ^ e) :=
          Real.log_le_log (lt_max_of_lt_left one_pos) h1
      _ = Real.log K + e * L := by
          rw [Real.log_mul (lt_of_lt_of_le one_pos hK1).ne' (by positivity), Real.log_pow, Real.log_exp]
  have h3 : Real.log K ≤ K - 1 := Real.log_le_sub_one_of_pos (lt_of_lt_of_le one_pos hK1)
  have h4 : 0 ≤ (K : ℝ) * L := mul_nonneg (Nat.cast_nonneg K) hL
  have h5 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  push_cast
  nlinarith

def quadBound (a N _d : ℕ) : ℕ :=
  N.factorial * ((N + 1) * (N + 2) * (a * N + 1) ^ 2) ^ (N * (N + 1)) + N * (N + 1)

theorem norm_coeff_bound_holds : NormCoeffBoundStatement quadBound := by
  intro a N d F _ _ _ G H L hL hG hHN hGHyp hHHyp hHL m
  have hGMonic : G.Monic := hG.monic
  have hGDeg : G.natDegree = N := hG.deg
  have hs1 : (1 : ℝ) ≤ ((a * N + 1) ^ 2 : ℕ) := by exact_mod_cast Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hOneLeExp : 1 ≤ Real.exp L := Real.one_le_exp hL
  have hGCoeffBound : ∀ k, bivariateHouseNorm (G.coeff k) ≤ ((a * N + 1) ^ 2 : ℕ) * Real.exp L := fun k =>
    bivariate_house_norm_le_of_log_bound _ (hG.coeff_total_degree_le k) (hHHyp k)
  have hHCoeffBound : ∀ k, bivariateHouseNorm (H.coeff k) ≤ ((a * N + 1) ^ 2 : ℕ) * Real.exp L := fun k =>
    bivariate_house_norm_le_of_log_bound _ (hGHyp k) (hHL k)
  obtain ⟨B, hBDef⟩ : ∃ B : ℝ, B = 1 + ∑ k ∈ Finset.range (N + 1), bivariateHouseNorm (G.coeff k) := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by
    rw [hBDef]
    exact add_nonneg zero_le_one (Finset.sum_nonneg fun k _ => bivariate_house_norm_nonneg _)
  have hBLe : B ≤ 1 + (N + 1) * (((a * N + 1) ^ 2 : ℕ) * Real.exp L) := by
    have h := Finset.sum_le_sum (s := Finset.range (N + 1)) (fun k _ => hGCoeffBound k)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
    push_cast at h ⊢
    rw [hBDef]
    linarith
  have hM : ∀ i j, bivariateHouseNorm
      (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hGMonic).basis (AdjoinRoot.root G) i j) ≤ B := by
    intro i j
    rw [hBDef, ← hGDeg]
    exact house_norm_left_mul_matrix_root_le G hGMonic i j
  have hcard : Fintype.card (Fin (AdjoinRoot.powerBasis' hGMonic).dim) = N := by
    rw [Fintype.card_fin, AdjoinRoot.powerBasis'_dim, hGDeg]
  have hP : ∀ i j, bivariateHouseNorm
      (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hGMonic).basis (AdjoinRoot.mk G H) i j) ≤
      ∑ k ∈ Finset.range (N + 1), ((a * N + 1) ^ 2 : ℕ) * Real.exp L * (N * B) ^ k := by
    intro i j
    rw [← AdjoinRoot.aeval_eq, ← Polynomial.aeval_algHom_apply,
      Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hHN), Matrix.sum_apply]
    refine (bivariate_house_norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [Matrix.smul_apply, smul_eq_mul]
    refine (bivariate_house_norm_mul_le _ _).trans (mul_le_mul (hHCoeffBound k) ?_ (bivariate_house_norm_nonneg _) (by positivity))
    have h := bivariate_house_norm_matrix_pow_le _ hB0 hM k i j
    rwa [hcard] at h
  have hResultantBound : bivariateHouseNorm (resultantNorm G H) ≤ N.factorial *
      (∑ k ∈ Finset.range (N + 1), ((a * N + 1) ^ 2 : ℕ) * Real.exp L * (N * B) ^ k) ^ N := by
    have h := bivariate_house_norm_det_le _ hP
    rw [hcard, ← Algebra.norm_eq_matrix_det] at h
    exact h
  have hsum := bound_le_aux N hs1 hOneLeExp hB0 hBLe
  have hK : 1 ≤ N.factorial * ((N + 1) * (N + 2) * (a * N + 1) ^ 2) ^ (N * (N + 1)) :=
    Nat.succ_le_of_lt (by positivity)
  refine log_max_le_of_le_exp_pow _ (N * (N + 1)) hK hL ?_
  calc house (((resultantNorm G H).coeff m : 𝓞 F) : F) ≤ bivariateHouseNorm (resultantNorm G H) := house_coeff_le_bivariate_house_norm _ m
    _ ≤ N.factorial *
        (∑ k ∈ Finset.range (N + 1), ((a * N + 1) ^ 2 : ℕ) * Real.exp L * (N * B) ^ k) ^ N := hResultantBound
    _ ≤ N.factorial * (((N + 1) * (N + 2) * ((a * N + 1) ^ 2 : ℕ) * Real.exp L) ^ (N + 1)) ^ N := by
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ hsum N) (Nat.cast_nonneg _)
        exact Finset.sum_nonneg fun k _ =>
          mul_nonneg (by positivity) (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) hB0) _)
    _ = _ := by
        have hq : ((N : ℝ) + 1) * (N + 2) * ((a * N + 1) ^ 2 : ℕ) * Real.exp L =
            (((N + 1) * (N + 2) * (a * N + 1) ^ 2 : ℕ) : ℝ) * Real.exp L := by
          push_cast
          ring
        rw [← pow_mul', hq, mul_pow, ← mul_assoc]
        congr 1
        norm_cast

end ArithmeticCore.D
