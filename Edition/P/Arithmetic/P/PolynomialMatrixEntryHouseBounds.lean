/- Reading edition
Combines coefficient house estimates for products and derivatives with degree bounds after
dehomogenization to obtain logarithmic bounds for entries of two polynomial matrices.
-/

import P.Arithmetic.F.FactorizationDetectionMatrices

noncomputable section
namespace ArithmeticCore.D
open Polynomial NumberField

variable {F : Type} [Field F] [NumberField F]

private theorem house_int_nonneg (x : 𝓞 F) : 0 ≤ house (x : F) := by
  unfold house
  exact norm_nonneg _

private theorem house_int_zero : house ((0 : 𝓞 F) : F) = 0 := by
  rw [show ((0 : 𝓞 F) : F) = 0 from map_zero (algebraMap (𝓞 F) F)]
  unfold house
  simp

private theorem house_int_one_le : house ((1 : 𝓞 F) : F) ≤ 1 := by
  rw [show ((1 : 𝓞 F) : F) = 1 from map_one (algebraMap (𝓞 F) F)]
  unfold house
  rw [map_one]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun i => ?_)
  simp

private theorem house_int_add_le (x y : 𝓞 F) : house ((x + y : 𝓞 F) : F) ≤ house (x : F) + house (y : F) := by
  rw [show ((x + y : 𝓞 F) : F) = (x : F) + (y : F) from map_add (algebraMap (𝓞 F) F) x y]
  unfold house
  rw [map_add]
  exact norm_add_le _ _

private theorem house_int_mul_le (x y : 𝓞 F) : house ((x * y : 𝓞 F) : F) ≤ house (x : F) * house (y : F) := by
  rw [show ((x * y : 𝓞 F) : F) = (x : F) * (y : F) from map_mul (algebraMap (𝓞 F) F) x y]
  unfold house
  rw [map_mul]
  exact norm_mul_le _ _

private theorem house_int_neg (x : 𝓞 F) : house ((-x : 𝓞 F) : F) = house (x : F) := by
  rw [show ((-x : 𝓞 F) : F) = -(x : F) from map_neg (algebraMap (𝓞 F) F) x]
  unfold house
  rw [map_neg, norm_neg]

private theorem house_int_sum_le {ι : Type} (s : Finset ι) (f : ι → 𝓞 F) :
    house (((∑ i ∈ s, f i : 𝓞 F)) : F) ≤ ∑ i ∈ s, house ((f i : 𝓞 F) : F) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; rw [house_int_zero]
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact (house_int_add_le _ _).trans (by linarith)

private theorem house_int_nsmul_le (n : ℕ) (x : 𝓞 F) : house (((n • x : 𝓞 F)) : F) ≤ n * house (x : F) := by
  induction n with
  | zero => rw [zero_nsmul, house_int_zero]; simp
  | succ n ih =>
    rw [succ_nsmul]
    refine (house_int_add_le _ _).trans ?_
    rw [Nat.cast_succ]
    linarith

def coeffHouseBound (P : (𝓞 F)[X][X]) (B : ℝ) : Prop := ∀ e : ℕ × ℕ, house ((bivariateCoeff2 P e : 𝓞 F) : F) ≤ B

theorem coeffHouseBound.mono {P : (𝓞 F)[X][X]} {B B' : ℝ} (h : coeffHouseBound P B) (hB : B ≤ B') : coeffHouseBound P B' :=
  fun e => (h e).trans hB

theorem coeffHouseBound.nonneg2 {P : (𝓞 F)[X][X]} {B : ℝ} (h : coeffHouseBound P B) : 0 ≤ B :=
  (house_int_nonneg _).trans (h (0, 0))

theorem coeffHouseBound.add {P Q : (𝓞 F)[X][X]} {B C : ℝ} (hP : coeffHouseBound P B) (hQ : coeffHouseBound Q C) :
    coeffHouseBound (P + Q) (B + C) := fun e => by
  unfold bivariateCoeff2
  rw [Polynomial.coeff_add, Polynomial.coeff_add]
  exact (house_int_add_le _ _).trans (add_le_add (hP e) (hQ e))

theorem coeffHouseBound.neg2 {P : (𝓞 F)[X][X]} {B : ℝ} (hP : coeffHouseBound P B) : coeffHouseBound (-P) B := fun e => by
  unfold bivariateCoeff2
  rw [Polynomial.coeff_neg, Polynomial.coeff_neg, house_int_neg]
  exact hP e

theorem coeffHouseBound.sub2 {P Q : (𝓞 F)[X][X]} {B C : ℝ} (hP : coeffHouseBound P B) (hQ : coeffHouseBound Q C) :
    coeffHouseBound (P - Q) (B + C) := by
  rw [sub_eq_add_neg]
  exact hP.add hQ.neg2

private theorem antidiagonal_indicator_sum_le (i A : ℕ) :
    ∑ x ∈ Finset.HasAntidiagonal.antidiagonal i, (if x.1 ≤ A then (1 : ℝ) else 0) ≤ A + 1 := by
  rw [Finset.sum_boole]
  have h : ((Finset.HasAntidiagonal.antidiagonal i).filter (fun x => x.1 ≤ A)).card ≤ (Finset.range (A + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun x => x.1) ?_ ?_
    · intro x hx
      simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_range] at hx ⊢
      omega
    · intro x hx y hy hxy
      simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.HasAntidiagonal.mem_antidiagonal] at hx hy
      exact Prod.ext hxy (by simp only at hxy; omega)
  rw [Finset.card_range] at h
  exact_mod_cast h

private theorem antidiagonal_indicator_sum_nonneg (i A : ℕ) :
    0 ≤ ∑ x ∈ Finset.HasAntidiagonal.antidiagonal i, (if x.1 ≤ A then (1 : ℝ) else 0) :=
  Finset.sum_nonneg fun x _ => by split_ifs <;> norm_num

theorem coeffHouseBound.mul {P Q : (𝓞 F)[X][X]} {A T : ℕ} {B C : ℝ} (hMeasurable2 : bidegreeAtMost A T P) (hP : coeffHouseBound P B)
    (hQ : coeffHouseBound Q C) : coeffHouseBound (P * Q) ((A + 1) * (T + 1) * (B * C)) := by
  rintro ⟨i, j⟩
  have hB := hP.nonneg2
  have hC := hQ.nonneg2
  have hAntidiagonalPair : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal i, ∀ y ∈ Finset.HasAntidiagonal.antidiagonal j,
      house ((((P.coeff x.1).coeff y.1 * (Q.coeff x.2).coeff y.2 : 𝓞 F)) : F) ≤
        (if x.1 ≤ A then (1 : ℝ) else 0) * (if y.1 ≤ T then (1 : ℝ) else 0) * (B * C) := by
    intro x _ y _
    by_cases hx : x.1 ≤ A
    · by_cases hy : y.1 ≤ T
      · rw [if_pos hx, if_pos hy, one_mul, one_mul]
        exact (house_int_mul_le _ _).trans
          (mul_le_mul (hP (x.1, y.1)) (hQ (x.2, y.2)) (house_int_nonneg _) hB)
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hMeasurable2.2 x.1) (not_le.1 hy)), zero_mul,
          house_int_zero, if_neg hy]
        simp
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hMeasurable2.1 (not_le.1 hx)), Polynomial.coeff_zero,
        zero_mul, house_int_zero, if_neg hx]
      simp
  unfold bivariateCoeff2
  simp only [Polynomial.coeff_mul, Polynomial.finsetSum_coeff]
  calc _ ≤ ∑ x ∈ Finset.HasAntidiagonal.antidiagonal i, ∑ y ∈ Finset.HasAntidiagonal.antidiagonal j,
        house ((((P.coeff x.1).coeff y.1 * (Q.coeff x.2).coeff y.2 : 𝓞 F)) : F) :=
        (house_int_sum_le _ _).trans (Finset.sum_le_sum fun x _ => house_int_sum_le _ _)
    _ ≤ ∑ x ∈ Finset.HasAntidiagonal.antidiagonal i, ∑ y ∈ Finset.HasAntidiagonal.antidiagonal j,
        (if x.1 ≤ A then (1 : ℝ) else 0) * (if y.1 ≤ T then (1 : ℝ) else 0) * (B * C) :=
        Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => hAntidiagonalPair x hx y hy
    _ = (∑ x ∈ Finset.HasAntidiagonal.antidiagonal i, (if x.1 ≤ A then (1 : ℝ) else 0)) *
        (∑ y ∈ Finset.HasAntidiagonal.antidiagonal j, (if y.1 ≤ T then (1 : ℝ) else 0)) * (B * C) := by
        rw [Finset.sum_mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ => by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul (mul_le_mul (antidiagonal_indicator_sum_le i A) (antidiagonal_indicator_sum_le j T)
          (antidiagonal_indicator_sum_nonneg j T) (by positivity)) le_rfl (mul_nonneg hB hC) (by positivity)

theorem coeff_inner_derivative4 {R : Type} [CommRing R] (u : R[X][X]) (i : ℕ) : (innerDerivative2 u).coeff i = derivative (u.coeff i) := by
  classical
  simp only [innerDerivative2, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq',
    Finset.sum_ite_eq, Polynomial.mem_support_iff]
  split_ifs with h
  · rfl
  · push_neg at h
    rw [h, derivative_zero]

theorem coeffHouseBound.derivative2 {P : (𝓞 F)[X][X]} {A T : ℕ} {B : ℝ} (hMeasurable2 : bidegreeAtMost A T P) (hP : coeffHouseBound P B) :
    coeffHouseBound (Polynomial.derivative P) (A * B) := by
  rintro ⟨i, j⟩
  have hB := hP.nonneg2
  unfold bivariateCoeff2
  simp only
  rw [Polynomial.coeff_derivative]
  by_cases hi : i + 1 ≤ A
  · rw [show P.coeff (i + 1) * ((i : (𝓞 F)[X]) + 1) = (i + 1) • P.coeff (i + 1) by
      rw [nsmul_eq_mul]; push_cast; ring, Polynomial.coeff_smul]
    exact (house_int_nsmul_le _ _).trans
      (mul_le_mul (by exact_mod_cast hi) (hP (i + 1, j)) (house_int_nonneg _) (Nat.cast_nonneg _))
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hMeasurable2.1 (by omega)), zero_mul,
      Polynomial.coeff_zero, house_int_zero]
    exact mul_nonneg (Nat.cast_nonneg _) hB

theorem coeffHouseBound.innerDerivative2 {P : (𝓞 F)[X][X]} {A T : ℕ} {B : ℝ} (hMeasurable2 : bidegreeAtMost A T P) (hP : coeffHouseBound P B) :
    coeffHouseBound (innerDerivative2 P) (T * B) := by
  rintro ⟨i, j⟩
  have hB := hP.nonneg2
  unfold bivariateCoeff2
  simp only
  rw [coeff_inner_derivative4, Polynomial.coeff_derivative]
  by_cases hj : j + 1 ≤ T
  · rw [show (P.coeff i).coeff (j + 1) * ((j : 𝓞 F) + 1) = (j + 1) • (P.coeff i).coeff (j + 1) by
      rw [nsmul_eq_mul]; push_cast; ring]
    exact (house_int_nsmul_le _ _).trans
      (mul_le_mul (by exact_mod_cast hj) (hP (i, j + 1)) (house_int_nonneg _) (Nat.cast_nonneg _))
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hMeasurable2.2 i) (by omega)), zero_mul,
      house_int_zero]
    exact mul_nonneg (Nat.cast_nonneg _) hB

section Box
variable {R : Type} [CommRing R]

theorem bidegreeAtMost.mono {A T A' T' : ℕ} {u : R[X][X]} (h : bidegreeAtMost A T u) (hA : A ≤ A') (hT : T ≤ T') :
    bidegreeAtMost A' T' u :=
  ⟨h.1.trans hA, fun i => (h.2 i).trans hT⟩

theorem bidegreeAtMost.derivative2 {A T : ℕ} {u : R[X][X]} (h : bidegreeAtMost A T u) : bidegreeAtMost A T (Polynomial.derivative u) := by
  refine ⟨(Polynomial.natDegree_derivative_le u).trans (by have := h.1; omega), fun i => ?_⟩
  rw [Polynomial.coeff_derivative, show u.coeff (i + 1) * ((i : R[X]) + 1) = (i + 1) • u.coeff (i + 1) by
    rw [nsmul_eq_mul]; push_cast; ring]
  exact (Polynomial.natDegree_smul_le _ _).trans (h.2 _)

theorem bidegreeAtMost.innerDerivative2 {A T : ℕ} {u : R[X][X]} (h : bidegreeAtMost A T u) : bidegreeAtMost A T (innerDerivative2 u) := by
  refine ⟨Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i hi => ?_, fun i => ?_⟩
  · rw [coeff_inner_derivative4, Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h.1 (by exact_mod_cast hi)),
      Polynomial.derivative_zero]
  · rw [coeff_inner_derivative4]
    exact (Polynomial.natDegree_derivative_le _).trans (by have := h.2 i; omega)

theorem bidegree_monomial (e : ℕ × ℕ) : bidegreeAtMost e.1 e.2 (bivariateMonomial2 e : R[X][X]) := by
  refine ⟨Polynomial.natDegree_monomial_le _, fun i => ?_⟩
  simp only [bivariateMonomial2, Polynomial.coeff_monomial]
  split_ifs
  · exact Polynomial.natDegree_monomial_le _
  · simp

theorem box_index_bounds {A T : ℕ} (k : Fin ((A + 1) * (T + 1))) : (bidegreeIndex A T k).1 ≤ A ∧ (bidegreeIndex A T k).2 ≤ T :=
  ⟨Nat.lt_succ_iff.1 (finProdFinEquiv.symm k).1.isLt, Nat.lt_succ_iff.1 (finProdFinEquiv.symm k).2.isLt⟩

theorem dehomogenized_coeff_eq_sum (G : (MvPolynomial (Fin 2) R)[X]) (i j : ℕ) :
    bivariateCoeff2 (dehomogenizeCoefficients G) (i, j) = ∑ m ∈ (G.coeff i).support, if j = m 1 then (G.coeff i).coeff m else 0 := by
  simp only [bivariateCoeff2, dehomogenizeCoefficients, Polynomial.coeff_map]
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq',
    Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [Fin.prod_univ_two, Polynomial.coeff_C_mul_X_pow, Polynomial.algebraMap_eq]

theorem HomogeneousMonicForm.conductorExponent_eq {a N i : ℕ} {G : (MvPolynomial (Fin 2) R)[X]} (hG : HomogeneousMonicForm a N G) {m : Fin 2 →₀ ℕ}
    (hm : m ∈ (G.coeff i).support) : i ≤ N ∧ m 0 + m 1 = a * (N - i) := by
  by_cases hi : i ≤ N
  · refine ⟨hi, ?_⟩
    have h1 := hG.hom i hi (MvPolynomial.mem_support_iff.1 hm)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at h1
    simpa [Fin.sum_univ_two] using h1
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)] at hm
    simp at hm

theorem HomogeneousMonicForm.dehomogenized_bidegree {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]} (hG : HomogeneousMonicForm a N G) :
    bidegreeAtMost N (a * N) (dehomogenizeCoefficients G) := by
  refine ⟨(Polynomial.natDegree_map_le).trans hG.deg.le, fun i => ?_⟩
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun j hj => ?_
  have := dehomogenized_coeff_eq_sum G i j
  simp only [bivariateCoeff2] at this
  rw [this]
  refine Finset.sum_eq_zero fun m hm => if_neg fun hjm => ?_
  obtain ⟨-, h⟩ := hG.conductorExponent_eq hm
  have : a * (N - i) ≤ a * N := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have : (a * N : ℕ) < j := by exact_mod_cast hj
  omega

end Box

theorem coeff_house_bound_monomial (e : ℕ × ℕ) : coeffHouseBound (bivariateMonomial2 e : (𝓞 F)[X][X]) 1 := by
  rintro ⟨i, j⟩
  simp only [bivariateCoeff2, bivariateMonomial2, Polynomial.coeff_monomial]
  by_cases h1 : e.1 = i
  · rw [if_pos h1, Polynomial.coeff_monomial]
    split_ifs
    · exact house_int_one_le
    · rw [house_int_zero]
      norm_num
  · rw [if_neg h1, Polynomial.coeff_zero, house_int_zero]
    norm_num

theorem HomogeneousMonicForm.dehomogenized_coeff_house_bound {a N : ℕ} {G : (MvPolynomial (Fin 2) (𝓞 F))[X]} {Λ : ℝ} (hG : HomogeneousMonicForm a N G)
    (hΛ : ∀ i m, Real.log (max 1 (house (((G.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) :
    coeffHouseBound (dehomogenizeCoefficients G) (Real.exp Λ) := by
  classical
  rintro ⟨i, j⟩
  rw [dehomogenized_coeff_eq_sum]
  refine (house_int_sum_le _ _).trans ?_
  have hle : ∀ m, house ((((G.coeff i).coeff m : 𝓞 F)) : F) ≤ Real.exp Λ := fun m =>
    (le_max_right _ _).trans
      ((Real.log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one (le_max_left _ _))).1 (hΛ i m))
  have hcard : ((G.coeff i).support.filter (fun m => j = m 1)).card ≤ 1 := by
    refine Finset.card_le_one.2 fun m hm m' hm' => ?_
    rw [Finset.mem_filter] at hm hm'
    have h1 := (hG.conductorExponent_eq hm.1).2
    have h2 := (hG.conductorExponent_eq hm'.1).2
    have h3 := hm.2
    have h4 := hm'.2
    ext k
    fin_cases k
    · simp only [Fin.zero_eta, Fin.isValue]
      omega
    · simp only [Fin.mk_one, Fin.isValue]
      omega
  calc ∑ m ∈ (G.coeff i).support, house (((if j = m 1 then (G.coeff i).coeff m else 0 : 𝓞 F)) : F)
      = ∑ m ∈ (G.coeff i).support.filter (fun m => j = m 1), house ((((G.coeff i).coeff m : 𝓞 F)) : F) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun m _ => ?_
        split_ifs
        · rfl
        · exact house_int_zero
    _ ≤ ∑ _m ∈ (G.coeff i).support.filter (fun m => j = m 1), Real.exp Λ := Finset.sum_le_sum fun m _ => hle m
    _ = ((G.coeff i).support.filter (fun m => j = m 1)).card * Real.exp Λ := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 1 * Real.exp Λ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Real.exp_pos _).le
    _ = Real.exp Λ := one_mul _

private theorem quadratic_entry_bound_le {n m B K : ℝ} (hn : 0 ≤ n) (hm : 0 ≤ m) (hK : K = 64 * (n + 1) ^ 6 * (m + 1) ^ 4) :
    4 * ((n + 1) * (m + 1)) ^ 2 * n ^ 2 * m * B ^ 2 ≤ K * B ^ 2 := by
  have hx : 1 ≤ n + 1 := by linarith
  have hy : 1 ≤ m + 1 := by linarith
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg B)
  calc 4 * ((n + 1) * (m + 1)) ^ 2 * n ^ 2 * m ≤ 4 * ((n + 1) * (m + 1)) ^ 2 * (n + 1) ^ 2 * (m + 1) := by
        gcongr <;> linarith
    _ = 4 * ((n + 1) ^ 4 * (m + 1) ^ 3) := by ring
    _ ≤ 64 * ((n + 1) ^ 6 * (m + 1) ^ 4) :=
        mul_le_mul (by norm_num) (mul_le_mul (pow_le_pow_right₀ hx (by norm_num))
          (pow_le_pow_right₀ hy (by norm_num)) (by positivity) (by positivity)) (by positivity) (by norm_num)
    _ = K := by rw [hK]; ring

private theorem linear_entry_bound_le {n m B K : ℝ} (hn : 0 ≤ n) (hm : 0 ≤ m) (hB : 1 ≤ B)
    (hK : K = 64 * (n + 1) ^ 6 * (m + 1) ^ 4) : (n + 1) * (m + 1) * ((n + 1) * B) ≤ K * B ^ 2 := by
  have hx : 1 ≤ n + 1 := by linarith
  have hy : 1 ≤ m + 1 := by linarith
  calc (n + 1) * (m + 1) * ((n + 1) * B) = (n + 1) ^ 2 * (m + 1) * B := by ring
    _ ≤ 64 * (n + 1) ^ 6 * (m + 1) ^ 4 * B ^ 2 := by
        have h1 : (n + 1) ^ 2 ≤ (n + 1) ^ 6 := pow_le_pow_right₀ hx (by norm_num)
        have h2 : m + 1 ≤ (m + 1) ^ 4 := by
          calc m + 1 = (m + 1) ^ 1 := (pow_one _).symm
            _ ≤ (m + 1) ^ 4 := pow_le_pow_right₀ hy (by norm_num)
        have h3 : B ≤ B ^ 2 := by nlinarith
        have h4 : (n + 1) ^ 2 * (m + 1) * B ≤ (n + 1) ^ 6 * (m + 1) ^ 4 * B ^ 2 :=
          mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3 (by linarith) (by positivity)
        nlinarith [h4, show (0 : ℝ) ≤ (n + 1) ^ 6 * (m + 1) ^ 4 * B ^ 2 by positivity]
    _ = K * B ^ 2 := by rw [hK]

private theorem log_max_le_of_exp_sq_bound {h K Λ : ℝ} (hK : 1 ≤ K) (hΛ : 0 ≤ Λ) (hh : h ≤ K * Real.exp Λ ^ 2) :
    Real.log (max 1 h) ≤ 2 * Λ + Real.log K := by
  have hE : 1 ≤ Real.exp Λ ^ 2 := one_le_pow₀ (Real.one_le_exp hΛ)
  have h1 : 1 ≤ K * Real.exp Λ ^ 2 := one_le_mul_of_one_le_of_one_le hK hE
  calc Real.log (max 1 h) ≤ Real.log (K * Real.exp Λ ^ 2) :=
        Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (max_le h1 hh)
    _ = 2 * Λ + Real.log K := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp]
        push_cast
        ring

theorem matrix_entry_log_house_bounds : matrixEntryHeightBounds := by
  intro a N F _ _ inputData Λ hΛ hG hInputBound
  have hB : 1 ≤ Real.exp Λ := Real.one_le_exp hΛ
  have hK1 : (1 : ℝ) ≤ (sexticBound a N : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (by unfold sexticBound; positivity)
  have hK : (sexticBound a N : ℝ) = 64 * ((N : ℝ) + 1) ^ 6 * (((a * N : ℕ) : ℝ) + 1) ^ 4 := by
    unfold sexticBound
    push_cast
    ring
  have hn : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hm : (0 : ℝ) ≤ ((a * N : ℕ) : ℝ) := Nat.cast_nonneg _
  have hnn : (N : ℝ) ≤ N + 1 := by linarith
  have hMeasurable2 : bidegreeAtMost N (a * N) (dehomogenizeCoefficients inputData) := hG.dehomogenized_bidegree
  have hExpBound : coeffHouseBound (dehomogenizeCoefficients inputData) (Real.exp Λ) := hG.dehomogenized_coeff_house_bound hInputBound
  have hFirstComponent := hMeasurable2.derivative2
  have hg := hExpBound.derivative2 hMeasurable2
  have hSecondComponent := hMeasurable2.innerDerivative2
  have ht := hExpBound.innerDerivative2 hMeasurable2
  have hPolyBound6 : ∀ A k, A ≤ N → bidegreeAtMost N (a * N) (bivariateMonomial2 (bidegreeIndex A (a * N) k) : (𝓞 F)[X][X]) := fun A k hA =>
    (bidegree_monomial _).mono ((box_index_bounds k).1.trans hA) (box_index_bounds k).2
  have hProductLe : (N + 1 : ℝ) * (((a * N : ℕ) : ℝ) + 1) * ((N + 1) * Real.exp Λ) ≤
      (sexticBound a N : ℝ) * Real.exp Λ ^ 2 := linear_entry_bound_le hn hm hB hK
  have hScaledProductLe : ∀ c : ℝ, 0 ≤ c → c ≤ N + 1 →
      (N + 1 : ℝ) * (((a * N : ℕ) : ℝ) + 1) * (c * Real.exp Λ) ≤ (sexticBound a N : ℝ) * Real.exp Λ ^ 2 :=
    fun c hc0 hc => le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc (by linarith))
      (by positivity)) hProductLe
  have hR : ∀ k, coeffHouseBound (derivationNumerator (dehomogenizeCoefficients inputData) (bivariateMonomial2 (bidegreeIndex (N - 1) (a * N) k)))
      ((sexticBound a N : ℝ) * Real.exp Λ ^ 2) := by
    intro k
    have hu := coeff_house_bound_monomial (F := F) (bidegreeIndex (N - 1) (a * N) k)
    have hk := hPolyBound6 (N - 1) k (Nat.sub_le _ _)
    have h1 : coeffHouseBound (curveDerivation (dehomogenizeCoefficients inputData) (bivariateMonomial2 (bidegreeIndex (N - 1) (a * N) k))) _ :=
      (coeffHouseBound.mul hFirstComponent hg (hu.innerDerivative2 hk)).sub2 (coeffHouseBound.mul hSecondComponent ht (hu.derivative2 hk))
    have h2 : coeffHouseBound (curveDerivation (dehomogenizeCoefficients inputData) (derivative (dehomogenizeCoefficients inputData))) _ :=
      (coeffHouseBound.mul hFirstComponent hg (hg.innerDerivative2 hFirstComponent)).sub2 (coeffHouseBound.mul hSecondComponent ht (hg.derivative2 hFirstComponent))
    exact ((coeffHouseBound.mul hFirstComponent hg h1).sub2 (coeffHouseBound.mul hk hu h2)).mono
      ((le_of_eq (by ring)).trans (quadratic_entry_bound_le hn hm hK))
  refine ⟨fun o c => log_max_le_of_exp_sq_bound hK1 hΛ ?_, fun o c => log_max_le_of_exp_sq_bound hK1 hΛ ?_⟩
  · induction c using Fin.addCases with
    | left hAdmissible4 =>
      simp only [differentialMatrix, Fin.addCases_left]
      exact hR hAdmissible4 _
    | right card_fin_fun_le_pow_self =>
      simp only [differentialMatrix, Fin.addCases_right]
      exact (coeffHouseBound.mul hMeasurable2 hExpBound (coeff_house_bound_monomial _)).neg2.mono
        ((le_of_eq (by ring)).trans (hScaledProductLe 1 zero_le_one (by linarith))) _
  · induction c using Fin.addCases with
    | left hcLe2 =>
      simp only [syzygyMatrix, Fin.addCases_left]
      exact (coeffHouseBound.mul (hPolyBound6 (N - 1) hcLe2 (Nat.sub_le _ _)) (coeff_house_bound_monomial _) hExpBound).mono
        ((le_of_eq (by ring)).trans (hScaledProductLe 1 zero_le_one (by linarith))) _
    | right hChainY2 =>
      simp only [syzygyMatrix, Fin.addCases_right]
      exact (coeffHouseBound.mul (hPolyBound6 (N - 1) hChainY2 (Nat.sub_le _ _)) (coeff_house_bound_monomial _) hg).mono
        ((le_of_eq (by ring)).trans (hScaledProductLe N hn hnn)) _

end ArithmeticCore.D
