/- Reading edition
Constructs a bounded frame from a polynomial relation by choosing an irreducible
homogeneous factor and coordinates whose top polynomial is separable and coprime to four
linear forms.
-/

import P.Arithmetic.U.UniformQuadrupleHeightReduction

noncomputable section

namespace ArithmeticCore.DiophantineExamples.Field

open Classical MvPolynomial ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth
    ArithmeticCore.DiophantineExamples.ExplicitInequalities2 IntermediateField NumberField Height Module
open IsDedekindDomain GaussNorm

namespace bounded_frame_of_polynomial_relation

def frameCoefficients (al x0 x1 : ℤ) : Fin 4 → Fin 3 → ℤ :=
  ![![1, -al, x0], ![0, 1, x1], ![0, 0, 1], ![-1, al - 1, -(x0 + x1 + 1)]]

def framePolynomial (G : MvPolynomial (Fin 3) ℤ) (al x0 x1 : ℤ) : MvPolynomial (Fin 2) ℤ :=
  aeval (fun j : Fin 3 => ratio_scalar_descends (frameCoefficients al x0 x1) 1 (X 0) (X 1) j.castSucc) G

def absCoeffSum2 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem aeval_homogeneous_scale_rat {σ : Type} (G : MvPolynomial σ ℤ) (e : ℕ) (he : G.IsHomogeneous e)
    (r : ℚ) (v : σ → ℚ) : aeval (fun j => r * v j) G = r ^ e * aeval v G := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg := he (mem_support_iff.mp hd)
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at hdeg
  rw [mul_left_comm]
  congr 1
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← hdeg, Finsupp.sum]

theorem aeval_homogeneous_scale {σ K : Type} [CommRing K] (G : MvPolynomial σ ℤ) (e : ℕ)
    (he : G.IsHomogeneous e) (r : K) (v : σ → K) :
    aeval (fun j => r * v j) G = r ^ e * aeval v G := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg := he (mem_support_iff.mp hd)
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at hdeg
  rw [mul_left_comm]
  congr 1
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← hdeg, Finsupp.sum]

theorem int_cast_eval_eq_aeval {σ K : Type} [CommRing K] (G : MvPolynomial σ ℤ) (r : σ → ℤ) :
    ((eval r G : ℤ) : K) = aeval (fun j => (r j : K)) G := by
  rw [aeval_def, eval₂_eq, eval_eq]
  push_cast
  rfl

theorem aeval_map_int_rat {σ K : Type} [Field K] [CharZero K] (G : MvPolynomial σ ℤ) (v : σ → K) :
    aeval v (map (Int.castRingHom ℚ) G) = aeval v G := by
  rw [← algebraMap_int_eq, aeval_map_algebraMap]

theorem frame_coefficients_sum_zero_and_eval {K : Type} [Field K] (G : MvPolynomial (Fin 3) ℤ) (e : ℕ)
    (he : G.IsHomogeneous e) (al x0 x1 : ℤ) (s : Fin 4 → K) (hs : NondegenerateZeroSum s)
    (hsG : aeval (Fin.init s) G = 0) (hb : s 0 - x0 * s 2 + al * (s 1 - x1 * s 2) ≠ 0) :
    (∀ j, ∑ i, frameCoefficients al x0 x1 i j = 0) ∧
      (∀ v : Fin 4 → ℤ, ∑ i, v i = 0 → ∃ z x y, v = ratio_scalar_descends (frameCoefficients al x0 x1) z x y) ∧
      (∀ i, s i = (s 0 - x0 * s 2 + al * (s 1 - x1 * s 2)) * ratio_scalar_descends (frameCoefficients al x0 x1) 1
        ((s 1 - x1 * s 2) / (s 0 - x0 * s 2 + al * (s 1 - x1 * s 2)))
        (s 2 / (s 0 - x0 * s 2 + al * (s 1 - x1 * s 2))) i) ∧
      aeval ![(s 1 - x1 * s 2) / (s 0 - x0 * s 2 + al * (s 1 - x1 * s 2)),
        s 2 / (s 0 - x0 * s 2 + al * (s 1 - x1 * s 2))] (framePolynomial G al x0 x1) = 0 := by
  have hsum : s 0 + s 1 + s 2 + s 3 = 0 := by simpa [Fin.sum_univ_four] using hs.1
  obtain ⟨A, hA⟩ : ∃ A, A = s 1 - x1 * s 2 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = s 0 - x0 * s 2 + al * A := ⟨_, rfl⟩
  rw [← hA, ← hB] at hb ⊢
  have h0 : s 0 = B - al * A + x0 * s 2 := by rw [hB]; ring
  have h1 : s 1 = A + x1 * s 2 := by rw [hA]; ring
  have h3 : s 3 = -B + (al - 1) * A - (x0 + x1 + 1) * s 2 := by
    rw [hB, hA]; linear_combination hsum
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j
    fin_cases j <;> simp [frameCoefficients, Fin.sum_univ_four]
  · intro v hWitness
    have hv' : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_four] using hWitness
    refine ⟨v 0 - x0 * v 2 + al * (v 1 - x1 * v 2), v 1 - x1 * v 2, v 2, ?_⟩
    funext i
    fin_cases i <;> simp [ratio_scalar_descends, frameCoefficients]
    linarith
  · intro i
    fin_cases i <;> simp only [ratio_scalar_descends, frameCoefficients] <;> simp <;> field_simp <;>
      simp only [h0, h1, h3] <;> ring
  · unfold framePolynomial
    rw [aeval_eq_bind₁, aeval_bind₁]
    have hPoint4 : (fun j : Fin 3 => aeval ![A / B, s 2 / B]
        (ratio_scalar_descends (frameCoefficients al x0 x1) 1 (X 0 : MvPolynomial (Fin 2) ℤ) (X 1) j.castSucc)) =
        fun j => B⁻¹ * Fin.init s j := by
      funext j
      fin_cases j <;> simp [ratio_scalar_descends, frameCoefficients, Fin.init] <;> field_simp <;> simp only [h0, h1] <;> ring
    rw [hPoint4, aeval_homogeneous_scale G e he, hsG, mul_zero]

theorem totalDegree_aeval_le_of_linear4 {σ τ : Type} (G : MvPolynomial σ ℤ) (g : σ → MvPolynomial τ ℤ)
    (hg : ∀ i, (g i).totalDegree ≤ 1) : (aeval g G).totalDegree ≤ G.totalDegree := by
  rw [aeval_def, eval₂_eq]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  refine le_trans ?_ (le_totalDegree hd)
  rw [Finsupp.sum]
  exact Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans
    (by simpa using Nat.mul_le_mul_left (d i) (hg i))

theorem intCast_eval_eq_aeval2 {σ : Type} (G : MvPolynomial σ ℤ) (r : σ → ℤ) :
    ((eval r G : ℤ) : ℚ) = aeval (fun j => (r j : ℚ)) G := by
  rw [aeval_def, eval₂_eq, eval_eq]
  push_cast
  rfl

theorem dehomogenize_ne_zero (G : MvPolynomial (Fin 3) ℤ) (e : ℕ) (hG : G ≠ 0)
    (he : G.IsHomogeneous e) : (aeval ![X 0, X 1, 1] G : MvPolynomial (Fin 2) ℤ) ≠ 0 := by
  intro hD0
  apply hG
  have hF : (G * X 2).IsHomogeneous (e + 1) := he.mul (isHomogeneous_X _ _)
  have h0 : G * X 2 = 0 := by
    refine hF.eq_zero_of_forall_eval_eq_zero fun r => ?_
    rw [eval_mul, eval_X]
    by_cases hr : r 2 = 0
    · simp [hr]
    apply mul_eq_zero_of_left
    have hrq : (r 2 : ℚ) ≠ 0 := by exact_mod_cast hr
    have key : ((eval r G : ℤ) : ℚ) = (r 2 : ℚ) ^ e *
        aeval ![(r 0 : ℚ) / r 2, (r 1 : ℚ) / r 2]
          (aeval ![X 0, X 1, 1] G : MvPolynomial (Fin 2) ℤ) := by
      rw [intCast_eval_eq_aeval2, aeval_eq_bind₁ ![X 0, X 1, 1], aeval_bind₁, ← aeval_homogeneous_scale_rat G e he]
      refine congrArg (fun f => aeval f G) ?_
      funext j
      fin_cases j <;> simp <;> field_simp
    rw [hD0, map_zero, mul_zero] at key
    exact_mod_cast key
  exact (mul_eq_zero.mp h0).resolve_right (X_ne_zero _)

theorem exists_small_nonvanishing_point (G : MvPolynomial (Fin 3) ℤ) (e : ℕ) (hG : G ≠ 0) (he : G.IsHomogeneous e) :
    ∃ x0 x1 : ℤ, 0 ≤ x0 ∧ x0 ≤ e ∧ 0 ≤ x1 ∧ x1 ≤ e ∧ eval ![x0, x1, 1] G ≠ 0 := by
  set D : MvPolynomial (Fin 2) ℤ := aeval ![X 0, X 1, 1] G with hDDef
  have hD : D ≠ 0 := dehomogenize_ne_zero G e hG he
  have hScoreEq : D.totalDegree ≤ e := by
    refine (totalDegree_aeval_le_of_linear4 G _ fun i => ?_).trans (by rw [he.totalDegree hG])
    fin_cases i <;> simp [totalDegree_X]
  obtain ⟨t, ht, htd⟩ := Finset.exists_mem_eq_sup D.support (support_nonempty.mpr hD)
    fun s => s.sum fun _ e => e
  have hDegree : D.totalDegree = Finsupp.degree t := htd
  obtain ⟨p, hpS, hp⟩ := combinatorial_nullstellensatz_exists_eval_nonzero D t
    (mem_support_iff.mp ht) hDegree (fun _ => Finset.Icc (0 : ℤ) e) fun i => by
      have h1 : t i ≤ D.totalDegree :=
        (monomial_le_degreeOf i ht).trans (degreeOf_le_totalDegree _ _)
      simp only [Int.card_Icc]
      omega
  refine ⟨p 0, p 1, (Finset.mem_Icc.mp (hpS 0)).1, (Finset.mem_Icc.mp (hpS 0)).2,
    (Finset.mem_Icc.mp (hpS 1)).1, (Finset.mem_Icc.mp (hpS 1)).2, ?_⟩
  have : eval p D = eval ![p 0, p 1, 1] G := by
    simp only [← aeval_eq_eval]
    rw [hDDef, aeval_eq_bind₁ ![X 0, X 1, 1], aeval_bind₁]
    refine congrArg (fun f => aeval f G) ?_
    funext j
    fin_cases j <;> simp
  rwa [← this]

theorem coeffAbsSum_eq_sum_of_subset2 {σ : Type} (P : MvPolynomial σ ℤ) (S : Finset (σ →₀ ℕ))
    (h : P.support ⊆ S) : absCoeffSum2 P = ∑ a ∈ S, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by simp [notMem_support_iff.mp ha]

theorem absCoeffSum_add_le {σ : Type} (P Q : MvPolynomial σ ℤ) : absCoeffSum2 (P + Q) ≤ absCoeffSum2 P + absCoeffSum2 Q := by
  classical
  rw [coeffAbsSum_eq_sum_of_subset2 (P + Q) (P.support ∪ Q.support) support_add,
    coeffAbsSum_eq_sum_of_subset2 P _ Finset.subset_union_left, coeffAbsSum_eq_sum_of_subset2 Q _ Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by
    rw [show (P + Q).coeff a = P.coeff a + Q.coeff a by simp]; exact Int.natAbs_add_le _ _

theorem absCoeffSum_sum_le {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    absCoeffSum2 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, absCoeffSum2 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [absCoeffSum2]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (absCoeffSum_add_le _ _).trans (by omega)

theorem absCoeffSum_monomial {σ : Type} (d : σ →₀ ℕ) (a : ℤ) : absCoeffSum2 (monomial d a) = a.natAbs := by
  classical
  by_cases ha : a = 0
  · simp [absCoeffSum2, ha]
  · simp [absCoeffSum2, support_monomial, ha]

theorem coeffAbsSum_mul_le4 {σ : Type} (P Q : MvPolynomial σ ℤ) : absCoeffSum2 (P * Q) ≤ absCoeffSum2 P * absCoeffSum2 Q := by
  classical
  have h : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [P.as_sum, Q.as_sum]
    rw [Finset.sum_mul_sum]
    simp
  rw [h, show absCoeffSum2 P * absCoeffSum2 Q =
      ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a).natAbs * (Q.coeff b).natAbs by
        rw [absCoeffSum2, absCoeffSum2, Finset.sum_mul_sum]]
  refine (absCoeffSum_sum_le _ _).trans (Finset.sum_le_sum fun a _ => (absCoeffSum_sum_le _ _).trans (le_of_eq ?_))
  exact Finset.sum_congr rfl fun b _ => by rw [absCoeffSum_monomial, Int.natAbs_mul]

theorem coeffAbsSum_one2 {σ : Type} : absCoeffSum2 (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, ← monomial_zero', absCoeffSum_monomial]; rfl

theorem coeffAbsSum_pow_le3 {σ : Type} (P : MvPolynomial σ ℤ) (n : ℕ) : absCoeffSum2 (P ^ n) ≤ absCoeffSum2 P ^ n := by
  induction n with
  | zero => simp [coeffAbsSum_one2]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (coeffAbsSum_mul_le4 _ _).trans (Nat.mul_le_mul_right _ ih)

theorem coeffAbsSum_prod_le2 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    absCoeffSum2 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, absCoeffSum2 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeffAbsSum_one2]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (coeffAbsSum_mul_le4 _ _).trans (Nat.mul_le_mul_left _ ih)

theorem coeffAbsSum_aeval_le {σ τ : Type} (G : MvPolynomial σ ℤ) (e M : ℕ) (hG : G.totalDegree ≤ e)
    (hM : 1 ≤ M) (g : σ → MvPolynomial τ ℤ) (hg : ∀ i, absCoeffSum2 (g i) ≤ M) :
    absCoeffSum2 (aeval g G) ≤ absCoeffSum2 G * M ^ e := by
  rw [aeval_def, eval₂_eq]
  refine (absCoeffSum_sum_le _ _).trans ?_
  rw [absCoeffSum2, Finset.sum_mul]
  refine Finset.sum_le_sum fun d hd => ?_
  refine (coeffAbsSum_mul_le4 _ _).trans (Nat.mul_le_mul ?_ ?_)
  · rw [algebraMap_eq, ← monomial_zero', absCoeffSum_monomial]
  · refine (coeffAbsSum_prod_le2 _ _).trans ?_
    calc ∏ i ∈ d.support, absCoeffSum2 (g i ^ d i) ≤ ∏ i ∈ d.support, M ^ d i :=
          Finset.prod_le_prod fun i _ => (coeffAbsSum_pow_le3 _ _).trans (Nat.pow_le_pow_left (hg i) _)
      _ = M ^ (d.sum fun _ e => e) := by rw [Finset.prod_pow_eq_pow_sum, Finsupp.sum]
      _ ≤ M ^ e := Nat.pow_le_pow_right hM ((le_totalDegree hd).trans hG)

theorem frame_parameter_sum_le_two_pow (m : ℕ) : 3 * (m + 1) ^ 2 + 2 * m + 1 ≤ 2 ^ (2 * m + 3) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [show 2 * (m + 1) + 3 = 2 * m + 3 + 2 by ring, pow_add]
    nlinarith

theorem totalDegree_intCast {σ : Type} (n : ℤ) : ((n : MvPolynomial σ ℤ)).totalDegree = 0 := by
  rw [← eq_intCast (C : ℤ →+* MvPolynomial σ ℤ) n, totalDegree_C]

theorem coeffAbsSum_intCast {σ : Type} (n : ℤ) : absCoeffSum2 (n : MvPolynomial σ ℤ) = n.natAbs := by
  rw [← eq_intCast (C : ℤ →+* MvPolynomial σ ℤ) n, ← monomial_zero', absCoeffSum_monomial]

theorem coeffAbsSum_X2 {σ : Type} (i : σ) : absCoeffSum2 (X i : MvPolynomial σ ℤ) = 1 := by
  rw [X, absCoeffSum_monomial]; rfl

theorem affineForm_totalDegree_le_one (c : Fin 4 → Fin 3 → ℤ) (i : Fin 4) :
    (ratio_scalar_descends c 1 (X 0 : MvPolynomial (Fin 2) ℤ) (X 1) i).totalDegree ≤ 1 := by
  unfold ratio_scalar_descends
  refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
  · rw [mul_one, totalDegree_intCast]; omega
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_intCast, totalDegree_X]
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_intCast, totalDegree_X]

theorem affineForm_coeffAbsSum_le (c : Fin 4 → Fin 3 → ℤ) (i : Fin 4) :
    absCoeffSum2 (ratio_scalar_descends c 1 (X 0 : MvPolynomial (Fin 2) ℤ) (X 1) i) ≤
      (c i 0).natAbs + (c i 1).natAbs + (c i 2).natAbs := by
  unfold ratio_scalar_descends
  refine (absCoeffSum_add_le _ _).trans (Nat.add_le_add ((absCoeffSum_add_le _ _).trans (Nat.add_le_add ?_ ?_)) ?_)
  · rw [mul_one, coeffAbsSum_intCast]
  · refine (coeffAbsSum_mul_le4 _ _).trans ?_
    rw [coeffAbsSum_intCast, coeffAbsSum_X2, mul_one]
  · refine (coeffAbsSum_mul_le4 _ _).trans ?_
    rw [coeffAbsSum_intCast, coeffAbsSum_X2, mul_one]

theorem abs_frameCoefficients_le (al x0 x1 : ℤ) (ha : 0 ≤ al) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (i : Fin 4)
    (j : Fin 3) :
    |frameCoefficients al x0 x1 i j| ≤ al + x0 + x1 + 1 := by
  fin_cases i <;> fin_cases j <;> simp [frameCoefficients]
  all_goals first
    | linarith
    | (rw [abs_le]; constructor <;> linarith)

theorem frameForm_coeffAbsSum_le (al x0 x1 : ℤ) (ha : 0 ≤ al) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (i : Fin 3) :
    ((absCoeffSum2 (ratio_scalar_descends (frameCoefficients al x0 x1) 1 (X 0 : MvPolynomial (Fin 2) ℤ) (X 1)
        (Fin.castSucc i)) : ℕ) : ℤ) ≤
      al + x0 + x1 + 1 := by
  refine (Nat.cast_le.mpr (affineForm_coeffAbsSum_le _ _)).trans ?_
  push_cast
  fin_cases i <;> simp [frameCoefficients, abs_of_nonneg ha, abs_of_nonneg h0, abs_of_nonneg h1] <;> linarith

theorem size (m e : ℕ) (G : MvPolynomial (Fin 3) ℤ) (he : G.IsHomogeneous e) (hem : e ≤ m)
    (hG : absCoeffSum2 G ≤ 2 ^ (m * (m + 3))) (al x0 x1 : ℤ) (haLe4 : 0 ≤ al ∧ al ≤ 3 * (e + 1) ^ 2)
    (hx : 0 ≤ x0 ∧ x0 ≤ e ∧ 0 ≤ x1 ∧ x1 ≤ e) :
    Bounded2 ((m + 3) ^ 3) (framePolynomial G al x0 x1) ∧
      ∀ i j, (frameCoefficients al x0 x1 i j).natAbs ≤ 2 ^ ((m + 3) ^ 3) := by
  obtain ⟨ha0, hA7⟩ := haLe4
  obtain ⟨h0, hMulNeZero, h1, hOneAux3⟩ := hx
  set M : ℕ := 3 * (m + 1) ^ 2 + 2 * m + 1 with hMDef
  have hsum : al + x0 + x1 + 1 ≤ (M : ℤ) := by
    have hNorm4 : (e : ℤ) ≤ m := by exact_mod_cast hem
    have hsq : ((e : ℤ) + 1) ^ 2 ≤ ((m : ℤ) + 1) ^ 2 := by nlinarith
    simp only [hMDef]
    push_cast
    linarith
  have hM2 : M ≤ 2 ^ (2 * m + 3) := frame_parameter_sum_le_two_pow m
  have hmono : 2 * m + 3 ≤ (m + 3) ^ 3 := by nlinarith
  have hM3 : M ≤ 2 ^ ((m + 3) ^ 3) := hM2.trans (Nat.pow_le_pow_right (by norm_num) hmono)
  have hComparison5 : ∀ i j, (frameCoefficients al x0 x1 i j).natAbs ≤ M := fun i j => by
    have := (abs_frameCoefficients_le al x0 x1 ha0 h0 h1 i j).trans hsum
    rw [← Int.natCast_natAbs] at this
    exact_mod_cast this
  have hDegreeEq : G.totalDegree ≤ e := by
    by_cases hGNonneg : G = 0
    · simp [hGNonneg]
    · rw [he.totalDegree hGNonneg]
  have hdeg : (framePolynomial G al x0 x1).totalDegree ≤ e :=
    (totalDegree_aeval_le_of_linear4 G _ fun i => affineForm_totalDegree_le_one _ _).trans hDegreeEq
  refine ⟨⟨hdeg.trans (hem.trans (by nlinarith)), ?_⟩, fun i j => (hComparison5 i j).trans hM3⟩
  change absCoeffSum2 (framePolynomial G al x0 x1) ≤ _
  have hAction4 : ∀ i : Fin 3,
      absCoeffSum2 (ratio_scalar_descends (frameCoefficients al x0 x1) 1 (X 0 : MvPolynomial (Fin 2) ℤ) (X 1) (Fin.castSucc i)) ≤ M :=
    fun i => by exact_mod_cast (frameForm_coeffAbsSum_le al x0 x1 ha0 h0 h1 i).trans hsum
  refine (coeffAbsSum_aeval_le G e M hDegreeEq (by omega) _ hAction4).trans ?_
  calc absCoeffSum2 G * M ^ e ≤ 2 ^ (m * (m + 3)) * (2 ^ (2 * m + 3)) ^ m :=
        Nat.mul_le_mul hG ((Nat.pow_le_pow_right (by omega) hem).trans (Nat.pow_le_pow_left hM2 m))
    _ = 2 ^ (m * (m + 3) + (2 * m + 3) * m) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ ((m + 3) ^ 3) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

def degreeExpansion (σ R : Type) [CommRing R] :
    MvPolynomial σ R →ₐ[R] Polynomial (MvPolynomial σ R) :=
  aeval fun i => Polynomial.C (MvPolynomial.X i) * Polynomial.X

theorem degreeExpansion_monomial {σ R : Type} [CommRing R] (u : σ →₀ ℕ) (a : R) :
    degreeExpansion σ R (monomial u a) = Polynomial.monomial u.degree (monomial u a) := by
  rw [degreeExpansion, aeval_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, monomial_eq]
  simp only [mul_pow, Finsupp.prod_mul, Polynomial.algebraMap_apply, algebraMap_eq]
  rw [Finsupp.prod, Finsupp.prod, Finsupp.prod, Finset.prod_pow_eq_pow_sum, map_mul, map_prod]
  simp only [map_pow]
  rw [Finsupp.degree_apply]
  ring

theorem coeff_degreeExpansion {σ R : Type} [CommRing R] (F : MvPolynomial σ R) (m : ℕ) :
    (degreeExpansion σ R F).coeff m = homogeneousComponent m F := by
  induction F using MvPolynomial.induction_on' with
  | monomial u a =>
    rw [degreeExpansion_monomial, Polynomial.coeff_monomial]
    ext d
    rw [coeff_homogeneousComponent, coeff_monomial]
    by_cases hud : u = d
    · subst hud
      by_cases h : u.degree = m <;> simp [h]
    · by_cases h : u.degree = m <;> simp [h, hud, coeff_monomial]
  | add p q hp hq => rw [map_add, Polynomial.coeff_add, hp, hq, map_add]

theorem homogeneous_of_dvd_homogeneous {σ R : Type} [CommRing R] [IsDomain R] {P H : MvPolynomial σ R}
    {n : ℕ} (hH : H ≠ 0) (hn : H.IsHomogeneous n) (hP : P ∣ H) : ∃ d, P.IsHomogeneous d := by
  obtain ⟨Q, rfl⟩ := hP
  have hfg : degreeExpansion σ R P * degreeExpansion σ R Q =
      Polynomial.monomial n (P * Q) := by
    rw [← map_mul]
    ext m : 1
    rw [coeff_degreeExpansion, Polynomial.coeff_monomial, homogeneousComponent_of_mem hn]
    by_cases h : m = n
    · simp [h]
    · simp [h, Ne.symm h]
  have hf : degreeExpansion σ R P ≠ 0 := by
    intro h
    rw [h, zero_mul] at hfg
    exact hH ((Polynomial.monomial_eq_zero_iff _ _).mp hfg.symm)
  have hg : degreeExpansion σ R Q ≠ 0 := by
    intro h
    rw [h, mul_zero] at hfg
    exact hH ((Polynomial.monomial_eq_zero_iff _ _).mp hfg.symm)
  have h1 := Polynomial.natDegree_mul hf hg
  rw [hfg, Polynomial.natDegree_monomial_eq _ hH] at h1
  have h2 := Polynomial.natTrailingDegree_mul hf hg
  rw [hfg, Polynomial.natTrailingDegree_monomial hH] at h2
  have h3 := Polynomial.natTrailingDegree_le_natDegree (degreeExpansion σ R P)
  have h4 := Polynomial.natTrailingDegree_le_natDegree (degreeExpansion σ R Q)
  refine ⟨(degreeExpansion σ R P).natDegree, fun u hu => ?_⟩
  have hc : (homogeneousComponent u.degree P).coeff u ≠ 0 := by
    rw [coeff_homogeneousComponent, ite_eq_left_iff.mpr (fun h => absurd rfl h)]
    exact hu
  rw [← coeff_degreeExpansion] at hc
  rw [show (Finsupp.weight 1) u = u.degree by rw [Finsupp.degree_eq_weight_one]; rfl]
  by_contra hNonzero
  rcases lt_or_gt_of_ne hNonzero with h | h
  · exact hc (by
      rw [Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (p := degreeExpansion σ R P)
        (by omega)]
      simp)
  · exact hc (by rw [Polynomial.coeff_eq_zero_of_natDegree_lt h]; simp)

theorem eval_map_int_rat {σ : Type} (v : σ → ℤ) (P : MvPolynomial σ ℤ) :
    eval (fun i => (v i : ℚ)) (map (Int.castRingHom ℚ) P) = (eval v P : ℚ) := by
  rw [eval_map, eval, coe_eval₂Hom]
  have := eval₂_comp_left (Int.castRingHom ℚ) (RingHom.id ℤ) v P
  simp only [eq_intCast, RingHom.comp_id] at this
  exact this.symm

theorem exists_int_lift_of_integral_coeffs {σ : Type} (P : MvPolynomial σ ℚ) (hP : ∀ a, ∃ z : ℤ, P.coeff a = z) :
    ∃ G : MvPolynomial σ ℤ, map (Int.castRingHom ℚ) G = P := by
  have : P ∈ Set.range (map (Int.castRingHom ℚ)) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro c hc
    rw [Finset.mem_coe, mem_coeffs_iff] at hc
    obtain ⟨a, -, rfl⟩ := hc
    obtain ⟨z, hz⟩ := hP a
    exact ⟨z, by simp [hz]⟩
  exact this

theorem exists_primitive_irreducible_factor {K : Type} [Field K] [CharZero K] (k : ℕ) (H : MvPolynomial (Fin 3) ℤ)
    (v : Fin 3 → K) (hH : H ≠ 0) (hk : H.IsHomogeneous k) (hWitness : aeval v H = 0) :
    ∃ (G : MvPolynomial (Fin 3) ℤ) (e : ℕ), Irreducible (map (Int.castRingHom ℚ) G) ∧
      G.IsHomogeneous e ∧ 1 ≤ e ∧ e ≤ k ∧ aeval v G = 0 ∧
      (∀ p : ℤ, (∀ a, p ∣ G.coeff a) → IsUnit p) ∧
      map (Int.castRingHom ℚ) G ∣ map (Int.castRingHom ℚ) H := by
  classical
  have hinj : Function.Injective (map (σ := Fin 3) (Int.castRingHom ℚ)) :=
    map_injective _ (RingHom.injective_int _)
  set auxPoly := map (Int.castRingHom ℚ) H with hHAux3
  have hMappedNe2 : auxPoly ≠ 0 := fun h => hH (hinj (by rw [← hHAux3, h, map_zero]))
  have hMappedHomogeneous : auxPoly.IsHomogeneous k := hk.map _
  have hvAux : aeval v auxPoly = 0 := by
    rw [hHAux3, aeval_map_int_rat, hWitness]
  obtain ⟨F, hWeightFamily, hSingle2⟩ : ∃ F ∈ UniqueFactorizationMonoid.factors auxPoly, aeval v F = 0 := by
    obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hMappedNe2
    have h := congrArg (aeval v) hu
    rw [map_mul, hvAux, map_multiset_prod] at h
    have hu0 : aeval v (u : MvPolynomial (Fin 3) ℚ) ≠ 0 := (u.isUnit.map (aeval v)).ne_zero
    have h' := (mul_eq_zero.mp h).resolve_right hu0
    rw [Multiset.prod_eq_zero_iff, Multiset.mem_map] at h'
    obtain ⟨F, hF, hF0⟩ := h'
    exact ⟨F, hF, hF0⟩
  have hIrred := UniqueFactorizationMonoid.irreducible_of_factor F hWeightFamily
  have hDvd16 := UniqueFactorizationMonoid.dvd_of_mem_factors hWeightFamily
  have hF0 : F ≠ 0 := hIrred.ne_zero
  obtain ⟨e, hFEq⟩ := homogeneous_of_dvd_homogeneous hMappedNe2 hMappedHomogeneous hDvd16
  have heAux4 : e ≤ k := by
    obtain ⟨Q, hQ⟩ := hDvd16
    have hQNonneg : Q ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hQ
      exact hMappedNe2 hQ
    have := totalDegree_mul_of_isDomain hF0 hQNonneg
    rw [← hQ, hMappedHomogeneous.totalDegree hMappedNe2, hFEq.totalDegree hF0] at this
    omega
  have he1 : 1 ≤ e := by
    by_contra h0
    have he0 : e = 0 := by omega
    have htd : F.totalDegree = 0 := by rw [hFEq.totalDegree hF0, he0]
    rw [totalDegree_eq_zero_iff_eq_C] at htd
    rw [htd, aeval_C] at hSingle2
    have hc0 : F.coeff 0 = 0 := (algebraMap ℚ K).injective (hSingle2.trans (map_zero _).symm)
    rw [hc0, C_0] at htd
    exact hF0 htd
  set D : ℕ := ∏ a ∈ F.support, (F.coeff a).den with hD
  have hD0 : (D : ℚ) ≠ 0 := by
    rw [hD, Nat.cast_ne_zero, Finset.prod_ne_zero_iff]
    exact fun a _ => (F.coeff a).den_nz
  obtain ⟨hG7, hGNonneg⟩ := exists_int_lift_of_integral_coeffs (C (D : ℚ) * F) (fun a => by
    rw [coeff_C_mul]
    by_cases haF : a ∈ F.support
    · obtain ⟨t, ht⟩ : (F.coeff a).den ∣ D := Finset.dvd_prod_of_mem _ haF
      refine ⟨(F.coeff a).num * t, ?_⟩
      rw [ht]
      push_cast
      rw [← Rat.mul_den_eq_num (F.coeff a)]
      ring
    · rw [notMem_support_iff.mp haF, mul_zero]
      exact ⟨0, by simp⟩)
  have hGNe4 : hG7 ≠ 0 := by
    rintro rfl
    rw [map_zero] at hGNonneg
    exact mul_ne_zero ((isUnit_iff_ne_zero.mpr hD0).map C).ne_zero hF0 hGNonneg.symm
  set g : ℤ := hG7.support.gcd hG7.coeff with hgDef
  have hg : ∀ a, g ∣ hG7.coeff a := by
    intro a
    by_cases ha : a ∈ hG7.support
    · exact Finset.gcd_dvd ha
    · rw [notMem_support_iff.mp ha]
      exact dvd_zero _
  have hg0 : g ≠ 0 := by
    rw [hgDef, Ne, Finset.gcd_eq_zero_iff]
    intro h
    apply hGNe4
    ext a
    by_cases ha : a ∈ hG7.support
    · simpa using h a ha
    · simpa using notMem_support_iff.mp ha
  obtain ⟨G, hG⟩ := exists_int_lift_of_integral_coeffs (C ((g : ℚ)⁻¹) * map (Int.castRingHom ℚ) hG7) (fun a => by
    obtain ⟨t, ht⟩ := hg a
    refine ⟨t, ?_⟩
    rw [coeff_C_mul, coeff_map, ht]
    have : (g : ℚ) ≠ 0 := by exact_mod_cast hg0
    simp only [eq_intCast, Int.cast_mul]
    field_simp)
  have hGAux : ∀ a, hG7.coeff a = g * G.coeff a := by
    intro a
    have h := congrArg (fun P => P.coeff a) hG
    simp only [coeff_map, coeff_C_mul, eq_intCast] at h
    have : (g : ℚ) ≠ 0 := by exact_mod_cast hg0
    have h2 : ((hG7.coeff a : ℤ) : ℚ) = (g * G.coeff a : ℤ) := by
      push_cast
      rw [h]
      field_simp
    exact_mod_cast h2
  set c : ℚ := (g : ℚ)⁻¹ * D with hc
  have hc0 : c ≠ 0 := mul_ne_zero (inv_ne_zero (by exact_mod_cast hg0)) hD0
  have hGBound2 : map (Int.castRingHom ℚ) G = C c * F := by
    rw [hG, hGNonneg, ← mul_assoc, ← C_mul]
  have hCData : IsUnit (C c : MvPolynomial (Fin 3) ℚ) := (isUnit_iff_ne_zero.mpr hc0).map C
  refine ⟨G, e, ?_, ?_, he1, heAux4, ?_, ?_, ?_⟩
  · rw [hGBound2, irreducible_isUnit_mul hCData]
    exact hIrred
  · apply IsHomogeneous.of_map (RingHom.injective_int (Int.castRingHom ℚ))
    rw [hGBound2]
    exact hFEq.C_mul c
  · rw [← aeval_map_int_rat, hGBound2, map_mul, hSingle2, mul_zero]
  · intro p hp
    have hpg : p * g ∣ g := by
      rw [hgDef]
      refine Finset.dvd_gcd fun a _ => ?_
      rw [hGAux a, mul_comm p g]
      exact mul_dvd_mul_left g (hp a)
    have : p ∣ 1 := by
      rw [← mul_dvd_mul_iff_right hg0, one_mul]
      exact hpg
    exact isUnit_of_dvd_one this
  · rw [hGBound2]
    exact hCData.mul_left_dvd.mpr hDvd16

theorem natAbs_coeff_eq_norm_map_complex (p : Polynomial ℤ) (i : ℕ) :
    ((p.coeff i).natAbs : ℝ) = ‖(p.map (Int.castRingHom ℂ)).coeff i‖ := by
  rw [Polynomial.coeff_map, eq_intCast, Complex.norm_intCast, Nat.cast_natAbs, Int.cast_abs]

theorem mahlerMeasure_le_sum_natAbs_coeff (h : Polynomial ℤ) :
    (h.map (Int.castRingHom ℂ)).mahlerMeasure ≤ ∑ i ∈ h.support, ((h.coeff i).natAbs : ℝ) := by
  refine (Polynomial.mahlerMeasure_le_sum_norm_coeff _).trans_eq ?_
  rw [Polynomial.sum_def, Polynomial.support_map_of_injective _ (RingHom.injective_int _)]
  exact Finset.sum_congr rfl fun i _ => (natAbs_coeff_eq_norm_map_complex h i).symm

theorem primitive_factor_coeff_sum_le (g h : Polynomial ℤ) (hg : g.IsPrimitive) (hh : h ≠ 0)
    (hd : g.map (Int.castRingHom ℚ) ∣ h.map (Int.castRingHom ℚ)) :
    ∑ i ∈ g.support, (g.coeff i).natAbs ≤
      2 ^ h.natDegree * ∑ i ∈ h.support, (h.coeff i).natAbs := by
  have hd' : g.map (algebraMap ℤ ℚ) ∣ h.map (algebraMap ℤ ℚ) := by
    simpa [algebraMap_int_eq] using hd
  have hgh : g ∣ h := hg.dvd_of_fraction_map_dvd_fraction_map hd'
  have hdeg : g.natDegree ≤ h.natDegree := Polynomial.natDegree_le_of_dvd hgh hh
  obtain ⟨q, rfl⟩ := hgh
  have hq : q ≠ 0 := by rintro rfl; exact hh (by simp)
  set M := ((g * q).map (Int.castRingHom ℂ)).mahlerMeasure with hM
  have hMBound : 0 ≤ M := Polynomial.mahlerMeasure_nonneg _
  have hDegreeEq : (g.map (Int.castRingHom ℂ)).natDegree = g.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _) _
  have hCoeffBound : ∀ i, ((g.coeff i).natAbs : ℝ) ≤ (g.natDegree.choose i : ℝ) * M := by
    intro i
    rw [natAbs_coeff_eq_norm_map_complex, ← hDegreeEq, hM, Polynomial.map_mul]
    exact Polynomial.norm_coeff_le_choose_mul_mahlerMeasure_of_one_le_mahlerMeasure i _ _
      (Polynomial.one_le_mahlerMeasure_of_ne_zero hq)
  have hsub : g.support ⊆ Finset.range (g.natDegree + 1) := fun i hi =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp i hi))
  have key : (∑ i ∈ g.support, ((g.coeff i).natAbs : ℝ)) ≤
      (2 : ℝ) ^ (g * q).natDegree * ∑ i ∈ (g * q).support, (((g * q).coeff i).natAbs : ℝ) := by
    calc (∑ i ∈ g.support, ((g.coeff i).natAbs : ℝ))
        ≤ ∑ i ∈ Finset.range (g.natDegree + 1), ((g.coeff i).natAbs : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ ∑ i ∈ Finset.range (g.natDegree + 1), (g.natDegree.choose i : ℝ) * M :=
          Finset.sum_le_sum fun i _ => hCoeffBound i
      _ = (2 : ℝ) ^ g.natDegree * M := by
          rw [← Finset.sum_mul]
          congr 1
          exact_mod_cast Nat.sum_range_choose g.natDegree
      _ ≤ (2 : ℝ) ^ (g * q).natDegree * M :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hdeg) hMBound
      _ ≤ _ := mul_le_mul_of_nonneg_left (mahlerMeasure_le_sum_natAbs_coeff _) (by positivity)
  exact_mod_cast key

theorem kronecker_substitution_eq_sum2 (m : ℕ) (P : MvPolynomial (Fin 3) ℤ) :
    aeval ![(1 : Polynomial ℤ), Polynomial.X, Polynomial.X ^ (m + 1)] P =
      ∑ a ∈ P.support, Polynomial.monomial (a 1 + (m + 1) * a 2) (P.coeff a) := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three,
    ← Polynomial.C_mul_X_pow_eq_monomial]
  change algebraMap ℤ (Polynomial ℤ) (P.coeff a) *
    (1 ^ a 0 * Polynomial.X ^ a 1 * (Polynomial.X ^ (m + 1)) ^ a 2) = _
  rw [one_pow, one_mul, ← pow_mul, pow_add, Polynomial.algebraMap_eq]

theorem homogeneous_exponent_sum (P : MvPolynomial (Fin 3) ℤ) (d : ℕ) (hP : P.IsHomogeneous d)
    (a : Fin 3 →₀ ℕ) (ha : a ∈ P.support) : a 0 + a 1 + a 2 = d := by
  have h := hP (MvPolynomial.mem_support_iff.mp ha)
  simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using h

theorem kronecker_exponent_injective2 (m d : ℕ) (hdm : d ≤ m) (a b : Fin 3 →₀ ℕ) (ha : a 0 + a 1 + a 2 = d)
    (hb : b 0 + b 1 + b 2 = d) (h : a 1 + (m + 1) * a 2 = b 1 + (m + 1) * b 2) : a = b := by
  have h2 : a 2 = b 2 := by
    have h' := congrArg (· / (m + 1)) h
    rw [Nat.add_mul_div_left _ _ (Nat.succ_pos m), Nat.add_mul_div_left _ _ (Nat.succ_pos m),
      Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)] at h'
    simpa using h'
  rw [h2] at h
  have h1 : a 1 = b 1 := Nat.add_right_cancel h
  ext i
  fin_cases i
  · show a 0 = b 0
    omega
  · exact h1
  · exact h2

theorem kronecker_substitution_coeff (m d : ℕ) (hdm : d ≤ m) (P : MvPolynomial (Fin 3) ℤ)
    (hP : P.IsHomogeneous d) (a : Fin 3 →₀ ℕ) (ha : a ∈ P.support) :
    (aeval ![(1 : Polynomial ℤ), Polynomial.X, Polynomial.X ^ (m + 1)] P).coeff
      (a 1 + (m + 1) * a 2) = P.coeff a := by
  rw [kronecker_substitution_eq_sum2, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b hb hba
    rw [if_neg]
    intro h
    exact hba (kronecker_exponent_injective2 m d hdm b a (homogeneous_exponent_sum P d hP b hb)
      (homogeneous_exponent_sum P d hP a ha) h)
  · intro h
    exact absurd ha h

theorem kronecker_substitution_coeffAbsSum (m d : ℕ) (hdm : d ≤ m) (P : MvPolynomial (Fin 3) ℤ)
    (hP : P.IsHomogeneous d) :
    ∑ i ∈ (aeval ![(1 : Polynomial ℤ), Polynomial.X, Polynomial.X ^ (m + 1)] P).support,
      ((aeval ![(1 : Polynomial ℤ), Polynomial.X, Polynomial.X ^ (m + 1)] P).coeff i).natAbs =
      absCoeffSum2 P := by
  set f : (Fin 3 →₀ ℕ) → ℕ := fun a => a 1 + (m + 1) * a 2 with hf
  have hsub : (aeval ![(1 : Polynomial ℤ), Polynomial.X, Polynomial.X ^ (m + 1)] P).support ⊆
      P.support.image f := by
    intro i hi
    by_contra hni
    apply (Polynomial.mem_support_iff.mp hi)
    rw [kronecker_substitution_eq_sum2, Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun b hb => ?_
    rw [Polynomial.coeff_monomial, if_neg]
    intro h
    exact hni (Finset.mem_image.mpr ⟨b, hb, h⟩)
  rw [Finset.sum_subset hsub fun i _ hi => by rw [Polynomial.notMem_support_iff.mp hi]; rfl]
  rw [Finset.sum_image fun a ha b hb h => kronecker_exponent_injective2 m d hdm a b (homogeneous_exponent_sum P d hP a ha)
    (homogeneous_exponent_sum P d hP b hb) h]
  unfold absCoeffSum2
  exact Finset.sum_congr rfl fun a ha => by rw [kronecker_substitution_coeff m d hdm P hP a ha]

theorem kronecker_substitution_map_rat (m : ℕ) (P : MvPolynomial (Fin 3) ℤ) :
    aeval ![(1 : Polynomial ℚ), Polynomial.X, Polynomial.X ^ (m + 1)]
        (map (Int.castRingHom ℚ) P) =
      (aeval ![(1 : Polynomial ℤ), Polynomial.X, Polynomial.X ^ (m + 1)] P).map
        (Int.castRingHom ℚ) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, map_X, hp, Polynomial.map_mul]
    fin_cases i <;> simp


theorem homogeneous_factor_coeffAbsSum_le (m e k : ℕ) (G H : MvPolynomial (Fin 3) ℤ) (he : G.IsHomogeneous e)
    (hk : H.IsHomogeneous k) (hkm2 : k ≤ m) (hH : H ≠ 0)
    (hG : ∀ p : ℤ, (∀ a, p ∣ G.coeff a) → IsUnit p)
    (hd : map (Int.castRingHom ℚ) G ∣ map (Int.castRingHom ℚ) H) :
    absCoeffSum2 G ≤ 2 ^ (m * (m + 1)) * absCoeffSum2 H := by
  have hGNonneg : G ≠ 0 := by
    rintro rfl
    have h2 := hG 2 (by simp)
    simp [Int.isUnit_iff] at h2
  have hinj : Function.Injective (map (Int.castRingHom ℚ) : MvPolynomial (Fin 3) ℤ → _) :=
    map_injective _ Int.cast_injective
  have hMG : map (Int.castRingHom ℚ) G ≠ 0 := fun h => hGNonneg (hinj (by rw [h, map_zero]))
  have hHAux10 : map (Int.castRingHom ℚ) H ≠ 0 := fun h => hH (hinj (by rw [h, map_zero]))
  have heAux4 : e ≤ k := by
    obtain ⟨Q, hQ⟩ := hd
    have hQNonneg : Q ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hQ
      exact hHAux10 hQ
    have h := congrArg totalDegree hQ
    rw [totalDegree_mul_of_isDomain hMG hQNonneg, (hk.map _).totalDegree hHAux10,
      (he.map _).totalDegree hMG] at h
    omega
  have hem : e ≤ m := heAux4.trans hkm2
  have hprim :
      (aeval ![(1 : Polynomial ℤ), Polynomial.X, Polynomial.X ^ (m + 1)] G).IsPrimitive := by
    intro r hr
    rw [Polynomial.C_dvd_iff_dvd_coeff] at hr
    refine hG r fun a => ?_
    by_cases ha : a ∈ G.support
    · rw [← kronecker_substitution_coeff m e hem G he a ha]
      exact hr _
    · rw [MvPolynomial.mem_support_iff, not_not] at ha
      rw [ha]
      exact dvd_zero r
  have hHNonneg : aeval ![(1 : Polynomial ℤ), Polynomial.X, Polynomial.X ^ (m + 1)] H ≠ 0 := by
    obtain ⟨a, ha0⟩ := ne_zero_iff.mp hH
    have ha : a ∈ H.support := MvPolynomial.mem_support_iff.mpr ha0
    intro h0
    have h := kronecker_substitution_coeff m k hkm2 H hk a ha
    rw [h0, Polynomial.coeff_zero] at h
    exact ha0 h.symm
  have hdvd : (aeval ![(1 : Polynomial ℤ), Polynomial.X, Polynomial.X ^ (m + 1)] G).map
      (Int.castRingHom ℚ) ∣
      (aeval ![(1 : Polynomial ℤ), Polynomial.X, Polynomial.X ^ (m + 1)] H).map
        (Int.castRingHom ℚ) := by
    rw [← kronecker_substitution_map_rat, ← kronecker_substitution_map_rat]
    exact map_dvd _ hd
  have hdeg : (aeval ![(1 : Polynomial ℤ), Polynomial.X, Polynomial.X ^ (m + 1)] H).natDegree ≤
      m * (m + 1) := by
    rw [kronecker_substitution_eq_sum2]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun a ha => ?_
    refine (Polynomial.natDegree_monomial_le _).trans ?_
    have h := homogeneous_exponent_sum H k hk a ha
    nlinarith
  have hB := primitive_factor_coeff_sum_le _ _ hprim hHNonneg hdvd
  rw [kronecker_substitution_coeffAbsSum m e hem G he, kronecker_substitution_coeffAbsSum m k hkm2 H hk] at hB
  exact hB.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hdeg))

theorem exists_irreducible_homogeneous_factor {K : Type} [Field K] [CharZero K] (m k : ℕ) (H : MvPolynomial (Fin 3) ℤ)
    (v : Fin 3 → K) (hH : H ≠ 0) (hk : H.IsHomogeneous k) (hb : Bounded2 m H)
    (hWitness : aeval v H = 0) :
    ∃ (G : MvPolynomial (Fin 3) ℤ) (e : ℕ), Irreducible (map (Int.castRingHom ℚ) G) ∧
      G.IsHomogeneous e ∧ 1 ≤ e ∧ e ≤ m ∧ aeval v G = 0 ∧ absCoeffSum2 G ≤ 2 ^ (m * (m + 3)) := by
  obtain ⟨G, e, hirr, he, he1, heAux4, hValFormula2, hprim, hdvd⟩ := exists_primitive_irreducible_factor k H v hH hk hWitness
  have hkm2 : k ≤ m := by
    have h := hb.1
    rwa [hk.totalDegree hH] at h
  refine ⟨G, e, hirr, he, he1, heAux4.trans hkm2, hValFormula2, ?_⟩
  have h1 := homogeneous_factor_coeffAbsSum_le m e k G H he hk hkm2 hH hprim hdvd
  have h2 : absCoeffSum2 H ≤ 2 ^ m := hb.2
  calc absCoeffSum2 G ≤ 2 ^ (m * (m + 1)) * absCoeffSum2 H := h1
    _ ≤ 2 ^ (m * (m + 1)) * 2 ^ m := Nat.mul_le_mul_left _ h2
    _ = 2 ^ (m * (m + 1) + m) := by rw [pow_add]
    _ ≤ 2 ^ (m * (m + 3)) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

def homogenizedExponent2 (d : ℕ) (a : Fin 2 →₀ ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![d - (a 0 + a 1), a 0, a 1]

theorem degree_homogenizedExponent (d : ℕ) (a : Fin 2 →₀ ℕ) (h : a 0 + a 1 ≤ d) :
    (homogenizedExponent2 d a).degree = d := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_three]
  simp only [homogenizedExponent2, Finsupp.coe_equivFunOnFinite_symm]
  simp
  omega

theorem dehomogenize_monomial_rat (d : ℕ) (a : Fin 2 →₀ ℕ) (c : ℚ) :
    (aeval ![1, X 0, X 1] (monomial (homogenizedExponent2 d a) c) : MvPolynomial (Fin 2) ℚ) =
      monomial a c := by
  rw [aeval_monomial, monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three, Fin.prod_univ_two]
  simp [homogenizedExponent2, algebraMap_eq]

theorem exists_homogenization_rat (P : MvPolynomial (Fin 2) ℚ) :
    ∃ Q : MvPolynomial (Fin 3) ℚ, Q.IsHomogeneous P.totalDegree ∧
      (aeval ![1, X 0, X 1] Q : MvPolynomial (Fin 2) ℚ) = P := by
  refine ⟨∑ a ∈ P.support, monomial (homogenizedExponent2 P.totalDegree a) (P.coeff a), ?_, ?_⟩
  · refine IsHomogeneous.sum _ _ _ fun a ha => isHomogeneous_monomial _ ?_
    refine degree_homogenizedExponent _ _ ?_
    have h := le_totalDegree ha
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h
  · rw [map_sum]
    simp_rw [dehomogenize_monomial_rat]
    exact (as_sum P).symm

theorem dehomogenize_eq_eval_one (P : MvPolynomial (Fin 3) ℚ) :
    (aeval ![1, X 0, X 1] P : MvPolynomial (Fin 2) ℚ) =
      Polynomial.eval 1 (finSuccEquiv ℚ 2 P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
    simp [Polynomial.algebraMap_apply]
  | add p q hp hq => rw [map_add, map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, Polynomial.eval_mul, hp, aeval_X]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [finSuccEquiv_X_zero]
    · rw [finSuccEquiv_X_succ]
      simp only [Polynomial.eval_C, Matrix.cons_val_succ]
      congr 1
      fin_cases j <;> rfl

theorem finSuccEquiv_natDegree_le (P : MvPolynomial (Fin 3) ℚ) (e : ℕ) (hP : P.IsHomogeneous e) :
    (finSuccEquiv ℚ 2 P).natDegree ≤ e := by
  rw [natDegree_finSuccEquiv]
  exact (degreeOf_le_totalDegree P 0).trans hP.totalDegree_le

theorem dehomogenize_eq_sum_coeff (P : MvPolynomial (Fin 3) ℚ) :
    (aeval ![1, X 0, X 1] P : MvPolynomial (Fin 2) ℚ) =
      ∑ i ∈ Finset.range ((finSuccEquiv ℚ 2 P).natDegree + 1),
        (finSuccEquiv ℚ 2 P).coeff i := by
  rw [dehomogenize_eq_eval_one, Polynomial.eval_eq_sum_range]
  simp

theorem homogeneousComponent_dehomogenize (P : MvPolynomial (Fin 3) ℚ) (e k : ℕ) (hP : P.IsHomogeneous e)
    (hk : k ≤ e) :
    homogeneousComponent (e - k) (aeval ![1, X 0, X 1] P : MvPolynomial (Fin 2) ℚ) =
      (finSuccEquiv ℚ 2 P).coeff k := by
  have hn := finSuccEquiv_natDegree_le P e hP
  rw [dehomogenize_eq_sum_coeff, map_sum]
  have h : ∀ i ∈ Finset.range ((finSuccEquiv ℚ 2 P).natDegree + 1),
      homogeneousComponent (e - k) ((finSuccEquiv ℚ 2 P).coeff i) =
        if k = i then (finSuccEquiv ℚ 2 P).coeff i else 0 := by
    intro i hi
    have hi' : i ≤ e := by rw [Finset.mem_range] at hi; omega
    rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr
      (hP.finSuccEquiv_coeff_isHomogeneous i (e - i) (by omega)))]
    by_cases hki : k = i
    · subst hki
      simp
    · simp [hki, show e - k ≠ e - i by omega]
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq]
  split_ifs with hk'
  · rfl
  · rw [Finset.mem_range, not_lt] at hk'
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

theorem dehomogenize_injective_fixed_degree (P Q : MvPolynomial (Fin 3) ℚ) (e : ℕ) (hP : P.IsHomogeneous e)
    (hQ : Q.IsHomogeneous e)
    (h : (aeval ![1, X 0, X 1] P : MvPolynomial (Fin 2) ℚ) = aeval ![1, X 0, X 1] Q) :
    P = Q := by
  apply (finSuccEquiv ℚ 2).injective
  ext1 k
  by_cases hk : k ≤ e
  · rw [← homogeneousComponent_dehomogenize P e k hP hk, ← homogeneousComponent_dehomogenize Q e k hQ hk, h]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
        ((finSuccEquiv_natDegree_le P e hP).trans_lt (by omega)),
      Polynomial.coeff_eq_zero_of_natDegree_lt
        ((finSuccEquiv_natDegree_le Q e hQ).trans_lt (by omega))]

theorem dehomogenize_totalDegree_of_not_dvd (G : MvPolynomial (Fin 3) ℚ) (e : ℕ) (he : G.IsHomogeneous e)
    (hX : ¬ X 0 ∣ G) :
    (aeval ![1, X 0, X 1] G : MvPolynomial (Fin 2) ℚ).totalDegree = e := by
  apply le_antisymm
  · rw [dehomogenize_eq_sum_coeff]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
    have hi' : i ≤ e := by
      have := finSuccEquiv_natDegree_le G e he
      rw [Finset.mem_range] at hi
      omega
    exact ((he.finSuccEquiv_coeff_isHomogeneous i (e - i) (by omega)).totalDegree_le).trans
      (Nat.sub_le e i)
  · by_contra hlt
    rw [not_le] at hlt
    have h0 := homogeneousComponent_dehomogenize G e 0 he (Nat.zero_le e)
    rw [Nat.sub_zero, homogeneousComponent_eq_zero _ _ hlt] at h0
    apply hX
    obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr h0.symm
    refine ⟨(finSuccEquiv ℚ 2).symm q, ?_⟩
    apply (finSuccEquiv ℚ 2).injective
    rw [map_mul, AlgEquiv.apply_symm_apply, finSuccEquiv_X_zero, hq]

theorem irreducible_dehomogenize2 (G : MvPolynomial (Fin 3) ℚ) (e : ℕ) (hirr : Irreducible G)
    (he : G.IsHomogeneous e) (hX : ¬ X 0 ∣ G) :
    Irreducible (aeval ![1, X 0, X 1] G : MvPolynomial (Fin 2) ℚ) := by
  have hD := dehomogenize_totalDegree_of_not_dvd G e he hX
  have hGNonneg : G ≠ 0 := by
    rintro rfl
    exact hX (dvd_zero _)
  have hD0 : (aeval ![1, X 0, X 1] G : MvPolynomial (Fin 2) ℚ) ≠ 0 := fun h =>
    hGNonneg (dehomogenize_injective_fixed_degree G 0 e he (isHomogeneous_zero _ _ _) (by rw [h, map_zero]))
  refine ⟨fun hu => ?_, fun A B hAB => ?_⟩
  · obtain ⟨r, hr, hDAux5⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
    have he0 : e = 0 := by rw [← hD, hDAux5, totalDegree_C]
    subst he0
    have hGAux8 : G = C r :=
      dehomogenize_injective_fixed_degree G (C r) 0 he (isHomogeneous_C (σ := Fin 3) r) (by rw [hDAux5]; simp)
    rw [hGAux8] at hirr
    exact hirr.not_isUnit (hr.map C)
  · have hNonneg : A ≠ 0 := by
      rintro rfl
      exact hD0 (by rw [hAB, zero_mul])
    have hB0 : B ≠ 0 := by
      rintro rfl
      exact hD0 (by rw [hAB, mul_zero])
    obtain ⟨A', hA', hAHomogenize⟩ := exists_homogenization_rat A
    obtain ⟨B', hB', hBPrimeEq⟩ := exists_homogenization_rat B
    have hProdBound : (A' * B').IsHomogeneous e := by
      rw [← hD, hAB, totalDegree_mul_of_isDomain hNonneg hB0]
      exact hA'.mul hB'
    have hG' : G = A' * B' := dehomogenize_injective_fixed_degree G (A' * B') e he hProdBound (by
      rw [map_mul, hAHomogenize, hBPrimeEq]
      exact hAB)
    rcases hirr.isUnit_or_isUnit hG' with h | h
    · left
      rw [← hAHomogenize]
      exact h.map _
    · right
      rw [← hBPrimeEq]
      exact h.map _

theorem framePolynomial_map_rat (G : MvPolynomial (Fin 3) ℤ) (al x0 x1 : ℤ) :
    map (Int.castRingHom ℚ) (framePolynomial G al x0 x1) =
      aeval ![(1 : MvPolynomial (Fin 2) ℚ), X 0, X 1]
        (aeval (![X 0 - C (al : ℚ) * X 1 + C (x0 : ℚ) * X 2, X 1 + C (x1 : ℚ) * X 2, X 2] :
          Fin 3 → MvPolynomial (Fin 3) ℚ) (map (Int.castRingHom ℚ) G)) := by
  unfold framePolynomial
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp, aeval_X, map_X]
    congr 1
    fin_cases i <;> (simp [ratio_scalar_descends, frameCoefficients]; try ring)

theorem coordinateChange_comp_inverse (al x0 x1 : ℤ) :
    (aeval (![X 0 - C (al : ℚ) * X 1 + C (x0 : ℚ) * X 2, X 1 + C (x1 : ℚ) * X 2, X 2] :
          Fin 3 → MvPolynomial (Fin 3) ℚ)).comp
      (aeval (![X 0 + C (al : ℚ) * X 1 - C ((x0 : ℚ) + al * x1) * X 2, X 1 - C (x1 : ℚ) * X 2,
          X 2] : Fin 3 → MvPolynomial (Fin 3) ℚ)) = AlgHom.id ℚ _ := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> (simp; try ring)

theorem inverse_comp_coordinateChange (al x0 x1 : ℤ) :
    (aeval (![X 0 + C (al : ℚ) * X 1 - C ((x0 : ℚ) + al * x1) * X 2, X 1 - C (x1 : ℚ) * X 2,
          X 2] : Fin 3 → MvPolynomial (Fin 3) ℚ)).comp
      (aeval (![X 0 - C (al : ℚ) * X 1 + C (x0 : ℚ) * X 2, X 1 + C (x1 : ℚ) * X 2, X 2] :
          Fin 3 → MvPolynomial (Fin 3) ℚ)) = AlgHom.id ℚ _ := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> (simp; try ring)

theorem coordinateChange_homogeneous (al x0 x1 : ℤ) (i : Fin 3) :
    ((![X 0 - C (al : ℚ) * X 1 + C (x0 : ℚ) * X 2, X 1 + C (x1 : ℚ) * X 2, X 2] :
          Fin 3 → MvPolynomial (Fin 3) ℚ) i).IsHomogeneous 1 := by
  fin_cases i
  · exact ((isHomogeneous_X ℚ 0).sub (isHomogeneous_C_mul_X _ 1)).add (isHomogeneous_C_mul_X _ 2)
  · exact (isHomogeneous_X ℚ 1).add (isHomogeneous_C_mul_X _ 2)
  · exact isHomogeneous_X ℚ 2

theorem coordinateChange_eval_at_centre (G : MvPolynomial (Fin 3) ℤ) (al x0 x1 : ℤ) :
    eval ![(0 : ℚ), 0, 1]
        (aeval (![X 0 - C (al : ℚ) * X 1 + C (x0 : ℚ) * X 2, X 1 + C (x1 : ℚ) * X 2, X 2] :
          Fin 3 → MvPolynomial (Fin 3) ℚ) (map (Int.castRingHom ℚ) G)) =
      ((eval ![x0, x1, 1] G : ℤ) : ℚ) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]; push_cast; ring
  | mul_X p i hp =>
    simp only [map_mul, hp, aeval_X, map_X, eval_X]
    push_cast
    congr 1
    fin_cases i <;> simp

theorem framePolynomial_irreducible (G : MvPolynomial (Fin 3) ℤ) (e : ℕ)
    (hirr : Irreducible (map (Int.castRingHom ℚ) G)) (he : G.IsHomogeneous e) (he1 : 1 ≤ e)
    (al x0 x1 : ℤ) (hc : eval ![x0, x1, 1] G ≠ 0) :
    Irreducible (map (Int.castRingHom ℚ) (framePolynomial G al x0 x1)) := by
  let E := AlgEquiv.ofAlgHom _ _ (coordinateChange_comp_inverse al x0 x1) (inverse_comp_coordinateChange al x0 x1)
  have hF : Irreducible (E (map (Int.castRingHom ℚ) G)) := (MulEquiv.irreducible_iff E).mpr hirr
  have hFEq := (he.map (Int.castRingHom ℚ)).aeval _ (coordinateChange_homogeneous al x0 x1)
  rw [one_mul] at hFEq
  rw [framePolynomial_map_rat]
  refine irreducible_dehomogenize2 _ e hF hFEq ?_
  rintro ⟨Q, hQ⟩
  have h0 := congrArg (eval ![(0 : ℚ), 0, 1]) hQ
  change eval ![(0 : ℚ), 0, 1] (aeval (![X 0 - C (al : ℚ) * X 1 + C (x0 : ℚ) * X 2,
    X 1 + C (x1 : ℚ) * X 2, X 2] : Fin 3 → MvPolynomial (Fin 3) ℚ) (map (Int.castRingHom ℚ) G)) =
    eval ![(0 : ℚ), 0, 1] (X 0 * Q) at h0
  rw [coordinateChange_eval_at_centre, map_mul, eval_X] at h0
  simp at h0
  exact hc h0

theorem support_degree_mul_lt {σ : Type} (Q R : MvPolynomial σ ℤ) (n m : ℕ)
    (hQ : ∀ d ∈ Q.support, d.degree < n) (hR : R.totalDegree ≤ m) :
    ∀ d ∈ (Q * R).support, d.degree < n + m := by
  classical
  intro d hd
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (support_mul Q R hd)
  have hb' : b.degree ≤ m := le_trans (le_of_eq rfl) ((le_totalDegree hb).trans hR)
  rw [map_add]
  exact Nat.add_lt_add_of_lt_of_le (hQ a ha) hb'

theorem support_degree_add_lt {σ : Type} (P Q : MvPolynomial σ ℤ) (n : ℕ)
    (hP : ∀ d ∈ P.support, d.degree < n) (hQ : ∀ d ∈ Q.support, d.degree < n) :
    ∀ d ∈ (P + Q).support, d.degree < n := by
  classical
  intro d hd
  rcases Finset.mem_union.mp (support_add hd) with h | h
  exacts [hP d h, hQ d h]

theorem support_degree_sum_lt {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) (n : ℕ)
    (hf : ∀ i ∈ s, ∀ d ∈ (f i).support, d.degree < n) :
    ∀ d ∈ (∑ i ∈ s, f i).support, d.degree < n := by
  classical
  intro d hd
  obtain ⟨i, hi, hd'⟩ := Finset.mem_biUnion.mp (support_sum hd)
  exact hf i hi d hd'

theorem support_degree_prod_sub_prod_lt {σ ι : Type} (s : Finset ι) (a b : ι → MvPolynomial σ ℤ)
    (k : ι → ℕ) (hab : ∀ i ∈ s, ∀ d ∈ (a i - b i).support, d.degree < k i)
    (ha : ∀ i ∈ s, (a i).totalDegree ≤ k i) (hb : ∀ i ∈ s, (b i).totalDegree ≤ k i) :
    ∀ d ∈ (∏ i ∈ s, a i - ∏ i ∈ s, b i).support, d.degree < ∑ i ∈ s, k i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    have hs := Finset.mem_insert_self i s
    have hsub : ∀ j ∈ s, j ∈ insert i s := fun j hj => Finset.mem_insert_of_mem hj
    have e1 : a i * ∏ j ∈ s, a j - b i * ∏ j ∈ s, b j =
        (a i - b i) * ∏ j ∈ s, a j + (∏ j ∈ s, a j - ∏ j ∈ s, b j) * b i := by ring
    rw [e1]
    refine support_degree_add_lt _ _ _ (support_degree_mul_lt _ _ _ _ (hab i hs) ?_) ?_
    · exact (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun j hj => ha j (hsub j hj))
    · rw [add_comm]
      exact support_degree_mul_lt _ _ _ _ (ih (fun j hj => hab j (hsub j hj))
        (fun j hj => ha j (hsub j hj)) (fun j hj => hb j (hsub j hj))) (hb i hs)

theorem support_degree_pow_sub_pow_lt {σ : Type} (a b : MvPolynomial σ ℤ) (n : ℕ)
    (hab : ∀ d ∈ (a - b).support, d.degree < 1) (ha : a.totalDegree ≤ 1)
    (hb : b.totalDegree ≤ 1) : ∀ d ∈ (a ^ n - b ^ n).support, d.degree < n := by
  have h := support_degree_prod_sub_prod_lt (Finset.range n) (fun _ => a) (fun _ => b) (fun _ => 1)
    (fun _ _ => hab) (fun _ _ => ha) (fun _ _ => hb)
  simpa using h

theorem support_degree_aeval_sub_aeval_lt {σ τ : Type} (G : MvPolynomial σ ℤ) (e : ℕ)
    (he : G.IsHomogeneous e) (a b : σ → MvPolynomial τ ℤ)
    (hab : ∀ i, ∀ d ∈ (a i - b i).support, d.degree < 1)
    (ha : ∀ i, (a i).totalDegree ≤ 1) (hb : ∀ i, (b i).totalDegree ≤ 1) :
    ∀ d ∈ (aeval a G - aeval b G).support, d.degree < e := by
  classical
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, ← Finset.sum_sub_distrib]
  refine support_degree_sum_lt _ _ _ fun c hc => ?_
  rw [← mul_sub, mul_comm]
  have hce : c.degree = e := (he.degree_eq_sum_deg_support hc).symm
  have hPowBound8 : ∀ (p : MvPolynomial τ ℤ) (n : ℕ), p.totalDegree ≤ 1 → (p ^ n).totalDegree ≤ n :=
    fun p n hp => (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left n hp)
  have h := support_degree_mul_lt _ (algebraMap ℤ (MvPolynomial τ ℤ) (G.coeff c)) _ 0
    (support_degree_prod_sub_prod_lt c.support (fun i => a i ^ c i) (fun i => b i ^ c i) (fun i => c i)
      (fun i _ => support_degree_pow_sub_pow_lt _ _ _ (hab i) (ha i) (hb i))
      (fun i _ => hPowBound8 _ _ (ha i)) (fun i _ => hPowBound8 _ _ (hb i)))
    (by rw [algebraMap_eq, totalDegree_C])
  rw [add_zero, ← Finsupp.degree_apply, hce] at h
  exact h

theorem linearPart_homogeneous (c : Fin 4 → Fin 3 → ℤ) (i : Fin 4) :
    (ratio_scalar_descends c 0 (X 0 : MvPolynomial (Fin 2) ℤ) (X 1) i).IsHomogeneous 1 := by
  unfold ratio_scalar_descends
  rw [mul_zero, zero_add, ← eq_intCast (C : ℤ →+* MvPolynomial (Fin 2) ℤ) (c i 1),
    ← eq_intCast (C : ℤ →+* MvPolynomial (Fin 2) ℤ) (c i 2)]
  exact (isHomogeneous_C_mul_X _ _).add (isHomogeneous_C_mul_X _ _)

theorem affineForm_sub_linearPart_degree_lt (c : Fin 4 → Fin 3 → ℤ) (i : Fin 4) :
    ∀ d ∈ (ratio_scalar_descends c 1 (X 0 : MvPolynomial (Fin 2) ℤ) (X 1) i -
      ratio_scalar_descends c 0 (X 0) (X 1) i).support, d.degree < 1 := by
  have h : ratio_scalar_descends c 1 (X 0 : MvPolynomial (Fin 2) ℤ) (X 1) i - ratio_scalar_descends c 0 (X 0) (X 1) i =
      C (c i 0) := by
    unfold ratio_scalar_descends
    rw [eq_intCast (C : ℤ →+* MvPolynomial (Fin 2) ℤ)]
    ring
  rw [h]
  intro d hd
  rw [MvPolynomial.mem_support_iff, coeff_C] at hd
  split_ifs at hd with h0
  · subst h0; simp
  · exact absurd rfl hd

theorem aeval_aeval_int2 {σ τ S : Type} [CommSemiring S] [Algebra ℤ S] (f : τ → S)
    (g : σ → MvPolynomial τ ℤ) (φ : MvPolynomial σ ℤ) :
    aeval f (aeval g φ) = aeval (fun i => aeval f (g i)) φ := by
  rw [aeval_eq_bind₁ g, aeval_bind₁]

theorem eq_single_of_degree_and_exponent (e : ℕ) (d : Fin 2 →₀ ℕ) (hd : d.degree = e)
    (h : d 0 = 0 ∨ d 1 = e) : d = Finsupp.single 1 e := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hd
  ext i
  fin_cases i <;> simp <;> omega

theorem binary_form_degree_and_top_coeff (L : MvPolynomial (Fin 2) ℤ) (e : ℕ) (hL : L.IsHomogeneous e) :
    (aeval ![1, Polynomial.X] L : Polynomial ℚ).natDegree ≤ e ∧
      (aeval ![1, Polynomial.X] L : Polynomial ℚ).coeff e = ((eval ![0, 1] L : ℤ) : ℚ) := by
  classical
  have hsum : (aeval ![1, Polynomial.X] L : Polynomial ℚ) =
      ∑ d ∈ L.support, Polynomial.C ((L.coeff d : ℤ) : ℚ) * Polynomial.X ^ d 1 := by
    rw [aeval_def, eval₂_eq']
    refine Finset.sum_congr rfl fun d _ => ?_
    simp [Fin.prod_univ_two]
  have hdeg : ∀ d ∈ L.support, d.degree = e := fun d hd =>
    (hL.degree_eq_sum_deg_support hd).symm
  have hRealization : eval ![0, 1] L = L.coeff (Finsupp.single 1 e) := by
    rw [eval_eq']
    rw [Finset.sum_eq_single (Finsupp.single 1 e)]
    · simp [Fin.prod_univ_two]
    · intro b hb hNonzero
      have h0 : b 0 ≠ 0 := fun h0 => hNonzero (eq_single_of_degree_and_exponent e b (hdeg b hb) (Or.inl h0))
      simp [Fin.prod_univ_two, zero_pow h0]
    · intro hn
      rw [notMem_support_iff.mp hn, zero_mul]
  refine ⟨?_, ?_⟩
  · rw [hsum]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
    have := Finsupp.le_degree 1 d
    rwa [hdeg d hd] at this
  · rw [hsum, Polynomial.finsetSum_coeff, hRealization]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single (Finsupp.single 1 e)]
    · simp
    · intro b hb hNonzero
      split_ifs with h
      · exact absurd (eq_single_of_degree_and_exponent e b (hdeg b hb) (Or.inr h.symm)) hNonzero
      · rfl
    · intro hn
      simp [notMem_support_iff.mp hn]


theorem framePolynomial_degree_and_top (G : MvPolynomial (Fin 3) ℤ) (e : ℕ) (he : G.IsHomogeneous e) (al x0 x1 : ℤ)
    (hc : eval ![x0, x1, 1] G ≠ 0) :
    (framePolynomial G al x0 x1).totalDegree = e ∧
      top (framePolynomial G al x0 x1) = aeval ![Polynomial.C (x0 : ℚ) * Polynomial.X - Polynomial.C (al : ℚ),
        1 + Polynomial.C (x1 : ℚ) * Polynomial.X, Polynomial.X] G ∧
      (aeval ![Polynomial.C (x0 : ℚ) * Polynomial.X - Polynomial.C (al : ℚ),
        1 + Polynomial.C (x1 : ℚ) * Polynomial.X, Polynomial.X] G : Polynomial ℚ).natDegree =
        e := by
  have hGNonneg : G ≠ 0 := by
    rintro rfl
    simp at hc
  obtain ⟨L, hLDef⟩ : ∃ L, L = aeval (fun j : Fin 3 =>
      ratio_scalar_descends (frameCoefficients al x0 x1) 0 (X 0 : MvPolynomial (Fin 2) ℤ) (X 1) j.castSucc) G := ⟨_, rfl⟩
  have hLSuccEq : L.IsHomogeneous e := by
    rw [hLDef]
    simpa using he.aeval _ (fun j => linearPart_homogeneous (frameCoefficients al x0 x1) j.castSucc)
  have hLow4 : ∀ d ∈ (framePolynomial G al x0 x1 - L).support, d.degree < e := by
    rw [hLDef]
    exact support_degree_aeval_sub_aeval_lt G e he _ _ (fun i => affineForm_sub_linearPart_degree_lt _ _)
      (fun i => affineForm_totalDegree_le_one _ _) (fun i => (linearPart_homogeneous _ _).totalDegree_le)
  have hcomp : homogeneousComponent e (framePolynomial G al x0 x1) = L := by
    have h : framePolynomial G al x0 x1 = L + (framePolynomial G al x0 x1 - L) := by ring
    rw [h, map_add, homogeneousComponent_eq_self hLSuccEq,
      homogeneousComponent_eq_zero' e _ fun d hd => (hLow4 d hd).ne, add_zero]
  have hVal2 : eval ![0, 1] L = eval ![x0, x1, 1] G := by
    have hk : ∀ {σ : Type} (f : σ → ℤ) (p : MvPolynomial σ ℤ), eval f p = aeval f p :=
      fun f p => by rw [aeval_eq_eval₂Hom, Algebra.algebraMap_self]; rfl
    rw [hk, hk, hLDef, aeval_aeval_int2]
    refine congrArg (fun f => aeval f G) (funext fun j => ?_)
    fin_cases j <;> simp [ratio_scalar_descends, frameCoefficients]
  have hLBound : L ≠ 0 := by
    rintro rfl
    rw [map_zero] at hVal2
    exact hc hVal2.symm
  have hDegree : (framePolynomial G al x0 x1).totalDegree = e := by
    refine le_antisymm ?_ ?_
    · exact (totalDegree_aeval_le_of_linear4 G _ fun i => affineForm_totalDegree_le_one _ _).trans
        (he.totalDegree hGNonneg).le
    · by_contra h
      have h0 := homogeneousComponent_eq_zero e _ (not_le.mp h)
      rw [hcomp] at h0
      exact hLBound h0
  have hT : (aeval ![1, Polynomial.X] L : Polynomial ℚ) =
      aeval ![Polynomial.C (x0 : ℚ) * Polynomial.X - Polynomial.C (al : ℚ),
        1 + Polynomial.C (x1 : ℚ) * Polynomial.X, Polynomial.X] G := by
    rw [hLDef, aeval_aeval_int2]
    refine congrArg (fun f => aeval f G) (funext fun j => ?_)
    fin_cases j <;> simp [ratio_scalar_descends, frameCoefficients] <;> ring
  refine ⟨hDegree, ?_, ?_⟩
  · unfold top
    rw [hDegree, hcomp, hT]
  · rw [← hT]
    have h := binary_form_degree_and_top_coeff L e hLSuccEq
    refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero h.1 ?_
    rw [h.2, hVal2]
    exact_mod_cast hc

theorem linear_degree_and_coeff {R : Type} [CommRing R] (c d : R) :
    (Polynomial.C c + Polynomial.C d * Polynomial.X : Polynomial R).natDegree ≤ 1 ∧
      (Polynomial.C c + Polynomial.C d * Polynomial.X : Polynomial R).coeff 1 = d := by
  constructor
  · rw [add_comm]; exact Polynomial.natDegree_linear_le
  · simp [Polynomial.coeff_C]

theorem linear_prod_degree_and_top_coeff {R : Type} [CommRing R] (c d : Fin 3 → R) (m : Fin 3 →₀ ℕ) :
    (∏ i, (Polynomial.C (c i) + Polynomial.C (d i) * Polynomial.X) ^ m i).natDegree ≤
        m 0 + m 1 + m 2 ∧
      (∏ i, (Polynomial.C (c i) + Polynomial.C (d i) * Polynomial.X) ^ m i).coeff
        (m 0 + m 1 + m 2) = ∏ i, d i ^ m i := by
  have hd : ∀ i, ((Polynomial.C (c i) + Polynomial.C (d i) * Polynomial.X) ^ m i).natDegree
      ≤ m i := fun i =>
    (Polynomial.natDegree_pow_le_of_le (m i) (linear_degree_and_coeff (c i) (d i)).1).trans (by simp)
  have hc : ∀ i, ((Polynomial.C (c i) + Polynomial.C (d i) * Polynomial.X) ^ m i).coeff (m i)
      = d i ^ m i := fun i => by
    have h := Polynomial.coeff_pow_of_natDegree_le (m := m i) (linear_degree_and_coeff (c i) (d i)).1
    rwa [mul_one, (linear_degree_and_coeff (c i) (d i)).2] at h
  rw [Fin.prod_univ_three, Fin.prod_univ_three]
  have hPair2 := Polynomial.natDegree_mul_le.trans (add_le_add (hd 0) (hd 1))
  refine ⟨Polynomial.natDegree_mul_le.trans (add_le_add hPair2 (hd 2)), ?_⟩
  rw [Polynomial.coeff_mul_add_eq_of_natDegree_le hPair2 (hd 2),
    Polynomial.coeff_mul_add_eq_of_natDegree_le (hd 0) (hd 1), hc, hc, hc]

theorem coeff_natDegree_mul_le (p q : Polynomial (Polynomial ℚ)) (n k : ℕ)
    (hp : ∀ i, (p.coeff i).natDegree ≤ n) (hq : ∀ i, (q.coeff i).natDegree ≤ k) :
    ∀ i, ((p * q).coeff i).natDegree ≤ n + k := by
  intro i
  rw [Polynomial.coeff_mul]
  exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun x _ =>
    Polynomial.natDegree_mul_le.trans (add_le_add (hp _) (hq _))

theorem coeff_natDegree_pow_le (p : Polynomial (Polynomial ℚ)) (n : ℕ)
    (hp : ∀ i, (p.coeff i).natDegree ≤ n) : ∀ k i, ((p ^ k).coeff i).natDegree ≤ k * n := by
  intro k
  induction k with
  | zero =>
    intro i
    rw [pow_zero, zero_mul, Nat.le_zero, Polynomial.coeff_one]
    split_ifs <;> simp
  | succ k ih =>
    intro i
    rw [pow_succ]
    exact (coeff_natDegree_mul_le _ _ _ _ ih hp i).trans (Nat.succ_mul k n).ge

theorem linear_coeff_natDegree_le_one (c d : Polynomial ℚ) (hc : c.natDegree ≤ 1) (hd : d.natDegree ≤ 1) :
    ∀ i, ((Polynomial.C c + Polynomial.C d * Polynomial.X).coeff i).natDegree ≤ 1 := by
  intro i
  have h1 : ((Polynomial.C c).coeff i).natDegree ≤ 1 := by
    rw [Polynomial.coeff_C]; split_ifs <;> simp [hc]
  have h2 : ((Polynomial.C d * Polynomial.X).coeff i).natDegree ≤ 1 := by
    rw [Polynomial.coeff_C_mul_X]; split_ifs <;> simp [hd]
  rw [Polynomial.coeff_add]
  exact (Polynomial.natDegree_add_le _ _).trans (max_le h1 h2)

theorem linear_prod_coeff_natDegree_le (c d : Fin 3 → Polynomial ℚ) (hc : ∀ j, (c j).natDegree ≤ 1)
    (hd : ∀ j, (d j).natDegree ≤ 1) (m : Fin 3 →₀ ℕ) (i : ℕ) :
    ((∏ j, (Polynomial.C (c j) + Polynomial.C (d j) * Polynomial.X) ^ m j).coeff i).natDegree
      ≤ m 0 + m 1 + m 2 := by
  have h := fun j => coeff_natDegree_pow_le _ 1 (linear_coeff_natDegree_le_one (c j) (d j) (hc j) (hd j)) (m j)
  rw [Fin.prod_univ_three]
  simpa using coeff_natDegree_mul_le _ _ _ _ (coeff_natDegree_mul_le _ _ _ _ (h 0) (h 1)) (h 2) i

theorem homogeneous_linear_aeval_bounds (G : MvPolynomial (Fin 3) ℤ) (e : ℕ) (he : G.IsHomogeneous e)
    (c d : Fin 3 → Polynomial ℚ) :
    (aeval (fun j => Polynomial.C (c j) + Polynomial.C (d j) * Polynomial.X) G :
        Polynomial (Polynomial ℚ)).natDegree ≤ e ∧
      (aeval (fun j => Polynomial.C (c j) + Polynomial.C (d j) * Polynomial.X) G :
        Polynomial (Polynomial ℚ)).coeff e = aeval d G ∧
      ((∀ j, (c j).natDegree ≤ 1) → (∀ j, (d j).natDegree ≤ 1) →
        ∀ i, ((aeval (fun j => Polynomial.C (c j) + Polynomial.C (d j) * Polynomial.X) G :
          Polynomial (Polynomial ℚ)).coeff i).natDegree ≤ e) := by
  have hsum : ∀ m ∈ G.support, m 0 + m 1 + m 2 = e := fun m hm => by
    have h := he (mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using h
  have hz : ∀ z : ℤ, algebraMap ℤ (Polynomial (Polynomial ℚ)) z =
      Polynomial.C (algebraMap ℤ (Polynomial ℚ) z) := fun z => by simp
  have hZero : ∀ z : ℤ, (algebraMap ℤ (Polynomial ℚ) z).natDegree = 0 := fun z => by simp
  rw [aeval_def, eval₂_eq', aeval_def, eval₂_eq']
  refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_, ?_, fun hc hd i => ?_⟩
  · rw [hz]
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      (((linear_prod_degree_and_top_coeff c d m).1).trans (hsum m hm).le)
  · rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [hz, Polynomial.coeff_C_mul, ← hsum m hm, (linear_prod_degree_and_top_coeff c d m).2]
  · rw [Polynomial.finsetSum_coeff]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
    rw [hz, Polynomial.coeff_C_mul]
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [hZero, zero_add, ← hsum m hm]
    exact linear_prod_coeff_natDegree_le c d hc hd m i

theorem generic_top_irreducible (G : MvPolynomial (Fin 3) ℤ) (e : ℕ)
    (hirr : Irreducible (map (Int.castRingHom ℚ) G)) (he : G.IsHomogeneous e)
    (x0 x1 : ℤ) (hc : eval ![x0, x1, 1] G ≠ 0) :
    Irreducible (aeval ![Polynomial.C (Polynomial.C (x0 : ℚ)) * Polynomial.X -
        Polynomial.C Polynomial.X, 1 + Polynomial.C (Polynomial.C (x1 : ℚ)) * Polynomial.X,
        Polynomial.X] G : Polynomial (Polynomial ℚ)) := by
  set IsCompatible7 := map (Int.castRingHom ℚ) G with hQParam
  set w : Fin 3 → MvPolynomial (Fin 3) ℚ :=
    ![C (x0 : ℚ) * X 2 - X 1, X 0 + C (x1 : ℚ) * X 2, X 2] with hw
  let φ : MvPolynomial (Fin 3) ℚ ≃ₐ[ℚ] MvPolynomial (Fin 3) ℚ :=
    AlgEquiv.ofAlgHom (aeval w) (aeval ![X 1 - C (x1 : ℚ) * X 2, C (x0 : ℚ) * X 2 - X 0, X 2])
      (algHom_ext fun i => by fin_cases i <;> simp [hw])
      (algHom_ext fun i => by fin_cases i <;> simp [hw])
  have hF : Irreducible (aeval w IsCompatible7) := (MulEquiv.irreducible_iff φ).mpr hirr
  have hw1 : ∀ i, (w i).IsHomogeneous 1 := by
    intro i
    fin_cases i
    · exact (isHomogeneous_C_mul_X _ _).sub (isHomogeneous_X _ _)
    · exact (isHomogeneous_X _ _).add (isHomogeneous_C_mul_X _ _)
    · exact isHomogeneous_X _ _
  have hCard : (aeval w IsCompatible7).IsHomogeneous e := by
    simpa using (he.map (Int.castRingHom ℚ)).aeval w hw1
  have hRealization : (eval ![(0 : ℚ), 0, 1]).comp ((aeval w).toRingHom.comp
      (map (Int.castRingHom ℚ))) = (Int.castRingHom ℚ).comp (eval ![x0, x1, 1]) :=
    ringHom_ext (fun r => by simp) (fun i => by fin_cases i <;> simp [hw])
  have hX : ¬ X 0 ∣ aeval w IsCompatible7 := by
    rintro ⟨q, hq⟩
    have h := RingHom.congr_fun hRealization G
    change (eval ![(0 : ℚ), 0, 1]) (aeval w IsCompatible7) =
      (Int.castRingHom ℚ) (eval ![x0, x1, 1] G) at h
    rw [hq, eval_mul, eval_X] at h
    simp at h
    exact hc (by exact_mod_cast h.symm)
  have hQ := irreducible_dehomogenize2 (aeval w IsCompatible7) e hF hCard hX
  let f : MvPolynomial (Fin 2) ℚ →+* Polynomial (Polynomial ℚ) :=
    (aeval (R := ℚ) (![Polynomial.C Polynomial.X, Polynomial.X] :
      Fin 2 → Polynomial (Polynomial ℚ))).toRingHom
  let g : Polynomial (Polynomial ℚ) →+* MvPolynomial (Fin 2) ℚ :=
    Polynomial.eval₂RingHom
      (Polynomial.eval₂RingHom (C : ℚ →+* MvPolynomial (Fin 2) ℚ) (X 0)) (X 1)
  let ψ : MvPolynomial (Fin 2) ℚ ≃+* Polynomial (Polynomial ℚ) :=
    RingEquiv.ofRingHom f g
      (Polynomial.ringHom_ext' (Polynomial.ringHom_ext (fun q => by simp [f, g]) (by simp [f, g]))
        (by simp [f, g]))
      (ringHom_ext (fun r => by simp [f, g]) (fun i => by fin_cases i <;> simp [f, g]))
  have key : f.comp ((aeval ![1, X 0, X 1]).toRingHom.comp ((aeval w).toRingHom.comp
      (map (Int.castRingHom ℚ)))) = (aeval ![Polynomial.C (Polynomial.C (x0 : ℚ)) *
        Polynomial.X - Polynomial.C Polynomial.X,
        1 + Polynomial.C (Polynomial.C (x1 : ℚ)) * Polynomial.X, Polynomial.X]).toRingHom :=
    ringHom_ext (fun r => by simp [f]) (fun i => by fin_cases i <;> simp [f, hw])
  have h := (MulEquiv.irreducible_iff ψ).mpr hQ
  have h2 : ψ (aeval ![1, X 0, X 1] (aeval w IsCompatible7)) = aeval ![Polynomial.C (Polynomial.C
      (x0 : ℚ)) * Polynomial.X - Polynomial.C Polynomial.X,
      1 + Polynomial.C (Polynomial.C (x1 : ℚ)) * Polynomial.X, Polynomial.X] G :=
    RingHom.congr_fun key G
  rwa [h2] at h

theorem generic_top_properties (G : MvPolynomial (Fin 3) ℤ) (e : ℕ)
    (hirr : Irreducible (map (Int.castRingHom ℚ) G)) (he : G.IsHomogeneous e) (he1 : 1 ≤ e)
    (x0 x1 : ℤ) (hc : eval ![x0, x1, 1] G ≠ 0) :
    Irreducible (aeval ![Polynomial.C (Polynomial.C (x0 : ℚ)) * Polynomial.X -
        Polynomial.C Polynomial.X, 1 + Polynomial.C (Polynomial.C (x1 : ℚ)) * Polynomial.X,
        Polynomial.X] G : Polynomial (Polynomial ℚ)) ∧
      (aeval ![Polynomial.C (Polynomial.C (x0 : ℚ)) * Polynomial.X -
        Polynomial.C Polynomial.X, 1 + Polynomial.C (Polynomial.C (x1 : ℚ)) * Polynomial.X,
        Polynomial.X] G : Polynomial (Polynomial ℚ)).natDegree = e ∧
      (aeval ![Polynomial.C (Polynomial.C (x0 : ℚ)) * Polynomial.X -
        Polynomial.C Polynomial.X, 1 + Polynomial.C (Polynomial.C (x1 : ℚ)) * Polynomial.X,
        Polynomial.X] G : Polynomial (Polynomial ℚ)).leadingCoeff =
        Polynomial.C ((eval ![x0, x1, 1] G : ℤ) : ℚ) ∧
      (∀ i, ((aeval ![Polynomial.C (Polynomial.C (x0 : ℚ)) * Polynomial.X -
        Polynomial.C Polynomial.X, 1 + Polynomial.C (Polynomial.C (x1 : ℚ)) * Polynomial.X,
        Polynomial.X] G : Polynomial (Polynomial ℚ)).coeff i).natDegree ≤ e) ∧
      ∀ al : ℤ, (aeval ![Polynomial.C (Polynomial.C (x0 : ℚ)) * Polynomial.X -
        Polynomial.C Polynomial.X, 1 + Polynomial.C (Polynomial.C (x1 : ℚ)) * Polynomial.X,
        Polynomial.X] G : Polynomial (Polynomial ℚ)).map (Polynomial.evalRingHom (al : ℚ)) =
        aeval ![Polynomial.C (x0 : ℚ) * Polynomial.X - Polynomial.C (al : ℚ),
          1 + Polynomial.C (x1 : ℚ) * Polynomial.X, Polynomial.X] G := by
  have hGenericTop := generic_top_irreducible G e hirr he x0 x1 hc
  set v : Fin 3 → Polynomial (Polynomial ℚ) := ![Polynomial.C (Polynomial.C (x0 : ℚ)) *
    Polynomial.X - Polynomial.C Polynomial.X,
    1 + Polynomial.C (Polynomial.C (x1 : ℚ)) * Polynomial.X, Polynomial.X] with hvDef
  set c : Fin 3 → Polynomial ℚ := ![-Polynomial.X, 1, 0] with hcEq
  set d : Fin 3 → Polynomial ℚ := ![Polynomial.C (x0 : ℚ), Polynomial.C (x1 : ℚ), 1]
    with hdDef2
  have hWitness : v = fun j => Polynomial.C (c j) + Polynomial.C (d j) * Polynomial.X := by
    funext j
    fin_cases j <;> simp [hvDef, hcEq, hdDef2] <;> ring
  have hDLeG : aeval d G = Polynomial.C ((eval ![x0, x1, 1] G : ℤ) : ℚ) := by
    have key : (aeval d).toRingHom = (Polynomial.C : ℚ →+* Polynomial ℚ).comp
        ((Int.castRingHom ℚ).comp (eval ![x0, x1, 1])) :=
      ringHom_ext (fun r => by simp) (fun i => by fin_cases i <;> simp [hdDef2])
    exact RingHom.congr_fun key G
  obtain ⟨h1, h2, h3⟩ := homogeneous_linear_aeval_bounds G e he c d
  rw [← hWitness] at h1 h2 h3
  have hNonzero : (aeval v G).coeff e ≠ 0 := by
    rw [h2, hDLeG, Ne, Polynomial.C_eq_zero]
    exact_mod_cast hc
  have hdeg : (aeval v G).natDegree = e := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero h1 hNonzero
  refine ⟨hGenericTop, hdeg, ?_, h3 (fun j => by fin_cases j <;> simp [hcEq])
    (fun j => by fin_cases j <;> simp [hdDef2]), fun al => ?_⟩
  · rw [Polynomial.leadingCoeff, hdeg, h2, hDLeG]
  · have key : (Polynomial.mapRingHom (Polynomial.evalRingHom (al : ℚ))).comp
        (aeval v).toRingHom = (aeval ![Polynomial.C (x0 : ℚ) * Polynomial.X -
          Polynomial.C (al : ℚ), 1 + Polynomial.C (x1 : ℚ) * Polynomial.X,
          Polynomial.X]).toRingHom :=
      ringHom_ext (R := ℤ) (fun r => by simp) (fun i => by fin_cases i <;> simp [hvDef])
    exact RingHom.congr_fun key G

theorem det_natDegree_le {n : ℕ} (M : Matrix (Fin n) (Fin n) (Polynomial ℚ)) (d : ℕ)
    (hM : ∀ i j, (M i j).natDegree ≤ d) : M.det.natDegree ≤ n * d := by
  rw [Matrix.det_apply']
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.natDegree_intCast, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc ∑ i, (M (σ i) i).natDegree ≤ ∑ _i : Fin n, d := Finset.sum_le_sum fun i _ => hM _ _
    _ = n * d := by simp

theorem separable_iff_resultant_ne_zero {K : Type} [Field K] [CharZero K] (f : Polynomial K) (e : ℕ)
    (he : 1 ≤ e) (hf : f.natDegree = e) :
    f.Separable ↔ Polynomial.resultant f (Polynomial.derivative f) e (e - 1) ≠ 0 := by
  have h1 : (Polynomial.derivative f).natDegree = e - 1 := by
    rw [Polynomial.natDegree_derivative, hf]
  have key : Polynomial.resultant f (Polynomial.derivative f) e (e - 1) =
      Polynomial.resultant f (Polynomial.derivative f) := by
    rw [h1, hf]
  have hfNe : f ≠ 0 := by
    rintro rfl
    simp at hf
    omega
  rw [key, Ne, Polynomial.resultant_eq_zero_iff, Polynomial.separable_def]
  constructor
  · rintro hs ⟨_, hn⟩
    exact hn hs
  · intro h
    by_contra hn
    exact h ⟨Or.inl hfNe, hn⟩

theorem exists_small_bad_specialization_set (P : Polynomial (Polynomial ℚ)) (e : ℕ) (c : ℚ) (hc : c ≠ 0)
    (hirr : Irreducible P) (hdeg : P.natDegree = e) (he : 1 ≤ e)
    (hlc : P.leadingCoeff = Polynomial.C c) (hSelection : ∀ i, (P.coeff i).natDegree ≤ e) :
    ∃ B : Finset ℚ, B.card ≤ 2 * e ^ 2 ∧
      ∀ a ∉ B, (P.map (Polynomial.evalRingHom a)).Separable := by
  classical
  set R := Polynomial.resultant P (Polynomial.derivative P) e (e - 1) with hR
  have hprim : P.IsPrimitive := by
    intro r hr
    rw [Polynomial.C_dvd_iff_dvd_coeff] at hr
    have h := hr P.natDegree
    rw [Polynomial.coeff_natDegree, hlc] at h
    exact isUnit_of_dvd_unit h (Polynomial.isUnit_C.mpr hc.isUnit)
  have hIrredMap : Irreducible (P.map (algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)))) :=
    (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map
      (K := FractionRing (Polynomial ℚ)) hprim).mp hirr
  have hinj : Function.Injective (algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ))) :=
    IsFractionRing.injective _ _
  have hFractionDegree : (P.map (algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)))).natDegree = e := by
    rw [Polynomial.natDegree_map_eq_of_injective hinj, hdeg]
  have hRK : algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)) R ≠ 0 := by
    rw [hR, ← Polynomial.resultant_map_map, ← Polynomial.derivative_map]
    exact (separable_iff_resultant_ne_zero _ e he hFractionDegree).mp hIrredMap.separable
  have hRBound : R ≠ 0 := fun h => hRK (by rw [h, map_zero])
  have hEntryBound : ∀ i j, ((Polynomial.sylvester P (Polynomial.derivative P) e (e - 1)) i j).natDegree
      ≤ e := by
    intro i j
    refine Fin.addCases (fun j₁ => ?_) (fun j₁ => ?_) j
    · simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
      split_ifs
      · rw [Polynomial.coeff_derivative]
        refine Polynomial.natDegree_mul_le.trans ?_
        have h2 : ((↑(↑i - ↑j₁ : ℕ) : Polynomial ℚ) + 1).natDegree = 0 := by
          rw [← Nat.cast_succ, Polynomial.natDegree_natCast]
        rw [h2, add_zero]
        exact hSelection _
      · simp
    · simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
      split_ifs
      · exact hSelection _
      · simp
  have hDegR : R.natDegree ≤ 2 * e ^ 2 := by
    have h1 : R.natDegree ≤ (e + (e - 1)) * e := det_natDegree_le _ e hEntryBound
    have h2 : e + (e - 1) ≤ 2 * e := by omega
    calc R.natDegree ≤ (e + (e - 1)) * e := h1
      _ ≤ 2 * e * e := Nat.mul_le_mul_right _ h2
      _ = 2 * e ^ 2 := by ring
  refine ⟨R.roots.toFinset, ?_, fun a ha => ?_⟩
  · exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' R).trans hDegR)
  · have hBallMem : R.eval a ≠ 0 := by
      intro h0
      apply ha
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hRBound]
      exact h0
    have hLeadingEvalNe : Polynomial.evalRingHom a P.leadingCoeff ≠ 0 := by
      rw [hlc, Polynomial.coe_evalRingHom, Polynomial.eval_C]
      exact hc
    have hSpecializedDegree : (P.map (Polynomial.evalRingHom a)).natDegree = e := by
      rw [Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ hLeadingEvalNe, hdeg]
    rw [separable_iff_resultant_ne_zero _ e he hSpecializedDegree, Polynomial.derivative_map,
      Polynomial.resultant_map_map, Polynomial.coe_evalRingHom]
    exact hBallMem

theorem map_aeval_ternary_int {A B : Type} [CommRing A] [CommRing B] [Algebra ℤ A] [Algebra ℤ B]
    (φ : A →+* B) (f : Fin 3 → A) (G : MvPolynomial (Fin 3) ℤ) :
    φ (aeval f G) = aeval (fun j => φ (f j)) G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp only [eq_intCast, map_intCast]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, map_mul, hp, aeval_X, aeval_X]

theorem X_zero_dvd_sub_specialization (F : MvPolynomial (Fin 3) ℚ) :
    X 0 ∣ F - aeval (![0, X 1, X 2] : Fin 3 → MvPolynomial (Fin 3) ℚ) F := by
  set z : Fin 3 → MvPolynomial (Fin 3) ℚ := ![0, X 1, X 2] with hz
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, add_sub_add_comm]; exact dvd_add hp hq
  | mul_X p i hp =>
    rw [map_mul, aeval_X, show p * X i - aeval z p * z i =
      (p - aeval z p) * X i + aeval z p * (X i - z i) by ring]
    refine dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right ?_ _)
    fin_cases i <;> simp [hz]

theorem irreducible_hyperplane_contradiction {K : Type} [Field K] [CharZero K] (F : MvPolynomial (Fin 3) ℚ)
    (hF : Irreducible F) (v : Fin 3 → K) (hWitness : aeval v F = 0)
    (f g : Fin 3 → MvPolynomial (Fin 3) ℚ) (hfg : ∀ j, aeval g (f j) = X j)
    (hz : aeval (fun j => aeval (![0, X 1, X 2] : Fin 3 → MvPolynomial (Fin 3) ℚ) (f j)) F = 0)
    (hl : aeval v (g 0) ≠ 0)
    (hLowerBound : eval 0 (g 0) = 0) : False := by
  have auxiliaryBlockCompatibility : aeval g (aeval f F) = F := by
    rw [comp_aeval_apply, show (fun j => aeval g (f j)) = X from funext hfg, aeval_X_left_apply]
  have hz' : aeval (![0, X 1, X 2] : Fin 3 → MvPolynomial (Fin 3) ℚ) (aeval f F) = 0 := by
    rw [comp_aeval_apply]; exact hz
  obtain ⟨U, hU⟩ : X 0 ∣ aeval f F := by
    have := X_zero_dvd_sub_specialization (aeval f F)
    rwa [hz', sub_zero] at this
  have hCover : F = g 0 * aeval g U := by rw [← auxiliaryBlockCompatibility, hU, map_mul, aeval_X]
  rcases hF.isUnit_or_isUnit hCover with h | h
  · have := h.map (eval 0)
    rw [hLowerBound] at this
    exact not_isUnit_zero this
  · have h2 := (h.map (aeval v)).ne_zero
    rw [hCover, map_mul] at hWitness
    exact mul_ne_zero hl h2 hWitness

theorem homogenize_vanishing_line (G : MvPolynomial (Fin 3) ℤ) (e : ℕ) (he : G.IsHomogeneous e)
    (p q : Fin 3 → ℚ)
    (hQ : aeval (fun j => Polynomial.C (p j) + Polynomial.C (q j) * Polynomial.X) G = 0) :
    aeval (fun j => C (p j) * X 1 + C (q j) * X 2 : Fin 3 → MvPolynomial (Fin 3) ℚ) G = 0 := by
  set K : MvPolynomial (Fin 3) ℚ := aeval (fun j => C (p j) * X 1 + C (q j) * X 2) G with hK
  have h0 : K * X 1 = 0 := by
    refine MvPolynomial.funext fun y => ?_
    rw [map_mul, eval_X, map_zero]
    by_cases hy : y 1 = 0
    · rw [hy, mul_zero]
    · apply mul_eq_zero_of_left
      have h1 : eval y K = aeval (fun j => y 1 * (p j + q j * (y 2 / y 1))) G := by
        rw [hK, map_aeval_ternary_int]
        refine congrArg (fun w => aeval w G) (funext fun j => ?_)
        simp only [map_add, map_mul, eval_C, eval_X]
        field_simp
      have h2 : aeval (fun j => p j + q j * (y 2 / y 1)) G = 0 := by
        have := congrArg (Polynomial.evalRingHom (y 2 / y 1)) hQ
        rw [map_aeval_ternary_int, map_zero] at this
        rw [← this]
        refine congrArg (fun w => aeval w G) (funext fun j => ?_)
        simp
      rw [h1, aeval_homogeneous_scale_rat G e he, h2, mul_zero]
  exact (mul_eq_zero.mp h0).resolve_right (X_ne_zero _)

theorem line_restriction_ne_zero {K : Type} [Field K] [CharZero K] (G : MvPolynomial (Fin 3) ℤ) (e : ℕ)
    (hirr : Irreducible (map (Int.castRingHom ℚ) G)) (he : G.IsHomogeneous e) (v : Fin 3 → K)
    (hWitness : aeval v G = 0) (p q : Fin 3 → ℚ) (f g : Fin 3 → MvPolynomial (Fin 3) ℚ)
    (hfg : ∀ j, aeval g (f j) = X j)
    (hpq : ∀ j, aeval (![0, X 1, X 2] : Fin 3 → MvPolynomial (Fin 3) ℚ) (f j) =
      C (p j) * X 1 + C (q j) * X 2)
    (hl : aeval v (g 0) ≠ 0) (hLowerBound : eval 0 (g 0) = 0) :
    aeval (fun j => Polynomial.C (p j) + Polynomial.C (q j) * Polynomial.X) G ≠ 0 := by
  intro hQ
  refine irreducible_hyperplane_contradiction _ hirr v ?_ f g hfg ?_ hl hLowerBound
  · rw [aeval_map_int_rat]; exact hWitness
  · rw [← algebraMap_int_eq, aeval_map_algebraMap]
    simp_rw [hpq]
    exact homogenize_vanishing_line G e he p q hQ

theorem natDegree_aeval_linear_le (G : MvPolynomial (Fin 3) ℤ) (e : ℕ) (hG : G.totalDegree ≤ e)
    (f : Fin 3 → Polynomial ℚ) (hf : ∀ j, (f j).natDegree ≤ 1) : (aeval f G).natDegree ≤ e := by
  rw [aeval_def, eval₂_eq]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [eq_intCast (algebraMap ℤ (Polynomial ℚ)), Polynomial.natDegree_intCast, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans ((Finset.sum_le_sum fun j _ =>
    Polynomial.natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (d j) (hf j))).trans ?_)
  refine le_trans ?_ ((le_totalDegree hd).trans hG)
  rw [Finsupp.sum]

theorem exists_small_integer_root_set (Q : Polynomial ℚ) (hQ : Q ≠ 0) :
    ∃ B : Finset ℤ, B.card ≤ Q.natDegree ∧ ∀ al : ℤ, al ∉ B → Q.eval (al : ℚ) ≠ 0 := by
  refine ⟨Q.roots.toFinset.image Int.floor, ?_, fun al haLe4 h0 => haLe4 ?_⟩
  · exact Finset.card_image_le.trans ((Multiset.toFinset_card_le _).trans
      (Polynomial.card_roots' Q))
  · refine Finset.mem_image.mpr ⟨al, ?_, Int.floor_intCast al⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ]
    exact h0

theorem isCoprime_nonzero_constant (P : Polynomial ℚ) (c : ℚ) (hc : c ≠ 0) : IsCoprime P (Polynomial.C c) :=
  ⟨0, Polynomial.C c⁻¹, by rw [zero_mul, zero_add, ← Polynomial.C_mul, inv_mul_cancel₀ hc,
    Polynomial.C_1]⟩

theorem isCoprime_linear_of_eval_ne_zero (P : Polynomial ℚ) (u w : ℚ) (hw : w ≠ 0) (h : P.eval (-u / w) ≠ 0) :
    IsCoprime P (Polynomial.C u + Polynomial.C w * Polynomial.X) := by
  have hw' : w * (-u / w) = -u := by field_simp
  have he : Polynomial.C u + Polynomial.C w * Polynomial.X =
      Polynomial.C w * (Polynomial.X - Polynomial.C (-u / w)) := by
    rw [mul_sub, ← Polynomial.C_mul, hw', Polynomial.C_neg]
    ring
  rw [he]
  refine IsCoprime.mul_right (isCoprime_nonzero_constant P w hw) ?_
  refine ((Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr ?_).symm
  rw [Polynomial.dvd_iff_isRoot]
  exact h

theorem top_coprime_of_line_eval_ne_zero (G : MvPolynomial (Fin 3) ℤ) (e : ℕ) (he : G.IsHomogeneous e)
    (x0 x1 : ℤ) (i : Fin 4) (p q : Fin 3 → ℚ)
    (hQ : aeval (fun j => Polynomial.C (p j) + Polynomial.C (q j) * Polynomial.X) G ≠ 0)
    (u w : ℤ → ℚ) (hw : ∀ al, w al ≠ 0)
    (hLin2 : ∀ al : ℤ, ratio_scalar_descends (frameCoefficients al x0 x1) 0 1 Polynomial.X i =
      Polynomial.C (u al) + Polynomial.C (w al) * Polynomial.X)
    (hPoint4 : ∀ (al : ℤ) (j : Fin 3), Polynomial.eval (-u al / w al)
      (![Polynomial.C (x0 : ℚ) * Polynomial.X - Polynomial.C (al : ℚ),
        1 + Polynomial.C (x1 : ℚ) * Polynomial.X, Polynomial.X] j) = p j + q j * al) :
    ∃ Q : Polynomial ℚ, Q ≠ 0 ∧ Q.natDegree ≤ e ∧ ∀ al : ℤ, Q.eval (al : ℚ) ≠ 0 →
      IsCoprime (aeval ![Polynomial.C (x0 : ℚ) * Polynomial.X - Polynomial.C (al : ℚ),
        1 + Polynomial.C (x1 : ℚ) * Polynomial.X, Polynomial.X] G : Polynomial ℚ)
        (ratio_scalar_descends (frameCoefficients al x0 x1) 0 1 Polynomial.X i) := by
  refine ⟨_, hQ, natDegree_aeval_linear_le G e he.totalDegree_le _ fun j => ?_, fun al haLe4 => ?_⟩
  · rw [add_comm]
    exact Polynomial.natDegree_linear_le
  · rw [hLin2]
    refine isCoprime_linear_of_eval_ne_zero _ _ _ (hw al) ?_
    rw [← Polynomial.coe_evalRingHom, map_aeval_ternary_int]
    rw [← Polynomial.coe_evalRingHom, map_aeval_ternary_int] at haLe4
    convert haLe4 using 3
    funext j
    rw [Polynomial.coe_evalRingHom, hPoint4]
    simp

theorem coprime_third_form_witness {K : Type} [Field K] [CharZero K] (G : MvPolynomial (Fin 3) ℤ) (e : ℕ)
    (hirr : Irreducible (map (Int.castRingHom ℚ) G)) (he : G.IsHomogeneous e)
    (x0 x1 : ℤ) (v : Fin 3 → K) (hWitness : aeval v G = 0) (hVSpec3 : v 2 ≠ 0) :
    ∃ Q : Polynomial ℚ, Q ≠ 0 ∧ Q.natDegree ≤ e ∧ ∀ al : ℤ, Q.eval (al : ℚ) ≠ 0 →
      IsCoprime (aeval ![Polynomial.C (x0 : ℚ) * Polynomial.X - Polynomial.C (al : ℚ),
        1 + Polynomial.C (x1 : ℚ) * Polynomial.X, Polynomial.X] G : Polynomial ℚ)
        (ratio_scalar_descends (frameCoefficients al x0 x1) 0 1 Polynomial.X 2) := by
  refine top_coprime_of_line_eval_ne_zero G e he x0 x1 2 ![0, 1, 0] ![-1, 0, 0] ?_ (fun _ => 0) (fun _ => 1)
    (fun _ => one_ne_zero) (fun al => ?_) (fun al j => ?_)
  · refine line_restriction_ne_zero G e hirr he v hWitness _ _ ![-X 2, X 1, X 0] ![X 2, X 1, -X 0] (fun j => ?_)
      (fun j => ?_) (by simpa using hVSpec3) (by simp)
    · fin_cases j <;> (refine MvPolynomial.funext fun y => ?_; simp <;> field_simp <;> ring)
    · fin_cases j <;> (refine MvPolynomial.funext fun y => ?_; simp <;> field_simp <;> ring)
  · (refine Polynomial.funext fun t => ?_; simp [ratio_scalar_descends, frameCoefficients] <;> ring)
  · fin_cases j <;> (simp <;> field_simp <;> ring)

theorem coprime_second_form_witness {K : Type} [Field K] [CharZero K] (G : MvPolynomial (Fin 3) ℤ) (e : ℕ)
    (hirr : Irreducible (map (Int.castRingHom ℚ) G)) (he : G.IsHomogeneous e)
    (x0 x1 : ℤ) (v : Fin 3 → K) (hWitness : aeval v G = 0) (hv1 : v 1 ≠ 0) :
    ∃ Q : Polynomial ℚ, Q ≠ 0 ∧ Q.natDegree ≤ e ∧ ∀ al : ℤ, Q.eval (al : ℚ) ≠ 0 →
      IsCoprime (aeval ![Polynomial.C (x0 : ℚ) * Polynomial.X - Polynomial.C (al : ℚ),
        1 + Polynomial.C (x1 : ℚ) * Polynomial.X, Polynomial.X] G : Polynomial ℚ)
        (ratio_scalar_descends (frameCoefficients al x0 x1) 0 1 Polynomial.X 1) := by
  by_cases hx : x1 = 0
  · refine ⟨1, one_ne_zero, by simp, fun al _ => ?_⟩
    have : ratio_scalar_descends (frameCoefficients al x0 x1) 0 1 Polynomial.X 1 = Polynomial.C (1 : ℚ) := by
      subst hx; (refine Polynomial.funext fun t => ?_; simp [ratio_scalar_descends, frameCoefficients] <;> ring)
    rw [this]
    exact isCoprime_nonzero_constant _ 1 one_ne_zero
  · have hx' : (x1 : ℚ) ≠ 0 := by exact_mod_cast hx
    refine top_coprime_of_line_eval_ne_zero G e he x0       x1 1 ![-(x0 : ℚ) / x1, 0, -1 / x1] ![-1, 0, 0] ?_
      (fun _ => 1) (fun _ => x1) (fun _ => hx') (fun al => ?_) (fun al j => ?_)
    · refine line_restriction_ne_zero G e hirr      he v hWitness _ _
        ![C (-(x0 : ℚ) / x1) * X 1 - X 2, X 0, C (-1 / (x1 : ℚ)) * X 1]
        ![X 1, C (-(x1 : ℚ)) * X 2, C (x0 : ℚ) * X 2 - X 0] (fun j => ?_) (fun j => ?_)
        (by simpa using hv1) (by simp)
      · fin_cases j <;> (refine MvPolynomial.funext fun y => ?_; simp <;> field_simp <;> ring)
      · fin_cases j <;> (refine MvPolynomial.funext fun y => ?_; simp <;> field_simp <;> ring)
    · (refine Polynomial.funext fun t => ?_; simp [ratio_scalar_descends, frameCoefficients] <;> ring)
    · fin_cases j <;> (simp <;> field_simp <;> ring)

theorem coprime_first_form_witness {K : Type} [Field K] [CharZero K] (G : MvPolynomial (Fin 3) ℤ) (e : ℕ)
    (hirr : Irreducible (map (Int.castRingHom ℚ) G)) (he : G.IsHomogeneous e) (he1 : 1 ≤ e)
    (x0 x1 : ℤ) (v : Fin 3 → K) (hWitness : aeval v G = 0) (hNz2 : v 0 ≠ 0) :
    ∃ Q : Polynomial ℚ, Q ≠ 0 ∧ Q.natDegree ≤ e ∧ ∀ al : ℤ, Q.eval (al : ℚ) ≠ 0 →
      IsCoprime (aeval ![Polynomial.C (x0 : ℚ) * Polynomial.X - Polynomial.C (al : ℚ),
        1 + Polynomial.C (x1 : ℚ) * Polynomial.X, Polynomial.X] G : Polynomial ℚ)
        (ratio_scalar_descends (frameCoefficients al x0 x1) 0 1 Polynomial.X 0) := by
  by_cases hx : x0 = 0
  · refine ⟨Polynomial.X, Polynomial.X_ne_zero, by simpa using he1, fun al haLe4 => ?_⟩
    have : ratio_scalar_descends (frameCoefficients al x0 x1) 0 1 Polynomial.X 0 = Polynomial.C (-(al : ℚ)) := by
      subst hx; (refine Polynomial.funext fun t => ?_; simp [ratio_scalar_descends, frameCoefficients] <;> ring)
    rw [this]
    exact isCoprime_nonzero_constant _ _ (by simpa using haLe4)
  · have hx' : (x0 : ℚ) ≠ 0 := by exact_mod_cast hx
    refine top_coprime_of_line_eval_ne_zero G e he x0       x1 0 ![0, 1, 0] ![0, (x1 : ℚ) / x0, 1 / x0] ?_
      (fun al => -(al : ℚ)) (fun _ => x0) (fun _ => hx') (fun al => ?_) (fun al j => ?_)
    · refine line_restriction_ne_zero G e hirr      he v hWitness _ _
        ![X 0, X 1 + C ((x1 : ℚ) / x0) * X 2, C (1 / (x0 : ℚ)) * X 2]
        ![X 0, X 1 - C (x1 : ℚ) * X 2, C (x0 : ℚ) * X 2] (fun j => ?_) (fun j => ?_)
        (by simpa using hNz2) (by simp)
      · fin_cases j <;> (refine MvPolynomial.funext fun y => ?_; simp <;> field_simp <;> ring)
      · fin_cases j <;> (refine MvPolynomial.funext fun y => ?_; simp <;> field_simp <;> ring)
    · (refine Polynomial.funext fun t => ?_; simp [ratio_scalar_descends, frameCoefficients] <;> ring)
    · fin_cases j <;> (simp <;> field_simp <;> ring)

theorem coprime_fourth_form_witness {K : Type} [Field K] [CharZero K] (G : MvPolynomial (Fin 3) ℤ) (e : ℕ)
    (hirr : Irreducible (map (Int.castRingHom ℚ) G)) (he : G.IsHomogeneous e)
    (x0 x1 : ℤ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (v : Fin 3 → K) (hWitness : aeval v G = 0)
    (hVal : v 0 + v 1 + v 2 ≠ 0) :
    ∃ Q : Polynomial ℚ, Q ≠ 0 ∧ Q.natDegree ≤ e ∧ ∀ al : ℤ, Q.eval (al : ℚ) ≠ 0 →
      IsCoprime (aeval ![Polynomial.C (x0 : ℚ) * Polynomial.X - Polynomial.C (al : ℚ),
        1 + Polynomial.C (x1 : ℚ) * Polynomial.X, Polynomial.X] G : Polynomial ℚ)
        (ratio_scalar_descends (frameCoefficients al x0 x1) 0 1 Polynomial.X 3) := by
  have hm : ((x0 : ℚ) + x1 + 1) ≠ 0 := by
    have : (0 : ℚ) ≤ x0 := by exact_mod_cast h0
    have : (0 : ℚ) ≤ x1 := by exact_mod_cast h1
    linarith
  have hm' : -((x0 : ℚ) + x1 + 1) ≠ 0 := neg_ne_zero.mpr hm
  refine top_coprime_of_line_eval_ne_zero G e he x0 x1 3
    ![-(x0 : ℚ) / (x0 + x1 + 1), 1 - x1 / (x0 + x1 + 1), -1 / (x0 + x1 + 1)]
    ![(x0 : ℚ) / (x0 + x1 + 1) - 1, x1 / (x0 + x1 + 1), 1 / (x0 + x1 + 1)] ?_
    (fun al => (al : ℚ) - 1) (fun _ => -((x0 : ℚ) + x1 + 1)) (fun _ => hm') (fun al => ?_)
    (fun al j => ?_)
  · refine line_restriction_ne_zero G e hirr he v hWitness _ _
      ![X 0 + C (-(x0 : ℚ) / (x0 + x1 + 1)) * X 1 + C ((x0 : ℚ) / (x0 + x1 + 1) - 1) * X 2,
        C (1 - (x1 : ℚ) / (x0 + x1 + 1)) * X 1 + C ((x1 : ℚ) / (x0 + x1 + 1)) * X 2,
        C (-1 / ((x0 : ℚ) + x1 + 1)) * X 1 + C (1 / ((x0 : ℚ) + x1 + 1)) * X 2]
      ![X 0 + X 1 + X 2, X 1 - C (x1 : ℚ) * X 2, X 1 + C ((x0 : ℚ) + 1) * X 2]
      (fun j => ?_) (fun j => ?_) (by simpa using hVal) (by simp)
    · fin_cases j <;> (refine MvPolynomial.funext fun y => ?_; simp <;> field_simp <;> ring)
    · fin_cases j <;> (refine MvPolynomial.funext fun y => ?_; simp <;> field_simp <;> ring)
  · (refine Polynomial.funext fun t => ?_; simp [ratio_scalar_descends, frameCoefficients] <;> ring)
  · rw [neg_div_neg_eq]
    fin_cases j <;> (simp <;> field_simp <;> ring)

theorem denominator_bad_set_card_le_one {K : Type} [Field K] [CharZero K] (G : MvPolynomial (Fin 3) ℤ) (e : ℕ)
    (he : G.IsHomogeneous e) (x0 x1 : ℤ) (hc : eval ![x0, x1, 1] G ≠ 0) (s : Fin 4 → K)
    (hs : NondegenerateZeroSum s) (hsG : aeval (Fin.init s) G = 0) :
    ∃ B : Finset ℤ, B.card ≤ 1 ∧ ∀ al : ℤ, al ∉ B →
      s 0 - x0 * s 2 + al * (s 1 - x1 * s 2) ≠ 0 := by
  set Q : Polynomial K := Polynomial.C (s 1 - x1 * s 2) * Polynomial.X +
    Polynomial.C (s 0 - x0 * s 2) with hQDef
  have hQ : Q ≠ 0 := by
    intro hQ
    have ha := congrArg (Polynomial.eval 0) hQ
    have hb := congrArg (Polynomial.eval 1) hQ
    simp only [hQDef, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_zero, mul_zero, zero_add, mul_one] at ha hb
    rw [ha, add_zero] at hb
    have hs0 : s 0 = x0 * s 2 := by linear_combination ha
    have hs1 : s 1 = x1 * s 2 := by linear_combination hb
    have key : aeval (Fin.init s) G = s 2 ^ e * ((eval ![x0, x1, 1] G : ℤ) : K) := by
      rw [int_cast_eval_eq_aeval, ← aeval_homogeneous_scale G e he]
      refine congrArg (fun w => aeval w G) (funext fun j => ?_)
      fin_cases j <;> (simp [Fin.init, hs0, hs1]; try ring)
    have h2 : s 2 ≠ 0 := hs.2.1 2
    have hc' : ((eval ![x0, x1, 1] G : ℤ) : K) ≠ 0 := by exact_mod_cast hc
    rw [hsG] at key
    exact mul_ne_zero (pow_ne_zero _ h2) hc' key.symm
  refine ⟨Q.roots.toFinset.preimage (fun a : ℤ => (a : K)) Int.cast_injective.injOn, ?_,
    fun al haLe4 h => haLe4 ?_⟩
  · refine (Finset.card_le_card_of_injOn (fun a : ℤ => (a : K)) (fun a ha => ?_)
      Int.cast_injective.injOn).trans ((Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' Q).trans ?_))
    · simpa using ha
    · rw [hQDef]
      exact Polynomial.natDegree_linear_le
  · rw [Finset.mem_preimage, Multiset.mem_toFinset, Polynomial.mem_roots hQ,
      Polynomial.IsRoot.def]
    simp only [hQDef, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    linear_combination h

theorem exists_small_bad_parameter_set {K : Type} [Field K] [CharZero K] (G : MvPolynomial (Fin 3) ℤ) (e : ℕ)
    (hirr : Irreducible (map (Int.castRingHom ℚ) G)) (he : G.IsHomogeneous e) (he1 : 1 ≤ e)
    (x0 x1 : ℤ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (hc : eval ![x0, x1, 1] G ≠ 0)
    (s : Fin 4 → K) (hs : NondegenerateZeroSum s) (hsG : aeval (Fin.init s) G = 0) :
    ∃ B : Finset ℤ, B.card ≤ 4 * e + 1 ∧ ∀ al ∉ B,
      s 0 - x0 * s 2 + al * (s 1 - x1 * s 2) ≠ 0 ∧
      ∀ i, IsCoprime (aeval ![Polynomial.C (x0 : ℚ) * Polynomial.X - Polynomial.C (al : ℚ),
        1 + Polynomial.C (x1 : ℚ) * Polynomial.X, Polynomial.X] G : Polynomial ℚ)
        (ratio_scalar_descends (frameCoefficients al x0 x1) 0 1 Polynomial.X i) := by
  have hWitness : aeval (Fin.init s) G = 0 := hsG
  have hsum : s 0 + s 1 + s 2 + s 3 = 0 := by simpa [Fin.sum_univ_four] using hs.1
  have hq : ∀ i, s i ≠ 0 := hs.2.1
  have hq3 : s 0 + s 1 + s 2 ≠ 0 := by
    rw [show s 0 + s 1 + s 2 = -s 3 by linear_combination hsum]
    exact neg_ne_zero.mpr (hq 3)
  obtain ⟨wittMat, hBb, hb⟩ := denominator_bad_set_card_le_one G e he x0 x1 hc s hs hsG
  obtain ⟨hQZero2, hQNonneg, hdNonneg, hr0⟩ :=
    coprime_first_form_witness G e hirr he he1 x0 x1 _ hWitness (by simpa [Fin.init] using hq 0)
  obtain ⟨hPowLe14, hQLower, hBasicBound, hr1⟩ :=
    coprime_second_form_witness G e hirr he x0 x1 _ hWitness (by simpa [Fin.init] using hq 1)
  obtain ⟨IsGoodPlace2, hQBound, hDistLe5, hR5⟩ :=
    coprime_third_form_witness G e hirr he x0 x1 _ hWitness (by simpa [Fin.init] using hq 2)
  obtain ⟨DiagonalRestrictionFormulas, hPCubeBound, hCubeLe2, hCube⟩ :=
    coprime_fourth_form_witness G e hirr he x0 x1 h0 h1 _ hWitness (by simpa [Fin.init] using hq3)
  obtain ⟨importedConstantZero, hB0, hFactor9⟩ := exists_small_integer_root_set hQZero2 hQNonneg
  obtain ⟨hBOne, hB1, hEvalEq2⟩ := exists_small_integer_root_set hPowLe14 hQLower
  obtain ⟨hMonoParams, hTwoLe, hCompAux6⟩ := exists_small_integer_root_set IsGoodPlace2 hQBound
  obtain ⟨hInitialBound3, hProbBound, hWitnessSpec15⟩ := exists_small_integer_root_set DiagonalRestrictionFormulas hPCubeBound
  refine ⟨wittMat ∪ importedConstantZero ∪ hBOne ∪ hMonoParams ∪ hInitialBound3, ?_, fun al haLe4 => ?_⟩
  · have := Finset.card_union_le (wittMat ∪ importedConstantZero ∪ hBOne ∪ hMonoParams) hInitialBound3
    have := Finset.card_union_le (wittMat ∪ importedConstantZero ∪ hBOne) hMonoParams
    have := Finset.card_union_le (wittMat ∪ importedConstantZero) hBOne
    have := Finset.card_union_le wittMat importedConstantZero
    omega
  · simp only [Finset.mem_union, not_or] at haLe4
    obtain ⟨⟨⟨⟨hab, ha0⟩, hA7⟩, haAux6⟩, haLower2⟩ := haLe4
    refine ⟨hb al hab, fun i => ?_⟩
    fin_cases i
    · exact hr0 al (hFactor9 al ha0)
    · exact hr1 al (hEvalEq2 al hA7)
    · exact hR5 al (hCompAux6 al haAux6)
    · exact hCube al (hWitnessSpec15 al haLower2)

theorem exists_good_frame_parameter {K : Type} [Field K] [CharZero K] (G : MvPolynomial (Fin 3) ℤ) (e : ℕ)
    (hirr : Irreducible (map (Int.castRingHom ℚ) G)) (he : G.IsHomogeneous e) (he1 : 1 ≤ e)
    (x0 x1 : ℤ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (hc : eval ![x0, x1, 1] G ≠ 0)
    (s : Fin 4 → K) (hs : NondegenerateZeroSum s) (hsG : aeval (Fin.init s) G = 0) :
    ∃ al : ℤ, 0 ≤ al ∧ al ≤ 3 * (e + 1) ^ 2 ∧ s 0 - x0 * s 2 + al * (s 1 - x1 * s 2) ≠ 0 ∧
      (top (framePolynomial G al x0 x1)).natDegree = (framePolynomial G al x0 x1).totalDegree ∧
      (top (framePolynomial G al x0 x1)).Separable ∧
      ∀ i, IsCoprime (top (framePolynomial G al x0 x1)) (ratio_scalar_descends (frameCoefficients al x0 x1) 0 1 Polynomial.X i) := by
  obtain ⟨hGenericTop, hPolyBound3, hTopDegree, hTopSpec, hspec⟩ := generic_top_properties G e hirr he he1 x0 x1 hc
  have hc' : ((eval ![x0, x1, 1] G : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hc
  obtain ⟨SplitIndex, hBI, hBadSetSpec⟩ := exists_small_bad_specialization_set _ e _ hc' hGenericTop hPolyBound3 he1 hTopDegree hTopSpec
  obtain ⟨total2, hJPrime3, hExceptionalSpec⟩ := exists_small_bad_parameter_set G e hirr he he1 x0 x1 h0 h1 hc s hs hsG
  set T : Finset ℤ := Finset.Icc 0 (3 * ((e : ℤ) + 1) ^ 2) with hT
  set S : Finset ℤ := Finset.filter (fun a : ℤ => ((a : ℤ) : ℚ) ∈ SplitIndex) T with hS
  set errorSubspace : Finset ℤ := total2 ∪ S with hCountable
  have hComparison3 : S.card ≤ SplitIndex.card :=
    Finset.card_le_card_of_injOn (fun a : ℤ => (a : ℚ))
      (fun a ha => (Finset.mem_filter.mp ha).2) (fun a _ b _ h => by simpa using h)
  have hCardUnionBound : errorSubspace.card ≤ 4 * e + 1 + 2 * e ^ 2 :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add hJPrime3 (hComparison3.trans hBI))
  have hCountBound : T.card = 3 * (e + 1) ^ 2 + 1 := by
    rw [hT, Int.card_Icc]
    have : (3 * ((e : ℤ) + 1) ^ 2 + 1 - 0) = ((3 * (e + 1) ^ 2 + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.toNat_natCast]
  have hlt : errorSubspace.card < T.card := by
    rw [hCountBound]
    nlinarith
  obtain ⟨al, halMem, halNotMem⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hIndexJ : al ∉ total2 := fun h => halNotMem (Finset.mem_union_left _ h)
  have hI : (al : ℚ) ∉ SplitIndex := fun h =>
    halNotMem (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨halMem, h⟩))
  obtain ⟨hCoeffAux3, hFirstCoeff⟩ := Finset.mem_Icc.mp halMem
  obtain ⟨hDegreeAux18, htop, hEstimate20⟩ := framePolynomial_degree_and_top G e he al x0 x1 hc
  obtain ⟨hb, hcop⟩ := hExceptionalSpec al hIndexJ
  refine ⟨al, hCoeffAux3, hFirstCoeff, hb, ?_, ?_, ?_⟩
  · rw [htop, hEstimate20, hDegreeAux18]
  · rw [htop, ← hspec al]
    exact hBadSetSpec _ hI
  · intro i
    rw [htop]
    exact hcop i

theorem dehomogenize_monomial_int (d : ℕ) (a : Fin 2 →₀ ℕ) (c : ℤ) :
    (aeval ![1, X 0, X 1] (monomial (homogenizedExponent2 d a) c) : MvPolynomial (Fin 2) ℤ) =
      monomial a c := by
  rw [aeval_monomial, monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three, Fin.prod_univ_two]
  simp [homogenizedExponent2, algebraMap_eq]

def homogenize8 (H : MvPolynomial (Fin 2) ℤ) : MvPolynomial (Fin 3) ℤ :=
  ∑ a ∈ H.support, monomial (homogenizedExponent2 H.totalDegree a) (H.coeff a)

theorem homogenization_isHomogeneous2 (H : MvPolynomial (Fin 2) ℤ) : (homogenize8 H).IsHomogeneous H.totalDegree := by
  refine IsHomogeneous.sum _ _ _ fun a ha => isHomogeneous_monomial _ ?_
  refine degree_homogenizedExponent _ _ ?_
  have h := le_totalDegree ha
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h

theorem dehomogenize_homogenization (H : MvPolynomial (Fin 2) ℤ) :
    (aeval ![1, X 0, X 1] (homogenize8 H) : MvPolynomial (Fin 2) ℤ) = H := by
  rw [homogenize8, map_sum]
  simp_rw [dehomogenize_monomial_int]
  exact (as_sum H).symm

theorem homogenization_coeffAbsSum_le (H : MvPolynomial (Fin 2) ℤ) : absCoeffSum2 (homogenize8 H) ≤ absCoeffSum2 H := by
  refine (absCoeffSum_sum_le _ _).trans (le_of_eq ?_)
  simp_rw [absCoeffSum_monomial]
  rfl

theorem homogenization_vanishes {K : Type} [Field K] (H : MvPolynomial (Fin 2) ℤ) (s : Fin 4 → K)
    (hs0 : s 0 ≠ 0) (hz : aeval ![s 1 / s 0, s 2 / s 0] H = 0) :
    aeval (Fin.init s) (homogenize8 H) = 0 := by
  have h1 : aeval ![s 1 / s 0, s 2 / s 0]
      (aeval ![1, X 0, X 1] (homogenize8 H) : MvPolynomial (Fin 2) ℤ) = 0 := by
    rw [dehomogenize_homogenization]; exact hz
  rw [comp_aeval_apply] at h1
  have h2 : aeval (Fin.init s) (homogenize8 H) = s 0 ^ H.totalDegree *
      aeval (fun j => aeval ![s 1 / s 0, s 2 / s 0]
        ((![1, X 0, X 1] : Fin 3 → MvPolynomial (Fin 2) ℤ) j)) (homogenize8 H) := by
    rw [← aeval_homogeneous_scale _ _ (homogenization_isHomogeneous2 H)]
    refine congrArg (fun w => aeval w (homogenize8 H)) (funext fun j => ?_)
    fin_cases j <;> simp [Fin.init] <;> field_simp
  rw [h2, h1, mul_zero]

end bounded_frame_of_polynomial_relation

theorem bounded_frame_of_polynomial_relation : FrameExistence3 := by
  intro F _ _ m H s hH hb hz hs
  have hs0 : s 0 ≠ 0 := hs.2.1 0
  have hGNonneg : bounded_frame_of_polynomial_relation.homogenize8 H ≠ 0 := by
    intro h0
    apply hH
    rw [← bounded_frame_of_polynomial_relation.dehomogenize_homogenization H, h0, map_zero]
  have hCoeffBound2 : Bounded2 m (bounded_frame_of_polynomial_relation.homogenize8 H) :=
    ⟨(bounded_frame_of_polynomial_relation.homogenization_isHomogeneous2 H).totalDegree_le.trans hb.1,
      (bounded_frame_of_polynomial_relation.homogenization_coeffAbsSum_le H).trans hb.2⟩
  obtain ⟨G, e, hirr, he, he1, hem, hGProperty, hLamBound2⟩ :=
      bounded_frame_of_polynomial_relation.exists_irreducible_homogeneous_factor m H.totalDegree
    (bounded_frame_of_polynomial_relation.homogenize8 H) (Fin.init s) hGNonneg
        (bounded_frame_of_polynomial_relation.homogenization_isHomogeneous2 H) hCoeffBound2
    (bounded_frame_of_polynomial_relation.homogenization_vanishes H s hs0 hz)
  have hGNonneg : G ≠ 0 := by rintro rfl; simp at hirr
  obtain ⟨x0, x1, h0, hMulNeZero, h1, hOneAux3, hc⟩ :=
      bounded_frame_of_polynomial_relation.exists_small_nonvanishing_point G e hGNonneg he
  obtain ⟨al, hCoeffAux3, hale, hNonneg6, hdeg, hsep, hcop⟩ :=
    bounded_frame_of_polynomial_relation.exists_good_frame_parameter G e hirr he he1 x0 x1 h0 h1 hc s hs hGProperty
  obtain ⟨hsum, hSmallDist, hPoint4, hZeroTerm⟩ := bounded_frame_of_polynomial_relation.frame_coefficients_sum_zero_and_eval
      G e he al x0 x1 s hs hGProperty hNonneg6
  obtain ⟨hAtomCount2, hcz⟩ := bounded_frame_of_polynomial_relation.size m e G he hem hLamBound2 al x0 x1 ⟨hCoeffAux3,
      hale⟩ ⟨h0, hMulNeZero, h1, hOneAux3⟩
  exact ⟨bounded_frame_of_polynomial_relation.framePolynomial G al x0 x1, bounded_frame_of_polynomial_relation.frameCoefficients al x0 x1,
    s 0 - x0 * s 2 + al * (s 1 - x1 * s 2),
    (s 1 - x1 * s 2) / (s 0 - x0 * s 2 + al * (s 1 - x1 * s 2)),
    s 2 / (s 0 - x0 * s 2 + al * (s 1 - x1 * s 2)), ⟨⟨hAtomCount2, hcz⟩,
    bounded_frame_of_polynomial_relation.framePolynomial_irreducible G e hirr he he1 al x0 x1 hc, ⟨hdeg, hsep, hcop⟩, hsum, hSmallDist,
    ⟨hs, hPoint4, hZeroTerm⟩⟩⟩

end ArithmeticCore.DiophantineExamples.Field
