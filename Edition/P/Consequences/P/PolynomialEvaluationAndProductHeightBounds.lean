/- Reading edition
Homogenizes integer polynomials to bound the height of their values and estimates
coefficients of finite products using total degree and coefficient bounds.
-/

module
public import P.Consequences.P.PolynomialAbcReductionsAndConsequences
import Mathlib.Analysis.Polynomial.MahlerMeasure

@[expose] public section

noncomputable section

namespace ArithmeticResults

open NumberField Real Polynomial StatementData

private def homogenize3 (n : ℕ) (f : ℚ[X]) : MvPolynomial (Fin 2) ℚ :=
  ∑ i ∈ Finset.range (n + 1),
    MvPolynomial.C (f.coeff i) * MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ (n - i)

private lemma homogenization_isHomogeneous (n : ℕ) (f : ℚ[X]) : (homogenize3 n f).IsHomogeneous n := by
  apply MvPolynomial.IsHomogeneous.sum
  intro i hi
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h := ((MvPolynomial.isHomogeneous_C (Fin 2) (f.coeff i)).mul
    ((MvPolynomial.isHomogeneous_X ℚ (0 : Fin 2)).pow i)).mul
    ((MvPolynomial.isHomogeneous_X ℚ (1 : Fin 2)).pow (n - i))
  convert h using 1
  omega

private lemma eval_homogenization_at_one {F : Type} [Field F] [CharZero F] {n : ℕ} {f : ℚ[X]} (hf : f.natDegree ≤ n)
    (x : F) : MvPolynomial.eval ![x, 1] (MvPolynomial.map (algebraMap ℚ F) (homogenize3 n f)) = aeval x f := by
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hf), homogenize3]
  simp [Algebra.smul_def]

private lemma homogenization_eq_sum_monomials (n : ℕ) (f : ℚ[X]) :
    homogenize3 n f = ∑ i ∈ Finset.range (n + 1),
      MvPolynomial.monomial (Finsupp.single 0 i + Finsupp.single 1 (n - i)) (f.coeff i) := by
  unfold homogenize3
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial,
    MvPolynomial.monomial_mul_monomial]
  simp

private lemma homogenization_support_card_le (n : ℕ) (f : ℚ[X]) : (homogenize3 n f).support.card ≤ n + 1 := by
  classical
  rw [homogenization_eq_sum_monomials]
  calc _ ≤ ((Finset.range (n + 1)).biUnion fun i => (MvPolynomial.monomial
          (Finsupp.single (0 : Fin 2) i + Finsupp.single (1 : Fin 2) (n - i)) (f.coeff i)).support).card :=
        Finset.card_le_card MvPolynomial.support_sum
    _ ≤ ∑ i ∈ Finset.range (n + 1), (MvPolynomial.monomial
          (Finsupp.single (0 : Fin 2) i + Finsupp.single (1 : Fin 2) (n - i)) (f.coeff i)).support.card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ Finset.range (n + 1), 1 :=
        Finset.sum_le_sum fun i _ =>
          (Finset.card_le_card MvPolynomial.support_monomial_subset).trans (by simp)
    _ = n + 1 := by simp

private lemma homogenization_coeff_int_bound (n : ℕ) (g : ℤ[X]) (s : Fin 2 →₀ ℕ) :
    ∃ m : ℤ, (homogenize3 n (g.map (Int.castRingHom ℚ))).coeff s = m ∧
      |m| ≤ ∑ i ∈ Finset.range (n + 1), |g.coeff i| := by
  classical
  refine ⟨∑ i ∈ Finset.range (n + 1),
    if Finsupp.single 0 i + Finsupp.single 1 (n - i) = s then g.coeff i else 0, ?_, ?_⟩
  · rw [homogenization_eq_sum_monomials, MvPolynomial.coeff_sum]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [MvPolynomial.coeff_monomial]
    split_ifs <;> simp
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    split_ifs <;> simp

private lemma absoluteValue_intCast_le_abs {K : Type} [Field K] (v : AbsoluteValue K ℝ) (m : ℤ) :
    v (m : K) ≤ |(m : ℝ)| := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · push_cast
    rw [Nat.abs_cast]
    exact v.apply_nat_le_self n
  · push_cast
    rw [map_neg_eq_map, abs_neg, Nat.abs_cast]
    exact v.apply_nat_le_self n

open Height AdmissibleAbsValues in
private lemma mulHeightBound_le_of_int_coeffs {K : Type} [Field K] [CharZero K]
    [AdmissibleAbsValues K] {ι ι' : Type} [Finite ι'] [Nonempty ι'] (q : ι' → MvPolynomial ι K)
    {B : ℝ} (hB : 0 ≤ B) {M : ℕ} (hM : ∀ j, (q j).support.card ≤ M)
    (hq : ∀ j, ∀ s ∈ (q j).support, ∃ m : ℤ, (q j).coeff s = m ∧ |(m : ℝ)| ≤ B) :
    mulHeightBound q ≤ (M * B) ^ totalWeight K := by
  have hSup4 (v : AbsoluteValue K ℝ) :
      ⨆ j, (AddMonoidAlgebra.coeff (q j)).sum (fun _ c ↦ v c) ≤ M * B := by
    refine Real.iSup_le (fun j ↦ ?_) (by positivity)
    calc (AddMonoidAlgebra.coeff (q j)).sum (fun _ c ↦ v c)
        = ∑ s ∈ (q j).support, v ((q j).coeff s) := rfl
      _ ≤ ∑ _s ∈ (q j).support, B := by
          refine Finset.sum_le_sum fun s hs ↦ ?_
          obtain ⟨m, hm, hBLe3⟩ := hq j s hs
          rw [hm]
          exact (absoluteValue_intCast_le_abs v m).trans hBLe3
      _ = (q j).support.card * B := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ M * B := by gcongr; exact_mod_cast hM j
  have hSupCoeffLe (v : nonarchAbsVal (K := K)) :
      ⨆ j, max (⨆ s : (q j).support, v.val ((q j).coeff s)) 1 = 1 := by
    have hWitness := isNonarchimedean _ v.prop
    refine le_antisymm (Real.iSup_le (fun j ↦ max_le (Real.iSup_le (fun s ↦ ?_) zero_le_one) le_rfl)
      zero_le_one) ?_
    · obtain ⟨m, hm, -⟩ := hq j s s.prop
      rw [hm]
      exact hWitness.apply_intCast_le_one (by simp) (by simp) (fun x ↦ by simp)
    · obtain ⟨j⟩ := ‹Nonempty ι'›
      exact Finite.le_ciSup_of_le j (le_max_right _ _)
  calc mulHeightBound q
      = (archAbsVal.map fun v ↦ ⨆ j, (AddMonoidAlgebra.coeff (q j)).sum (fun _ c ↦ v c)).prod *
          ∏ᶠ v : nonarchAbsVal, ⨆ j, max (⨆ s : (q j).support, v.val ((q j).coeff s)) 1 :=
        mulHeightBound_eq q
    _ ≤ (archAbsVal.map fun _ : AbsoluteValue K ℝ ↦ (M * B : ℝ)).prod := by
        rw [finprod_congr hSupCoeffLe, finprod_one, mul_one]
        exact Multiset.prod_map_le_prod_map₀ _ _
          (fun v _ ↦ Real.iSup_nonneg fun j ↦ Finsupp.sum_nonneg fun _ _ ↦ by positivity)
          fun v _ ↦ hSup4 v
    _ = (M * B) ^ totalWeight K := by rw [Multiset.map_const', Multiset.prod_replicate]; rfl

theorem ht_aeval_int_polynomial_le {F : Type} [Field F] [NumberField F] (g : ℤ[X]) {H : ℕ}
    (hH : ∀ i, |g.coeff i| ≤ (H : ℤ)) (x : F) :
    ht (aeval x (g.map (Int.castRingHom ℚ))) ≤
      g.natDegree * ht x + log (((g.natDegree + 1) ^ 2 * (H + 1) : ℕ) : ℝ) := by
  set N := g.natDegree
  set C : ℝ := (((N + 1) ^ 2 * (H + 1) : ℕ) : ℝ) with hCEq
  set q : Fin 2 → MvPolynomial (Fin 2) F := fun j ↦
    MvPolynomial.map (algebraMap ℚ F) (homogenize3 N ((![g, 1] j).map (Int.castRingHom ℚ)))
  have hG : ∀ j i, |(![g, 1] j).coeff i| ≤ (H : ℤ) + 1 := by
    intro j i
    fin_cases j
    · simpa using (hH i).trans (by omega)
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, coeff_one]
      split_ifs
      · simp
      · rw [abs_zero]
        positivity
  have hB : ∀ j, ∀ s ∈ (q j).support, ∃ m : ℤ, (q j).coeff s = m ∧
      |(m : ℝ)| ≤ (((N + 1) * (H + 1) : ℕ) : ℝ) := by
    intro j s _
    obtain ⟨m, hm, hBLe3⟩ := homogenization_coeff_int_bound N (![g, 1] j) s
    refine ⟨m, by simp [q, MvPolynomial.coeff_map, hm], ?_⟩
    have h : |m| ≤ (((N + 1) * (H + 1) : ℕ) : ℤ) := by
      refine hBLe3.trans ((Finset.sum_le_sum fun i _ ↦ hG j i).trans ?_)
      simp
    rw [← Int.cast_abs]
    exact_mod_cast h
  have hOneLe2 : (1 : ℝ) ≤ C := by
    rw [hCEq]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity)
  have key : max (Height.mulHeightBound q) 1 ≤ C ^ Height.totalWeight F := by
    refine max_le ((mulHeightBound_le_of_int_coeffs q (by positivity) (M := N + 1) (fun j ↦
      (Finset.card_le_card (MvPolynomial.support_map_subset _ _)).trans
        (homogenization_support_card_le _ _)) hB).trans (le_of_eq ?_)) (one_le_pow₀ hOneLe2)
    rw [hCEq]; push_cast; ring
  have hK : log (max (Height.mulHeightBound q) 1) ≤ log C * Module.finrank ℚ F := by
    calc log (max (Height.mulHeightBound q) 1) ≤ log (C ^ Height.totalWeight F) :=
          log_le_log (lt_of_lt_of_le one_pos (le_max_right _ _)) key
      _ = log C * Module.finrank ℚ F := by rw [log_pow, totalWeight_eq_finrank, mul_comm]
  have hom : ∀ j, (q j).IsHomogeneous N := fun j ↦ (homogenization_isHomogeneous N _).map _
  have h := Height.logHeight_eval_le hom ![x, 1]
  have hWitness : (fun j ↦ MvPolynomial.eval ![x, 1] (q j)) = ![aeval x (g.map (Int.castRingHom ℚ)), 1] := by
    funext j
    fin_cases j
    · simp only [q]
      exact eval_homogenization_at_one natDegree_map_le x
    · simp [q, eval_homogenization_at_one (f := (1 : ℚ[X])) (n := N) (by simp)]
  rw [hWitness] at h
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold ht
  rw [Height.logHeight₁_eq_logHeight, Height.logHeight₁_eq_logHeight, div_le_iff₀ hd]
  have e : (N * (Height.logHeight ![x, 1] / Module.finrank ℚ F) + log C) * Module.finrank ℚ F =
      N * Height.logHeight ![x, 1] + log C * Module.finrank ℚ F := by
    field_simp
  rw [e]
  linarith

theorem abs_coeff_prod_le_of_total_degree {ι : Type} (J : Finset ι) (f : ι → ℤ[X]) {e H : ℕ}
    (hIndexJ : ∀ i ∈ J, 1 ≤ (f i).natDegree) (he : ∑ i ∈ J, (f i).natDegree ≤ e)
    (hH : ∀ i k, |(f i).coeff k| ≤ (H : ℤ)) (k : ℕ) :
    |(∏ i ∈ J, f i).coeff k| ≤ (((2 * (e + 1) * (H + 1)) ^ e : ℕ) : ℤ) := by
  classical
  set v := Int.castRingHom ℂ
  have hWitness : Isometry v := Complex.isometry_intCast
  have hdeg : ∀ i ∈ J, (f i).natDegree ≤ e := fun i hi ↦
    (Finset.single_le_sum (fun j _ ↦ Nat.zero_le _) hi).trans he
  have hcard : J.card ≤ e := by
    simpa using (Finset.sum_le_sum hIndexJ).trans he
  have hE : (1 : ℝ) ≤ (e + 1) * (H + 1) := one_le_mul_of_one_le_of_one_le (by simp) (by simp)
  have hM : ∀ i ∈ J, (f i).mapMahlerMeasure v ≤ (e + 1) * (H + 1) := by
    intro i hi
    refine ((f i).mapMahlerMeasure_le_sum_norm_coeff v hWitness).trans ?_
    rw [Polynomial.sum_def]
    calc ∑ n ∈ (f i).support, ‖(f i).coeff n‖ ≤ ∑ _n ∈ (f i).support, ((H : ℝ) + 1) :=
          Finset.sum_le_sum fun n _ ↦ by
            rw [Int.norm_eq_abs, ← Int.cast_abs]
            exact_mod_cast (hH i n).trans (by omega)
      _ = (f i).support.card * ((H : ℝ) + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (e + 1) * (H + 1) := by
          gcongr
          exact_mod_cast (card_supp_le_succ_natDegree _).trans (by have := hdeg i hi; omega)
  have hProdBound : ∀ s : Finset ι,
      (∏ i ∈ s, f i).mapMahlerMeasure v = ∏ i ∈ s, (f i).mapMahlerMeasure v := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, mapMahlerMeasure_mul, ih]
  set P := ∏ i ∈ J, f i
  have h2 : ((P.natDegree.choose k : ℕ) : ℝ) ≤ 2 ^ e := by
    exact_mod_cast (Nat.choose_le_two_pow _ _).trans
      (Nat.pow_le_pow_right (by norm_num) ((natDegree_prod_le _ _).trans he))
  have h3 : P.mapMahlerMeasure v ≤ ((e + 1) * (H + 1) : ℝ) ^ e := by
    rw [hProdBound]
    calc ∏ i ∈ J, (f i).mapMahlerMeasure v ≤ ∏ _i ∈ J, ((e + 1) * (H + 1) : ℝ) :=
          Finset.prod_le_prod₀ (fun i _ ↦ mapMahlerMeasure_nonneg _ _) hM
      _ = ((e + 1) * (H + 1) : ℝ) ^ J.card := by simp
      _ ≤ _ := pow_le_pow_right₀ hE hcard
  have h : |((P.coeff k : ℤ) : ℝ)| ≤ (((2 * (e + 1) * (H + 1)) ^ e : ℕ) : ℝ) := by
    rw [← Int.norm_eq_abs]
    calc ‖P.coeff k‖ ≤ (P.natDegree.choose k) * P.mapMahlerMeasure v :=
          norm_coeff_le_choose_mul_mapMahlerMeasure v hWitness k P
      _ ≤ 2 ^ e * ((e + 1) * (H + 1) : ℝ) ^ e :=
          mul_le_mul h2 h3 (mapMahlerMeasure_nonneg _ _) (by positivity)
      _ = _ := by push_cast; rw [← mul_pow, ← mul_assoc]
  rw [← Int.cast_abs] at h
  exact_mod_cast h

end ArithmeticResults
