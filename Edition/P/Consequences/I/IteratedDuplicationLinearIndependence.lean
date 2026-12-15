/- Reading edition
Proves products of iterated duplication numerator and denominator powers are linearly
independent over ℚ when the discriminant is nonzero, using homogeneity and coprimality of
the iterates.
-/

module
public import P.Consequences.E.EllipticHeightAndTorsionReductions

public section

namespace ArithmeticResults

open MvPolynomial

private noncomputable def iterNumerator (A B : ℤ) (i : ℕ) : MvPolynomial (Fin 2) ℚ :=
  map (Int.castRingHom ℚ) (iteratedDuplicationForms A B i 0)

private noncomputable def iterDenominator (A B : ℤ) (i : ℕ) : MvPolynomial (Fin 2) ℚ :=
  map (Int.castRingHom ℚ) (iteratedDuplicationForms A B i 1)

private noncomputable def iterMonomialProduct (A B : ℤ) (j : ℕ) (a : Fin j → Fin 4) :
    MvPolynomial (Fin 2) ℚ :=
  ∏ i : Fin j, iterNumerator A B i ^ (a i : ℕ) * iterDenominator A B i ^ (3 - (a i : ℕ))

private lemma iterNumerator_zero (A B : ℤ) : iterNumerator A B 0 = X 0 := by
  simp [iterNumerator, iteratedDuplicationForms]

private lemma iterDenominator_zero (A B : ℤ) : iterDenominator A B 0 = X 1 := by
  simp [iterDenominator, iteratedDuplicationForms]

private lemma iterNumerator_succ (A B : ℤ) (i : ℕ) :
    iterNumerator A B (i + 1) =
      ((1 : ℤ) : MvPolynomial (Fin 2) ℚ) * (iterNumerator A B i ^ 4 * iterDenominator A B i ^ 0) +
      ((-2 * A : ℤ) : MvPolynomial (Fin 2) ℚ) * (iterNumerator A B i ^ 2 * iterDenominator A B i ^ 2) +
      ((-8 * B : ℤ) : MvPolynomial (Fin 2) ℚ) * (iterNumerator A B i ^ 1 * iterDenominator A B i ^ 3) +
      ((A ^ 2 : ℤ) : MvPolynomial (Fin 2) ℚ) * (iterNumerator A B i ^ 0 * iterDenominator A B i ^ 4) := by
  simp only [iterNumerator, iterDenominator, iteratedDuplicationForms, duplicationForms]
  simp
  ring

private lemma iterDenominator_succ (A B : ℤ) (i : ℕ) :
    iterDenominator A B (i + 1) =
      ((4 : ℤ) : MvPolynomial (Fin 2) ℚ) * (iterNumerator A B i ^ 3 * iterDenominator A B i ^ 1) +
      ((4 * A : ℤ) : MvPolynomial (Fin 2) ℚ) * (iterNumerator A B i ^ 1 * iterDenominator A B i ^ 3) +
      ((4 * B : ℤ) : MvPolynomial (Fin 2) ℚ) * (iterNumerator A B i ^ 0 * iterDenominator A B i ^ 4) := by
  simp only [iterNumerator, iterDenominator, iteratedDuplicationForms, duplicationForms]
  simp
  ring

private lemma intCast_isHomogeneous (n : ℤ) :
    (n : MvPolynomial (Fin 2) ℚ).IsHomogeneous 0 := by
  simpa using isHomogeneous_C (Fin 2) (n : ℚ)

private lemma isHomogeneous_coeff_term {u v : MvPolynomial (Fin 2) ℚ} {d : ℕ} (hu : u.IsHomogeneous d)
    (hWitness : v.IsHomogeneous d) (c : ℤ) {k l : ℕ} (hCeil : k + l = 4) :
    ((c : MvPolynomial (Fin 2) ℚ) * (u ^ k * v ^ l)).IsHomogeneous (4 * d) := by
  have h := (intCast_isHomogeneous c).mul ((hu.pow k).mul (hWitness.pow l))
  convert h using 1
  rw [← hCeil]
  ring

private lemma iter_isHomogeneous (A B : ℤ) (i : ℕ) :
    (iterNumerator A B i).IsHomogeneous (4 ^ i) ∧ (iterDenominator A B i).IsHomogeneous (4 ^ i) := by
  induction i with
  | zero =>
    rw [iterNumerator_zero, iterDenominator_zero, pow_zero]
    exact ⟨isHomogeneous_X ℚ 0, isHomogeneous_X ℚ 1⟩
  | succ i ih =>
    obtain ⟨hu, hWitness⟩ := ih
    rw [iterNumerator_succ, iterDenominator_succ, pow_succ' (4 : ℕ) i]
    refine ⟨?_, ?_⟩
    · exact (((isHomogeneous_coeff_term hu hWitness _ (k := 4) (l := 0) rfl).add
        (isHomogeneous_coeff_term hu hWitness _ (k := 2) (l := 2) rfl)).add
        (isHomogeneous_coeff_term hu hWitness _ (k := 1) (l := 3) rfl)).add
        (isHomogeneous_coeff_term hu hWitness _ (k := 0) (l := 4) rfl)
    · exact ((isHomogeneous_coeff_term hu hWitness _ (k := 3) (l := 1) rfl).add
        (isHomogeneous_coeff_term hu hWitness _ (k := 1) (l := 3) rfl)).add
        (isHomogeneous_coeff_term hu hWitness _ (k := 0) (l := 4) rfl)

private lemma isRelPrime_pow_left {x y : MvPolynomial (Fin 2) ℚ} (h : IsRelPrime x y) (m : ℕ) :
    IsRelPrime (x ^ m) y := by
  induction m with
  | zero => simpa using isRelPrime_one_left
  | succ m ih => rw [pow_succ]; exact ih.mul_left h

private lemma isRelPrime_pow_pow {x y : MvPolynomial (Fin 2) ℚ} (h : IsRelPrime x y) (m n : ℕ) :
    IsRelPrime (x ^ m) (y ^ n) :=
  isRelPrime_pow_left (isRelPrime_pow_left h.symm n).symm m

private lemma isUnit_four_disc {A B : ℤ} (hΔ : shortDiscriminantFactor A B ≠ 0) :
    IsUnit ((4 * shortDiscriminantFactor A B : ℤ) : MvPolynomial (Fin 2) ℚ) := by
  rw [← map_intCast (C : ℚ →+* MvPolynomial (Fin 2) ℚ)]
  refine (isUnit_iff_ne_zero.mpr ?_).map C
  exact_mod_cast mul_ne_zero four_ne_zero hΔ

private lemma iter_isRelPrime {A B : ℤ} (hΔ : shortDiscriminantFactor A B ≠ 0) (i : ℕ) :
    IsRelPrime (iterNumerator A B i) (iterDenominator A B i) := by
  induction i with
  | zero =>
    rw [iterNumerator_zero, iterDenominator_zero]
    exact (X_prime (i := (0 : Fin 2))).irreducible.isRelPrime_iff_not_dvd.mpr
      (by rw [X_dvd_X]; decide)
  | succ i ih =>
    intro d hU hV
    set u := iterNumerator A B i
    set v := iterDenominator A B i
    have hSevenUnit : ((4 * shortDiscriminantFactor A B : ℤ) : MvPolynomial (Fin 2) ℚ) * v ^ 7 =
        (12 * u ^ 2 * v + 16 * (A : MvPolynomial (Fin 2) ℚ) * v ^ 3) * iterNumerator A B (i + 1) -
        (3 * u ^ 3 - 5 * (A : MvPolynomial (Fin 2) ℚ) * u * v ^ 2 -
          27 * (B : MvPolynomial (Fin 2) ℚ) * v ^ 3) * iterDenominator A B (i + 1) := by
      rw [iterNumerator_succ, iterDenominator_succ, shortDiscriminantFactor]
      push_cast
      ring
    have hSevenU : ((4 * shortDiscriminantFactor A B : ℤ) : MvPolynomial (Fin 2) ℚ) * u ^ 7 =
        (4 * ((shortDiscriminantFactor A B : ℤ) : MvPolynomial (Fin 2) ℚ) * u ^ 3 -
          4 * (A : MvPolynomial (Fin 2) ℚ) ^ 2 * (B : MvPolynomial (Fin 2) ℚ) * u ^ 2 * v +
          4 * (A : MvPolynomial (Fin 2) ℚ) * (3 * (A : MvPolynomial (Fin 2) ℚ) ^ 3 +
            22 * (B : MvPolynomial (Fin 2) ℚ) ^ 2) * u * v ^ 2 +
          12 * (B : MvPolynomial (Fin 2) ℚ) * ((A : MvPolynomial (Fin 2) ℚ) ^ 3 +
            8 * (B : MvPolynomial (Fin 2) ℚ) ^ 2) * v ^ 3) * iterNumerator A B (i + 1) +
        ((A : MvPolynomial (Fin 2) ℚ) ^ 2 * (B : MvPolynomial (Fin 2) ℚ) * u ^ 3 +
          (A : MvPolynomial (Fin 2) ℚ) * (5 * (A : MvPolynomial (Fin 2) ℚ) ^ 3 +
            32 * (B : MvPolynomial (Fin 2) ℚ) ^ 2) * u ^ 2 * v +
          2 * (B : MvPolynomial (Fin 2) ℚ) * (13 * (A : MvPolynomial (Fin 2) ℚ) ^ 3 +
            96 * (B : MvPolynomial (Fin 2) ℚ) ^ 2) * u * v ^ 2 -
          3 * (A : MvPolynomial (Fin 2) ℚ) ^ 2 * ((A : MvPolynomial (Fin 2) ℚ) ^ 3 +
            8 * (B : MvPolynomial (Fin 2) ℚ) ^ 2) * v ^ 3) * iterDenominator A B (i + 1) := by
      rw [iterNumerator_succ, iterDenominator_succ, shortDiscriminantFactor]
      push_cast
      ring
    have hWeightEq : d ∣ v ^ 7 := (isUnit_four_disc hΔ).dvd_mul_left.mp
      (hSevenUnit ▸ dvd_sub (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _))
    have hdu : d ∣ u ^ 7 := (isUnit_four_disc hΔ).dvd_mul_left.mp
      (hSevenU ▸ dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _))
    exact isRelPrime_pow_pow ih 7 7 hdu hWeightEq

private lemma iterDenominator_ne_zero {A B : ℤ} (hΔ : shortDiscriminantFactor A B ≠ 0) (i : ℕ) :
    iterDenominator A B i ≠ 0 := by
  intro h0
  have hunit : IsUnit (iterNumerator A B i) :=
    iter_isRelPrime hΔ i dvd_rfl (h0 ▸ dvd_zero _)
  have hle := totalDegree_le_of_dvd_of_isDomain hunit.dvd one_ne_zero
  rw [totalDegree_one, (iter_isHomogeneous A B i).1.totalDegree hunit.ne_zero] at hle
  have hpos : 1 ≤ 4 ^ i := Nat.one_le_pow _ _ (by norm_num)
  omega

private lemma eq_zero_of_dvd_low_degree {u v a : MvPolynomial (Fin 2) ℚ} {d m k : ℕ} (huv : IsRelPrime u v)
    (hWitness : v.IsHomogeneous d) (hNz2 : v ≠ 0) (ha : a.IsHomogeneous m) (hm : m < d)
    (hdvd : v ∣ a * u ^ k) : a = 0 := by
  have hrel : IsRelPrime v (u ^ k) := by simpa using isRelPrime_pow_pow huv.symm 1 k
  have h1 : v ∣ a := hrel.dvd_of_dvd_mul_right hdvd
  by_contra ha0
  have hle := totalDegree_le_of_dvd_of_isDomain h1 ha0
  rw [hWitness.totalDegree hNz2, ha.totalDegree ha0] at hle
  omega

private lemma coeffs_zero_of_homogeneous_relation {u v : MvPolynomial (Fin 2) ℚ} {d m : ℕ}
    (huv : IsRelPrime u v) (hWitness : v.IsHomogeneous d) (hNz2 : v ≠ 0) (hm : m < d)
    {a : Fin 4 → MvPolynomial (Fin 2) ℚ} (ha : ∀ e, (a e).IsHomogeneous m)
    (h : ∑ e : Fin 4, a e * (u ^ (e : ℕ) * v ^ (3 - (e : ℕ))) = 0) : ∀ e, a e = 0 := by
  have h' : a 0 * v ^ 3 + a 1 * (u * v ^ 2) + a 2 * (u ^ 2 * v) + a 3 * u ^ 3 = 0 := by
    simp [Fin.sum_univ_four] at h
    linear_combination h
  have h3 : a 3 = 0 := eq_zero_of_dvd_low_degree (k := 3) huv hWitness hNz2 (ha 3) hm
    ⟨-(a 0 * v ^ 2 + a 1 * (u * v) + a 2 * u ^ 2), by linear_combination h'⟩
  have g2 : a 0 * v ^ 2 + a 1 * (u * v) + a 2 * u ^ 2 = 0 := by
    have : v * (a 0 * v ^ 2 + a 1 * (u * v) + a 2 * u ^ 2) = 0 := by
      linear_combination h' - u ^ 3 * h3
    exact (mul_eq_zero.mp this).resolve_left hNz2
  have h2 : a 2 = 0 := eq_zero_of_dvd_low_degree (k := 2) huv hWitness hNz2 (ha 2) hm
    ⟨-(a 0 * v + a 1 * u), by linear_combination g2⟩
  have g1 : a 0 * v + a 1 * u = 0 := by
    have : v * (a 0 * v + a 1 * u) = 0 := by linear_combination g2 - u ^ 2 * h2
    exact (mul_eq_zero.mp this).resolve_left hNz2
  have h1 : a 1 = 0 := eq_zero_of_dvd_low_degree (k := 1) huv hWitness hNz2 (ha 1) hm
    ⟨-a 0, by linear_combination g1⟩
  have h0 : a 0 = 0 := by
    have : v * a 0 = 0 := by linear_combination g1 - u * h1
    exact (mul_eq_zero.mp this).resolve_left hNz2
  intro e
  fin_cases e
  exacts [h0, h1, h2, h3]

private lemma iterMonomialProduct_succ (A B : ℤ) (j : ℕ) (a : Fin (j + 1) → Fin 4) :
    iterMonomialProduct A B (j + 1) a = iterMonomialProduct A B j (Fin.init a) *
      (iterNumerator A B j ^ (a (Fin.last j) : ℕ) * iterDenominator A B j ^ (3 - (a (Fin.last j) : ℕ))) := by
  rw [iterMonomialProduct, Fin.prod_univ_castSucc]
  simp [iterMonomialProduct, Fin.init]

private lemma iterMonomialProduct_isHomogeneous (A B : ℤ) (j : ℕ) (a : Fin j → Fin 4) :
    (iterMonomialProduct A B j a).IsHomogeneous (4 ^ j - 1) := by
  induction j with
  | zero => simpa [iterMonomialProduct] using isHomogeneous_one (σ := Fin 2) (R := ℚ)
  | succ j ih =>
    rw [iterMonomialProduct_succ]
    obtain ⟨hu, hWitness⟩ := iter_isHomogeneous A B j
    have h := (ih (Fin.init a)).mul ((hu.pow (a (Fin.last j) : ℕ)).mul
      (hWitness.pow (3 - (a (Fin.last j) : ℕ))))
    convert h using 1
    have he : (a (Fin.last j) : ℕ) < 4 := (a (Fin.last j)).isLt
    have hpos : 1 ≤ 4 ^ j := Nat.one_le_pow _ _ (by norm_num)
    rw [← mul_add, Nat.add_sub_cancel' (by omega), pow_succ]
    omega

private lemma iterMonomialProduct_linearIndependent {A B : ℤ} (hΔ : shortDiscriminantFactor A B ≠ 0) (j : ℕ) :
    LinearIndependent ℚ (iterMonomialProduct A B j) := by
  induction j with
  | zero =>
    rw [Fintype.linearIndependent_iff]
    intro g hg a
    rw [Fintype.sum_unique, iterMonomialProduct, Fin.prod_univ_zero, smul_eq_zero] at hg
    convert hg.resolve_right one_ne_zero using 2
  | succ j ih =>
    rw [Fintype.linearIndependent_iff] at ih ⊢
    intro g hg
    have hsum : ∑ e : Fin 4, (∑ b : Fin j → Fin 4, g (Fin.snoc b e) • iterMonomialProduct A B j b) *
        (iterNumerator A B j ^ (e : ℕ) * iterDenominator A B j ^ (3 - (e : ℕ))) = 0 := by
      rw [← hg, ← (Fin.snocEquiv fun _ => Fin 4).sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp [Fin.snocEquiv, iterMonomialProduct_succ, Fin.init_snoc, Fin.snoc_last]
    have hpos : 1 ≤ 4 ^ j := Nat.one_le_pow _ _ (by norm_num)
    have hZeroTerm := coeffs_zero_of_homogeneous_relation (iter_isRelPrime hΔ j) (iter_isHomogeneous A B j).2
      (iterDenominator_ne_zero hΔ j) (m := 4 ^ j - 1) (by omega)
      (fun e => IsHomogeneous.sum _ _ _ fun b _ => by
        rw [smul_eq_C_mul]
        exact (iterMonomialProduct_isHomogeneous A B j b).C_mul _) hsum
    intro a
    rw [← Fin.snoc_init_self a]
    exact ih (fun b => g (Fin.snoc b (a (Fin.last j)))) (hZeroTerm _) (Fin.init a)

private lemma map_int_product_eq (A B : ℤ) (j : ℕ) (a : Fin j → Fin 4) :
    map (Int.castRingHom ℚ) (duplicationMonomialProduct A B j a) = iterMonomialProduct A B j a := by
  simp [duplicationMonomialProduct, iterMonomialProduct, iterNumerator, iterDenominator, map_prod]

theorem duplication_products_linearIndependent : DuplicationProductsIndependent := by
  intro A B hΔ j
  have h : (fun a : Fin j → Fin 4 => map (Int.castRingHom ℚ) (duplicationMonomialProduct A B j a)) =
      iterMonomialProduct A B j := funext (map_int_product_eq A B j)
  rw [h]
  exact iterMonomialProduct_linearIndependent hΔ j

end ArithmeticResults
