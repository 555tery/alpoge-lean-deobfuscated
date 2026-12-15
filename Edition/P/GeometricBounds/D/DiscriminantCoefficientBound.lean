/- Reading edition
Introduces subadditive submultiplicative natural size functions, extends them to
polynomial coefficient sums, and bounds determinants to show the discriminant has absolute
coefficient sum at most 2^((3δ)^5).
-/

import P.GeometricBounds.P.PlaneCurveDiscriminantMatrix

noncomputable section

open MvPolynomial Matrix

namespace ArithmeticCore.MilnorWood2.PlaneCurveHeights.ComplexBranchEstimates.DiscriminantExists.DiscriminantCoefficientBound2

open PlaneCurveDiscriminant

private structure NatSizeFunction {R : Type*} [CommRing R] (ν : R → ℕ) : Prop where
  map_zero : ν 0 = 0
  map_one : ν 1 = 1
  map_neg : ∀ x, ν (-x) = ν x
  map_add_le : ∀ x y, ν (x + y) ≤ ν x + ν y
  mul_le2 : ∀ x y, ν (x * y) ≤ ν x * ν y

private def coeffSizeSum {R σ : Type*} [CommRing R] (ν : R → ℕ) (p : MvPolynomial σ R) : ℕ :=
  ∑ m ∈ p.support, ν (p.coeff m)

section DyadicBounds

variable {R σ : Type*} [CommRing R] {ν : R → ℕ}

private theorem size_sum_le2 (hν : NatSizeFunction ν) {ι : Type*} (s : Finset ι) (f : ι → R) :
    ν (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ν (f i) :=
  Finset.le_sum_of_subadditive ν hν.map_zero.le hν.map_add_le s f

private theorem size_prod_le2 (hν : NatSizeFunction ν) {ι : Type*} (s : Finset ι) (f : ι → R) :
    ν (∏ i ∈ s, f i) ≤ ∏ i ∈ s, ν (f i) :=
  Finset.le_prod_of_submultiplicative ν hν.map_one.le hν.mul_le2 s f

private theorem coeff_size_sum_eq_of_support_subset (hν : NatSizeFunction ν) {p : MvPolynomial σ R}
    {S : Finset (σ →₀ ℕ)} (hS : p.support ⊆ S) :
    coeffSizeSum ν p = ∑ m ∈ S, ν (p.coeff m) := by
  unfold coeffSizeSum
  refine Finset.sum_subset hS fun m _ hm => ?_
  rw [notMem_support_iff.mp hm, hν.map_zero]

private theorem coeff_size_sum_monomial (hν : NatSizeFunction ν) (s : σ →₀ ℕ) (c : R) :
    coeffSizeSum ν (monomial s c) = ν c := by
  classical
  rw [coeff_size_sum_eq_of_support_subset hν support_monomial_subset, Finset.sum_singleton, coeff_monomial]
  simp

private theorem size_coeff_le_coeff_size_sum (hν : NatSizeFunction ν) (p : MvPolynomial σ R)
    (m : σ →₀ ℕ) : ν (p.coeff m) ≤ coeffSizeSum ν p := by
  by_cases hm : m ∈ p.support
  · exact Finset.single_le_sum (f := fun m => ν (p.coeff m)) (fun _ _ => Nat.zero_le _) hm
  · rw [notMem_support_iff.mp hm, hν.map_zero]
    exact Nat.zero_le _

private theorem coeff_size_sum_zero :
    coeffSizeSum ν (0 : MvPolynomial σ R) = 0 := by
  simp [coeffSizeSum]

private theorem coeff_size_sum_add_le [DecidableEq σ] (hν : NatSizeFunction ν)
    (p q : MvPolynomial σ R) :
    coeffSizeSum ν (p + q) ≤ coeffSizeSum ν p + coeffSizeSum ν q := by
  rw [coeff_size_sum_eq_of_support_subset hν support_add,
    coeff_size_sum_eq_of_support_subset hν (Finset.subset_union_left (s₂ := q.support)),
    coeff_size_sum_eq_of_support_subset hν (Finset.subset_union_right (s₁ := p.support)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by
    exact hν.map_add_le _ _

private theorem coeff_size_sum_is_size [DecidableEq σ] (hν : NatSizeFunction ν) :
    NatSizeFunction (coeffSizeSum (σ := σ) ν) where
  map_zero := coeff_size_sum_zero
  map_one := by
    rw [show (1 : MvPolynomial σ R) = monomial 0 1 by rw [← C_1, C_apply],
      coeff_size_sum_monomial hν, hν.map_one]
  map_neg p := by
    simp only [coeffSizeSum, support_neg, coeff_neg, hν.map_neg]
  map_add_le := coeff_size_sum_add_le hν
  mul_le2 p q := by
    have h : p * q = ∑ a ∈ p.support, ∑ b ∈ q.support,
        monomial (a + b) (p.coeff a * q.coeff b) := by
      conv_lhs => rw [p.as_sum, q.as_sum]
      rw [Finset.sum_mul_sum]
      simp only [monomial_mul_monomial]
    have hsum := fun {ι : Type _} (s : Finset ι) (f : ι → MvPolynomial σ R) =>
      Finset.le_sum_of_subadditive (coeffSizeSum ν) (coeff_size_sum_zero).le
        (coeff_size_sum_add_le hν) s f
    rw [h]
    calc _ ≤ ∑ a ∈ p.support, coeffSizeSum ν
          (∑ b ∈ q.support, monomial (a + b) (p.coeff a * q.coeff b)) := hsum _ _
      _ ≤ ∑ a ∈ p.support, ∑ b ∈ q.support,
          coeffSizeSum ν (monomial (a + b) (p.coeff a * q.coeff b)) :=
        Finset.sum_le_sum fun a _ => hsum _ _
      _ ≤ ∑ a ∈ p.support, ∑ b ∈ q.support, ν (p.coeff a) * ν (q.coeff b) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by
          rw [coeff_size_sum_monomial hν]
          exact hν.mul_le2 _ _
      _ = coeffSizeSum ν p * coeffSizeSum ν q := by
        rw [coeffSizeSum, coeffSizeSum, Finset.sum_mul_sum]

private theorem nat_abs_is_size : NatSizeFunction Int.natAbs where
  map_zero := rfl
  map_one := rfl
  map_neg := Int.natAbs_neg
  map_add_le := Int.natAbs_add_le
  mul_le2 x y := (Int.natAbs_mul x y).le

private theorem size_det_le2 {n : Type*} [Fintype n] [DecidableEq n] (hν : NatSizeFunction ν)
    (M : Matrix n n R) {E : ℕ} (hE : ∀ i j, ν (M i j) ≤ E) :
    ν M.det ≤ (Fintype.card n).factorial * E ^ Fintype.card n := by
  rw [det_apply]
  refine (size_sum_le2 hν _ _).trans ?_
  calc ∑ τ : Equiv.Perm n, ν (Equiv.Perm.sign τ • ∏ i, M (τ i) i)
        ≤ ∑ tau3 : Equiv.Perm n, E ^ Fintype.card n := by
        refine Finset.sum_le_sum fun τ _ => ?_
        have hs : ν (Equiv.Perm.sign τ • ∏ i, M (τ i) i) = ν (∏ i, M (τ i) i) := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> rw [h]
          · rw [one_smul]
          · rw [Units.neg_smul, one_smul, hν.map_neg]
        rw [hs]
        refine (size_prod_le2 hν _ _).trans ?_
        exact (Finset.prod_le_pow_card _ _ _ fun i _ => hE _ _).trans_eq (by rw [Finset.card_univ])
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, smul_eq_mul]

end DyadicBounds

private theorem int_poly_size_is_size :
    NatSizeFunction (coeffSizeSum (σ := Fin 3 →₀ ℕ) Int.natAbs) :=
  coeff_size_sum_is_size nat_abs_is_size

private theorem nested_poly_size_is_size :
    NatSizeFunction (coeffSizeSum (σ := Fin 3) (coeffSizeSum (σ := Fin 3 →₀ ℕ) Int.natAbs)) :=
  coeff_size_sum_is_size int_poly_size_is_size

private theorem size_pderiv_universal_form_le (δ : ℕ) (i : Fin 3) :
    coeffSizeSum (coeffSizeSum Int.natAbs) (pderiv i (genericForm δ)) ≤ (degreeAntidiag δ).card * δ := by
  rw [genericForm, map_sum]
  refine (size_sum_le2 nested_poly_size_is_size _ _).trans ?_
  rw [Finset.card_eq_sum_ones, Finset.sum_mul]
  refine Finset.sum_le_sum fun μ hμ => ?_
  rw [pderiv_monomial, coeff_size_sum_monomial int_poly_size_is_size, one_mul]
  refine (int_poly_size_is_size.mul_le2 _ _).trans ?_
  have h1 : coeffSizeSum Int.natAbs (X μ) = 1 := by
    rw [X, coeff_size_sum_monomial nat_abs_is_size]
    rfl
  have h2 : ((μ i : ℕ) : MvPolynomial (Fin 3 →₀ ℕ) ℤ) = monomial 0 ((μ i : ℕ) : ℤ) := by
    rw [← C_apply, map_natCast]
  have h3 : μ i ≤ δ := by
    rw [Finset.mem_finsuppAntidiag] at hμ
    rw [← hμ.1]
    exact Finset.single_le_sum (f := fun j => μ j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [h1, one_mul, h2, coeff_size_sum_monomial nat_abs_is_size, Int.natAbs_natCast]
  exact h3

private theorem size_division_part_le (n : ℕ) (α : Fin 3 →₀ ℕ)
    (F : MvPolynomial (Fin 3) (MvPolynomial (Fin 3 →₀ ℕ) ℤ)) (j : Fin 3) :
    coeffSizeSum (coeffSizeSum Int.natAbs) (divisionPart n α F j) ≤ (degreeAntidiag n).card * coeffSizeSum (coeffSizeSum Int.natAbs) F := by
  unfold divisionPart
  refine (size_sum_le2 nested_poly_size_is_size _ _).trans ?_
  rw [Finset.card_eq_sum_ones, Finset.sum_mul]
  refine Finset.sum_le_sum fun μ _ => ?_
  rw [one_mul]
  split_ifs
  · rw [coeff_size_sum_monomial int_poly_size_is_size]
    exact size_coeff_le_coeff_size_sum int_poly_size_is_size F μ
  · rw [nested_poly_size_is_size.map_zero]
    exact Nat.zero_le _

private def degreeBound15 (δ : ℕ) : ℕ :=
  (degreeAntidiag δ).card * δ +
    6 * ((degreeAntidiag (δ - 1)).card * ((degreeAntidiag δ).card * δ)) ^ 3

private theorem size_disc_row_poly_le (δ : ℕ) (r : DiscRowIndex δ) :
    coeffSizeSum (coeffSizeSum Int.natAbs) (discRowPoly δ (genericForm δ) r) ≤ degreeBound15 δ := by
  rcases r with ⟨i, β⟩ | α
  · simp only [discRowPoly]
    refine (nested_poly_size_is_size.mul_le2 _ _).trans ?_
    rw [coeff_size_sum_monomial int_poly_size_is_size, int_poly_size_is_size.map_one,
      one_mul]
    exact (size_pderiv_universal_form_le δ i).trans (Nat.le_add_right _ _)
  · simp only [discRowPoly]
    refine (size_det_le2 nested_poly_size_is_size _
      (E := (degreeAntidiag (δ - 1)).card * ((degreeAntidiag δ).card * δ))
      fun i j => ?_).trans ?_
    · exact (size_division_part_le _ _ _ _).trans
        (Nat.mul_le_mul_left _ (size_pderiv_universal_form_le δ i))
    · rw [Fintype.card_fin]
      exact Nat.le_add_left _ _

theorem discriminant_coeff_sum_le {δ : ℕ} (hδ : 2 ≤ δ) :
    ∑ m ∈ (discriminantPoly δ).support, ((discriminantPoly δ).coeff m).natAbs ≤
      2 ^ (3 * δ) ^ 5 := by
  have hDetAux4 : coeffSizeSum Int.natAbs (discriminantPoly δ) ≤
      (Fintype.card (DiscColIndex δ)).factorial * degreeBound15 δ ^ Fintype.card (DiscColIndex δ) := by
    refine size_det_le2 int_poly_size_is_size _ fun c γ => ?_
    exact (size_coeff_le_coeff_size_sum int_poly_size_is_size _ γ.1).trans
      (size_disc_row_poly_le δ _)
  refine hDetAux4.trans ?_
  have hN : Fintype.card (DiscColIndex δ) = (2 * δ - 2).choose 2 := by
    rw [Fintype.card_coe, card_monomials_of_degree, show 2 * δ - 4 + 2 = 2 * δ - 2 by omega]
  rw [hN]
  set N := (2 * δ - 2).choose 2
  have hPowBound8 : ∀ a b : ℕ, a ≤ b → 2 ^ a ≤ 2 ^ b := fun a b h => Nat.pow_le_pow_right (by norm_num) h
  have hcard : ∀ n, (degreeAntidiag n).card ≤ 2 ^ (n + 2) := fun n => by
    rw [card_monomials_of_degree]
    exact Nat.choose_le_two_pow _ _
  have hA : (degreeAntidiag δ).card * δ ≤ 2 ^ (2 * δ + 2) := by
    calc (degreeAntidiag δ).card * δ ≤ 2 ^ (δ + 2) * 2 ^ δ :=
          Nat.mul_le_mul (hcard δ) Nat.lt_two_pow_self.le
      _ = 2 ^ (2 * δ + 2) := by rw [← pow_add]; ring_nf
  have hB : (degreeAntidiag (δ - 1)).card * ((degreeAntidiag δ).card * δ) ≤
      2 ^ (3 * δ + 3) := by
    calc _ ≤ 2 ^ (δ + 1) * 2 ^ (2 * δ + 2) :=
          Nat.mul_le_mul ((hcard _).trans (hPowBound8 _ _ (by omega))) hA
      _ = 2 ^ (3 * δ + 3) := by rw [← pow_add]; ring_nf
  have hE : degreeBound15 δ ≤ 2 ^ (9 * δ + 12) := by
    unfold degreeBound15
    have h3 : ((degreeAntidiag (δ - 1)).card * ((degreeAntidiag δ).card * δ)) ^ 3 ≤
        2 ^ (9 * δ + 9) :=
      (Nat.pow_le_pow_left hB 3).trans_eq (by rw [← pow_mul]; ring_nf)
    have h4 : 2 ^ (2 * δ + 2) ≤ 2 ^ (9 * δ + 9) := hPowBound8 _ _ (by omega)
    calc _ ≤ 2 ^ (9 * δ + 9) + 6 * 2 ^ (9 * δ + 9) := Nat.add_le_add (hA.trans h4) (by omega)
      _ ≤ 2 ^ (9 * δ + 12) := by
        have hAuxBound : 2 ^ (9 * δ + 12) = 8 * 2 ^ (9 * δ + 9) := by
          rw [show 9 * δ + 12 = 3 + (9 * δ + 9) by omega, pow_add]
          norm_num
        omega
  have hN2 : N ≤ 2 ^ (2 * δ) :=
    (Nat.choose_le_two_pow _ _).trans (hPowBound8 _ _ (by omega))
  have hNFourth : N ≤ 4 * δ ^ 2 :=
    (Nat.choose_le_pow _ _).trans (by
      calc (2 * δ - 2) ^ 2 ≤ (2 * δ) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ = 4 * δ ^ 2 := by ring)
  have hNoCurve : N * degreeBound15 δ ≤ 2 ^ (11 * δ + 12) :=
    (Nat.mul_le_mul hN2 hE).trans_eq (by rw [← pow_add]; ring_nf)
  have hExp : (11 * δ + 12) * (4 * δ ^ 2) ≤ (3 * δ) ^ 5 := by
    have h2 : 4 ≤ δ ^ 2 := by nlinarith
    have h3 : 2 * δ ^ 2 ≤ δ ^ 3 := by nlinarith
    have h5 : 4 * δ ^ 3 ≤ δ ^ 5 := by nlinarith
    nlinarith
  calc N.factorial * degreeBound15 δ ^ N ≤ N ^ N * degreeBound15 δ ^ N :=
        Nat.mul_le_mul_right _ (Nat.factorial_le_pow N)
    _ = (N * degreeBound15 δ) ^ N := (mul_pow _ _ _).symm
    _ ≤ (2 ^ (11 * δ + 12)) ^ N := Nat.pow_le_pow_left hNoCurve N
    _ = 2 ^ ((11 * δ + 12) * N) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ (3 * δ) ^ 5 := hPowBound8 _ _ ((Nat.mul_le_mul_left _ hNFourth).trans hExp)

end ArithmeticCore.MilnorWood2.PlaneCurveHeights.ComplexBranchEstimates.DiscriminantExists.DiscriminantCoefficientBound2
