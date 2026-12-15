/- Reading edition
Defines the least simultaneous bound on total degree and logarithmic coefficient norm for
integer multivariate polynomials and proves its arithmetic size inequalities.
-/

module
public import P.Arithmetic.S.SizeFunctionIteratedGrowthBounds

@[expose] public section

noncomputable section

namespace ArithmeticCore.FrobeniusProjectiveFiltration
open ArithmeticCore.V.Vojta MvPolynomial

variable {ι : Type}

private def coeffNorm (q : MvPolynomial ι ℤ) : ℕ := ∑ a ∈ q.support, (q.coeff a).natAbs

private theorem sum_nat_abs_coeff_eq_coeff_norm {q : MvPolynomial ι ℤ} {s : Finset (ι →₀ ℕ)} (h : q.support ⊆ s) :
    ∑ a ∈ s, (q.coeff a).natAbs = coeffNorm q := by
  refine (Finset.sum_subset h fun a _ ha => ?_).symm
  rw [MvPolynomial.mem_support_iff, not_not] at ha
  simp [ha]

private theorem coeff_norm_add_le5 (p q : MvPolynomial ι ℤ) : coeffNorm (p + q) ≤ coeffNorm p + coeffNorm q := by
  classical
  calc coeffNorm (p + q) = ∑ a ∈ p.support ∪ q.support, ((p + q).coeff a).natAbs :=
        (sum_nat_abs_coeff_eq_coeff_norm support_add).symm
    _ ≤ ∑ a ∈ p.support ∪ q.support, ((p.coeff a).natAbs + (q.coeff a).natAbs) :=
        Finset.sum_le_sum fun a _ => by
          rw [show (p + q).coeff a = p.coeff a + q.coeff a by simp]
          exact Int.natAbs_add_le _ _
    _ = coeffNorm p + coeffNorm q := by
        rw [Finset.sum_add_distrib, sum_nat_abs_coeff_eq_coeff_norm Finset.subset_union_left,
          sum_nat_abs_coeff_eq_coeff_norm Finset.subset_union_right]

private theorem coeff_norm_sum_le6 {α : Type*} (s : Finset α) (f : α → MvPolynomial ι ℤ) :
    coeffNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, coeffNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeffNorm]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (coeff_norm_add_le5 _ _).trans (Nat.add_le_add_left ih _)

private theorem coeff_norm_monomial (m : ι →₀ ℕ) (c : ℤ) : coeffNorm (monomial m c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [coeffNorm, hc]
  · simp [coeffNorm, support_monomial, hc]

private theorem coeff_norm_mul_le7 (p q : MvPolynomial ι ℤ) : coeffNorm (p * q) ≤ coeffNorm p * coeffNorm q := by
  have hpq : p * q = ∑ a ∈ p.support, ∑ b ∈ q.support, monomial (a + b) (p.coeff a * q.coeff b) := by
    conv_lhs => rw [p.as_sum, q.as_sum]
    rw [Finset.sum_mul_sum]
    simp [monomial_mul_monomial]
  rw [hpq]
  calc _ ≤ ∑ a ∈ p.support, coeffNorm (∑ b ∈ q.support, monomial (a + b) (p.coeff a * q.coeff b)) :=
        coeff_norm_sum_le6 _ _
    _ ≤ ∑ a ∈ p.support, ∑ b ∈ q.support, coeffNorm (monomial (a + b) (p.coeff a * q.coeff b)) :=
        Finset.sum_le_sum fun a _ => coeff_norm_sum_le6 _ _
    _ = ∑ a ∈ p.support, ∑ b ∈ q.support, (p.coeff a).natAbs * (q.coeff b).natAbs := by
        simp [coeff_norm_monomial, Int.natAbs_mul]
    _ = coeffNorm p * coeffNorm q := by rw [coeffNorm, coeffNorm, Finset.sum_mul_sum]

private theorem bounded_mono166 {g h : ℕ} {q : MvPolynomial ι ℤ} (hq : Bounded2 g q) (hgh : g ≤ h) : Bounded2 h q :=
  ⟨hq.1.trans hgh, hq.2.trans (Nat.pow_le_pow_right (by norm_num) hgh)⟩

private theorem bounded_degree_add_coeff_norm (q : MvPolynomial ι ℤ) : Bounded2 (q.totalDegree + coeffNorm q) q :=
  ⟨Nat.le_add_right _ _, (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left _ _))⟩

private theorem bounded_neg2 {g : ℕ} {q : MvPolynomial ι ℤ} (hq : Bounded2 g q) : Bounded2 g (-q) := by
  refine ⟨by rw [totalDegree_neg]; exact hq.1, ?_⟩
  simpa [support_neg] using hq.2

private theorem bounded_add2 {g h : ℕ} {p q : MvPolynomial ι ℤ} (hp : Bounded2 g p) (hq : Bounded2 h q) :
    Bounded2 (g + h + 1) (p + q) := by
  refine ⟨(totalDegree_add p q).trans (max_le (by have := hp.1; omega) (by have := hq.1; omega)), ?_⟩
  have h1 : 2 ^ g ≤ 2 ^ (g + h) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ h ≤ 2 ^ (g + h) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 2 ^ (g + h + 1) = 2 ^ (g + h) * 2 := pow_succ _ _
  have := coeff_norm_add_le5 p q
  have := hp.2
  have := hq.2
  unfold coeffNorm at *
  omega

private theorem bounded_mul39 {g h : ℕ} {p q : MvPolynomial ι ℤ} (hp : Bounded2 g p) (hq : Bounded2 h q) :
    Bounded2 (g + h) (p * q) := by
  refine ⟨(totalDegree_mul p q).trans (Nat.add_le_add hp.1 hq.1), ?_⟩
  calc _ = coeffNorm (p * q) := rfl
    _ ≤ coeffNorm p * coeffNorm q := coeff_norm_mul_le7 p q
    _ ≤ 2 ^ g * 2 ^ h := Nat.mul_le_mul hp.2 hq.2
    _ = 2 ^ (g + h) := (pow_add _ _ _).symm

def polynomialSize (q : MvPolynomial ι ℤ) : ℕ := sInf {g | Bounded2 g q}

theorem polynomial_size_le_iff {g : ℕ} {q : MvPolynomial ι ℤ} : polynomialSize q ≤ g ↔ Bounded2 g q := by
  refine ⟨fun h => bounded_mono166 (Nat.sInf_mem (s := {g | Bounded2 g q}) ⟨_, bounded_degree_add_coeff_norm q⟩) h,
      fun h => Nat.sInf_le h⟩

theorem polynomial_size_zero : polynomialSize (0 : MvPolynomial ι ℤ) = 0 := by
  refine Nat.le_zero.mp (polynomial_size_le_iff.mpr ⟨by simp, by simp⟩)

theorem polynomial_size_one : polynomialSize (1 : MvPolynomial ι ℤ) = 0 := by
  classical
  refine Nat.le_zero.mp (polynomial_size_le_iff.mpr ⟨by simp, ?_⟩)
  rw [← C_1, support_C]
  simp

theorem polynomial_size_neg (q : MvPolynomial ι ℤ) : polynomialSize (-q) = polynomialSize q := by
  refine le_antisymm (polynomial_size_le_iff.mpr (bounded_neg2 (polynomial_size_le_iff.mp le_rfl))) ?_
  refine polynomial_size_le_iff.mpr ?_
  simpa using bounded_neg2 (polynomial_size_le_iff.mp (le_refl (polynomialSize (-q))))

theorem polynomial_size_mul_le (q r : MvPolynomial ι ℤ) : polynomialSize (q * r) ≤ polynomialSize q + polynomialSize r :=
  polynomial_size_le_iff.mpr (bounded_mul39 (polynomial_size_le_iff.mp le_rfl) (polynomial_size_le_iff.mp le_rfl))

theorem polynomial_size_add_le (q r : MvPolynomial ι ℤ) : polynomialSize (q + r) ≤ polynomialSize q + polynomialSize r + 1 :=
  polynomial_size_le_iff.mpr (bounded_add2 (polynomial_size_le_iff.mp le_rfl) (polynomial_size_le_iff.mp le_rfl))

variable (ι) in
def mvPolynomialSizeStructure : RingSize2 (MvPolynomial ι ℤ) where
  size := polynomialSize
  size_zero := polynomial_size_zero
  size_one := polynomial_size_one
  bounded_neg3 := polynomial_size_neg
  bounded_mul5 := polynomial_size_mul_le
  bounded_add3 := polynomial_size_add_le

theorem size_le_iff_bounded {g : ℕ} {q : MvPolynomial ι ℤ} : (mvPolynomialSizeStructure ι).size q ≤ g ↔ Bounded2 g q :=
  polynomial_size_le_iff

theorem size_variable_le_one (l : ι) : (mvPolynomialSizeStructure ι).size (X l) ≤ 1 := by
  classical
  refine size_le_iff_bounded.mpr ⟨by rw [totalDegree_X], ?_⟩
  rw [X, support_monomial]
  simp

end ArithmeticCore.FrobeniusProjectiveFiltration
