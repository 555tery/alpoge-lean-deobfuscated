/- Reading edition
Defines projective vanishing by local polynomial divisibility and factors a nonzero
polynomial at distinct prescribed points with an explicit bound on the remaining degree.
-/

module

public import P.PrimeCoordinates.P.ProjectivePolynomialPairScores

@[expose] public section

open Polynomial
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.ProjectiveInterpolation

variable {k : Type} [Field k] {ι : Type}

def compare_of_coordinate_dependence (b : OnePoint k) (D : ℕ) (q : k[X]) : k[X] := b.elim (reflect D q) fun c => q.comp (X + C c)
def ratio_scalar_descends (b : OnePoint k) : k[X] := b.elim 1 fun c => X - C c
def localUnitPolynomial (b : OnePoint k) (e : ℕ) : k[X] := b.elim (X ^ e) fun _ => 1
def VanishesToOrder (b : OnePoint k) (D m : ℕ) (q : k[X]) : Prop := X ^ m ∣ compare_of_coordinate_dependence b D q

theorem localPolynomial_infty (D : ℕ) (q : k[X]) : compare_of_coordinate_dependence OnePoint.infty D q = reflect D q := rfl
theorem localPolynomial_coe (c : k) (D : ℕ) (q : k[X]) : compare_of_coordinate_dependence (c : OnePoint k) D q = q.comp (X + C c) := rfl
theorem pointFactor_infty : ratio_scalar_descends (OnePoint.infty : OnePoint k) = 1 := rfl
theorem pointFactor_coe (c : k) : ratio_scalar_descends (c : OnePoint k) = X - C c := rfl

theorem localPolynomial_zero (b : OnePoint k) (D : ℕ) : compare_of_coordinate_dependence b D (0 : k[X]) = 0 := by
  induction b using OnePoint.rec with
  | infty => simp [localPolynomial_infty]
  | coe c => simp [localPolynomial_coe]

theorem localPolynomial_sub (b : OnePoint k) (D : ℕ) (p q : k[X]) : compare_of_coordinate_dependence b D (p - q) =
    compare_of_coordinate_dependence b D p - compare_of_coordinate_dependence b D q := by
  induction b using OnePoint.rec with
  | infty => simp only [localPolynomial_infty, reflect_sub]
  | coe c => simp only [localPolynomial_coe, sub_comp]

theorem localPolynomial_C_mul (b : OnePoint k) (D : ℕ) (a : k) (q : k[X]) : compare_of_coordinate_dependence b D (C a *
    q) = C a * compare_of_coordinate_dependence b D q := by
  induction b using OnePoint.rec with
  | infty => simp only [localPolynomial_infty, reflect_C_mul]
  | coe c => simp only [localPolynomial_coe, mul_comp, C_comp]

theorem localPolynomial_mul (b : OnePoint k) {D E : ℕ} {p q : k[X]} (hp : p.natDegree ≤ D) (hq : q.natDegree ≤ E) :
    compare_of_coordinate_dependence b (D + E) (p * q) = compare_of_coordinate_dependence b D p *
        compare_of_coordinate_dependence b E q := by
  induction b using OnePoint.rec with
  | infty => exact reflect_mul p q hp hq
  | coe c => simp only [localPolynomial_coe, mul_comp]

theorem localPolynomial_one (b : OnePoint k) : compare_of_coordinate_dependence b 0 (1 : k[X]) = 1 := by
  induction b using OnePoint.rec with
  | infty => simp [localPolynomial_infty]
  | coe c => simp [localPolynomial_coe]

theorem localPolynomial_pow_linear (b : OnePoint k) {p : k[X]} (hp : p.natDegree ≤ 1) (m : ℕ) :
    compare_of_coordinate_dependence b m (p ^ m) = compare_of_coordinate_dependence b 1 p ^ m := by
  induction m with
  | zero => simp [localPolynomial_one]
  | succ m ih =>
    have hm : (p ^ m).natDegree ≤ m := natDegree_pow_le.trans (by nlinarith)
    rw [pow_succ, localPolynomial_mul b hm hp, ih, pow_succ]

theorem pointFactor_monic (b : OnePoint k) : (ratio_scalar_descends b).Monic := by
  induction b using OnePoint.rec with
  | infty => exact monic_one
  | coe c => exact monic_X_sub_C c

theorem natDegree_pointFactor_le (b : OnePoint k) : (ratio_scalar_descends b).natDegree ≤ 1 := by
  induction b using OnePoint.rec with
  | infty => simp [pointFactor_infty]
  | coe c => simp [pointFactor_coe]

theorem natDegree_pointFactor_pow_le (b : OnePoint k) (m : ℕ) : (ratio_scalar_descends b ^ m).natDegree ≤ m :=
  natDegree_pow_le.trans (by have := natDegree_pointFactor_le b; nlinarith)

theorem localPolynomial_pointFactor (b : OnePoint k) : compare_of_coordinate_dependence b 1 (ratio_scalar_descends b) = X := by
  induction b using OnePoint.rec with
  | infty => simp [localPolynomial_infty, pointFactor_infty]
  | coe c => simp [localPolynomial_coe, pointFactor_coe]

theorem natDegree_localUnitPolynomial_le (b : OnePoint k) (e : ℕ) : (localUnitPolynomial b e).natDegree ≤ e := by
  induction b using OnePoint.rec with
  | infty => simp [localUnitPolynomial]
  | coe c => simp [localUnitPolynomial]

theorem localPolynomial_localUnit_eq_one (b : OnePoint k) (e : ℕ) : compare_of_coordinate_dependence b e
    (localUnitPolynomial b e) = 1 := by
  induction b using OnePoint.rec with
  | infty => simp [localPolynomial_infty, localUnitPolynomial, reflect_monomial]
  | coe c => simp [localPolynomial_coe, localUnitPolynomial]

theorem coprime_X_localPointFactor_of_ne {b b' : OnePoint k} (h : b ≠ b') :
    IsCoprime X (compare_of_coordinate_dependence b' 1 (ratio_scalar_descends b)) := by
  rw [irreducible_X.coprime_iff_not_dvd, X_dvd_iff]
  induction b using OnePoint.rec with
  | infty =>
    induction b' using OnePoint.rec with
    | infty => exact absurd rfl h
    | coe c' => simp [localPolynomial_coe, pointFactor_infty]
  | coe c =>
    induction b' using OnePoint.rec with
    | infty => simp [localPolynomial_infty, pointFactor_coe]
    | coe c' =>
      have hc : c' - c ≠ 0 := sub_ne_zero.2 fun e => h (by rw [e])
      simpa [localPolynomial_coe, pointFactor_coe] using hc

theorem vanishesToOrder_zero_order (b : OnePoint k) (D : ℕ) (q : k[X]) : VanishesToOrder b D 0 q := by simp [VanishesToOrder]

theorem vanishesToOrder_zero (b : OnePoint k) (D m : ℕ) : VanishesToOrder b D m (0 : k[X]) := by simp [VanishesToOrder,
    localPolynomial_zero]

theorem VanishesToOrder.mono {b : OnePoint k} {D m m' : ℕ} {q : k[X]} (h : VanishesToOrder b D m q) (hm :
    m' ≤ m) : VanishesToOrder b D m' q :=
  (pow_dvd_pow X hm).trans h

theorem VanishesToOrder.sub2 {b : OnePoint k} {D m : ℕ} {p q : k[X]} (hp : VanishesToOrder b D m p) (hq : VanishesToOrder b D m q) :
    VanishesToOrder b D m (p - q) := by
  rw [VanishesToOrder, localPolynomial_sub]
  exact dvd_sub hp hq

theorem VanishesToOrder.const_mul3 {b : OnePoint k} {D m : ℕ} {q : k[X]} (a : k) (hq : VanishesToOrder b D m q) :
    VanishesToOrder b D m (C a * q) := by
  rw [VanishesToOrder, localPolynomial_C_mul]
  exact Dvd.dvd.mul_left hq _

theorem VanishesToOrder.mul {b : OnePoint k} {D E m m' : ℕ} {p q : k[X]} (dp : p.natDegree ≤ D) (dq : q.natDegree ≤ E)
    (hp : VanishesToOrder b D m p) (hq : VanishesToOrder b E m' q) : VanishesToOrder b (D + E) (m + m') (p * q) := by
  rw [VanishesToOrder, localPolynomial_mul b dp dq, pow_add]
  exact mul_dvd_mul hp hq

theorem vanishesToOrder_pointFactor_pow (b : OnePoint k) (m : ℕ) : VanishesToOrder b m m (ratio_scalar_descends b ^ m) := by
  rw [VanishesToOrder, localPolynomial_pow_linear b (natDegree_pointFactor_le b), localPolynomial_pointFactor]

theorem vanishes_iff_le_order_of_ne_zero {b : OnePoint k} {D m : ℕ} {q : k[X]} (h0 : q ≠ 0) (hq : q.natDegree ≤ D) :
    VanishesToOrder b D m q ↔ m ≤ projectiveVanishingOrder b D q := by
  induction b using OnePoint.rec with
  | infty =>
    change X ^ m ∣ reflect D q ↔ m ≤ D - q.natDegree
    rw [X_pow_dvd_iff]
    constructor
    · intro h
      by_contra hm
      have hc := h (D - q.natDegree) (by omega)
      rw [coeff_reflect, revAt_le (by omega), Nat.sub_sub_self hq] at hc
      exact h0 (leadingCoeff_eq_zero.1 hc)
    · intro h j hj
      rw [coeff_reflect, revAt_le (by omega)]
      exact coeff_eq_zero_of_natDegree_lt (by omega)
  | coe c =>
    change X ^ m ∣ q.comp (X + C c) ↔ m ≤ rootMultiplicity c q
    rw [le_rootMultiplicity_iff h0, X_sub_C_pow_dvd_iff]

theorem vanishes_iff_zero_or_le_order {b : OnePoint k} {D m : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) :
    VanishesToOrder b D m q ↔ q = 0 ∨ m ≤ projectiveVanishingOrder b D q := by
  by_cases h0 : q = 0
  · simp [h0, vanishesToOrder_zero]
  · simp [h0, vanishes_iff_le_order_of_ne_zero h0 hq]

theorem projectiveVanishingOrder_mul (b : OnePoint k) {D E : ℕ} {p q : k[X]} (dp : p.natDegree ≤ D) (dq : q.natDegree ≤ E)
    (hp : p ≠ 0) (hq : q ≠ 0) : projectiveVanishingOrder b (D + E) (p * q) = projectiveVanishingOrder b D p +
        projectiveVanishingOrder b E q := by
  induction b using OnePoint.rec with
  | infty =>
    change D + E - (p * q).natDegree = D - p.natDegree + (E - q.natDegree)
    rw [natDegree_mul hp hq]
    omega
  | coe c => exact rootMultiplicity_mul (mul_ne_zero hp hq)

theorem VanishesToOrder.exists_const_sub_raise_order {b : OnePoint k} {D m : ℕ} {p q : k[X]} (hp :
    VanishesToOrder b D m p) (hq : VanishesToOrder b D m q)
    (hp' : ¬ VanishesToOrder b D (m + 1) p) : ∃ a : k, VanishesToOrder b D (m + 1) (q - C a * p) := by
  obtain ⟨p₁, f670928⟩ := hp
  obtain ⟨q₁, eq⟩ := hq
  have h1 : p₁.coeff 0 ≠ 0 := fun h => hp' (by
    rw [VanishesToOrder, f670928, pow_succ]
    exact mul_dvd_mul_left _ (X_dvd_iff.2 h))
  refine ⟨q₁.coeff 0 / p₁.coeff 0, ?_⟩
  rw [VanishesToOrder, localPolynomial_sub, localPolynomial_C_mul, f670928, eq, pow_succ, mul_left_comm, ← mul_sub]
  refine mul_dvd_mul_left _ (X_dvd_iff.2 ?_)
  rw [coeff_sub, coeff_C_mul, div_mul_cancel₀ _ h1, sub_self]

theorem VanishesToOrder.exists_pointFactor_quotient {b : OnePoint k} {D m : ℕ} {q : k[X]} (h : VanishesToOrder b D m q) (h0 : q ≠ 0)
    (hq : q.natDegree ≤ D) : ∃ (e : ℕ) (r : k[X]), D = m + e ∧ r.natDegree ≤ e ∧ q = ratio_scalar_descends b ^ m * r := by
  rw [vanishes_iff_le_order_of_ne_zero h0 hq] at h
  induction b using OnePoint.rec with
  | infty =>
    change m ≤ D - q.natDegree at h
    exact ⟨D - m, q, by omega, by omega, by simp [pointFactor_infty]⟩
  | coe c =>
    obtain ⟨r, hr⟩ := (le_rootMultiplicity_iff h0).1 h
    have hr0 : r ≠ 0 := fun e => h0 (by rw [hr, e, mul_zero])
    have hd : q.natDegree = m + r.natDegree := by
      rw [hr, natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero c)) hr0, natDegree_pow, natDegree_X_sub_C, mul_one]
    exact ⟨D - m, r, by omega, by omega, hr⟩

theorem VanishesToOrder.cancel_pointFactor_pow_of_ne {b b' : OnePoint k} (hb : b ≠ b') {m e m' : ℕ} {r : k[X]} (hr : r.natDegree ≤ e)
    (h : VanishesToOrder b' (m + e) m' (ratio_scalar_descends b ^ m * r)) : VanishesToOrder b' e m' r := by
  rw [VanishesToOrder, localPolynomial_mul b' (natDegree_pointFactor_pow_le b m) hr,
      localPolynomial_pow_linear b' (natDegree_pointFactor_le b)] at h
  exact (coprime_X_localPointFactor_of_ne hb).pow.dvd_of_dvd_mul_left h

def vanishingProduct (m : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) : k[X] := ∏ v ∈ N, ratio_scalar_descends (b v) ^ m v

theorem vanishingProduct_ne_zero (m : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) : vanishingProduct m N b ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ (pointFactor_monic (b v)).ne_zero

theorem natDegree_vanishingProduct_le (m : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) :
    (vanishingProduct m N b).natDegree ≤ ∑ v ∈ N, m v :=
  (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun v _ => natDegree_pointFactor_pow_le (b v) (m v))

theorem vanishingProduct_double_eq (n : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) :
    vanishingProduct (fun v => 2 * n v) N b = finiteVanishingProduct n N b := by
  refine Finset.prod_congr rfl fun v _ => ?_
  induction b v using OnePoint.rec with
  | infty => simp [pointFactor_infty]
  | coe c => simp [pointFactor_coe]

theorem vanishesToOrder_vanishingProduct (m : ι → ℕ) {N : Finset ι} (b : ι → OnePoint k) {v : ι} (hWitness : v ∈ N) :
    VanishesToOrder (b v) (∑ w ∈ N, m w) (m v) (vanishingProduct m N b) := by
  classical
  rw [vanishingProduct, ← Finset.mul_prod_erase N _ hWitness, ← Finset.add_sum_erase N _ hWitness]
  exact VanishesToOrder.mul (m' := 0) (natDegree_pointFactor_pow_le _ _) (natDegree_vanishingProduct_le m (N.erase v) b)
      (vanishesToOrder_pointFactor_pow _ _)
    (vanishesToOrder_zero_order _ _ _)

theorem exists_vanishingProduct_quotient (m : ι → ℕ) (b : ι → OnePoint k) (N : Finset ι) (hb : Set.InjOn b N) {D : ℕ}
    {q : k[X]} (h0 : q ≠ 0) (hq : q.natDegree ≤ D) (h : ∀ v ∈ N, VanishesToOrder (b v) D (m v) q) :
    ∃ (e : ℕ) (r : k[X]), D = ∑ v ∈ N, m v + e ∧ r.natDegree ≤ e ∧ q = vanishingProduct m N b * r := by
  classical
  induction N using Finset.induction_on generalizing D q with
  | empty => exact ⟨D, q, by simp, hq, by simp [vanishingProduct]⟩
  | insert v N hWitness ih =>
    obtain ⟨e, r, rfl, hr, rfl⟩ := (h v (Finset.mem_insert_self v N)).exists_pointFactor_quotient h0 hq
    have hImagesNe : ∀ w ∈ N, b v ≠ b w := fun w hw e =>
      hWitness (hb (by simp) (by simp [hw]) e ▸ hw)
    obtain ⟨e', r', rfl, hr', rfl⟩ := ih (hb.mono (by simp)) (right_ne_zero_of_mul h0) hr
      fun w hw => (h w (Finset.mem_insert_of_mem hw)).cancel_pointFactor_pow_of_ne (hImagesNe w hw) hr
    refine ⟨e', r', by rw [Finset.sum_insert hWitness, add_assoc], hr', ?_⟩
    rw [vanishingProduct, vanishingProduct, Finset.prod_insert hWitness, mul_assoc]

end AuxiliaryTheory.PrimeCoordinates.ProjectiveInterpolation
