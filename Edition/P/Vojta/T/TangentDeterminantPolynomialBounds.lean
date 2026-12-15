/- Reading edition
Uses determinants with replaced Jacobian columns to express tangent coordinates and
logarithmic minors after clearing denominators, with explicit polynomial size bounds.
-/

module
public import P.Vojta.E.EffectiveHeightBoundsFromPrimeSelection
public import P.Vojta.G.GrowthIterationAndJumpClosure
public import P.Arithmetic.S.SmallPolynomialClosure
public import P.Arithmetic.I.IteratedDerivativesAndJacobianRelations

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta
open MvPolynomial

namespace TangentBoundsOfLift

open ArithmeticCore.UniformSelection.PolyNorms (coeffNatAbsSum5 coeff_l1_norm_mul_le coeff_l1_norm_sum_le coeff_l1_norm_prod_le coeff_l1_norm_neg coeff_l1_norm_monomial coeff_l1_norm_one)

section TranscendenceBasisAlgSize

variable {σ : Type}

theorem bounded_mono108 {g g' : ℕ} {P : MvPolynomial σ ℤ} (hg : g ≤ g') (h : Bounded2 g P) : Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem bounded_zero (g : ℕ) : Bounded2 g (0 : MvPolynomial σ ℤ) := by simp [Bounded2]

theorem bounded_one (g : ℕ) : Bounded2 g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  change coeffNatAbsSum5 (1 : MvPolynomial σ ℤ) ≤ 2 ^ g
  rw [coeff_l1_norm_one]
  exact Nat.one_le_two_pow

theorem bounded_X (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) := by
  refine ⟨by rw [totalDegree_X], ?_⟩
  change coeffNatAbsSum5 (monomial (Finsupp.single i 1) (1 : ℤ)) ≤ 2 ^ 1
  rw [coeff_l1_norm_monomial]
  norm_num

theorem bounded_neg2 {g : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 g P) : Bounded2 g (-P) := by
  refine ⟨by rw [totalDegree_neg]; exact h.1, ?_⟩
  change coeffNatAbsSum5 (-P) ≤ 2 ^ g
  rw [coeff_l1_norm_neg]
  exact h.2

theorem bounded_int_unit_smul {g : ℕ} {P : MvPolynomial σ ℤ} (u : ℤˣ) (h : Bounded2 g P) : Bounded2 g (u • P) := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simpa using h
  · simpa using bounded_neg2 h

theorem bounded_mul31 {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 g P) (hQ : Bounded2 g' Q) :
    Bounded2 (g + g') (P * Q) :=
  ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1),
    (coeff_l1_norm_mul_le P Q).trans (by rw [pow_add]; exact Nat.mul_le_mul hP.2 hQ.2)⟩

theorem bounded_prod16 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) {g : ℕ}
    (h : ∀ i ∈ s, Bounded2 g (f i)) : Bounded2 (s.card * g) (∏ i ∈ s, f i) := by
  refine ⟨(totalDegree_finsetProd s f).trans ?_, (coeff_l1_norm_prod_le s f).trans ?_⟩
  · calc ∑ i ∈ s, (f i).totalDegree ≤ ∑ _i ∈ s, g := Finset.sum_le_sum fun i hi => (h i hi).1
      _ = s.card * g := by simp
  · calc ∏ i ∈ s, coeffNatAbsSum5 (f i) ≤ ∏ _i ∈ s, 2 ^ g := Finset.prod_le_prod fun i hi => (h i hi).2
      _ = 2 ^ (s.card * g) := by rw [Finset.prod_const, ← pow_mul, mul_comm]

theorem bounded_pderiv {g : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 g P) (i : σ) :
    Bounded2 (2 * g) (pderiv i P) := by
  refine ⟨(ArithmeticCore.UniformSelection.PolyNorms.JacobianRelations.total_degree_pderiv_le i P).trans (h.1.trans (by omega)), ?_⟩
  calc coeffNatAbsSum5 (pderiv i P) ≤ P.totalDegree * coeffNatAbsSum5 P := ArithmeticCore.UniformSelection.PolyNorms.JacobianRelations.coeff_l1_norm_pderiv_le5 i P
    _ ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul (h.1.trans Nat.lt_two_pow_self.le) h.2
    _ = 2 ^ (2 * g) := by rw [← pow_add, two_mul]

theorem bounded_det {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι (MvPolynomial σ ℤ)) {g : ℕ}
    (h : ∀ i j, Bounded2 g (M i j)) : Bounded2 (Fintype.card ι * (g + Fintype.card ι)) M.det := by
  have hSignTerm : ∀ π : Equiv.Perm ι, Bounded2 (Fintype.card ι * g) (Equiv.Perm.sign π • ∏ i, M (π i) i) :=
    fun π => bounded_int_unit_smul _ (by simpa using bounded_prod16 Finset.univ _ fun i _ => h (π i) i)
  rw [Matrix.det_apply]
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun π _ => (hSignTerm π).1.trans ?_), ?_⟩
  · exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  calc coeffNatAbsSum5 (∑ π : Equiv.Perm ι, Equiv.Perm.sign π • ∏ i, M (π i) i)
      ≤ ∑ π : Equiv.Perm ι, coeffNatAbsSum5 (Equiv.Perm.sign π • ∏ i, M (π i) i) := coeff_l1_norm_sum_le _ _
    _ ≤ ∑ perm8 : Equiv.Perm ι, 2 ^ (Fintype.card ι * g) := Finset.sum_le_sum fun π _ => (hSignTerm π).2
    _ = (Fintype.card ι).factorial * 2 ^ (Fintype.card ι * g) := by simp [Fintype.card_perm]
    _ ≤ 2 ^ (Fintype.card ι * Fintype.card ι) * 2 ^ (Fintype.card ι * g) := by
        refine Nat.mul_le_mul_right _ ((Nat.factorial_le_pow _).trans ?_)
        rw [pow_mul]
        exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ = 2 ^ (Fintype.card ι * (g + Fintype.card ι)) := by rw [← pow_add]; ring_nf

end TranscendenceBasisAlgSize

section BoundedLinearSystemSolution

open Matrix

variable {σ ν F : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]

def jacobian5 (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) : Matrix ν ν (MvPolynomial (σ ⊕ ν) ℤ) :=
  Matrix.of fun i j => pderiv (.inr j) (ρ i)

def replacedJacobianDet (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (s : σ) (j : ν) : MvPolynomial (σ ⊕ ν) ℤ :=
  (Matrix.of fun i k => if k = j then pderiv (.inl s) (ρ i) else pderiv (.inr k) (ρ i)).det

def numerator6 (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (s : σ) : σ ⊕ ν → MvPolynomial (σ ⊕ ν) ℤ
  | .inl t => if s = t then (jacobian5 ρ).det else 0
  | .inr j => -replacedJacobianDet ρ s j

omit [Fintype σ] [DecidableEq σ] in
theorem aeval_dependent_jacobian_det (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → F) :
    aeval x (jacobian5 ρ).det = (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det := by
  rw [AlgHom.map_det]
  congr 1

theorem jacobian_det_mul_tangent_eq_aeval {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {x : σ ⊕ ν → F} {v : σ → σ ⊕ ν → F}
    (hT : IsTangentData ρ x v) (s : σ) (l : σ ⊕ ν) : aeval x (jacobian5 ρ).det * v s l = aeval x (numerator6 ρ s l) := by
  rcases l with t | j
  · rw [hT.2.2.1 s t]
    by_cases hst : s = t <;> simp [numerator6, hst]
  · set A : Matrix ν ν F := Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i)) with hA
    set c : ν → F := fun i => aeval x (pderiv (.inl s) (ρ i)) with hc
    have hw : A *ᵥ (fun j => v s (.inr j)) = -c := by
      funext i
      have h := hT.2.2.2 s i
      rw [Fintype.sum_sum_type] at h
      simp only [hT.2.2.1, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
      simp only [Matrix.mulVec, dotProduct, hA, hc, Matrix.of_apply, Pi.neg_apply]
      rw [eq_neg_iff_add_eq_zero, add_comm]
      simpa [mul_comm] using h
    have hCramer : A.det • (fun j => v s (.inr j)) = -A.cramer c := by
      rw [← map_neg, Matrix.cramer_eq_adjugate_mulVec, ← hw, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
        Matrix.smul_mulVec, Matrix.one_mulVec]
    have h := congrFun hCramer j
    simp only [Pi.smul_apply, smul_eq_mul, Pi.neg_apply, Matrix.cramer_apply] at h
    rw [aeval_dependent_jacobian_det, h]
    simp only [numerator6, replacedJacobianDet, map_neg, AlgHom.map_det]
    congr 2
    ext i k
    by_cases hk : k = j <;> simp [AlgHom.mapMatrix_apply, hk, hA, hc]

end BoundedLinearSystemSolution

section Quotients

open Matrix

variable {σ ν F : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]

omit [Fintype σ] [DecidableEq σ] in
theorem bounded_dependent_jacobian_det {g : ℕ} {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} (hρ : ∀ i, Bounded2 g (ρ i)) :
    Bounded2 (Fintype.card ν * (2 * g + Fintype.card ν)) (jacobian5 ρ).det :=
  bounded_det _ fun i _ => bounded_pderiv (hρ i) _

omit [Fintype σ] in
theorem bounded_tangent_numerator {g : ℕ} {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} (hρ : ∀ i, Bounded2 g (ρ i)) (s : σ)
    (l : σ ⊕ ν) : Bounded2 (Fintype.card ν * (2 * g + Fintype.card ν)) (numerator6 ρ s l) := by
  rcases l with t | j
  · by_cases hst : s = t
    · simpa [numerator6, hst] using bounded_dependent_jacobian_det hρ
    · simpa [numerator6, hst] using bounded_zero (σ := σ ⊕ ν) (Fintype.card ν * (2 * g + Fintype.card ν))
  · refine bounded_neg2 (bounded_det _ fun i k => ?_)
    simp only [Matrix.of_apply]
    split_ifs <;> exact bounded_pderiv (hρ i) _

theorem cleared_log_minor_eq_aeval_det {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {x : σ ⊕ ν → F} {v : σ → σ ⊕ ν → F}
    (hT : IsTangentData ρ x v) (I : σ → σ ⊕ ν) (hx : ∀ t, x (I t) ≠ 0) :
    aeval x (∏ t, (jacobian5 ρ).det * X (I t)) * tangentLogMinor x v I =
      aeval x (Matrix.of fun s t => numerator6 ρ s (I t)).det := by
  have hD : aeval x (jacobian5 ρ).det ≠ 0 := by rw [aeval_dependent_jacobian_det]; exact hT.2.1
  have hMatEq : (Matrix.of fun s t => v s (I t) / x (I t)) = Matrix.of fun s t =>
      (aeval x (jacobian5 ρ).det * x (I t))⁻¹ * aeval x (numerator6 ρ s (I t)) := by
    ext s t
    rw [Matrix.of_apply, Matrix.of_apply, ← jacobian_det_mul_tangent_eq_aeval hT, div_eq_mul_inv, mul_inv]
    field_simp
  have hDetMulRow := Matrix.det_mul_row (fun t => (aeval x (jacobian5 ρ).det * x (I t))⁻¹)
    (Matrix.of fun s t => aeval x (numerator6 ρ s (I t)))
  simp only [Matrix.of_apply] at hDetMulRow
  rw [tangentLogMinor, hMatEq, hDetMulRow, map_prod, ← mul_assoc, ← Finset.prod_mul_distrib]
  simp only [map_mul, aeval_X]
  rw [Finset.prod_eq_one fun t _ => mul_inv_cancel₀ (mul_ne_zero hD (hx t)), one_mul, AlgHom.map_det]
  congr 1

theorem four_mul_cubic_sum_le_add_two_pow_self (g : ℕ) : 4 * g ^ 3 + 4 * g ^ 2 + 4 * g ≤ (g + 2) ^ (g + 2) := by
  rcases Nat.lt_or_ge g 2 with hg | hg
  · interval_cases g <;> norm_num
  · calc 4 * g ^ 3 + 4 * g ^ 2 + 4 * g ≤ 4 * g ^ 3 + 4 * g ^ 2 + 4 * g + (g ^ 4 + 4 * g ^ 3 + 20 * g ^ 2 + 28 * g + 16) :=
          Nat.le_add_right _ _
      _ = (g + 2) ^ 4 := by ring
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)

end Quotients

end TangentBoundsOfLift

open TangentBoundsOfLift in
theorem tangent_minor_bounds_of_lift : TangentBoundsOfLift := by
  intro G G' hG g σ ν F _ _ _ _ _ ρ x v hcard hρ hT
  have hD : aeval x (jacobian5 ρ).det ≠ 0 := by rw [aeval_dependent_jacobian_det]; exact hT.2.1
  rw [Fintype.card_sum] at hcard
  have h1 : G g ≤ G^[99] g := by simpa using hG.1.iterate_growth_le_tower (i := 1) (j := 99) (b := g) (by norm_num) le_rfl
  have hB : 4 * g ^ 3 + 4 * g ^ 2 + 4 * g ≤ G' g := ((four_mul_cubic_sum_le_add_two_pow_self g).trans (hG.1.2 g)).trans (h1.trans (hG.2 g))
  have hh : Fintype.card ν * (2 * g + Fintype.card ν) ≤ 3 * g ^ 2 := by
    calc Fintype.card ν * (2 * g + Fintype.card ν) ≤ g * (3 * g) := Nat.mul_le_mul (by omega) (by omega)
      _ = 3 * g ^ 2 := by ring
  have hCardProductLeGPrime : Fintype.card ν * (2 * g + Fintype.card ν) ≤ G' g := by
    refine hh.trans (le_trans ?_ hB)
    calc 3 * g ^ 2 ≤ 3 * g ^ 2 + (4 * g ^ 3 + g ^ 2 + 4 * g) := Nat.le_add_right _ _
      _ = 4 * g ^ 3 + 4 * g ^ 2 + 4 * g := by ring
  refine ⟨fun v' hT' => ?_, fun s l => ⟨_, _, bounded_mono108 hCardProductLeGPrime (bounded_tangent_numerator hρ s l),
    bounded_mono108 hCardProductLeGPrime (bounded_dependent_jacobian_det hρ), hD, jacobian_det_mul_tangent_eq_aeval hT s l⟩, fun I => ?_⟩
  · funext s l
    exact mul_left_cancel₀ hD ((jacobian_det_mul_tangent_eq_aeval hT' s l).trans (jacobian_det_mul_tangent_eq_aeval hT s l).symm)
  by_cases hz : ∃ t, x (I t) = 0
  · obtain ⟨t, ht⟩ := hz
    refine ⟨0, 1, bounded_zero _, bounded_one _, by simp, ?_⟩
    rw [map_one, map_zero, one_mul, tangentLogMinor]
    exact Matrix.det_eq_zero_of_column_eq_zero t fun s => by simp [ht]
  push Not at hz
  refine ⟨_, _, bounded_mono108 ?_ (bounded_det _ fun s t => bounded_tangent_numerator hρ s (I t)),
    bounded_mono108 ?_ (bounded_prod16 Finset.univ _ fun t _ => bounded_mul31 (bounded_dependent_jacobian_det hρ) (bounded_X (I t))),
    ?_, cleared_log_minor_eq_aeval_det hT I hz⟩
  · calc Fintype.card σ * (Fintype.card ν * (2 * g + Fintype.card ν) + Fintype.card σ) ≤ g * (3 * g ^ 2 + g) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ ≤ g * (3 * g ^ 2 + g) + (g ^ 3 + 3 * g ^ 2 + 4 * g) := Nat.le_add_right _ _
      _ = 4 * g ^ 3 + 4 * g ^ 2 + 4 * g := by ring
      _ ≤ G' g := hB
  · rw [Finset.card_univ]
    calc Fintype.card σ * (Fintype.card ν * (2 * g + Fintype.card ν) + 1) ≤ g * (3 * g ^ 2 + 1) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ ≤ g * (3 * g ^ 2 + 1) + (g ^ 3 + 4 * g ^ 2 + 3 * g) := Nat.le_add_right _ _
      _ = 4 * g ^ 3 + 4 * g ^ 2 + 4 * g := by ring
      _ ≤ G' g := hB
  · simp only [map_prod, map_mul, aeval_X]
    exact Finset.prod_ne_zero_iff.2 fun t _ => mul_ne_zero hD (hz t)

end ArithmeticCore.V.Vojta
