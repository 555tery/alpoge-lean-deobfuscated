/- Reading edition
Linearizes matrix equations over multivariate integer polynomials by encoding polynomials
of bounded degree as coefficient vectors indexed by an exponent box, with entry bounds on
the resulting integer matrices.
-/

module
public import P.Arithmetic.Q.QuantitativeSyzygyAndIdealMembershipStatements
public import P.Vojta.B.BoundedIntegerPolynomialClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.Specialization12.Homogenization
open MvPolynomial ArithmeticCore.V.Vojta Matrix

variable {σ : Type} [Fintype σ] [DecidableEq σ]

def degreeBox (σ : Type) [Fintype σ] [DecidableEq σ] (k : ℕ) : Finset (σ →₀ ℕ) :=
  (Fintype.piFinset fun _ : σ => Finset.range (k + 1)).map Finsupp.equivFunOnFinite.symm.toEmbedding

theorem mem_degreeBox_iff {k : ℕ} {s : σ →₀ ℕ} : s ∈ degreeBox σ k ↔ ∀ i, s i ≤ k := by
  rw [degreeBox, Finset.mem_map_equiv]
  simp [Fintype.mem_piFinset]

theorem card_degreeBox (k : ℕ) : (degreeBox σ k).card = (k + 1) ^ Fintype.card σ := by
  simp [degreeBox]

theorem mem_degreeBox_of_totalDegree_le {R : Type} [CommSemiring R] {p : MvPolynomial σ R} {k : ℕ}
    (hp : p.totalDegree ≤ k) {s : σ →₀ ℕ} (hs : s ∈ p.support) : s ∈ degreeBox σ k :=
  mem_degreeBox_iff.mpr fun i => ((monomial_le_degreeOf i hs).trans (degreeOf_le_totalDegree p
      i)).trans hp

def coefficientMatrix3 {μ ι : Type} (A : Matrix μ ι (MvPolynomial σ ℤ)) (k k' : ℕ) :
    Matrix (μ × degreeBox σ k') (ι × degreeBox σ k) ℤ :=
  fun p q => (A p.1 q.1 * monomial (q.2 : σ →₀ ℕ) 1).coeff p.2

def toMvPolynomial2 {Λ ι : Type} [CommRing Λ] (k : ℕ) (c : ι × degreeBox σ k → Λ) : ι → MvPolynomial σ Λ :=
  fun i => ∑ s : degreeBox σ k, monomial (s : σ →₀ ℕ) (c (i, s))

def coeffVector2 {Λ ι : Type} [CommRing Λ] (k : ℕ) (x : ι → MvPolynomial σ Λ) : ι × degreeBox σ k → Λ
    :=
  fun p => (x p.1).coeff p.2

theorem asUnivariate_coeffVector_eq {Λ ι : Type} [CommRing Λ] {k : ℕ} {x : ι → MvPolynomial σ Λ}
    (hx : ∀ i, (x i).totalDegree ≤ k) : toMvPolynomial2 k (coeffVector2 k x) = x := by
  funext i
  calc toMvPolynomial2 k (coeffVector2 k x) i = ∑ s ∈ degreeBox σ k, monomial s ((x i).coeff s) :=
        Finset.sum_coe_sort (degreeBox σ k) fun s => monomial s ((x i).coeff s)
    _ = ∑ s ∈ (x i).support, monomial s ((x i).coeff s) :=
        (Finset.sum_subset (fun s hs => mem_degreeBox_of_totalDegree_le (hx i) hs)
          fun s _ hs => by rw [notMem_support_iff.mp hs, monomial_zero]).symm
    _ = x i := (as_sum (x i)).symm

theorem asUnivariate_sum_smul {Λ ι κ : Type} [CommRing Λ] [Fintype κ] (k : ℕ) (a : κ → Λ)
    (w : κ → ι × degreeBox σ k → Λ) :
    toMvPolynomial2 k (∑ j, a j • w j) = ∑ j, (C (a j) : MvPolynomial σ Λ) • toMvPolynomial2 k (w j) := by
  funext i
  simp only [toMvPolynomial2, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, Finset.mul_sum,
      C_mul_monomial]
  exact Finset.sum_comm

theorem intMap_asUnivariate {Λ ι : Type} [CommRing Λ] (k : ℕ) (c : ι × degreeBox σ k → ℤ) (i : ι) :
    castPoly2 Λ (toMvPolynomial2 k c i) = toMvPolynomial2 k (fun q => (c q : Λ)) i := by
  simp [toMvPolynomial2, castPoly2, map_monomial]

theorem coeff_mulVec_asUnivariate {Λ μ ι : Type} [CommRing Λ] [Fintype ι] (A : Matrix μ ι (MvPolynomial σ
    ℤ))
    (k : ℕ) (c : ι × degreeBox σ k → Λ) (m : μ) (t : σ →₀ ℕ) :
    ((A.map (castPoly2 Λ) *ᵥ toMvPolynomial2 k c) m).coeff t =
      ∑ q : ι × degreeBox σ k, ((A m q.1 * monomial (q.2 : σ →₀ ℕ) 1).coeff t : Λ) * c q := by
  simp only [mulVec, dotProduct, Matrix.map_apply, toMvPolynomial2, Finset.mul_sum, coeff_sum,
      Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => ?_
  rw [coeff_mul_monomial', coeff_mul_monomial']
  split_ifs <;> simp [castPoly2, coeff_map]

theorem coeffMatrix_mulVec_eq_coeff {Λ μ ι : Type} [CommRing Λ] [Fintype ι] (A : Matrix μ ι (MvPolynomial σ
    ℤ))
    (k k' : ℕ) (c : ι × degreeBox σ k → Λ) (m : μ) (t : degreeBox σ k') :
    ((coefficientMatrix3 A k k').map (Int.cast : ℤ → Λ) *ᵥ c) (m, t) = ((A.map (castPoly2 Λ) *ᵥ toMvPolynomial2 k c)
        m).coeff t := by
  rw [coeff_mulVec_asUnivariate]
  rfl

theorem coeff_mul_monomial_eq_zero_outside_box {p : MvPolynomial σ ℤ} {g k : ℕ} (hp : p.totalDegree ≤ g) {s : σ →₀
    ℕ}
    (hs : s ∈ degreeBox σ k) {t : σ →₀ ℕ} (ht : t ∉ degreeBox σ (k + g)) : (p * monomial s
        1).coeff t = 0 := by
  rw [coeff_mul_monomial']
  split_ifs with hst
  · rw [mul_one]
    by_contra h
    apply ht
    rw [mem_degreeBox_iff]
    intro i
    have h1 := mem_degreeBox_iff.mp (mem_degreeBox_of_totalDegree_le hp (mem_support_iff.mpr h)) i
    have h2 := mem_degreeBox_iff.mp hs i
    have h3 := Finsupp.le_def.1 hst i
    rw [Finsupp.tsub_apply] at h1
    omega
  · rfl

theorem mulVec_eq_zero_of_coeffMatrix {Λ μ ι : Type} [CommRing Λ] [Fintype ι] {A : Matrix μ ι (MvPolynomial
    σ ℤ)}
    {g k : ℕ} (hA : ∀ m i, (A m i).totalDegree ≤ g) {c : ι × degreeBox σ k → Λ}
    (hc : (coefficientMatrix3 A k (k + g)).map (Int.cast : ℤ → Λ) *ᵥ c = 0) : A.map (castPoly2 Λ) *ᵥ toMvPolynomial2 k
        c = 0 := by
  funext m
  refine MvPolynomial.ext _ _ fun t => ?_
  rw [Pi.zero_apply]
  by_cases ht : t ∈ degreeBox σ (k + g)
  · have := congrFun hc (m, ⟨t, ht⟩)
    rw [coeffMatrix_mulVec_eq_coeff] at this
    simpa using this
  · rw [coeff_mulVec_asUnivariate, Finset.sum_eq_zero fun q _ => by
      rw [coeff_mul_monomial_eq_zero_outside_box (hA m q.1) q.2.2 ht, Int.cast_zero, zero_mul]]
    simp

omit [Fintype σ] [DecidableEq σ] in
theorem intMap_int_eq_self (p : MvPolynomial σ ℤ) : castPoly2 ℤ p = p := by
  simp [castPoly2, MvPolynomial.map_id]

theorem mulVec_eq_zero_of_coeffMatrix_int {μ ι : Type} [Fintype ι] {A : Matrix μ ι (MvPolynomial σ ℤ)} {g k
    : ℕ}
    (hA : ∀ m i, (A m i).totalDegree ≤ g) {c : ι × degreeBox σ k → ℤ} (hc : coefficientMatrix3 A k (k +
        g) *ᵥ c = 0) :
    A *ᵥ toMvPolynomial2 k c = 0 := by
  have hT : (coefficientMatrix3 A k (k + g)).map (Int.cast : ℤ → ℤ) = coefficientMatrix3 A k (k + g) :=
    Matrix.ext fun _ _ => Int.cast_id
  have h := mulVec_eq_zero_of_coeffMatrix (Λ := ℤ) hA (c := c) (by rw [hT]; exact hc)
  have hA' : A.map (castPoly2 ℤ) = A := Matrix.ext fun m i => intMap_int_eq_self (A m i)
  rwa [hA'] at h

theorem coeffMatrix_mulVec_coeffs_eq_zero {Λ μ ι : Type} [CommRing Λ] [Fintype ι] {A : Matrix μ ι
    (MvPolynomial σ ℤ)}
    {k : ℕ} {x : ι → MvPolynomial σ Λ} (hx : ∀ i, (x i).totalDegree ≤ k) (hAx : A.map (castPoly2 Λ) *ᵥ
        x = 0)
    (k' : ℕ) : (coefficientMatrix3 A k k').map (Int.cast : ℤ → Λ) *ᵥ coeffVector2 k x = 0 := by
  funext p
  obtain ⟨m, t⟩ := p
  rw [coeffMatrix_mulVec_eq_coeff, asUnivariate_coeffVector_eq hx, hAx]
  simp

omit [Fintype σ] [DecidableEq σ] in
theorem nat_abs_coeff_le_of_bounded5 {g : ℕ} {p : MvPolynomial σ ℤ} (hp : Bounded2 g p) (u : σ →₀ ℕ) :
    (p.coeff u).natAbs ≤ 2 ^ g := by
  by_cases hu : u ∈ p.support
  · exact (Finset.single_le_sum (f := fun a => (p.coeff a).natAbs) (fun a _ => Nat.zero_le _)
      hu).trans hp.2
  · rw [notMem_support_iff.mp hu]; simp

theorem abs_coeffMatrix_entry_le {μ ι : Type} {A : Matrix μ ι (MvPolynomial σ ℤ)} {g k k' : ℕ}
    (hA : ∀ m i, Bounded2 g (A m i)) (p : μ × degreeBox σ k') (q : ι × degreeBox σ k) :
    |coefficientMatrix3 A k k' p q| ≤ 2 ^ g := by
  simp only [coefficientMatrix3, coeff_mul_monomial']
  split_ifs
  · rw [mul_one, Int.abs_eq_natAbs]
    exact_mod_cast nat_abs_coeff_le_of_bounded5 (hA _ _) _
  · simp

theorem bounded_asUnivariate_of_coeff_bound {ι : Type} {k K : ℕ} (c : ι × degreeBox σ k → ℤ) (hc : ∀ q, (c q).natAbs ≤
    2 ^ K) (i : ι) :
    Bounded2 (K + Fintype.card σ * k + (k + 1) ^ Fintype.card σ) (toMvPolynomial2 k c i) := by
  have hMonoBounded : ∀ s : degreeBox σ k, Bounded2 (K + Fintype.card σ * k) (monomial (s : σ →₀ ℕ) (c (i,
      s))) := by
    intro s
    rw [monomial_eq, Finsupp.prod]
    have hC : Bounded2 K (C (c (i, s)) : MvPolynomial σ ℤ) := (polynomial_bound_properties2 σ σ K K 0 0).2.2.2.1 _
        (hc _)
    have hX : ∀ j ∈ (s : σ →₀ ℕ).support, Bounded2 k ((X j : MvPolynomial σ ℤ) ^ (s : σ →₀ ℕ) j) :=
        by
      intro j _
      have h1 := (polynomial_bound_properties2 σ σ 1 1 (X j) 0).2.2.2.2.2.2.2.1 ((polynomial_bound_properties2 σ σ 1 1 0 0).2.2.1 j)
        ((s : σ →₀ ℕ) j)
      rw [mul_one] at h1
      exact (polynomial_bound_properties2 σ σ _ _ _ 0).1 (mem_degreeBox_iff.mp s.2 j) h1
    have hP := ((polynomial_bound_properties2 σ σ k k 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 (s : σ →₀ ℕ).support
      (fun j => (X j : MvPolynomial σ ℤ) ^ (s : σ →₀ ℕ) j) hX).2
    have hP' : Bounded2 (Fintype.card σ * k) (∏ j ∈ (s : σ →₀ ℕ).support, (X j : MvPolynomial σ ℤ) ^
        (s : σ →₀ ℕ) j) :=
      (polynomial_bound_properties2 σ σ _ _ _ 0).1 (Nat.mul_le_mul_right k (Finset.card_le_univ _)) hP
    exact (polynomial_bound_properties2 σ σ K _ _ _).2.2.2.2.2.2.1 hC hP'
  have hsum := ((polynomial_bound_properties2 σ (degreeBox σ k) (K + Fintype.card σ * k) 0 0
      0).2.2.2.2.2.2.2.2.2.2.2.2.1
    Finset.univ (fun s : degreeBox σ k => monomial (s : σ →₀ ℕ) (c (i, s))) fun s _ => hMonoBounded s).1
  rw [Finset.card_univ, Fintype.card_coe, card_degreeBox] at hsum
  exact hsum

end ArithmeticCore.Specialization12.Homogenization
