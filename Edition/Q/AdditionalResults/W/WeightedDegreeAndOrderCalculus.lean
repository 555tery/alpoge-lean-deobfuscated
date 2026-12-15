/- Reading edition
Proves closure of weighted degree and order bounds under algebra operations, relates them
to a grading polynomial and divisibility, and builds weight filtrations through which
evaluation of homogeneous polynomials lands.
-/

module
public import Q.AdditionalResults.W.WittAuxiliaryPolynomialSetup

@[expose] public section

noncomputable section
namespace WittAuxiliary
open MvPolynomial
open scoped Polynomial ENNReal

variable {σ R : Type*} [CommRing R] {w : σ → ℕ}

namespace WeightedBounds
theorem weight_single_one {M : Type*} [AddCommMonoid M] (u : σ → M) (v : σ) :
    Finsupp.weight u (Finsupp.single v 1) = u v := by
  simp [Finsupp.weight_apply, Finsupp.sum_single_index]

theorem eq_zero_of_mem_support_C {c : R} {a : σ →₀ ℕ} (ha : a ∈ (C c : MvPolynomial σ R).support) : a = 0 := by
  classical
  rw [mem_support_iff, coeff_C] at ha
  split_ifs at ha with h0
  · exact h0.symm
  · exact absurd rfl ha

theorem eq_single_of_mem_support_X {v : σ} {a : σ →₀ ℕ} (ha : a ∈ (X v : MvPolynomial σ R).support) :
    a = Finsupp.single v 1 := by
  classical
  rw [mem_support_iff, coeff_X'] at ha
  split_ifs at ha with h0
  · exact h0.symm
  · exact absurd rfl ha
end WeightedBounds

open WeightedBounds

theorem WeightedDegeneration.mono {N N' : ℕ} {P : MvPolynomial σ R} (h : WeightedDegeneration w N P) (hN :
    N ≤ N') : WeightedDegeneration w N' P :=
  fun a ha => (h a ha).trans hN
theorem WeightedOrderAtLeast.mono {s s' : ℕ} {P : MvPolynomial σ R} (h : WeightedOrderAtLeast w s P) (hs :
    s' ≤ s) : WeightedOrderAtLeast w s' P :=
  fun a ha => hs.trans (h a ha)
theorem WeightedDegeneration.topPath (N : ℕ) : WeightedDegeneration w N (0 : MvPolynomial σ R) := fun a ha => by simp at ha
theorem WeightedOrderAtLeast.topPath (s : ℕ) : WeightedOrderAtLeast w s (0 : MvPolynomial σ R) := fun a ha => by simp at ha
theorem WeightedOrderAtLeast.map_const_bot (P : MvPolynomial σ R) : WeightedOrderAtLeast w 0 P := fun _ _ => Nat.zero_le _
theorem WeightedDegeneration.C (N : ℕ) (c : R) : WeightedDegeneration w N (C c : MvPolynomial σ R) := fun a ha => by
  rw [eq_zero_of_mem_support_C ha]; simp
theorem WeightedDegeneration.add {N : ℕ} {P Q : MvPolynomial σ R} (h : WeightedDegeneration w N P) (h' :
    WeightedDegeneration w N Q) : WeightedDegeneration w N (P + Q) := by
  classical
  intro a ha
  rcases Finset.mem_union.mp (support_add ha) with h1 | h1
  exacts [h a h1, h' a h1]
theorem WeightedOrderAtLeast.add {s : ℕ} {P Q : MvPolynomial σ R} (h : WeightedOrderAtLeast w s P) (h' :
    WeightedOrderAtLeast w s Q) : WeightedOrderAtLeast w s (P + Q) := by
  classical
  intro a ha
  rcases Finset.mem_union.mp (support_add ha) with h1 | h1
  exacts [h a h1, h' a h1]
theorem WeightedDegeneration.neg2 {N : ℕ} {P : MvPolynomial σ R} (h : WeightedDegeneration w N P) : WeightedDegeneration w N (-P) :=
  fun a ha => h a (by simpa using ha)
theorem WeightedOrderAtLeast.neg2 {s : ℕ} {P : MvPolynomial σ R} (h : WeightedOrderAtLeast w s P) : WeightedOrderAtLeast w s (-P) :=
  fun a ha => h a (by simpa using ha)
theorem WeightedDegeneration.smul {N : ℕ} {P : MvPolynomial σ R} (c : R) (h : WeightedDegeneration w N P) :
    WeightedDegeneration w N (c • P) := by
  intro a ha; apply h; rw [mem_support_iff] at ha ⊢; intro h0; apply ha; simp [coeff_smul, h0]
theorem WeightedOrderAtLeast.smul {s : ℕ} {P : MvPolynomial σ R} (c : R) (h : WeightedOrderAtLeast w s P) :
    WeightedOrderAtLeast w s (c • P) := by
  intro a ha; apply h; rw [mem_support_iff] at ha ⊢; intro h0; apply ha; simp [coeff_smul, h0]
theorem WeightedDegeneration.sum2 {ι : Type*} {t : Finset ι} {N : ℕ} {P : ι → MvPolynomial σ R}
    (h : ∀ i ∈ t, WeightedDegeneration w N (P i)) : WeightedDegeneration w N (∑ i ∈ t, P i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using WeightedDegeneration.topPath N
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))
theorem WeightedOrderAtLeast.sum2 {ι : Type*} {t : Finset ι} {s : ℕ} {P : ι → MvPolynomial σ R}
    (h : ∀ i ∈ t, WeightedOrderAtLeast w s (P i)) : WeightedOrderAtLeast w s (∑ i ∈ t, P i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using WeightedOrderAtLeast.topPath s
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))
theorem WeightedDegeneration.mul {N N' : ℕ} {P Q : MvPolynomial σ R} (h : WeightedDegeneration w N P) (h' : WeightedDegeneration w N' Q) :
    WeightedDegeneration w (N + N') (P * Q) := by
  classical
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.mp (support_mul P Q ha)
  rw [map_add]; exact add_le_add (h b hb) (h' c hc)
theorem WeightedOrderAtLeast.mul {s s' : ℕ} {P Q : MvPolynomial σ R} (h : WeightedOrderAtLeast w s P) (h' : WeightedOrderAtLeast w s' Q) :
    WeightedOrderAtLeast w (s + s') (P * Q) := by
  classical
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.mp (support_mul P Q ha)
  rw [map_add]; exact add_le_add (h b hb) (h' c hc)
theorem WeightedDegeneration.abelianProd {ι : Type*} {t : Finset ι} {N : ι → ℕ} {P : ι → MvPolynomial σ R}
    (h : ∀ i ∈ t, WeightedDegeneration w (N i) (P i)) : WeightedDegeneration w (∑ i ∈ t, N i) (∏ i ∈ t, P i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using (WeightedDegeneration.C (w := w) 0 (1 : R))
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))
theorem WeightedOrderAtLeast.abelianProd {ι : Type*} {t : Finset ι} {s : ι → ℕ} {P : ι → MvPolynomial σ R}
    (h : ∀ i ∈ t, WeightedOrderAtLeast w (s i) (P i)) : WeightedOrderAtLeast w (∑ i ∈ t, s i) (∏ i ∈ t, P i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using (WeightedOrderAtLeast.map_const_bot (w := w) (1 : MvPolynomial σ R))
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))
theorem weighted_degree_iff_total (N : ℕ) (P : MvPolynomial σ R) : WeightedDegeneration w N P ↔ weightedTotalDegree w P ≤ N := by
  simp [WeightedDegeneration, weightedTotalDegree, Finset.sup_le_iff]

namespace WeightedBounds
variable (w) in
def gradingPoly : MvPolynomial σ R →ₐ[R] (MvPolynomial σ R)[X] :=
  aeval fun v => Polynomial.C (X v) * Polynomial.X ^ (w v)

theorem gradingPoly_monomial (a : σ →₀ ℕ) (c : R) :
    gradingPoly w (monomial a c) = Polynomial.C (monomial a c) * Polynomial.X ^ Finsupp.weight w a := by
  classical
  rw [gradingPoly, aeval_monomial, monomial_eq, Finsupp.weight_apply]
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum,
    map_mul, map_prod, map_pow, Polynomial.algebraMap_apply, algebraMap_eq, smul_eq_mul]
  rw [mul_assoc]; congr 3
  exact Finset.sum_congr rfl fun v _ => mul_comm _ _

theorem gradingPoly_coeff (P : MvPolynomial σ R) (j : ℕ) :
    (gradingPoly w P).coeff j = weightedHomogeneousComponent w j P := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum, Polynomial.finset_sum_coeff, weightedHomogeneousComponent_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [gradingPoly_monomial, Polynomial.coeff_C_mul_X_pow]
  by_cases h : Finsupp.weight w a = j
  · simp [h]
  · simp [h, Ne.symm h]

theorem eq_zero_of_gradingPoly_eq_zero {P : MvPolynomial σ R} (h : gradingPoly w P = 0) : P = 0 := by
  classical
  ext a
  have h1 := congrArg (fun q => q.coeff (Finsupp.weight w a)) h
  simp only [gradingPoly_coeff, Polynomial.coeff_zero] at h1
  have := coeff_congr a h1
  simpa [coeff_weightedHomogeneousComponent] using this

theorem natDegree_gradingPoly {P : MvPolynomial σ R} (hP : P ≠ 0) :
    (gradingPoly w P).natDegree = weightedTotalDegree w P := by
  classical
  have hSupportNonempty : P.support.Nonempty := by
    rwa [Finset.nonempty_iff_ne_empty, Ne, support_eq_empty]
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image P.support (Finsupp.weight w) hSupportNonempty
  have htop : weightedTotalDegree w P = Finsupp.weight w a :=
    le_antisymm (Finset.sup_le hmax) (le_weightedTotalDegree w ha)
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [gradingPoly_coeff]
    exact weightedHomogeneousComponent_eq_zero _ _ hj
  · rw [gradingPoly_coeff, htop]
    intro h0
    have := coeff_congr a h0
    simp [coeff_weightedHomogeneousComponent] at this
    exact (mem_support_iff.1 ha) this

theorem order_iff_X_pow_dvd (s : ℕ) (P : MvPolynomial σ R) :
    WeightedOrderAtLeast w s P ↔ Polynomial.X ^ s ∣ gradingPoly w P := by
  classical
  rw [Polynomial.X_pow_dvd_iff]
  constructor
  · intro h d hd
    rw [gradingPoly_coeff]
    apply weightedHomogeneousComponent_eq_zero'
    intro a ha hw
    have := h a ha
    omega
  · intro h a ha
    by_contra hlt
    push_neg at hlt
    have h2 := h _ hlt
    rw [gradingPoly_coeff] at h2
    have := coeff_congr a h2
    simp [coeff_weightedHomogeneousComponent] at this
    exact (mem_support_iff.1 ha) this

open Classical in
theorem mem_supported_iff_weighted (t : Set σ) (P : MvPolynomial σ R) :
    P ∈ supported R t ↔ WeightedDegeneration (fun v => if v ∈ t then 0 else 1) 0 P := by
  rw [mem_supported]
  constructor
  · intro h a ha
    rw [Nat.le_zero, Finsupp.weight_apply, Finsupp.sum]
    apply Finset.sum_eq_zero
    intro v hWitness
    have : v ∈ t := h (Finset.mem_coe.2 ((mem_vars v).2 ⟨a, ha, hWitness⟩))
    simp [this]
  · intro h v hWitness
    obtain ⟨a, ha, hva⟩ := (mem_vars v).1 (Finset.mem_coe.1 hWitness)
    by_contra hvt
    have h1 := h a ha
    rw [Nat.le_zero, Finsupp.weight_apply, Finsupp.sum, Finset.sum_eq_zero_iff] at h1
    have h2 := h1 v hva
    simp [hvt] at h2
    exact (Finsupp.mem_support_iff.1 hva) h2
end WeightedBounds

theorem weightedTotalDegree_mul [IsDomain R] {P Q : MvPolynomial σ R} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    weightedTotalDegree w (P * Q) = weightedTotalDegree w P + weightedTotalDegree w Q := by
  rw [← natDegree_gradingPoly (mul_ne_zero hP hQ), ← natDegree_gradingPoly hP, ← natDegree_gradingPoly hQ, map_mul]
  exact Polynomial.natDegree_mul (fun h => hP (eq_zero_of_gradingPoly_eq_zero h)) (fun h => hQ (eq_zero_of_gradingPoly_eq_zero h))
theorem WeightedDegeneration.of_dvd3 [IsDomain R] {N : ℕ} {P Q : MvPolynomial σ R} (h : WeightedDegeneration w N P) (hP : P ≠ 0)
    (hd : Q ∣ P) : WeightedDegeneration w N Q := by
  obtain ⟨S, rfl⟩ := hd
  have hQ : Q ≠ 0 := left_ne_zero_of_mul hP
  have hS : S ≠ 0 := right_ne_zero_of_mul hP
  rw [weighted_degree_iff_total] at h ⊢
  rw [weightedTotalDegree_mul hQ hS] at h
  omega
theorem WeightedOrderAtLeast.of_const_mul_error [IsDomain R] {s : ℕ} {P U : MvPolynomial σ R} (h : WeightedOrderAtLeast w s (U * P))
    (hU : constantCoeff U ≠ 0) : WeightedOrderAtLeast w s P := by
  rw [order_iff_X_pow_dvd] at h ⊢
  rw [map_mul] at h
  refine Prime.pow_dvd_of_dvd_mul_left Polynomial.prime_X s ?_ h
  rw [Polynomial.X_dvd_iff, gradingPoly_coeff]
  intro h0
  have := coeff_congr 0 h0
  apply hU
  simpa [constantCoeff_eq, coeff_weightedHomogeneousComponent] using this
theorem supported_of_dvd [IsDomain R] {t : Set σ} {P Q : MvPolynomial σ R} (h : P ∈ supported R t)
    (hP : P ≠ 0) (hd : Q ∣ P) : Q ∈ supported R t := by
  rw [mem_supported_iff_weighted] at h ⊢
  exact h.of_dvd3 hP hd

def weightFiltration2 (R : Type*) [CommRing R] (u : σ → ℤ) : Filtration2 (MvPolynomial σ R) where
  F x := { carrier := {P | ∀ a ∈ P.support, Finsupp.weight u a ≤ x}
           zero_mem' := fun a ha => by simp at ha
           add_mem' := fun {P Q} hP hQ a ha => by
             classical
             rcases Finset.mem_union.mp (support_add ha) with h | h
             exacts [hP a h, hQ a h]
           neg_mem' := fun {P} hP a ha => hP a (by simpa using ha) }
  one := by
    show ∀ a ∈ (1 : MvPolynomial σ R).support, Finsupp.weight u a ≤ 0
    intro a ha
    rw [← C_1] at ha
    rw [eq_zero_of_mem_support_C ha]; simp
  mul := by
    intro x y a b ha hb
    show ∀ c ∈ (a * b).support, Finsupp.weight u c ≤ x + y
    classical
    intro c hc
    obtain ⟨d, hd, e, he, rfl⟩ := Finset.mem_add.mp (support_mul a b hc)
    rw [map_add]; exact add_le_add (ha d hd) (hb e he)
theorem mem_weightFiltration_iff {u : σ → ℤ} {x : ℤ} {P : MvPolynomial σ R} :
    P ∈ (weightFiltration2 R u).F x ↔ ∀ a ∈ P.support, Finsupp.weight u a ≤ x := Iff.rfl
theorem weightFiltration_monotone (u : σ → ℤ) : Monotone (weightFiltration2 R u).F := fun x y hxy P hP =>
  mem_weightFiltration_iff.2 fun a ha => (mem_weightFiltration_iff.1 hP a ha).trans hxy
theorem C_mem_weightFiltration (u : σ → ℤ) (c : R) : C c ∈ (weightFiltration2 R u).F 0 :=
  mem_weightFiltration_iff.2 fun a ha => by rw [eq_zero_of_mem_support_C ha]; simp
theorem X_mem_weightFiltration (u : σ → ℤ) (v : σ) : X v ∈ (weightFiltration2 R u).F (u v) :=
  mem_weightFiltration_iff.2 fun a ha => by rw [eq_single_of_mem_support_X ha, weight_single_one]
theorem weight_nat_cast (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => (w v : ℤ)) a = (Finsupp.weight w a : ℕ) := by
  simp [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, nsmul_eq_mul]
theorem mem_weightFiltration_iff_degree {N : ℕ} {P : MvPolynomial σ R} :
    P ∈ (weightFiltration2 R fun v => (w v : ℤ)).F N ↔ WeightedDegeneration w N P := by
  rw [mem_weightFiltration_iff]
  refine forall₂_congr fun a _ => ?_
  rw [weight_nat_cast, Nat.cast_le]
theorem mem_negWeightFiltration_iff_order {s : ℕ} {P : MvPolynomial σ R} :
    P ∈ (weightFiltration2 R fun v => -(w v : ℤ)).F (-s) ↔ WeightedOrderAtLeast w s P := by
  rw [mem_weightFiltration_iff]
  refine forall₂_congr fun a _ => ?_
  have : Finsupp.weight (fun v => -(w v : ℤ)) a = -(Finsupp.weight w a : ℤ) := by
    rw [← weight_nat_cast]
    simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_neg_distrib]
  rw [this, neg_le_neg_iff, Nat.cast_le]

theorem Filtration2.pow {S : Type*} [CommRing S] (Φ : Filtration2 S) {x : ℤ} {a : S} (h : a ∈ Φ.F x) (r : ℕ) :
    a ^ r ∈ Φ.F (r * x) := by
  induction r with
  | zero => simpa using Φ.one
  | succ r ih =>
    have := Φ.mul ih h
    rw [pow_succ]
    convert this using 2
    push_cast; ring
theorem Filtration2.abelianProd {S ι : Type*} [CommRing S] (Φ : Filtration2 S) {t : Finset ι} {x : ι → ℤ} {a : ι → S}
    (h : ∀ i ∈ t, a i ∈ Φ.F (x i)) : ∏ i ∈ t, a i ∈ Φ.F (∑ i ∈ t, x i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using Φ.one
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact Φ.mul (h i (by simp)) (ih fun j hj => h j (by simp [hj]))
theorem Filtration2.intCast2 {S : Type*} [CommRing S] (Φ : Filtration2 S) (c : ℤ) : (c : S) ∈ Φ.F 0 := by
  rw [← zsmul_one]
  exact AddSubgroup.zsmul_mem _ Φ.one c

namespace WeightedBounds
theorem Filtration2.term {S : Type*} [CommRing S] [Algebra R S] (Φ : Filtration2 S)
    (hR : ∀ c : R, algebraMap R S c ∈ Φ.F 0) (u : σ → ℤ) (g : σ → S) (P : MvPolynomial σ R)
    (hg : ∀ v ∈ P.vars, g v ∈ Φ.F (u v)) (a : σ →₀ ℕ) (ha : a ∈ P.support) :
    algebraMap R S (AddMonoidAlgebra.coeff P a) * ∏ i ∈ a.support, g i ^ a i ∈ Φ.F (Finsupp.weight u a) := by
  have h2 : ∏ i ∈ a.support, g i ^ a i ∈ Φ.F (∑ i ∈ a.support, (a i : ℤ) * u i) :=
    WittAuxiliary.Filtration2.abelianProd Φ fun i hi => WittAuxiliary.Filtration2.pow Φ (hg i ((mem_vars i).2 ⟨a, ha, hi⟩)) (a i)
  have := Φ.mul (hR (AddMonoidAlgebra.coeff P a)) h2
  rw [zero_add] at this
  convert this using 2
  simp [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]
end WeightedBounds

theorem Filtration2.aeval_mem_of_homogeneous {S : Type*} [CommRing S] [Algebra R S] (Φ : Filtration2 S)
    (hR : ∀ c : R, algebraMap R S c ∈ Φ.F 0) (u : σ → ℤ) (g : σ → S) (x : ℤ) (P : MvPolynomial σ R)
    (hg : ∀ v ∈ P.vars, g v ∈ Φ.F (u v)) (hP : ∀ a ∈ P.support, Finsupp.weight u a = x) :
    aeval g P ∈ Φ.F x := by
  rw [aeval_def, eval₂_eq]
  refine sum_mem fun a ha => ?_
  rw [← hP a ha]
  exact WeightedBounds.Filtration2.term Φ hR u g P hg a ha
theorem Filtration2.aeval_mem_of_weight_le {S : Type*} [CommRing S] [Algebra R S] (Φ : Filtration2 S) (hm : Monotone Φ.F)
    (hR : ∀ c : R, algebraMap R S c ∈ Φ.F 0) (u : σ → ℤ) (g : σ → S) (x : ℤ) (P : MvPolynomial σ R)
    (hg : ∀ v ∈ P.vars, g v ∈ Φ.F (u v)) (hP : ∀ a ∈ P.support, Finsupp.weight u a ≤ x) :
    aeval g P ∈ Φ.F x := by
  rw [aeval_def, eval₂_eq]
  refine sum_mem fun a ha => ?_
  exact hm (hP a ha) (WeightedBounds.Filtration2.term Φ hR u g P hg a ha)

end WittAuxiliary
