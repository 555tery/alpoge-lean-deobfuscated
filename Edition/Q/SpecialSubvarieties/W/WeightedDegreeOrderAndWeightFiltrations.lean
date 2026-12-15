/- Reading edition
Shows weighted degree upper bounds and weighted order lower bounds on multivariate
polynomials are closed under ring operations, adds a grading polynomial that detects them,
and builds integer weight filtrations stable under filtered evaluation.
-/

module
public import Q.SpecialSubvarieties.W.WittAuxiliaryPolynomialSetup

@[expose] public section

noncomputable section
namespace WittAuxiliary
open MvPolynomial
open scoped Polynomial ENNReal

variable {σ R : Type*} [CommRing R] {w : σ → ℕ}

namespace WeightedBounds
theorem weight_single_one {M : Type*} [AddCommMonoid M] (u : σ → M) (v : σ) :
    Finsupp.weight u (Finsupp.single v 1) = u v := by
  simp [Finsupp.weight_single]
theorem eq_zero_of_mem_support_C {c : R} {a : σ →₀ ℕ} (ha : a ∈ (C c : MvPolynomial σ R).support) :
    a = 0 := by
  rw [C_apply] at ha; exact Finset.mem_singleton.mp (support_monomial_subset ha)
theorem eq_single_of_mem_support_X {v : σ} {a : σ →₀ ℕ} (ha : a ∈ (X v : MvPolynomial σ R).support) :
    a = Finsupp.single v 1 := by
  exact Finset.mem_singleton.mp (support_monomial_subset ha)
end WeightedBounds

open WeightedBounds

theorem WeightedDegeneration.mono {N N' : ℕ} {P : MvPolynomial σ R} (h : WeightedDegeneration w N P) (hN : N ≤ N') : WeightedDegeneration w N' P :=
  fun a ha => (h a ha).trans hN
theorem WeightedOrderAtLeast.mono {s s' : ℕ} {P : MvPolynomial σ R} (h : WeightedOrderAtLeast w s P) (hs : s' ≤ s) : WeightedOrderAtLeast w s' P :=
  fun a ha => hs.trans (h a ha)
theorem WeightedDegeneration.topPath (N : ℕ) : WeightedDegeneration w N (0 : MvPolynomial σ R) := by
  simp [WeightedDegeneration]
theorem WeightedOrderAtLeast.topPath (s : ℕ) : WeightedOrderAtLeast w s (0 : MvPolynomial σ R) := by
  simp [WeightedOrderAtLeast]
theorem WeightedOrderAtLeast.map_const_bot (P : MvPolynomial σ R) : WeightedOrderAtLeast w 0 P := fun _ _ => Nat.zero_le _
theorem WeightedDegeneration.C (N : ℕ) (c : R) : WeightedDegeneration w N (C c : MvPolynomial σ R) :=
  fun a ha => by simp [eq_zero_of_mem_support_C ha]
theorem WeightedDegeneration.add {N : ℕ} {P Q : MvPolynomial σ R} (h : WeightedDegeneration w N P) (h' : WeightedDegeneration w N Q) :
    WeightedDegeneration w N (P + Q) := by
  classical
  exact fun a ha => (Finset.mem_union.mp (support_add ha)).elim (h a) (h' a)
theorem WeightedOrderAtLeast.add {s : ℕ} {P Q : MvPolynomial σ R} (h : WeightedOrderAtLeast w s P) (h' : WeightedOrderAtLeast w s Q) :
    WeightedOrderAtLeast w s (P + Q) := by
  classical
  exact fun a ha => (Finset.mem_union.mp (support_add ha)).elim (h a) (h' a)
theorem WeightedDegeneration.neg2 {N : ℕ} {P : MvPolynomial σ R} (h : WeightedDegeneration w N P) : WeightedDegeneration w N (-P) :=
  fun a ha => h a (by simpa using ha)
theorem WeightedOrderAtLeast.neg2 {s : ℕ} {P : MvPolynomial σ R} (h : WeightedOrderAtLeast w s P) : WeightedOrderAtLeast w s (-P) :=
  fun a ha => h a (by simpa using ha)
theorem WeightedDegeneration.smul {N : ℕ} {P : MvPolynomial σ R} (c : R) (h : WeightedDegeneration w N P) : WeightedDegeneration w N (c • P) :=
  fun a ha => h a (support_smul ha)
theorem WeightedOrderAtLeast.smul {s : ℕ} {P : MvPolynomial σ R} (c : R) (h : WeightedOrderAtLeast w s P) : WeightedOrderAtLeast w s (c • P) :=
  fun a ha => h a (support_smul ha)
theorem WeightedDegeneration.sum2 {ι : Type*} {t : Finset ι} {N : ℕ} {P : ι → MvPolynomial σ R}
    (h : ∀ i ∈ t, WeightedDegeneration w N (P i)) : WeightedDegeneration w N (∑ i ∈ t, P i) :=
  Finset.sum_induction _ _ (fun _ _ => WeightedDegeneration.add) (WeightedDegeneration.topPath N) h
theorem WeightedOrderAtLeast.sum2 {ι : Type*} {t : Finset ι} {s : ℕ} {P : ι → MvPolynomial σ R}
    (h : ∀ i ∈ t, WeightedOrderAtLeast w s (P i)) : WeightedOrderAtLeast w s (∑ i ∈ t, P i) :=
  Finset.sum_induction _ _ (fun _ _ => WeightedOrderAtLeast.add) (WeightedOrderAtLeast.topPath s) h
theorem WeightedDegeneration.mul {N N' : ℕ} {P Q : MvPolynomial σ R} (h : WeightedDegeneration w N P) (h' : WeightedDegeneration w N' Q) :
    WeightedDegeneration w (N + N') (P * Q) := by
  classical
  intro c hc
  obtain ⟨d, hd, e, he, rfl⟩ := Finset.mem_add.mp (support_mul P Q hc)
  rw [map_add]; exact add_le_add (h d hd) (h' e he)
theorem WeightedOrderAtLeast.mul {s s' : ℕ} {P Q : MvPolynomial σ R} (h : WeightedOrderAtLeast w s P) (h' : WeightedOrderAtLeast w s' Q) :
    WeightedOrderAtLeast w (s + s') (P * Q) := by
  classical
  intro c hc
  obtain ⟨d, hd, e, he, rfl⟩ := Finset.mem_add.mp (support_mul P Q hc)
  rw [map_add]; exact add_le_add (h d hd) (h' e he)
theorem WeightedDegeneration.abelianProd {ι : Type*} {t : Finset ι} {N : ι → ℕ} {P : ι → MvPolynomial σ R}
    (h : ∀ i ∈ t, WeightedDegeneration w (N i) (P i)) : WeightedDegeneration w (∑ i ∈ t, N i) (∏ i ∈ t, P i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using WeightedDegeneration.C (w := w) 0 (1 : R)
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))
theorem WeightedOrderAtLeast.abelianProd {ι : Type*} {t : Finset ι} {s : ι → ℕ} {P : ι → MvPolynomial σ R}
    (h : ∀ i ∈ t, WeightedOrderAtLeast w (s i) (P i)) : WeightedOrderAtLeast w (∑ i ∈ t, s i) (∏ i ∈ t, P i) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact WeightedOrderAtLeast.map_const_bot _
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))
theorem weighted_degree_iff_total (N : ℕ) (P : MvPolynomial σ R) : WeightedDegeneration w N P ↔ weightedTotalDegree w P ≤ N :=
  Finset.sup_le_iff.symm
namespace WeightedBounds
variable (w) in
def gradingPoly : MvPolynomial σ R →ₐ[R] (MvPolynomial σ R)[X] :=
  aeval fun v => Polynomial.C (X v) * Polynomial.X ^ (w v)

theorem gradingPoly_monomial (a : σ →₀ ℕ) (c : R) :
    gradingPoly w (monomial a c) = Polynomial.C (monomial a c) * Polynomial.X ^ Finsupp.weight w a := by
  rw [gradingPoly, aeval_monomial, monomial_eq, Finsupp.weight_apply, Finsupp.sum,
    ← Finset.prod_pow_eq_pow_sum]
  simp only [Finsupp.prod, map_mul, map_prod, map_pow, mul_pow, ← pow_mul', Finset.prod_mul_distrib,
    smul_eq_mul, Polynomial.algebraMap_apply, algebraMap_eq, mul_assoc]
theorem gradingPoly_coeff (P : MvPolynomial σ R) (j : ℕ) :
    (gradingPoly w P).coeff j = weightedHomogeneousComponent w j P := by
  induction P using MvPolynomial.induction_on' with
  | monomial a c =>
    rw [gradingPoly_monomial, Polynomial.coeff_C_mul_X_pow]
    have hm := isWeightedHomogeneous_monomial w a c rfl
    split_ifs with e
    · subst e; exact hm.weightedHomogeneousComponent_same.symm
    · exact (hm.weightedHomogeneousComponent_ne _ e).symm
  | add p q hp hq => simp only [map_add, Polynomial.coeff_add, hp, hq]
theorem eq_zero_of_gradingPoly_eq_zero {P : MvPolynomial σ R} (h : gradingPoly w P = 0) : P = 0 := by
  ext d
  simpa [coeff_weightedHomogeneousComponent, h] using
    (congr_arg (·.coeff d) (gradingPoly_coeff (w := w) P (Finsupp.weight w d))).symm
theorem natDegree_gradingPoly {P : MvPolynomial σ R} (hP : P ≠ 0) :
    (gradingPoly w P).natDegree = weightedTotalDegree w P := by
  refine le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun j hj => ?_)
    (Finset.sup_le fun d hd => Polynomial.le_natDegree_of_ne_zero ?_) <;> rw [gradingPoly_coeff]
  · exact weightedHomogeneousComponent_eq_zero (h := hj)
  · exact fun e => mem_support_iff.1 hd
      (by simpa [coeff_weightedHomogeneousComponent] using congr_arg (·.coeff d) e)
theorem order_iff_X_pow_dvd (s : ℕ) (P : MvPolynomial σ R) :
    WeightedOrderAtLeast w s P ↔ Polynomial.X ^ s ∣ gradingPoly w P := by
  rw [Polynomial.X_pow_dvd_iff]
  refine ⟨fun h d hd => ?_, fun h a ha => not_lt.1 fun hl => mem_support_iff.1 ha ?_⟩
  · rw [gradingPoly_coeff]
    exact weightedHomogeneousComponent_eq_zero' (h := fun a ha e => Nat.not_lt.2 (h a ha) (e ▸ hd))
  · simpa [coeff_weightedHomogeneousComponent] using
      congr_arg (·.coeff a) ((gradingPoly_coeff P _).symm.trans (h _ hl))
open Classical in
theorem mem_supported_iff_weighted (t : Set σ) (P : MvPolynomial σ R) :
    P ∈ supported R t ↔ WeightedDegeneration (fun v => if v ∈ t then 0 else 1) 0 P := by
  simp [mem_supported, WeightedDegeneration, Finsupp.weight_apply, Finsupp.sum, Finset.sum_eq_zero_iff,
    Set.subset_def, mem_vars_iff_mem_support]
  grind
end WeightedBounds

theorem weightedTotalDegree_mul [IsDomain R] {P Q : MvPolynomial σ R} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    weightedTotalDegree w (P * Q) = weightedTotalDegree w P + weightedTotalDegree w Q := by
  have h0 : ∀ {Q : MvPolynomial σ R}, Q ≠ 0 → gradingPoly w Q ≠ 0 := fun h e => h (eq_zero_of_gradingPoly_eq_zero e)
  rw [← natDegree_gradingPoly hP, ← natDegree_gradingPoly hQ, ← natDegree_gradingPoly (mul_ne_zero hP hQ), map_mul,
    Polynomial.natDegree_mul (h0 hP) (h0 hQ)]
theorem WeightedDegeneration.of_dvd3 [IsDomain R] {N : ℕ} {P Q : MvPolynomial σ R} (h : WeightedDegeneration w N P) (hP : P ≠ 0)
    (hd : Q ∣ P) : WeightedDegeneration w N Q := by
  obtain ⟨U, rfl⟩ := hd
  rw [weighted_degree_iff_total] at h ⊢
  rw [weightedTotalDegree_mul (left_ne_zero_of_mul hP) (right_ne_zero_of_mul hP)] at h
  omega
theorem WeightedOrderAtLeast.of_const_mul_error [IsDomain R] {s : ℕ} {P U : MvPolynomial σ R} (h : WeightedOrderAtLeast w s (U * P))
    (hU : constantCoeff U ≠ 0) : WeightedOrderAtLeast w s P := by
  rw [order_iff_X_pow_dvd, map_mul] at h
  rw [order_iff_X_pow_dvd]
  refine Polynomial.prime_X.pow_dvd_of_dvd_mul_left s ?_ h
  rw [Polynomial.X_dvd_iff, gradingPoly_coeff]
  exact fun e => hU (by
    simpa [coeff_weightedHomogeneousComponent, constantCoeff_eq] using congr_arg (·.coeff 0) e)
theorem supported_of_dvd [IsDomain R] {t : Set σ} {P Q : MvPolynomial σ R} (h : P ∈ supported R t)
    (hP : P ≠ 0) (hd : Q ∣ P) : Q ∈ supported R t := by
  rw [mem_supported_iff_weighted] at h ⊢; exact h.of_dvd3 hP hd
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
theorem weightFiltration_monotone (u : σ → ℤ) : Monotone (weightFiltration2 R u).F :=
  fun _ _ hxy _ hP => mem_weightFiltration_iff.2 fun a ha => (mem_weightFiltration_iff.1 hP a ha).trans hxy
theorem C_mem_weightFiltration (u : σ → ℤ) (c : R) : C c ∈ (weightFiltration2 R u).F 0 :=
  mem_weightFiltration_iff.2 fun a ha => by simp [eq_zero_of_mem_support_C ha]
theorem X_mem_weightFiltration (u : σ → ℤ) (v : σ) : X v ∈ (weightFiltration2 R u).F (u v) :=
  mem_weightFiltration_iff.2 fun a ha => by rw [eq_single_of_mem_support_X ha, weight_single_one]
theorem weight_nat_cast (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => (w v : ℤ)) a = (Finsupp.weight w a : ℕ) := by
  simp [Finsupp.weight_apply, Finsupp.sum]
theorem mem_weightFiltration_iff_degree {N : ℕ} {P : MvPolynomial σ R} :
    P ∈ (weightFiltration2 R fun v => (w v : ℤ)).F N ↔ WeightedDegeneration w N P := by
  simp [mem_weightFiltration_iff, WeightedDegeneration, weight_nat_cast]
theorem mem_negWeightFiltration_iff_order {s : ℕ} {P : MvPolynomial σ R} :
    P ∈ (weightFiltration2 R fun v => -(w v : ℤ)).F (-s) ↔ WeightedOrderAtLeast w s P := by
  have e (a : σ →₀ ℕ) :
      Finsupp.weight (fun v => -(w v : ℤ)) a = -Finsupp.weight (fun v => (w v : ℤ)) a := by
    simp [Finsupp.weight_apply, Finsupp.sum]
  simp [mem_weightFiltration_iff, WeightedOrderAtLeast, e, weight_nat_cast]
theorem Filtration2.pow {S : Type*} [CommRing S] (Φ : Filtration2 S) {x : ℤ} {a : S} (h : a ∈ Φ.F x) (r : ℕ) :
    a ^ r ∈ Φ.F (r * x) := by
  induction r with
  | zero => simpa using Φ.one
  | succ r ih => rw [pow_succ, Nat.cast_succ, add_one_mul]; exact Φ.mul ih h
theorem Filtration2.abelianProd {S ι : Type*} [CommRing S] (Φ : Filtration2 S) {t : Finset ι} {x : ι → ℤ} {a : ι → S}
    (h : ∀ i ∈ t, a i ∈ Φ.F (x i)) : ∏ i ∈ t, a i ∈ Φ.F (∑ i ∈ t, x i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using Φ.one
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact Φ.mul (h i (by simp)) (ih fun j hj => h j (by simp [hj]))
theorem Filtration2.intCast2 {S : Type*} [CommRing S] (Φ : Filtration2 S) (c : ℤ) : (c : S) ∈ Φ.F 0 := by
  simpa using zsmul_mem Φ.one c
namespace WeightedBounds
theorem Filtration2.term {S : Type*} [CommRing S] [Algebra R S] (Φ : Filtration2 S)
    (hR : ∀ c : R, algebraMap R S c ∈ Φ.F 0) (u : σ → ℤ) (g : σ → S) (P : MvPolynomial σ R)
    (hg : ∀ v ∈ P.vars, g v ∈ Φ.F (u v)) (a : σ →₀ ℕ) (ha : a ∈ P.support) :
    algebraMap R S (AddMonoidAlgebra.coeff P a) * ∏ i ∈ a.support, g i ^ a i ∈
      Φ.F (Finsupp.weight u a) := by
  have := Φ.mul (hR (AddMonoidAlgebra.coeff P a)) (Φ.abelianProd fun i hi =>
    Φ.pow (hg i ((mem_vars_iff_mem_support i).2 ⟨a, ha, hi⟩)) (a i))
  simpa [Finsupp.weight_apply, Finsupp.sum] using this
end WeightedBounds

theorem Filtration2.aeval_mem_of_homogeneous {S : Type*} [CommRing S] [Algebra R S] (Φ : Filtration2 S)
    (hR : ∀ c : R, algebraMap R S c ∈ Φ.F 0) (u : σ → ℤ) (g : σ → S) (x : ℤ)
    (P : MvPolynomial σ R) (hg : ∀ v ∈ P.vars, g v ∈ Φ.F (u v))
    (hP : ∀ a ∈ P.support, Finsupp.weight u a = x) :
    aeval g P ∈ Φ.F x := by
  rw [aeval_def, eval₂_eq]
  exact sum_mem fun a ha => by rw [← hP a ha]; exact Filtration2.term Φ hR u g P hg a ha
theorem Filtration2.aeval_mem_of_weight_le {S : Type*} [CommRing S] [Algebra R S] (Φ : Filtration2 S) (hm : Monotone Φ.F)
    (hR : ∀ c : R, algebraMap R S c ∈ Φ.F 0) (u : σ → ℤ) (g : σ → S) (x : ℤ) (P : MvPolynomial σ R)
    (hg : ∀ v ∈ P.vars, g v ∈ Φ.F (u v)) (hP : ∀ a ∈ P.support, Finsupp.weight u a ≤ x) :
    aeval g P ∈ Φ.F x := by
  rw [aeval_def, eval₂_eq]
  exact sum_mem fun a ha => hm (hP a ha) (Filtration2.term Φ hR u g P hg a ha)
end WittAuxiliary
