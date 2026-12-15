/- Reading edition
Constructs a two-sided inverse through any prescribed degree cutoff for a shear followed
by higher-order corrections using a finite geometric sum of substitution defects.
-/

import P.NumberFields.W.WeightedTaylorShiftStatements

noncomputable section
namespace ArithmeticCore.NumberFields
open MvPolynomial

variable {R : Type} [CommRing R] {r : ℕ}

private def orderIdeal2 (R : Type) [CommRing R] (r k : ℕ) : Ideal (MvPolynomial (Fin r) R) where
  carrier := {p | ∀ μ : Fin r →₀ ℕ, μ.degree < k → p.coeff μ = 0}
  add_mem' := by
    intro p q hp hq μ hμ
    simp [hp μ hμ, hq μ hμ]
  zero_mem' := by intro μ _; simp
  smul_mem' := by
    intro c p hp μ hμ
    rw [smul_eq_mul, coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have h2 : x.1.degree + x.2.degree = μ.degree := by rw [← map_add, hx]
    rw [hp x.2 (by omega), mul_zero]

private lemma mem_vanishingIdeal_iff4 {k : ℕ} {p : MvPolynomial (Fin r) R} :
    p ∈ orderIdeal2 R r k ↔ ∀ μ : Fin r →₀ ℕ, μ.degree < k → p.coeff μ = 0 := Iff.rfl

private lemma congr_iff_sub_mem_vanishingIdeal {m : ℕ} {p q : MvPolynomial (Fin r) R} :
    congrBelowDegree m p q ↔ p - q ∈ orderIdeal2 R r m := by
  simp only [congrBelowDegree, mem_vanishingIdeal_iff4, coeff_sub, sub_eq_zero]

private lemma vanishingIdeal_antitone {k l : ℕ} (hKLeL3 : k ≤ l) : orderIdeal2 R r l ≤ orderIdeal2 R r k :=
  fun _ hp μ hμ => hp μ (lt_of_lt_of_le hμ hKLeL3)

private lemma mem_vanishingIdeal_zero (p : MvPolynomial (Fin r) R) : p ∈ orderIdeal2 R r 0 :=
  fun _ hμ => absurd hμ (Nat.not_lt_zero _)

private lemma mul_mem_vanishingIdeal_add {k l : ℕ} {p q : MvPolynomial (Fin r) R}
    (hp : p ∈ orderIdeal2 R r k) (hq : q ∈ orderIdeal2 R r l) : p * q ∈ orderIdeal2 R r (k + l) := by
  intro μ hμ
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have h2 : x.1.degree + x.2.degree = μ.degree := by rw [← map_add, hx]
  rcases lt_or_ge x.1.degree k with h | h
  · rw [hp _ h, zero_mul]
  · rw [hq _ (by omega), mul_zero]

private lemma X_mem_vanishingIdeal_one (i : Fin r) : (X i : MvPolynomial (Fin r) R) ∈ orderIdeal2 R r 1 := by
  intro μ hμ
  have : μ = 0 := (Finsupp.degree_eq_zero_iff μ).1 (by omega)
  subst this
  exact coeff_zero_X i

private lemma constant_coeff_eq_zero_of_mem_order_ideal {p : MvPolynomial (Fin r) R} (hp : p ∈ orderIdeal2 R r 1) :
    constantCoeff p = 0 :=
  hp 0 (by simp)

private lemma pow_mem_vanishingIdeal_mul {k : ℕ} {p : MvPolynomial (Fin r) R} (hp : p ∈ orderIdeal2 R r k)
    (n : ℕ) : p ^ n ∈ orderIdeal2 R r (n * k) := by
  induction n with
  | zero => simpa using mem_vanishingIdeal_zero (1 : MvPolynomial (Fin r) R)
  | succ n ih => rw [pow_succ, Nat.succ_mul]; exact mul_mem_vanishingIdeal_add ih hp

private lemma prod_pow_mem_vanishingIdeal_sum {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ orderIdeal2 R r 1) (s : Finset (Fin r)) (d : Fin r →₀ ℕ) :
    ∏ j ∈ s, A j ^ d j ∈ orderIdeal2 R r (∑ j ∈ s, d j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mem_vanishingIdeal_zero (1 : MvPolynomial (Fin r) R)
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    have h := pow_mem_vanishingIdeal_mul (hA j) (d j)
    rw [mul_one] at h
    exact mul_mem_vanishingIdeal_add h ih

private lemma bind_mem_vanishingIdeal {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ orderIdeal2 R r 1) {k : ℕ} {p : MvPolynomial (Fin r) R}
    (hp : p ∈ orderIdeal2 R r k) : bind₁ A p ∈ orderIdeal2 R r k := by
  rw [as_sum p, map_sum]
  refine Ideal.sum_mem _ fun μ hμ => ?_
  rw [bind₁_monomial]
  refine Ideal.mul_mem_left _ _ (vanishingIdeal_antitone ?_ (prod_pow_mem_vanishingIdeal_sum hA μ.support μ))
  by_contra h
  exact (mem_support_iff.1 hμ) (hp μ (by rw [Finsupp.degree_apply]; omega))

private lemma pow_sub_pow_mem_vanishingIdeal_succ {a x : MvPolynomial (Fin r) R}
    (ha : a ∈ orderIdeal2 R r 1) (hx : x ∈ orderIdeal2 R r 1) (hax : a - x ∈ orderIdeal2 R r 2)
    (n : ℕ) : a ^ n - x ^ n ∈ orderIdeal2 R r (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : a ^ (n + 1) - x ^ (n + 1) = (a - x) * a ^ n + x * (a ^ n - x ^ n) := by ring
    rw [e]
    refine Ideal.add_mem _ (vanishingIdeal_antitone ?_ (mul_mem_vanishingIdeal_add hax (pow_mem_vanishingIdeal_mul ha n)))
      (vanishingIdeal_antitone ?_ (mul_mem_vanishingIdeal_add hx ih)) <;> omega

private lemma prod_pow_sub_mem_vanishingIdeal_succ {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ orderIdeal2 R r 1) (hLinearPart : ∀ j, A j - X j ∈ orderIdeal2 R r 2)
    (s : Finset (Fin r)) (d : Fin r →₀ ℕ) :
    ∏ j ∈ s, A j ^ d j - ∏ j ∈ s, X j ^ d j ∈ orderIdeal2 R r (∑ j ∈ s, d j + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    have e : A j ^ d j * ∏ i ∈ s, A i ^ d i - X j ^ d j * ∏ i ∈ s, X i ^ d i =
        (A j ^ d j - X j ^ d j) * ∏ i ∈ s, A i ^ d i +
          X j ^ d j * (∏ i ∈ s, A i ^ d i - ∏ i ∈ s, X i ^ d i) := by ring
    rw [e]
    have h1 := pow_sub_pow_mem_vanishingIdeal_succ (hA j) (X_mem_vanishingIdeal_one j) (hLinearPart j) (d j)
    have h2 := pow_mem_vanishingIdeal_mul (X_mem_vanishingIdeal_one (R := R) j) (d j)
    rw [mul_one] at h2
    refine Ideal.add_mem _ (vanishingIdeal_antitone ?_ (mul_mem_vanishingIdeal_add h1 (prod_pow_mem_vanishingIdeal_sum hA s d)))
      (vanishingIdeal_antitone ?_ (mul_mem_vanishingIdeal_add h2 ih)) <;> omega

private lemma bind_sub_mem_vanishingIdeal_succ {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ orderIdeal2 R r 1) (hLinearPart : ∀ j, A j - X j ∈ orderIdeal2 R r 2) {k : ℕ}
    {p : MvPolynomial (Fin r) R} (hp : p ∈ orderIdeal2 R r k) :
    bind₁ A p - p ∈ orderIdeal2 R r (k + 1) := by
  rw [as_sum p, map_sum, ← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ fun μ hμ => ?_
  rw [bind₁_monomial, monomial_eq, Finsupp.prod, ← mul_sub]
  refine Ideal.mul_mem_left _ _ (vanishingIdeal_antitone ?_ (prod_pow_sub_mem_vanishingIdeal_succ hA hLinearPart _ μ))
  by_contra h
  exact (mem_support_iff.1 hμ) (hp μ (by rw [Finsupp.degree_apply]; omega))

private lemma bind_sub_bind_mem_ideal {I : Ideal (MvPolynomial (Fin r) R)}
    {A B : Fin r → MvPolynomial (Fin r) R} (hAB : ∀ i, A i - B i ∈ I)
    (p : MvPolynomial (Fin r) R) : bind₁ A p - bind₁ B p ∈ I := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, add_sub_add_comm]; exact I.add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, map_mul, bind₁_X_right, bind₁_X_right,
      show bind₁ A p * A i - bind₁ B p * B i =
        (bind₁ A p - bind₁ B p) * A i + bind₁ B p * (A i - B i) by ring]
    exact I.add_mem (I.mul_mem_right _ hp) (I.mul_mem_left _ (hAB i))

private def idSubSubstitution (A : Fin r → MvPolynomial (Fin r) R) : Module.End R (MvPolynomial (Fin r) R) :=
  1 - (bind₁ A).toLinearMap

private lemma substitutionDefect_apply (A : Fin r → MvPolynomial (Fin r) R) (p : MvPolynomial (Fin r) R) :
    idSubSubstitution A p = p - bind₁ A p := rfl

private lemma defect_pow_mem_vanishingIdeal_add {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ orderIdeal2 R r 1) (hLinearPart : ∀ j, A j - X j ∈ orderIdeal2 R r 2) {k : ℕ}
    {p : MvPolynomial (Fin r) R} (hp : p ∈ orderIdeal2 R r k) (n : ℕ) :
    (idSubSubstitution A ^ n) p ∈ orderIdeal2 R r (k + n) := by
  induction n with
  | zero => simpa using hp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, substitutionDefect_apply, ← neg_sub, ← add_assoc]
    exact neg_mem (bind_sub_mem_vanishingIdeal_succ hA hLinearPart ih)

private def coordinateLift (A : Fin r → MvPolynomial (Fin r) R) (m : ℕ) (i : Fin r) :
    MvPolynomial (Fin r) R :=
  (∑ n ∈ Finset.range m, idSubSubstitution A ^ n) (X i)

private lemma truncatedInverse_mem_vanishingIdeal {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ orderIdeal2 R r 1) (hLinearPart : ∀ j, A j - X j ∈ orderIdeal2 R r 2) (m : ℕ)
    (i : Fin r) : coordinateLift A m i ∈ orderIdeal2 R r 1 := by
  rw [coordinateLift, LinearMap.sum_apply]
  exact Ideal.sum_mem _ fun n _ =>
    vanishingIdeal_antitone (by omega) (defect_pow_mem_vanishingIdeal_add hA hLinearPart (X_mem_vanishingIdeal_one i) n)

private lemma bind_truncatedInverse_sub_X_mem {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ orderIdeal2 R r 1) (hLinearPart : ∀ j, A j - X j ∈ orderIdeal2 R r 2) (m : ℕ)
    (i : Fin r) : bind₁ A (coordinateLift A m i) - X i ∈ orderIdeal2 R r m := by
  have key := mul_neg_geom_sum (idSubSubstitution A) m
  rw [show (1 : Module.End R (MvPolynomial (Fin r) R)) - idSubSubstitution A = (bind₁ A).toLinearMap from
    sub_sub_cancel _ _] at key
  have h := LinearMap.congr_fun key (X i)
  simp only [Module.End.mul_apply, AlgHom.toLinearMap_apply, LinearMap.sub_apply,
    Module.End.one_apply] at h
  rw [coordinateLift, h, sub_sub_cancel_left]
  simpa using neg_mem (defect_pow_mem_vanishingIdeal_add hA hLinearPart (mem_vanishingIdeal_zero (X i)) m)

private lemma bind_bind_truncatedInverse_sub_mem {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ orderIdeal2 R r 1) (hLinearPart : ∀ j, A j - X j ∈ orderIdeal2 R r 2) (m : ℕ)
    (y : MvPolynomial (Fin r) R) : bind₁ A (bind₁ (coordinateLift A m) y) - y ∈ orderIdeal2 R r m := by
  have h := bind_sub_bind_mem_ideal (A := fun i => bind₁ A (coordinateLift A m i)) (B := X)
    (bind_truncatedInverse_sub_X_mem hA hLinearPart m) y
  rwa [bind₁_X_left, AlgHom.id_apply, ← bind₁_bind₁] at h

private lemma mem_vanishingIdeal_of_bind_mem {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ orderIdeal2 R r 1) (hLinearPart : ∀ j, A j - X j ∈ orderIdeal2 R r 2) {m : ℕ}
    {x : MvPolynomial (Fin r) R} (hx : bind₁ A x ∈ orderIdeal2 R r m) : x ∈ orderIdeal2 R r m := by
  suffices ∀ k ≤ m, x ∈ orderIdeal2 R r k from this m le_rfl
  intro k
  induction k with
  | zero => exact fun _ => mem_vanishingIdeal_zero x
  | succ k ih =>
    intro hk
    have e : x = bind₁ A x - (bind₁ A x - x) := by ring
    rw [e]
    exact Ideal.sub_mem _ (vanishingIdeal_antitone hk hx)
      (bind_sub_mem_vanishingIdeal_succ hA hLinearPart (ih (by omega)))

private lemma truncatedInverse_bind_sub_mem {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ orderIdeal2 R r 1) (hLinearPart : ∀ j, A j - X j ∈ orderIdeal2 R r 2) (m : ℕ)
    (y : MvPolynomial (Fin r) R) : bind₁ (coordinateLift A m) (bind₁ A y) - y ∈ orderIdeal2 R r m := by
  refine mem_vanishingIdeal_of_bind_mem hA hLinearPart ?_
  rw [map_sub]
  exact bind_bind_truncatedInverse_sub_mem hA hLinearPart m (bind₁ A y)

private def coordinateShear3 (i₁ : Fin r) (a : Fin r → R) (j : Fin r) : MvPolynomial (Fin r) R :=
  X j - C (a j) * X i₁

private lemma bind_shear_bind_neg_shear {i₁ : Fin r} {a : Fin r → R} (ha : a i₁ = 0)
    (η : MvPolynomial (Fin r) R) : bind₁ (coordinateShear3 i₁ a) (bind₁ (coordinateShear3 i₁ (-a)) η) = η := by
  rw [bind₁_bind₁]
  have e : (fun i => bind₁ (coordinateShear3 i₁ a) (coordinateShear3 i₁ (-a) i)) = X := by
    funext i
    simp only [coordinateShear3, map_sub, map_mul, bind₁_X_right, bind₁_C_right, Pi.neg_apply, ha,
      map_zero, zero_mul, sub_zero, map_neg]
    ring
  rw [e, bind₁_X_left, AlgHom.id_apply]

private lemma shear_mem_vanishingIdeal_one (i₁ : Fin r) (a : Fin r → R) (j : Fin r) :
    coordinateShear3 i₁ a j ∈ orderIdeal2 R r 1 :=
  Ideal.sub_mem _ (X_mem_vanishingIdeal_one j) (Ideal.mul_mem_left _ _ (X_mem_vanishingIdeal_one i₁))

private lemma aeval_sheared_eq_bind_bind (i₁ : Fin r) (a : Fin r → R) (h : Fin r → MvPolynomial (Fin r) R)
    (η : MvPolynomial (Fin r) R) :
    aeval (shearedCoordinate2 i₁ a h) η = bind₁ (coordinateShear3 i₁ a) (bind₁ (fun i => X i + h i) η) := by
  rw [aeval_eq_bind₁, bind₁_bind₁]
  rfl

theorem exists_truncated_shear_inverse : shearInverseStatement := by
  intro R _ r m i₁ a h ha hh
  set F : Fin r → MvPolynomial (Fin r) R := fun i => X i + h i with hF
  have h2 : ∀ i, h i ∈ orderIdeal2 R r 2 := fun i => by simpa using congr_iff_sub_mem_vanishingIdeal.1 (hh i)
  have hFSub : ∀ i, F i - X i ∈ orderIdeal2 R r 2 := fun i => by simpa [hF] using h2 i
  have hFMem : ∀ i, F i ∈ orderIdeal2 R r 1 := fun i =>
    Ideal.add_mem _ (X_mem_vanishingIdeal_one i) (vanishingIdeal_antitone (by omega) (h2 i))
  have hΨ := truncatedInverse_mem_vanishingIdeal hFMem hFSub m
  refine ⟨fun i => bind₁ (coordinateLift F m) (coordinateShear3 i₁ (-a) i), ⟨fun i => ⟨?_, ?_⟩, fun η => ⟨?_, ?_⟩⟩⟩
  · exact constant_coeff_eq_zero_of_mem_order_ideal (bind_mem_vanishingIdeal hΨ (shear_mem_vanishingIdeal_one i₁ (-a) i))
  · exact constant_coeff_eq_zero_of_mem_order_ideal (bind_mem_vanishingIdeal (shear_mem_vanishingIdeal_one i₁ a) (hFMem i))
  · have e := bind_shear_bind_neg_shear (i₁ := i₁) (a := -a) (by simp [ha]) (bind₁ F η)
    rw [neg_neg] at e
    rw [congr_iff_sub_mem_vanishingIdeal, aeval_sheared_eq_bind_bind, aeval_eq_bind₁, ← bind₁_bind₁, ← hF, e]
    exact truncatedInverse_bind_sub_mem hFMem hFSub m η
  · have key := bind_mem_vanishingIdeal (shear_mem_vanishingIdeal_one i₁ a)
      (bind_bind_truncatedInverse_sub_mem hFMem hFSub m (bind₁ (coordinateShear3 i₁ (-a)) η))
    rw [map_sub, bind_shear_bind_neg_shear ha] at key
    rw [congr_iff_sub_mem_vanishingIdeal, aeval_sheared_eq_bind_bind, aeval_eq_bind₁, ← bind₁_bind₁, ← hF]
    exact key

end ArithmeticCore.NumberFields
