/- Reading edition
Shows that maps eventually preserving addition, multiplication and one preserve field
operations, determinants and polynomial evaluation eventually, and defines the eventual
preimage of subfields.
-/

import Mathlib

namespace ArithmeticCore.BogomolovMiyaokaYauTheory

open Filter

universe u

structure EventuallyRingHom2 {I : Type u} (U : Filter I) {A : Type} {B : I → Type} [Field A] [∀ i, Field (B i)]
    (φ : ∀ i, A → B i) : Prop where
  add : ∀ a b, ∀ᶠ i in U, φ i (a + b) = φ i a + φ i b
  mul : ∀ a b, ∀ᶠ i in U, φ i (a * b) = φ i a * φ i b
  one : ∀ᶠ i in U, φ i 1 = 1

theorem EventuallyRingHom2.of_ringHom {I : Type u} (U : Filter I) {A : Type} {B : I → Type} [Field A] [∀ i, Field (B i)]
    (φ : ∀ i, A →+* B i) : EventuallyRingHom2 U fun i => ⇑(φ i) :=
  ⟨fun a b => .of_forall fun _ => map_add _ a b, fun a b => .of_forall fun _ => map_mul _ a b,
    .of_forall fun _ => map_one _⟩

namespace EventuallyRingHom2

variable {I : Type u} {U : Filter I} {A : Type} {B : I → Type} [Field A] [∀ i, Field (B i)] {φ : ∀ i, A → B i}
  (h : EventuallyRingHom2 U φ)
include h

theorem eventually_map_zero2 : ∀ᶠ i in U, φ i 0 = 0 := by
  filter_upwards [h.add 0 0] with i hi
  rw [add_zero] at hi
  exact left_eq_add.mp hi

theorem neg2 (a : A) : ∀ᶠ i in U, φ i (-a) = -φ i a := by
  filter_upwards [h.add a (-a), h.eventually_map_zero2] with i h1 h2
  rw [add_neg_cancel, h2] at h1
  exact (neg_eq_of_add_eq_zero_right h1.symm).symm

theorem sub2 (a b : A) : ∀ᶠ i in U, φ i (a - b) = φ i a - φ i b := by
  filter_upwards [h.add a (-b), h.neg2 b] with i h1 h2
  rw [sub_eq_add_neg, h1, h2, sub_eq_add_neg]

theorem eventually_ne_zero2 {a : A} (ha : a ≠ 0) : ∀ᶠ i in U, φ i a ≠ 0 := by
  filter_upwards [h.mul a a⁻¹, h.one] with i h1 h2 h3
  rw [mul_inv_cancel₀ ha, h2, h3, zero_mul] at h1
  exact one_ne_zero h1

theorem eventually_ne2 {a b : A} (ha : a ≠ b) : ∀ᶠ i in U, φ i a ≠ φ i b := by
  filter_upwards [h.eventually_ne_zero2 (sub_ne_zero.mpr ha), h.sub2 a b] with i h1 h2
  rw [h2] at h1
  exact sub_ne_zero.mp h1

theorem eventually_eq_iff (a b : A) : ∀ᶠ i in U, φ i a = φ i b ↔ a = b := by
  by_cases hab : a = b
  · exact .of_forall fun i => by simp [hab]
  · filter_upwards [h.eventually_ne2 hab] with i hi
    simp [hab, hi]

theorem eventually_eq_zero_iff (a : A) : ∀ᶠ i in U, φ i a = 0 ↔ a = 0 := by
  filter_upwards [h.eventually_eq_iff a 0, h.eventually_map_zero2] with i h1 h2
  rw [← h1, h2]

theorem inv2 (a : A) : ∀ᶠ i in U, φ i a⁻¹ = (φ i a)⁻¹ := by
  by_cases ha : a = 0
  · filter_upwards [h.eventually_map_zero2] with i hi
    simp [ha, hi]
  · filter_upwards [h.mul a a⁻¹, h.one] with i h1 h2
    rw [mul_inv_cancel₀ ha, h2] at h1
    exact eq_inv_of_mul_eq_one_right h1.symm

theorem isBetweenAt_of_affine (a b : A) : ∀ᶠ i in U, φ i (a / b) = φ i a / φ i b := by
  filter_upwards [h.mul a b⁻¹, h.inv2 b] with i h1 h2
  rw [div_eq_mul_inv, h1, h2, div_eq_mul_inv]

theorem pow (a : A) (n : ℕ) : ∀ᶠ i in U, φ i (a ^ n) = φ i a ^ n := by
  induction n with
  | zero => filter_upwards [h.one] with i hi; simpa using hi
  | succ n ih => filter_upwards [ih, h.mul (a ^ n) a] with i h1 h2; rw [pow_succ, h2, h1, pow_succ]

theorem eventually_zpow (a : A) (n : ℤ) : ∀ᶠ i in U, φ i (a ^ n) = φ i a ^ n := by
  cases n with
  | ofNat n => filter_upwards [h.pow a n] with i hi; simpa using hi
  | negSucc n => filter_upwards [h.pow a (n + 1), h.inv2 (a ^ (n + 1))] with i h1 h2; simp [h1, h2]

theorem natCast (n : ℕ) : ∀ᶠ i in U, φ i n = n := by
  induction n with
  | zero => filter_upwards [h.eventually_map_zero2] with i hi; simpa using hi
  | succ n ih => filter_upwards [ih, h.add n 1, h.one] with i h1 h2 h3; rw [Nat.cast_succ, h2, h1, h3, Nat.cast_succ]

theorem eventually_intCast (n : ℤ) : ∀ᶠ i in U, φ i n = n := by
  cases n with
  | ofNat n => filter_upwards [h.natCast n] with i hi; simpa using hi
  | negSucc n =>
    filter_upwards [h.natCast (n + 1), h.neg2 ((n + 1 : ℕ) : A)] with i h1 h2
    rw [Int.cast_negSucc, h2, h1, Int.cast_negSucc]

theorem sum2 {ι : Type} (s : Finset ι) (a : ι → A) : ∀ᶠ i in U, φ i (∑ j ∈ s, a j) = ∑ j ∈ s, φ i (a j) := by
  classical
  induction s using Finset.induction_on with
  | empty => filter_upwards [h.eventually_map_zero2] with i hi; simpa using hi
  | insert j s hj ih =>
    filter_upwards [ih, h.add (a j) (∑ j ∈ s, a j)] with i h1 h2
    rw [Finset.sum_insert hj, h2, h1, Finset.sum_insert hj]

theorem abelianProd {ι : Type} (s : Finset ι) (a : ι → A) : ∀ᶠ i in U, φ i (∏ j ∈ s, a j) = ∏ j ∈ s, φ i (a j) := by
  classical
  induction s using Finset.induction_on with
  | empty => filter_upwards [h.one] with i hi; simpa using hi
  | insert j s hj ih =>
    filter_upwards [ih, h.mul (a j) (∏ j ∈ s, a j)] with i h1 h2
    rw [Finset.prod_insert hj, h2, h1, Finset.prod_insert hj]

theorem eventually_map_sum_mul {ι : Type} (s : Finset ι) (a b : ι → A) :
    ∀ᶠ i in U, φ i (∑ j ∈ s, a j * b j) = ∑ j ∈ s, φ i (a j) * φ i (b j) := by
  filter_upwards [h.sum2 s fun j => a j * b j, (eventually_all_finset s).mpr fun j _ => h.mul (a j) (b j)] with i h1 h2
  rw [h1, Finset.sum_congr rfl h2]

theorem det {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι A) :
    ∀ᶠ i in U, φ i M.det = (M.map (φ i)).det := by
  filter_upwards [h.eventually_map_sum_mul Finset.univ (fun σ : Equiv.Perm ι => ((Equiv.Perm.sign σ : ℤ) : A)) fun σ => ∏ j, M (σ j) j,
    eventually_all.mpr fun σ : Equiv.Perm ι => h.eventually_intCast (Equiv.Perm.sign σ),
    eventually_all.mpr fun σ : Equiv.Perm ι => h.abelianProd Finset.univ fun j => M (σ j) j] with i h1 h2 h3
  rw [Matrix.det_apply', h1, Matrix.det_apply']
  exact Finset.sum_congr rfl fun σ _ => by rw [h2, h3]; rfl

theorem aeval {ι : Type} (a : ι → A) (p : MvPolynomial ι ℤ) :
    ∀ᶠ i in U, φ i (MvPolynomial.aeval a p) = MvPolynomial.aeval (fun j => φ i (a j)) p := by
  induction p using MvPolynomial.induction_on with
  | C n => filter_upwards [h.eventually_intCast n] with i hi; simpa using hi
  | add p q hp hq =>
    filter_upwards [hp, hq, h.add (MvPolynomial.aeval a p) (MvPolynomial.aeval a q)] with i h1 h2 h3
    rw [map_add, h3, h1, h2, map_add]
  | mul_X p j hp =>
    filter_upwards [hp, h.mul (MvPolynomial.aeval a p) (a j)] with i h1 h2
    rw [map_mul, MvPolynomial.aeval_X, h2, h1, map_mul, MvPolynomial.aeval_X]

def eventualComap (E : ∀ i, Subfield (B i)) : Subfield A where
  carrier := {a | ∀ᶠ i in U, φ i a ∈ E i}
  mul_mem' {a b} ha hb := by filter_upwards [ha, hb, h.mul a b] with i h1 h2 h3; rw [h3]; exact mul_mem h1 h2
  one_mem' := by filter_upwards [h.one] with i h1; rw [h1]; exact one_mem _
  add_mem' {a b} ha hb := by filter_upwards [ha, hb, h.add a b] with i h1 h2 h3; rw [h3]; exact add_mem h1 h2
  zero_mem' := by filter_upwards [h.eventually_map_zero2] with i h1; rw [h1]; exact zero_mem _
  neg_mem' {a} ha := by filter_upwards [ha, h.neg2 a] with i h1 h2; rw [h2]; exact neg_mem h1
  inv_mem' a ha := by filter_upwards [ha, h.inv2 a] with i h1 h2; rw [h2]; exact inv_mem h1

theorem mem_eventualComap_iff (E : ∀ i, Subfield (B i)) (a : A) : a ∈ h.eventualComap E ↔ ∀ᶠ i in U, φ i a ∈ E i := Iff.rfl

end EventuallyRingHom2

theorem eventually_forall_of_forall_choice {I : Type} (U : Ultrafilter I) {α : I → Type} [∀ i, Nonempty (α i)] (p : ∀ i, α i → Prop)
    (h : ∀ a : ∀ i, α i, ∀ᶠ i in U, p i (a i)) : ∀ᶠ i in U, ∀ a, p i a := by
  classical
  filter_upwards [h fun i => Classical.epsilon fun a => ¬p i a] with i hi a
  by_contra ha
  exact Classical.epsilon_spec (p := fun a => ¬p i a) ⟨a, ha⟩ hi

theorem exists_eventually_eq_of_finite2 {I α : Type} (U : Ultrafilter I) (a : I → α) (s : Set α) (hs : s.Finite) (h : ∀ᶠ i in U, a i ∈ s) :
    ∃ c ∈ s, ∀ᶠ i in U, a i = c :=
  (Ultrafilter.eventually_exists_mem_iff hs).mp (h.mono fun i hi => ⟨a i, hi, rfl⟩)

end ArithmeticCore.BogomolovMiyaokaYauTheory
