/- Reading edition
Defines coordinates and basic constructors for length-two Witt vectors and derives
explicit addition and multiplication formulas using ghost components and polynomial lifts.
-/

module
public import Mathlib

@[expose] public section

noncomputable section
namespace ArithmeticCore.FrobeniusProjectiveFiltration

abbrev WittTwo (p : ℕ) (R : Type*) : Type _ := TruncatedWittVector p 2 R

def signedWittAddCorrection (p : ℕ) {R : Type*} [CommRing R] (a b : R) : R :=
  -∑ i ∈ Finset.Ioo 0 p, a ^ i * b ^ (p - i) * ((p.choose i / p : ℕ) : R)

section Carry
variable {p : ℕ} {R S : Type*} [CommRing R] [CommRing S]

theorem mul_wittCarry_eq [Fact p.Prime] (a b : R) : (p : R) * signedWittAddCorrection p a b = a ^ p + b ^ p - (a + b) ^ p := by
  rw [add_pow_prime_eq' (Fact.out : p.Prime) a b, signedWittAddCorrection]
  ring

theorem map_wittCarry (f : R →+* S) (a b : R) : f (signedWittAddCorrection p a b) = signedWittAddCorrection p (f a) (f b) := by
  simp [signedWittAddCorrection, map_sum]

theorem wittCarry_comm (a b : R) : signedWittAddCorrection p a b = signedWittAddCorrection p b a := by
  unfold signedWittAddCorrection
  congr 1
  refine Finset.sum_nbij' (fun i => p - i) (fun i => p - i) ?_ ?_ ?_ ?_ ?_ <;>
    intro i hi <;> simp only [Finset.mem_Ioo] at hi ⊢
  · omega
  · omega
  · omega
  · omega
  · rw [Nat.sub_sub_self hi.2.le, Nat.choose_symm hi.2.le]
    ring

@[simp] theorem wittCarry_zero_left (a : R) : signedWittAddCorrection p 0 a = 0 := by
  rw [signedWittAddCorrection, Finset.sum_eq_zero, neg_zero]
  intro i hi
  rw [Finset.mem_Ioo] at hi
  rw [zero_pow hi.1.ne', zero_mul, zero_mul]

@[simp] theorem wittCarry_zero_right (a : R) : signedWittAddCorrection p a 0 = 0 := by
  rw [signedWittAddCorrection, Finset.sum_eq_zero, neg_zero]
  intro i hi
  rw [Finset.mem_Ioo] at hi
  rw [zero_pow (Nat.sub_pos_of_lt hi.2).ne', mul_zero, zero_mul]

end Carry

namespace WittTwo
variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]

def ofCoeffs (a b : R) : WittTwo p R := TruncatedWittVector.mk p ![a, b]

def trunc : WittVector p R →+* WittTwo p R := WittVector.truncate 2

def firstCoeff : WittTwo p R →+* R where
  toFun u := u.coeff 0
  map_one' := by
    show (1 : WittTwo p R).coeff 0 = 1
    rw [← map_one (WittVector.truncate (p := p) (R := R) 2), WittVector.coeff_truncate]
    simp
  map_mul' u v := by
    obtain ⟨x, rfl⟩ := WittVector.truncate_surjective p 2 R u
    obtain ⟨y, rfl⟩ := WittVector.truncate_surjective p 2 R v
    show (WittVector.truncate 2 x * WittVector.truncate 2 y).coeff 0 = _
    rw [← map_mul, WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.coeff_truncate]
    simpa using WittVector.mul_coeff_zero x y
  map_zero' := TruncatedWittVector.coeff_zero p 2 R 0
  map_add' u v := by
    obtain ⟨x, rfl⟩ := WittVector.truncate_surjective p 2 R u
    obtain ⟨y, rfl⟩ := WittVector.truncate_surjective p 2 R v
    show (WittVector.truncate 2 x + WittVector.truncate 2 y).coeff 0 = _
    rw [← map_add, WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.coeff_truncate]
    simpa using WittVector.add_coeff_zero x y

def secondCoeff (u : WittTwo p R) : R := u.coeff 1

def verschiebung2 (a : R) : WittTwo p R := ofCoeffs 0 a

def teichmuller2 (a : R) : WittTwo p R := ofCoeffs a 0

private theorem firstCoeff_eq_coeff_zero (u : WittTwo p R) : firstCoeff u = u.coeff 0 := rfl

@[simp] theorem firstCoeff_ofPair (a b : R) : firstCoeff (ofCoeffs a b : WittTwo p R) = a := by
  rw [firstCoeff_eq_coeff_zero, ofCoeffs, TruncatedWittVector.coeff_mk]
  rfl

omit [Fact p.Prime] [CommRing R] in
@[simp] theorem secondCoeff_ofPair (a b : R) : secondCoeff (ofCoeffs a b : WittTwo p R) = b := by
  rw [secondCoeff, ofCoeffs, TruncatedWittVector.coeff_mk]
  rfl

@[simp] theorem firstCoeff_verschiebung (a : R) : firstCoeff (verschiebung2 a : WittTwo p R) = 0 := firstCoeff_ofPair _ _

omit [Fact p.Prime] in
@[simp] theorem secondCoeff_verschiebung (a : R) : secondCoeff (verschiebung2 a : WittTwo p R) = a := secondCoeff_ofPair _ _

@[simp] theorem firstCoeff_teichmuller (a : R) : firstCoeff (teichmuller2 a : WittTwo p R) = a := firstCoeff_ofPair _ _

omit [Fact p.Prime] in
@[simp] theorem secondCoeff_teichmuller (a : R) : secondCoeff (teichmuller2 a : WittTwo p R) = 0 := secondCoeff_ofPair _ _

@[simp] theorem firstCoeff_trunc (w : WittVector p R) : firstCoeff (trunc w) = w.coeff 0 := by
  rw [firstCoeff_eq_coeff_zero, trunc, WittVector.coeff_truncate]
  rfl

@[simp] theorem secondCoeff_trunc (w : WittVector p R) : secondCoeff (trunc w) = w.coeff 1 := by
  rw [secondCoeff, trunc, WittVector.coeff_truncate]
  rfl

theorem ext_coeffs {u v : WittTwo p R} (h₀ : firstCoeff u = firstCoeff v) (h₁ : secondCoeff u = secondCoeff v) : u = v := by
  rw [firstCoeff_eq_coeff_zero, firstCoeff_eq_coeff_zero] at h₀
  ext i
  fin_cases i
  exacts [h₀, h₁]

@[simp] theorem secondCoeff_zero : secondCoeff (0 : WittTwo p R) = 0 :=
  TruncatedWittVector.coeff_zero p 2 R 1

@[simp] theorem secondCoeff_one : secondCoeff (1 : WittTwo p R) = 0 := by
  rw [← map_one (trunc (p := p) (R := R)), secondCoeff_trunc]
  exact WittVector.one_coeff_eq_of_pos (p := p) (R := R) 1 one_pos

private theorem ghostComponent_one_eq {A : Type*} [CommRing A] (w : WittVector p A) :
    WittVector.ghostComponent 1 w = p * w.coeff 1 + w.coeff 0 ^ p := by
  simp [WittVector.ghostComponent_apply, wittPolynomial_one]

private theorem add_coeff_one_of_charZero {A : Type*} [CommRing A] [IsDomain A] [CharZero A]
    (x y : WittVector p A) : (x + y).coeff 1 = x.coeff 1 + y.coeff 1 + signedWittAddCorrection p (x.coeff 0) (y.coeff 0) := by
  have hp : (p : A) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  apply mul_left_cancel₀ hp
  have h := map_add (WittVector.ghostComponent 1) x y
  rw [ghostComponent_one_eq, ghostComponent_one_eq, ghostComponent_one_eq, WittVector.add_coeff_zero] at h
  rw [mul_add, mul_wittCarry_eq]
  linear_combination h

private theorem mul_coeff_one_of_charZero {A : Type*} [CommRing A] [IsDomain A] [CharZero A]
    (x y : WittVector p A) : (x * y).coeff 1 =
      x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 + p * (x.coeff 1 * y.coeff 1) := by
  have hp : (p : A) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  apply mul_left_cancel₀ hp
  have h := map_mul (WittVector.ghostComponent 1) x y
  rw [ghostComponent_one_eq, ghostComponent_one_eq, ghostComponent_one_eq, WittVector.mul_coeff_zero] at h
  linear_combination h

private theorem exists_common_polynomial_lift (x y : WittVector p R) :
    ∃ (f : MvPolynomial (Fin 2 × ℕ) ℤ →+* R) (x' y' : WittVector p (MvPolynomial (Fin 2 × ℕ) ℤ)),
      WittVector.map f x' = x ∧ WittVector.map f y' = y := by
  refine ⟨MvPolynomial.eval₂Hom (Int.castRingHom R) fun q => (![x, y] q.1).coeff q.2,
    WittVector.mk p fun n => MvPolynomial.X (0, n), WittVector.mk p fun n => MvPolynomial.X (1, n), ?_, ?_⟩ <;>
  · ext n
    simp [WittVector.map_coeff]

private theorem witt_add_coeff_one2 (x y : WittVector p R) :
    (x + y).coeff 1 = x.coeff 1 + y.coeff 1 + signedWittAddCorrection p (x.coeff 0) (y.coeff 0) := by
  obtain ⟨f, x, y, rfl, rfl⟩ := exists_common_polynomial_lift x y
  rw [← map_add (WittVector.map f) x y, WittVector.map_coeff, add_coeff_one_of_charZero]
  simp only [WittVector.map_coeff, map_add, map_wittCarry]

private theorem witt_mul_coeff_one2 (x y : WittVector p R) : (x * y).coeff 1 =
    x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 + p * (x.coeff 1 * y.coeff 1) := by
  obtain ⟨f, x, y, rfl, rfl⟩ := exists_common_polynomial_lift x y
  rw [← map_mul (WittVector.map f) x y, WittVector.map_coeff, mul_coeff_one_of_charZero]
  simp only [WittVector.map_coeff, map_add, map_mul, map_pow, map_natCast]

theorem secondCoeff_add (u v : WittTwo p R) :
    secondCoeff (u + v) = secondCoeff u + secondCoeff v + signedWittAddCorrection p (firstCoeff u) (firstCoeff v) := by
  obtain ⟨x, rfl⟩ : ∃ x, trunc x = u := WittVector.truncate_surjective p 2 R u
  obtain ⟨y, rfl⟩ : ∃ y, trunc y = v := WittVector.truncate_surjective p 2 R v
  rw [← map_add]
  simp only [secondCoeff_trunc, firstCoeff_trunc, witt_add_coeff_one2]

theorem secondCoeff_mul (u v : WittTwo p R) : secondCoeff (u * v) =
    firstCoeff u ^ p * secondCoeff v + firstCoeff v ^ p * secondCoeff u + p * (secondCoeff u * secondCoeff v) := by
  obtain ⟨x, rfl⟩ : ∃ x, trunc x = u := WittVector.truncate_surjective p 2 R u
  obtain ⟨y, rfl⟩ : ∃ y, trunc y = v := WittVector.truncate_surjective p 2 R v
  rw [← map_mul]
  simp only [secondCoeff_trunc, firstCoeff_trunc, witt_mul_coeff_one2]

theorem secondCoeff_mul_charP [CharP R p] (u v : WittTwo p R) :
    secondCoeff (u * v) = firstCoeff u ^ p * secondCoeff v + firstCoeff v ^ p * secondCoeff u := by
  simp [secondCoeff_mul]

end WittTwo
end ArithmeticCore.FrobeniusProjectiveFiltration
