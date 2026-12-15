/- Reading edition
Derives addition, multiplication and odd-prime negation formulas for the second Witt
coordinate and proves the addition correction polynomial is homogeneous of degree p.
-/

import P.Arithmetic.E.ExplicitAbcWittFormDefinitions

noncomputable section
namespace ArithmeticCore.Flat.ExplicitAbc
open MvPolynomial
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

namespace SecondWittCoordinateFormulas

variable (p : ℕ) [hp : Fact p.Prime]

def wittAddCarryInt : MvPolynomial (Fin 2) ℤ :=
  aeval (fun v : Fin 2 × ℕ => if v.2 = 0 then X v.1 else 0) (WittVector.wittAdd p 1)

omit hp in
theorem bind_wittPolynomial_one {σ : Type} (f : ℕ → MvPolynomial σ ℤ) :
    bind₁ f (wittPolynomial p ℤ 1) = C (p : ℤ) * f 1 + f 0 ^ p := by
  simp [wittPolynomial_one]

theorem C_prime_ne_zero {σ : Type} : (C (p : ℤ) : MvPolynomial σ ℤ) ≠ 0 := by
  simpa using hp.out.ne_zero

theorem prime_mul_wittAdd_one : C (p : ℤ) * WittVector.wittAdd p 1 =
    C (p : ℤ) * (X (0, 1) + X (1, 1)) + X (0, 0) ^ p + X (1, 0) ^ p - (X (0, 0) + X (1, 0)) ^ p := by
  have h := _root_.wittStructureInt_prop p (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) 1
  rw [bind_wittPolynomial_one] at h
  simp only [map_add, bind₁_X_right, wittPolynomial_one, map_mul, map_pow, rename_C, rename_X] at h
  have h0 : wittStructureInt p (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) 0 = X (0, 0) + X (1, 0) :=
    WittVector.wittAdd_zero p
  rw [h0] at h
  rw [WittVector.wittAdd]
  linear_combination h

theorem prime_mul_wittAddCarryInt : C (p : ℤ) * wittAddCarryInt p = X 0 ^ p + X 1 ^ p - (X 0 + X 1) ^ p := by
  have h := congrArg (aeval (fun v : Fin 2 × ℕ => if v.2 = 0 then (X v.1 : MvPolynomial (Fin 2) ℤ) else 0))
    (prime_mul_wittAdd_one p)
  simpa [wittAddCarryInt] using h

theorem wittAdd_one_eq_add_carry : WittVector.wittAdd p 1 = X (0, 1) + X (1, 1) + rename (fun i => (i, 0)) (wittAddCarryInt p) := by
  apply mul_left_cancel₀ (C_prime_ne_zero p)
  have h := congrArg (rename fun i : Fin 2 => (i, 0)) (prime_mul_wittAddCarryInt p)
  simp only [map_mul, map_sub, map_add, map_pow, rename_C, rename_X] at h
  linear_combination prime_mul_wittAdd_one p - h

theorem wittMul_one_eq2 : WittVector.wittMul p 1 =
    C (p : ℤ) * X (0, 1) * X (1, 1) + X (0, 1) * X (1, 0) ^ p + X (1, 1) * X (0, 0) ^ p := by
  apply mul_left_cancel₀ (C_prime_ne_zero p)
  have h := _root_.wittStructureInt_prop p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) 1
  rw [bind_wittPolynomial_one] at h
  simp only [map_mul, bind₁_X_right, wittPolynomial_one, map_add, map_pow, rename_C, rename_X] at h
  have h0 : wittStructureInt p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) 0 = X (0, 0) * X (1, 0) :=
    WittVector.wittMul_zero p
  rw [h0] at h
  rw [WittVector.wittMul]
  linear_combination h

theorem wittNeg_one_of_ne_two (hp2 : p ≠ 2) : WittVector.wittNeg p 1 = -X (0, 1) := by
  apply mul_left_cancel₀ (C_prime_ne_zero p)
  have h := _root_.wittStructureInt_prop p (-X 0 : MvPolynomial (Fin 1) ℤ) 1
  rw [bind_wittPolynomial_one] at h
  simp only [map_neg, bind₁_X_right, wittPolynomial_one, map_add, map_mul, map_pow, rename_C, rename_X] at h
  have h0 : wittStructureInt p (-X 0 : MvPolynomial (Fin 1) ℤ) 0 = -X (0, 0) :=
    WittVector.wittNeg_zero p
  rw [h0, (hp.out.odd_of_ne_two hp2).neg_pow] at h
  rw [WittVector.wittNeg]
  linear_combination h

variable {p}

theorem add_coeff_one_eq_add_carry {S : Type} [CommRing S] (x y : WittVector p S) :
    (x + y).coeff 1 = x.coeff 1 + y.coeff 1 + aeval ![x.coeff 0, y.coeff 0] (wittAddCarryInt p) := by
  rw [WittVector.add_coeff, wittAdd_one_eq_add_carry]
  simp only [WittVector.peval, map_add, aeval_X, aeval_rename]
  have hWitness : (Function.uncurry ![x.coeff, y.coeff] ∘ fun i : Fin 2 => (i, 0)) = ![x.coeff 0, y.coeff 0] := by
    funext i
    fin_cases i <;> rfl
  rw [hWitness]
  rfl

theorem mul_coeff_one_eq {S : Type} [CommRing S] (x y : WittVector p S) :
    (x * y).coeff 1 = p * x.coeff 1 * y.coeff 1 + x.coeff 1 * y.coeff 0 ^ p + y.coeff 1 * x.coeff 0 ^ p := by
  rw [WittVector.mul_coeff, wittMul_one_eq2]
  simp [WittVector.peval]

theorem neg_coeff_one_of_ne_two (hp2 : p ≠ 2) {S : Type} [CommRing S] (x : WittVector p S) : (-x).coeff 1 = -x.coeff 1 := by
  rw [WittVector.neg_coeff, wittNeg_one_of_ne_two p hp2]
  simp [WittVector.peval]

theorem aeval_carry_eq_aeval_int_carry {S : Type} [CommRing S] [Algebra (PrimeFieldClosure p) S] (a b : S) :
    aeval ![a, b] (teichmullerSumCoeffOne p) = aeval ![a, b] (wittAddCarryInt p) := by
  have h := WittVector.map_coeff (p := p) (aeval ![a, b] : MvPolynomial (Fin 2) (PrimeFieldClosure p) →ₐ[PrimeFieldClosure p] S).toRingHom
    (WittVector.teichmuller p (X 0) + WittVector.teichmuller p (X 1)) 1
  rw [map_add, WittVector.map_teichmuller, WittVector.map_teichmuller, add_coeff_one_eq_add_carry] at h
  simp [WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_pos, teichmullerSumCoeffOne] at h ⊢
  exact h.symm

theorem carry_eq_map_int_carry : teichmullerSumCoeffOne p = map (algebraMap ℤ (PrimeFieldClosure p)) (wittAddCarryInt p) := by
  have h := aeval_carry_eq_aeval_int_carry (p := p) (S := MvPolynomial (Fin 2) (PrimeFieldClosure p)) (X 0) (X 1)
  have hX : (![X 0, X 1] : Fin 2 → MvPolynomial (Fin 2) (PrimeFieldClosure p)) = X := by
    funext i
    fin_cases i <;> rfl
  rw [hX, aeval_X_left_apply, ← aeval_map_algebraMap (A := PrimeFieldClosure p), aeval_X_left_apply] at h
  exact h

variable (p) in
theorem wittAddCarryInt_homogeneous : (wittAddCarryInt p).IsHomogeneous p := by
  have hx : ∀ i : Fin 2, (X i ^ p : MvPolynomial (Fin 2) ℤ).IsHomogeneous p := fun i => by
    simpa using (isHomogeneous_X ℤ i).pow p
  have h1 : (X 0 + X 1 : MvPolynomial (Fin 2) ℤ).IsHomogeneous 1 := (isHomogeneous_X ℤ 0).add (isHomogeneous_X ℤ 1)
  have h2 := h1.pow p
  rw [one_mul] at h2
  have hR : (X 0 ^ p + X 1 ^ p - (X 0 + X 1) ^ p : MvPolynomial (Fin 2) ℤ).IsHomogeneous p :=
    ((hx 0).add (hx 1)).sub h2
  rw [← prime_mul_wittAddCarryInt] at hR
  intro d hd
  apply hR
  rw [coeff_C_mul]
  exact mul_ne_zero (by exact_mod_cast hp.out.ne_zero) hd

end SecondWittCoordinateFormulas

theorem second_witt_coordinate_formulas : SecondWittCoordinateFormulas := by
  intro p hp hp2
  refine ⟨?_, fun S _ _ x y => ⟨?_, ?_, SecondWittCoordinateFormulas.neg_coeff_one_of_ne_two hp2 x⟩⟩
  · rw [SecondWittCoordinateFormulas.carry_eq_map_int_carry]
    exact (SecondWittCoordinateFormulas.wittAddCarryInt_homogeneous p).map _
  · rw [SecondWittCoordinateFormulas.add_coeff_one_eq_add_carry, SecondWittCoordinateFormulas.aeval_carry_eq_aeval_int_carry]
  · have hS : ((p : ℕ) : S) = 0 := by
      rw [← map_natCast (algebraMap (PrimeFieldClosure p) S), ← map_natCast (algebraMap (ZMod p) (PrimeFieldClosure p)), ZMod.natCast_self,
        map_zero, map_zero]
    rw [SecondWittCoordinateFormulas.mul_coeff_one_eq, hS]
    ring

end ArithmeticCore.Flat.ExplicitAbc
