/- Reading edition
Decomposes length two Witt vectors into Teichmüller and Verschiebung terms, establishes
the unit criterion in characteristic p, and proves functoriality of coefficientwise maps.
-/

module
public import P.Arithmetic.L.LengthTwoWittVectorArithmetic

@[expose] public section

noncomputable section
namespace ArithmeticCore.FrobeniusProjectiveFiltration.WittTwo
variable {p : ℕ} [Fact p.Prime] {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

@[simp] theorem verschiebung_zero : (verschiebung2 0 : WittTwo p R) = 0 :=
  ext_coeffs (by simp) (by simp)

theorem verschiebung_add (a b : R) : (verschiebung2 (a + b) : WittTwo p R) = verschiebung2 a + verschiebung2 b :=
  ext_coeffs (by simp) (by rw [secondCoeff_add]; simp)

theorem verschiebung_neg (a : R) : (verschiebung2 (-a) : WittTwo p R) = -verschiebung2 a := by
  rw [eq_neg_iff_add_eq_zero, ← verschiebung_add, neg_add_cancel, verschiebung_zero]

theorem verschiebung_eq_zero_iff {a : R} : (verschiebung2 a : WittTwo p R) = 0 ↔ a = 0 :=
  ⟨fun h => by simpa using congrArg secondCoeff h, fun h => h ▸ verschiebung_zero⟩

theorem secondCoeff_add_verschiebung (u : WittTwo p R) (a : R) : secondCoeff (u + verschiebung2 a) = secondCoeff u + a := by
  rw [secondCoeff_add]; simp

theorem secondCoeff_neg (u : WittTwo p R) :
    secondCoeff (-u) = -secondCoeff u - signedWittAddCorrection p (firstCoeff u) (-firstCoeff u) := by
  have h := secondCoeff_add u (-u)
  rw [add_neg_cancel, secondCoeff_zero, map_neg] at h
  linear_combination -h

theorem eq_verschiebung_of_firstCoeff_zero {u : WittTwo p R} (h : firstCoeff u = 0) : u = verschiebung2 (secondCoeff u) :=
  ext_coeffs (by simp [h]) (by simp)

theorem teichmuller_add_verschiebung (u : WittTwo p R) : teichmuller2 (firstCoeff u) + verschiebung2 (secondCoeff u) = u :=
  ext_coeffs (by simp) (by rw [secondCoeff_add_verschiebung]; simp)

@[simp] theorem teichmuller_one : (teichmuller2 1 : WittTwo p R) = 1 :=
  ext_coeffs (by simp) (by simp)

theorem teichmuller_mul (a b : R) : (teichmuller2 (a * b) : WittTwo p R) = teichmuller2 a * teichmuller2 b :=
  ext_coeffs (by simp) (by rw [secondCoeff_mul]; simp)

theorem teichmuller_pow (a : R) (n : ℕ) : (teichmuller2 (a ^ n) : WittTwo p R) = teichmuller2 a ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, teichmuller_mul, ih, pow_succ]

theorem eq_teichmuller_of_secondCoeff_zero {u : WittTwo p R} (h : secondCoeff u = 0) : u = teichmuller2 (firstCoeff u) :=
  ext_coeffs (by simp) (by simp [h])

theorem trunc_surjective : Function.Surjective (trunc : WittVector p R → WittTwo p R) :=
  WittVector.truncate_surjective p 2 R

section CharP
variable [CharP R p]

theorem mul_verschiebung (u : WittTwo p R) (a : R) : u * verschiebung2 a = verschiebung2 (firstCoeff u ^ p * a) :=
  ext_coeffs (by simp) (by simp [secondCoeff_mul_charP, zero_pow (Fact.out : p.Prime).ne_zero])

theorem verschiebung_mul_verschiebung (a b : R) : (verschiebung2 a * verschiebung2 b : WittTwo p R) = 0 := by
  rw [mul_verschiebung]; simp [zero_pow (Fact.out : p.Prime).ne_zero]

private theorem one_add_mul_one_sub_verschiebung (c : R) :
    (1 + verschiebung2 c : WittTwo p R) * (1 - verschiebung2 c) = 1 := by
  calc (1 + verschiebung2 c : WittTwo p R) * (1 - verschiebung2 c) = 1 - verschiebung2 c * verschiebung2 c := by ring
    _ = 1 := by rw [verschiebung_mul_verschiebung, sub_zero]

theorem is_unit_iff_first_coeff_is_unit {u : WittTwo p R} : IsUnit u ↔ IsUnit (firstCoeff u) := by
  refine ⟨fun h => h.map firstCoeff, fun h => ?_⟩
  obtain ⟨b, hb⟩ : ∃ b, firstCoeff u * b = 1 := ⟨_, h.mul_val_inv⟩
  have h0 : firstCoeff (u * teichmuller2 b) = 1 := by simp [hb]
  have key : IsUnit (u * teichmuller2 b) := by
    rw [← teichmuller_add_verschiebung (u * teichmuller2 b), h0, teichmuller_one]
    exact IsUnit.of_mul_eq_one _ (one_add_mul_one_sub_verschiebung _)
  exact isUnit_of_mul_isUnit_left key

end CharP

def mapLattice (f : R →+* S) : WittTwo p R →+* WittTwo p S where
  toFun u := ofCoeffs (f (firstCoeff u)) (f (secondCoeff u))
  map_one' := by exact ext_coeffs (by simp) (by simp)
  map_mul' := by exact fun x y => ext_coeffs (by simp) (by simp [secondCoeff_mul])
  map_zero' := by exact ext_coeffs (by simp) (by simp)
  map_add' := by exact fun x y => ext_coeffs (by simp) (by simp [secondCoeff_add, map_wittCarry])

@[simp] theorem firstCoeff_map (f : R →+* S) (u : WittTwo p R) : firstCoeff (mapLattice f u) = f (firstCoeff u) :=
  firstCoeff_ofPair _ _

@[simp] theorem secondCoeff_map (f : R →+* S) (u : WittTwo p R) : secondCoeff (mapLattice f u) = f (secondCoeff u) :=
  secondCoeff_ofPair _ _

@[simp] theorem map_teichmuller2 (f : R →+* S) (a : R) : mapLattice f (teichmuller2 a : WittTwo p R) = teichmuller2 (f a) :=
  ext_coeffs (by simp) (by simp)

@[simp] theorem map_verschiebung (f : R →+* S) (a : R) : mapLattice f (verschiebung2 a : WittTwo p R) = verschiebung2 (f a) :=
  ext_coeffs (by simp) (by simp)

theorem map_trunc (f : R →+* S) (w : WittVector p R) : mapLattice f (trunc w) = trunc (WittVector.map f w) :=
  ext_coeffs (by simp) (by simp)

theorem map_comp_map (g : S →+* T) (f : R →+* S) :
    (mapLattice g : WittTwo p S →+* WittTwo p T).comp (mapLattice f) = mapLattice (g.comp f) :=
  RingHom.ext fun u => ext_coeffs (by simp) (by simp)

theorem firstCoeff_comp_map (f : R →+* S) :
    (firstCoeff : WittTwo p S →+* S).comp (mapLattice f) = f.comp firstCoeff :=
  RingHom.ext fun u => by simp

end ArithmeticCore.FrobeniusProjectiveFiltration.WittTwo
