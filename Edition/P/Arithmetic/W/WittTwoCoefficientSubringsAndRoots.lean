/- Reading edition
Defines the subring of length two Witt vectors with both coefficients in a given subring
and proves inverse and polynomial root membership criteria.
-/

module
public import P.Arithmetic.W.WittTwoDecompositionUnitsAndMaps

@[expose] public section

noncomputable section
namespace ArithmeticCore.FrobeniusProjectiveFiltration.WittTwo
open Polynomial
variable {p : ℕ} [Fact p.Prime] {R S : Type*} [CommRing R] [CommRing S]

omit [Fact p.Prime] in
private theorem witt_carry_mem_subring {O : Subring R} {a b : R} (ha : a ∈ O) (hb : b ∈ O) : signedWittAddCorrection p a b ∈ O :=
  O.neg_mem (O.sum_mem fun _ _ => O.mul_mem (O.mul_mem (O.pow_mem ha _) (O.pow_mem hb _)) (natCast_mem O _))

variable (p) in
def coeffSubring (O : Subring R) : Subring (WittTwo p R) where
  carrier := {u | firstCoeff u ∈ O ∧ secondCoeff u ∈ O}
  mul_mem' := by
    intro u v hu hWitness
    change firstCoeff u ∈ O ∧ secondCoeff u ∈ O at hu
    change firstCoeff v ∈ O ∧ secondCoeff v ∈ O at hWitness
    change firstCoeff (u * v) ∈ O ∧ secondCoeff (u * v) ∈ O
    rw [map_mul, secondCoeff_mul]
    exact ⟨O.mul_mem hu.1 hWitness.1, O.add_mem (O.add_mem (O.mul_mem (O.pow_mem hu.1 _) hWitness.2)
      (O.mul_mem (O.pow_mem hWitness.1 _) hu.2)) (O.mul_mem (natCast_mem O _) (O.mul_mem hu.2 hWitness.2))⟩
  one_mem' := by
    change firstCoeff (1 : WittTwo p R) ∈ O ∧ secondCoeff (1 : WittTwo p R) ∈ O
    rw [map_one, secondCoeff_one]
    exact ⟨O.one_mem, O.zero_mem⟩
  add_mem' := by
    intro u v hu hWitness
    change firstCoeff u ∈ O ∧ secondCoeff u ∈ O at hu
    change firstCoeff v ∈ O ∧ secondCoeff v ∈ O at hWitness
    change firstCoeff (u + v) ∈ O ∧ secondCoeff (u + v) ∈ O
    rw [map_add, secondCoeff_add]
    exact ⟨O.add_mem hu.1 hWitness.1, O.add_mem (O.add_mem hu.2 hWitness.2) (witt_carry_mem_subring hu.1 hWitness.1)⟩
  zero_mem' := by
    change firstCoeff (0 : WittTwo p R) ∈ O ∧ secondCoeff (0 : WittTwo p R) ∈ O
    rw [map_zero, secondCoeff_zero]
    exact ⟨O.zero_mem, O.zero_mem⟩
  neg_mem' := by
    intro u hu
    change firstCoeff u ∈ O ∧ secondCoeff u ∈ O at hu
    change firstCoeff (-u) ∈ O ∧ secondCoeff (-u) ∈ O
    rw [map_neg, secondCoeff_neg]
    exact ⟨O.neg_mem hu.1, O.sub_mem (O.neg_mem hu.2) (witt_carry_mem_subring hu.1 (O.neg_mem hu.1))⟩

theorem mem_coeffSubring_iff {O : Subring R} {u : WittTwo p R} :
    u ∈ coeffSubring p O ↔ firstCoeff u ∈ O ∧ secondCoeff u ∈ O := Iff.rfl

omit [Fact p.Prime] in
theorem witt_add_correction_mem {O : Subring R} {a b : R} (ha : a ∈ O) (hb : b ∈ O) : signedWittAddCorrection p a b ∈ O :=
  witt_carry_mem_subring ha hb

theorem teichmuller_mem_coeffSubring {O : Subring R} {a : R} (ha : a ∈ O) : teichmuller2 a ∈ coeffSubring p O := by
  rw [mem_coeffSubring_iff, firstCoeff_teichmuller, secondCoeff_teichmuller]
  exact ⟨ha, O.zero_mem⟩

theorem map_mem_coeffSubring {O : Subring S} {f : R →+* S} (hf : ∀ a, f a ∈ O) (u : WittTwo p R) :
    mapLattice f u ∈ coeffSubring p O := by
  rw [mem_coeffSubring_iff, firstCoeff_map, secondCoeff_map]
  exact ⟨hf _, hf _⟩

private theorem eval_mem_coeffSubring {O : Subring R} {Q : (WittTwo p R)[X]} (hQ : ∀ i, Q.coeff i ∈ coeffSubring p O)
    {y : WittTwo p R} (hy : y ∈ coeffSubring p O) : Q.eval y ∈ coeffSubring p O := by
  rw [eval_eq_sum_range]
  exact Subring.sum_mem _ fun i _ => Subring.mul_mem _ (hQ i) (Subring.pow_mem _ hy _)

variable [CharP R p]

theorem inv_mem_of_firstCoeff_mem {O : Subring R} {u v : WittTwo p R} (hu : u ∈ coeffSubring p O) (h : u * v = 1)
    (hWitness : firstCoeff v ∈ O) : v ∈ coeffSubring p O := by
  have h0 := congrArg firstCoeff h
  rw [map_mul, map_one] at h0
  have h1 := congrArg secondCoeff h
  rw [secondCoeff_mul_charP, secondCoeff_one] at h1
  have hPowBound8 : (firstCoeff u * firstCoeff v) ^ p = 1 := by rw [h0, one_pow]
  have hv1 : secondCoeff v = -(firstCoeff v ^ p * (firstCoeff v ^ p * secondCoeff u)) := by
    linear_combination firstCoeff v ^ p * h1 - secondCoeff v * hPowBound8
  rw [mem_coeffSubring_iff] at hu ⊢
  rw [hv1]
  exact ⟨hWitness, O.neg_mem (O.mul_mem (O.pow_mem hWitness _) (O.mul_mem (O.pow_mem hWitness _) hu.2))⟩

theorem eval_add_verschiebung (Q : (WittTwo p R)[X]) (y : WittTwo p R) (b : R) :
    Q.eval (y + verschiebung2 b) = Q.eval y + verschiebung2 (firstCoeff ((derivative Q).eval y) ^ p * b) := by
  have h2 : (verschiebung2 b : WittTwo p R) ^ 2 = 0 := by rw [sq, verschiebung_mul_verschiebung]
  rw [eval_add_of_sq_eq_zero Q y _ h2, mul_verschiebung]

theorem root_mem_of_derivative_unit {O : Subring R} {Q : (WittTwo p R)[X]} (hQ : ∀ i, Q.coeff i ∈ coeffSubring p O)
    {y : WittTwo p R} (h0 : Q.eval y = 0) (hy : firstCoeff y ∈ O) {c : R} (hc : c ∈ O)
    (h1 : c * firstCoeff ((derivative Q).eval y) = 1) : y ∈ coeffSubring p O := by
  have hRealization := eval_add_verschiebung Q (teichmuller2 (firstCoeff y)) (secondCoeff y)
  rw [teichmuller_add_verschiebung, h0] at hRealization
  have hd : firstCoeff ((derivative Q).eval (teichmuller2 (firstCoeff y))) = firstCoeff ((derivative Q).eval y) := by
    rw [← eval₂_at_apply, ← eval₂_at_apply, firstCoeff_teichmuller]
  rw [hd] at hRealization
  have he := congrArg secondCoeff hRealization
  rw [secondCoeff_zero, secondCoeff_add_verschiebung] at he
  have hE := (mem_coeffSubring_iff.1 (eval_mem_coeffSubring hQ (teichmuller_mem_coeffSubring (p := p) hy))).2
  have hPowBound8 : (c * firstCoeff ((derivative Q).eval y)) ^ p = 1 := by rw [h1, one_pow]
  have hy1 : secondCoeff y = -(c ^ p * secondCoeff (Q.eval (teichmuller2 (firstCoeff y)))) := by
    linear_combination (-c ^ p) * he - secondCoeff y * hPowBound8
  refine mem_coeffSubring_iff.2 ⟨hy, ?_⟩
  rw [hy1]
  exact O.neg_mem (O.mul_mem (O.pow_mem hc _) hE)

end ArithmeticCore.FrobeniusProjectiveFiltration.WittTwo
