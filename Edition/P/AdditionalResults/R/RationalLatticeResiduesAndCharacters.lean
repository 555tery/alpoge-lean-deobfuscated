/- Reading edition
Proves integrality of lattice pairings, constructs representatives modulo the lattice for
points of bounded denominator, and establishes integer power identities for characters.
-/

import P.AdditionalResults.R.RationalThetaAxiomsAndCoords

namespace Torsion5.LatticeResidues

open Matrix MvPolynomial Transcendence.K
variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {r m : ℕ} {e : ℚ → k} {θ : RatCharSpace n → k}
  {a b c l : RatCharSpace n}

omit [Fintype n] [DecidableEq n] in
theorem mem_hom_iff_intertwines : a ∈ intLattice n ↔ (∀ i, ∃ z : ℤ, a.1 i = z) ∧ ∀ i, ∃ z : ℤ, a.2 i = z := by
  simp [intLattice, AddSubgroup.mem_prod, AddSubgroup.mem_pi, AddSubgroup.mem_zmultiples_iff, eq_comm]

omit [DecidableEq n] in
theorem dot_product_integral_of_integral {u v : n → ℚ} (hu : ∀ i, ∃ z : ℤ, u i = z) (hWitness : ∀ i, ∃ z : ℤ, v i = z) :
    ∃ z : ℤ, u ⬝ᵥ v = z := by
  choose s hs using hu
  choose t ht using hWitness
  exact ⟨∑ i, s i * t i, by simp [dotProduct, hs, ht]⟩

omit [DecidableEq n] in
theorem symplectic_pairing_integral (ha : a ∈ intLattice n) (hb : b ∈ intLattice n) : ∃ z : ℤ, hyPolar a b = z := by
  obtain ⟨s, hs⟩ := dot_product_integral_of_integral (mem_hom_iff_intertwines.1 ha).1 (mem_hom_iff_intertwines.1 hb).2
  obtain ⟨t, ht⟩ := dot_product_integral_of_integral (mem_hom_iff_intertwines.1 ha).2 (mem_hom_iff_intertwines.1 hb).1
  exact ⟨s - t, by rw [hyPolar, hs, ht, Int.cast_sub]⟩

omit [Fintype n] [DecidableEq n] in
theorem up {M N : ℕ} (h : M ∣ N) (ha : M • a ∈ intLattice n) : N • a ∈ intLattice n := by
  obtain ⟨c, rfl⟩ := h
  rw [mul_comm, mul_smul]
  exact nsmul_mem ha c

omit [Fintype n] [DecidableEq n] in
theorem nsmul_torsion_rep_mem (hm : m ≠ 0) (b : LayeredIndex n m) : m • hpq2 b ∈ intLattice n := by
  have : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm
  exact mem_hom_iff_intertwines.2 ⟨fun i => ⟨b.1 i, by simp [hpq2]; field_simp⟩, fun i => ⟨b.2 i, by simp [hpq2]; field_simp⟩⟩

omit [Fintype n] [DecidableEq n] in
theorem exists_residue_mod_lattice (hm : m ≠ 0) (h : m • c ∈ intLattice n) : ∃ b : LayeredIndex n m, c - hpq2 b ∈ intLattice n := by
  have m0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm
  have : ∀ x : ℚ, (∃ z : ℤ, m • x = z) → ∃ y : Fin m, ∃ z : ℤ, x - y / m = z := by
    rintro x ⟨z, hz⟩
    obtain ⟨y, hy⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg z (Int.natCast_ne_zero.2 hm))
    have := Int.emod_lt_of_pos z (Int.natCast_pos.2 (Nat.pos_of_ne_zero hm))
    refine ⟨⟨y, by omega⟩, z / m, ?_⟩
    have e := Int.emod_add_mul_ediv z m
    rw [hy] at e
    have e' : (y : ℚ) + m * (z / m : ℤ) = z := by exact_mod_cast e
    rw [nsmul_eq_mul] at hz
    field_simp
    linear_combination hz - e'
  choose s hs using fun i => this _ ((mem_hom_iff_intertwines.1 h).1 i)
  choose t ht using fun i => this _ ((mem_hom_iff_intertwines.1 h).2 i)
  exact ⟨(s, t), mem_hom_iff_intertwines.2 ⟨hs, ht⟩⟩

theorem character_int_mul_and_ne_zero (h : AbstractTheta r e θ) (z : ℤ) (s : ℚ) : e (z * s) = e s ^ z ∧ e s ≠ 0 := by
  have e0 : e 0 = 1 := by
    have := h.add 1 0
    rw [add_zero, h.one] at this
    linear_combination this
  let ε : Multiplicative ℚ →* k := ⟨⟨fun x => e x.toAdd, e0⟩, fun x y => h.add _ _⟩
  exact ⟨by simpa [ε] using map_zpow ε (.ofAdd s) z,
    left_ne_zero_of_mul_eq_one ((h.add s (-s)).symm.trans (by rw [add_neg_cancel, e0]))⟩

end Torsion5.LatticeResidues
