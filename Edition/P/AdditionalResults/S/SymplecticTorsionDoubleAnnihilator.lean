/- Reading edition
Proves skew-symmetry of the rational symplectic pairing and a double annihilator criterion
for membership in a subgroup containing the integral lattice.
-/

import P.AdditionalResults.I.IntegralSymplecticDualityCriterion
import P.AdditionalResults.E.EtaleIdentityChartsAndDimension

namespace BoundedRepresentation

open AbelianVarietyArithmetic flagWeightsSatisfy Transcendence.K Matrix
variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {M : ComplexSubfield} [NumberField M]
  {E : ℚ → AlgNumbers} {θ : RatCharSpace n → AlgNumbers} {Φ : absoluteGaloisGroup M →* AddMonoid.End (RatCharSpace n ⧸ flagWeightsSatisfy.intLattice n)} {θ' : RatCharSpace n' → AlgNumbers}
  {Φ' : absoluteGaloisGroup M →* AddMonoid.End (RatCharSpace n' ⧸ flagWeightsSatisfy.intLattice n')} {e : AlgNumbers →+* ℂ} {Ω : Matrix n n ℂ} {Ω' : Matrix n' n' ℂ}
  {c c' : ℂ}

omit [DecidableEq n] in
theorem ratSymp_skew (a b : RatCharSpace n) : hyPolar a b = -hyPolar b a := by simp [hyPolar, dotProduct_comm]

theorem mem_of_torsion_double_annihilator {l : ℕ} (relativeMass : l ≠ 0) {Q : AddSubgroup (RatCharSpace n)} (h : flagWeightsSatisfy.intLattice n ≤ Q) {x : RatCharSpace n}
    (hx : l • x ∈ flagWeightsSatisfy.intLattice n) (k : ∀ b ∈ flagWeightsSatisfy.intLattice n, (∀ y ∈ Q, l • y ∈ flagWeightsSatisfy.intLattice n → ∃ z : ℤ, hyPolar b y = z) →
      ∃ z : ℤ, hyPolar x b = z) : x ∈ Q := by
  by_contra c
  obtain ⟨χ, hχ⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero
    (mt (QuotientAddGroup.eq_zero_iff x).1 c)
  let f : RatCharSpace n →+ AddCircle (1 : ℚ) := AddMonoidHom.comp χ (QuotientAddGroup.mk' Q)
  choose s hs using fun i => QuotientAddGroup.mk_surjective (f (Pi.single i (l : ℚ)⁻¹, 0))
  choose t ht using fun i => QuotientAddGroup.mk_surjective (f (0, Pi.single i (l : ℚ)⁻¹))
  have l1 : (l : ℚ) ≠ 0 := Nat.cast_ne_zero.2 relativeMass
  have key : ∀ y : RatCharSpace n, l • y ∈ flagWeightsSatisfy.intLattice n → (f y = 0 ↔ ∃ z : ℤ, hyPolar y (-(l • t), l • s) = z) := fun y hy => by
    obtain ⟨h1, h2⟩ := LatticeResidues.mem_hom_iff_intertwines.1 hy
    choose u hu using h1
    choose v hWitness using h2
    replace hu : ∀ i, l * y.1 i = u i := fun i => (nsmul_eq_mul _ _).symm.trans (hu i)
    replace hWitness : ∀ i, l * y.2 i = v i := fun i => (nsmul_eq_mul _ _).symm.trans (hWitness i)
    have e : y = ∑ i, u i • ((Pi.single i (l : ℚ)⁻¹, 0) : RatCharSpace n) +
        ∑ i, v i • ((0, Pi.single i (l : ℚ)⁻¹) : RatCharSpace n) := by
      ext i <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply, ← hu, ← hWitness] <;>
        field_simp
    have e' : hyPolar y (-(l • t), l • s) = ∑ i, u i • s i + ∑ i, v i • t i := by
      simp [hyPolar, dotProduct, ← hu, ← hWitness, mul_assoc, mul_left_comm]
    have : f y = (hyPolar y (-(l • t), l • s) : ℚ) := by
      rw [e']
      conv_lhs => rw [e]
      simp only [map_add, map_sum, map_zsmul, ← hs, ← ht]
      simp only [← QuotientAddGroup.mk'_apply, map_add, map_sum, map_zsmul]
    rw [this, AddCircle.coe_eq_zero_iff]
    simp [eq_comm]
  have q : ∀ y ∈ Q, l • y ∈ flagWeightsSatisfy.intLattice n → ∃ z : ℤ, hyPolar (-(l • t), l • s) y = z := fun y a b =>
    ((key y b).1 ((congrArg χ ((QuotientAddGroup.eq_zero_iff y).2 a)).trans (map_zero χ))).elim
      fun z e => ⟨-z, by rw [ratSymp_skew, e, Int.cast_neg]⟩
  exact hχ ((key x hx).2 (k _ (mem_intLattice_of_integral_pairings fun y a => q y (h a) (nsmul_mem a l)) q))

end BoundedRepresentation
