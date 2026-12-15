/- Reading edition
Characterizes rational integers through the doubled exponential and proves lattice
membership from integrality of symplectic pairings with every lattice vector.
-/

import P.AdditionalResults.R.RationalLatticeResiduesAndCharacters
import P.AdditionalResults.A.AbelianVarietiesAndGeometricPoints
import P.AdditionalResults.C.ComputableFunctionAndPredicateRules

namespace BoundedRepresentation

open AbelianVarietyArithmetic flagWeightsSatisfy Transcendence.K Matrix
variable {n : Type} [Fintype n] [DecidableEq n] {M : ComplexSubfield} [NumberField M] {E : ℚ → AlgNumbers} {θ : RatCharSpace n → AlgNumbers}
  {Φ : absoluteGaloisGroup M →* AddMonoid.End (RatCharSpace n ⧸ intLattice n)} {e : AlgNumbers →+* ℂ} {Ω : Matrix n n ℂ} {c : ℂ} {l : ℕ}
  {L : AddSubgroup (RatCharSpace n)} {R : Finset (RatCharSpace n)} {F : V n → ℂ}

theorem ex_two_mul_eq_one_iff_integral (t : ℚ) : ex (2 * t : ℚ) = 1 ↔ ∃ z : ℤ, t = z := by
  rw [ex, Complex.exp_eq_one_iff]
  refine exists_congr fun z => ?_
  have : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  rw [← Rat.cast_inj (α := ℂ)]
  push_cast
  exact ⟨fun h => mul_right_cancel₀ this (by linear_combination h),
    fun h => by linear_combination (2 * Real.pi * Complex.I : ℂ) * h⟩

noncomputable def ratSympBilinear (n : Type) [Fintype n] : RatCharSpace n →ₗ[ℚ] RatCharSpace n →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ hyPolar (fun _ _ _ => by simp [hyPolar]; ring) (fun _ _ _ => by simp [hyPolar]; ring)
    (fun _ _ _ => by simp [hyPolar]; ring) (fun _ _ _ => by simp [hyPolar]; ring)

omit [DecidableEq n] in
theorem ratSymp_eq_bilinear (a b : RatCharSpace n) : hyPolar a b = ratSympBilinear n a b := rfl

theorem mem_intLattice_of_integral_pairings {a : RatCharSpace n} (h : ∀ b ∈ intLattice n, ∃ z : ℤ, hyPolar a b = z) : a ∈ intLattice n := by
  have o : ∀ i j : n, ∃ z : ℤ, (Pi.single i 1 : n → ℚ) j = z := fun i j =>
    ⟨if j = i then 1 else 0, by simp [Pi.single_apply]⟩
  refine LatticeResidues.mem_hom_iff_intertwines.2 ⟨fun i => ?_, fun i => ?_⟩
  · simpa [hyPolar] using h (0, Pi.single i 1) (LatticeResidues.mem_hom_iff_intertwines.2 ⟨fun _ => ⟨0, by simp⟩, o i⟩)
  · obtain ⟨z, hz⟩ := h (Pi.single i 1, 0) (LatticeResidues.mem_hom_iff_intertwines.2 ⟨o i, fun _ => ⟨0, by simp⟩⟩)
    exact ⟨-z, by simpa [hyPolar, neg_eq_iff_eq_neg] using hz⟩

end BoundedRepresentation
