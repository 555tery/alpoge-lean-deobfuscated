/- Reading edition
Derives character identities and preservation under field embeddings, then proves that
congruence on 2m²-torsion gives a trivial translation phase on m-torsion.
-/

import P.AdditionalResults.R.RationalLatticeAndPadicValueGroup
import P.AdditionalResults.T.TwistedThetaAdditionRelations
import P.AdditionalResults.C.ComplexThetaAdditionIdentity
import P.AdditionalResults.C.ComputableFunctionAndPredicateRules
import P.AdditionalResults.E.EtaleIdentityChartsAndDimension

namespace Jacobian2

open AbelianVarietyArithmetic Torsion5 Transcendence.K Matrix TwistedTheta
set_option linter.unusedSectionVars false
section
variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {r l : ℕ} {E : ℚ → k} {θ : RatCharSpace n → k}
  {L : AddSubgroup (RatCharSpace n)} {R : Finset (RatCharSpace n)}

theorem character_zero (h : AbstractTheta r E θ) : E 0 = 1 := by simpa [h.add, h.one] using (h.add 1 0).symm

theorem character_nat_mul (h : AbstractTheta r E θ) (m : ℕ) (t : ℚ) : E (m * t) = E t ^ m := by
  induction m with
  | zero => simpa using character_zero h
  | succ m ih => rw [Nat.cast_succ, add_one_mul, h.add, ih, pow_succ]

theorem character_two_mul_int (h : AbstractTheta r E θ) (z : ℤ) : E (2 * z) = 1 := by
  have e : ∀ m : ℕ, E (2 * m) = 1 := fun m => by
    have := character_nat_mul h (2 * m) 1
    rw [h.one, pow_mul] at this
    simpa using this
  obtain ⟨m, rfl | rfl⟩ := z.eq_nat_or_neg
  · exact e m
  · have := h.add (2 * (-m : ℤ)) (2 * m)
    rw [e, mul_one] at this
    rw [← this, ← character_zero h]
    congr 1
    push_cast
    ring

theorem abstract_theta_map (h : AbstractTheta r E θ) {k' : Type} [Field k'] (g : k →+* k') :
    AbstractTheta r (fun t => g (E t)) fun a => g (θ a) :=
  AbstractTheta.transfer5 (f := RingHom.id k) (fun _ _ e => e) g one_ne_zero (by simpa using h)

theorem dotProduct_nsmul_components (m : ℕ) (x : RatCharSpace n) : (m • x).1 ⬝ᵥ (m • x).2 = m ^ 2 * (x.1 ⬝ᵥ x.2) := by
  simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul]
  simp only [nsmul_eq_mul]
  ring

theorem exists_nsmul_preimage {m : ℕ} (hm : m ≠ 0) (a : RatCharSpace n) : ∃ b, a = m • b := ⟨(m : ℚ)⁻¹ • a, by
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 hm)]⟩

theorem exists_lattice_shift_trivial_phase (h : AbstractTheta r E θ) {U : RatCharSpace n →ₗ[ℚ] RatCharSpace n} {m : ℕ} (hm : m ≠ 0)
    (hU : ∀ a, (2 * m ^ 2) • a ∈ intLattice n → U a - a ∈ intLattice n) {a : RatCharSpace n} (ha : m • a ∈ intLattice n) :
    ∃ y ∈ intLattice n, U a = a + y ∧ E (y.1 ⬝ᵥ y.2 + hyPolar a y) = 1 := by
  obtain ⟨b, rfl⟩ := exists_nsmul_preimage (m := 2 * m) (by positivity) a
  have hμ := hU b (by rwa [smul_smul, show m * (2 * m) = 2 * m ^ 2 by ring] at ha)
  obtain ⟨s, t, e1, e2⟩ := RationalLattice.lattice_pairing_and_dot_integral ha hμ
  refine ⟨_, nsmul_mem hμ (2 * m), by rw [smul_sub, add_sub_cancel, map_nsmul], ?_⟩
  generalize (2 * m) • b = a at e1
  rw [← character_two_mul_int h (2 * m ^ 2 * t + s), dotProduct_nsmul_components, e2]
  congr 1
  simp only [rat_symp_eq_bilin, map_nsmul, LinearMap.smul_apply] at e1 ⊢
  simp only [nsmul_eq_mul] at e1 ⊢
  push_cast
  linear_combination 2 * e1

end

theorem padic_norm_nat_eq_one_of_not_dvd {p D : ℕ} [Fact p.Prime] (h : ¬ p ∣ D) : ‖(D : PadicAlgCl p)‖ = 1 :=
  le_antisymm (IsUltrametricDist.norm_natCast_le_one _ D) (not_lt.1 fun l => h (ArithmeticAuxiliaries.norm_nat_cast_lt_one_iff_dvd.1 l))

end Jacobian2
