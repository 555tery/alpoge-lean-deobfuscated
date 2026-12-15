/- Reading edition
Derives theta value invariance from fixed torsion and proves that a nonzero half-period
value attains the maximal p-adic norm under the stated Galois hypotheses.
-/

import P.AdditionalResults.U.UltrametricThetaNormMax
import P.AdditionalResults.P.PadicNormDescentViaRootsOfUnity
import P.AdditionalResults.C.CoprimeFactorPowerDivisibility
import P.AdditionalResults.A.AlgebraicThetaRealizationData
import P.AdditionalResults.A.AbstractThetaCharacterAndTorsionPhase

namespace Jacobian2

open AbelianVarietyArithmetic ThetaArithmetic Torsion5 Transcendence.K Matrix
variable {n : Type} [Fintype n] [DecidableEq n] {M : ComplexSubfield} [NumberField M] {E : ℚ → AlgNumbers} {θ : RatCharSpace n → AlgNumbers}
  {Φ : absoluteGaloisGroup M →* AddMonoid.End (RatCharSpace n ⧸ intLattice n)} {e : AlgNumbers →+* ℂ} {Ω : Matrix n n ℂ} {c : ℂ} {l : ℕ}
  {L : AddSubgroup (RatCharSpace n)} {R : Finset (RatCharSpace n)} {F : V n → ℂ}
set_option linter.unusedSectionVars false

def FixesTorsion (Φ : absoluteGaloisGroup M →* AddMonoid.End (RatCharSpace n ⧸ intLattice n)) (g : absoluteGaloisGroup M) (A : ℕ) : Prop :=
  ∀ y, A • y = 0 → Φ g y = y

theorem exists_lift_preserving_fixed_torsion (h : AlgebraicAbsoluteValue E θ Φ) (g : absoluteGaloisGroup M) {N : ℕ} (hN : N ≠ 0) : ∃ U, IsCompatibleTorsionAction E θ g.1 N U ∧
    (∀ a : RatCharSpace n, N • a ∈ intLattice n → Φ g a = U a) ∧
      ∀ A, A ∣ N → FixesTorsion Φ g A → ∀ a, A • a ∈ intLattice n → U a - a ∈ intLattice n := by
  obtain ⟨U, u1, hLeMul3⟩ := h.law g N hN
  refine ⟨U, u1, hLeMul3, ?_⟩
  rintro A ⟨c, rfl⟩ f a ha
  rw [← QuotientAddGroup.eq_iff_sub_mem, ← hLeMul3 a (by
    rw [mul_comm, mul_smul]; exact nsmul_mem ha c)]
  exact f _ ((QuotientAddGroup.eq_zero_iff (A • a)).2 ha)

theorem nsmul_mem_lattice_of_dvd2 {A B : ℕ} (h : A ∣ B) {a : RatCharSpace n} (ha : A • a ∈ intLattice n) : B • a ∈ intLattice n :=
  UltrametricTheta.torsion_le_of_dvd h ha

theorem theta_fixed_of_fixes_twice_sq_torsion (h : AlgebraicAbsoluteValue E θ Φ) {g : absoluteGaloisGroup M} {m : ℕ} (hm : m ≠ 0) (f : FixesTorsion Φ g (2 * m ^ 2))
    {a : RatCharSpace n} (ha : m • a ∈ intLattice n) : g.1 (θ a) = θ a := by
  obtain ⟨U, u1, -, hLeU⟩ := exists_lift_preserving_fixed_torsion h g (N := 2 * m ^ 2) (by positivity)
  obtain ⟨y, one_le_y, y2, hCubeAux⟩ := exists_lattice_shift_trivial_phase (h.thetaRel 2 le_rfl) hm (hLeU _ dvd_rfl f) ha
  rw [(u1.2 a (nsmul_mem_lattice_of_dvd2 ⟨2 * m, by ring⟩ ha)).1, y2, (h.thetaRel 2 le_rfl).remaining_condition _ _ one_le_y, hCubeAux, one_mul]

theorem fixes_torsion_mul_two_pow {g : absoluteGaloisGroup M} {A : ℕ} (hA : A ≠ 0) (h₁ : FixesTorsion Φ g A)
    (h₂ : ∀ j, FixesTorsion Φ g (2 ^ j)) (j : ℕ) : FixesTorsion Φ g (A * 2 ^ j) := by
  intro D h
  obtain ⟨k, c, hc, e, he⟩ := T.CoprimePowerDivisibility.coordinateSubmodule (r := 2) A hA
  obtain ⟨x, y, u⟩ := Nat.isCoprime_iff_coprime.2 (hc.pow_right (k + j))
  have e1 : D = x • c • D + y • 2 ^ (k + j) • D := by
    rw [← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul, ← add_smul, u, one_smul]
  rw [e1, map_add, map_zsmul, map_zsmul, h₂ (k + j) (c • D) (by
    rw [smul_smul, show 2 ^ (k + j) * c = e * (A * 2 ^ j) by
      rw [pow_add]; linear_combination 2 ^ j * he, mul_smul, h, smul_zero]), h₁ _ (by
    rw [smul_smul, show A * 2 ^ (k + j) = 2 ^ k * (A * 2 ^ j) by ring, mul_smul, h, smul_zero])]

theorem exists_number_field_fixing_torsion (h : AlgebraicAbsoluteValue E θ Φ) {A : ℕ} (hA : A ≠ 0) : ∃ (K : ComplexSubfield) (_ : NumberField K) (le : M ≤ K),
    ∀ g : absoluteGaloisGroup K, FixesTorsion Φ (upper_companion le g) A := by
  obtain ⟨S, hS⟩ := h.cont A hA
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (S : Set AlgNumbers)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ =>
      ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x).isIntegral
  exact ⟨M ⊔ IntermediateField.adjoin ℚ (S : Set AlgNumbers), ⟨⟩, le_sup_left, fun g => hS _ fun t ht =>
    g.2 t (le_sup_right (a := M) (IntermediateField.subset_adjoin _ _ ht))⟩

theorem exists_half_period_padic_max (h : AlgebraicAbsoluteValue E θ Φ) (k : termModel e Ω c E θ) [Fact l.Prime] (h2 : ¬ l ∣ 2)
    (ι : AlgNumbers →+* PadicAlgCl l) (u : ∀ g : absoluteGaloisGroup M, ActsByResiduePower ι 1 g.1 → ∀ j, FixesTorsion Φ g (2 ^ j)) :
    ∃ a₀, 2 • a₀ ∈ intLattice n ∧ θ a₀ ≠ 0 ∧ ∀ a, ‖ι (θ a)‖ ≤ ‖ι (θ a₀)‖ ∧
      ∃ b, 2 • b ∈ intLattice n ∧ ‖ι (θ (a + b))‖ = ‖ι (θ a₀)‖ := by
  obtain ⟨a₀, z0, hMax2⟩ := (abstract_theta_map (h.thetaRel 2 le_rfl) ι).exists_max_norm_on_every_torsion_coset le_rfl (padic_norm_nat_eq_one_of_not_dvd h2)
    (theta_norm_ratio_bounded k.sg le_rfl e k.exceptionRateNNReal ι) fun N hPos13 => by
      obtain ⟨K, _, le, hK⟩ := exists_number_field_fixing_torsion h (A := 2 * N ^ 2) (by positivity)
      obtain ⟨ρ, rho4, hρ⟩ := RationalLattice.additional_joint_input_proof ι K
      refine ⟨ρ, rho4, fun a j ha => ?_⟩
      obtain ⟨w, hw⟩ := ArithmeticAuxiliaries.norm_descent_of_galois_fixed K l ι (θ a) fun g hg =>
        theta_fixed_of_fixes_twice_sq_torsion h (g := upper_companion le g) (m := N * 2 ^ j) (by positivity) (by
          rw [show 2 * (N * 2 ^ j) ^ 2 = 2 * N ^ 2 * 2 ^ (2 * j) by ring]
          exact fixes_torsion_mul_two_pow (by positivity) (hK g) (u _ hg) _) ha
      by_cases hWZero5 : w = 0
      · left
        simpa [hWZero5] using hw
      · exact Or.inr (hw ▸ hρ w hWZero5)
  obtain ⟨b, b1, b2⟩ := (hMax2 0).2
  rw [zero_add] at b2
  refine ⟨b, b1, fun d => z0 (norm_eq_zero.1 (by rw [← b2, d, map_zero, norm_zero])), ?_⟩
  rwa [b2]

end Jacobian2
