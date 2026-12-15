/- Reading edition
Identifies the q-expansion coefficients of a Γ(p) modular form matching the congruence
Eisenstein series with the explicit Bernoulli and divisor-sum coefficients, and records
their behavior under field automorphisms.
-/

module
public import P.Arithmetic.L.LevelPEisensteinQExpansion

@[expose] public section

namespace ArithmeticCore.ExtendedVars.RationalPlaces

open ArithmeticResults StatementData Real UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm

namespace EisensteinFormsGaloisCoeffs

private theorem period_mem_strictPeriods_Gamma (p : ℕ) :
    (p : ℝ) ∈ (Gamma p : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  rw [strictPeriods_Gamma]
  exact AddSubgroup.mem_zmultiples _

theorem qExpansion_coeff_eq_eisenstein_coeff (hE : EisensteinQExpansion) {p k : ℕ} [Fact p.Prime] (hk : 3 ≤ k)
    (a : Fin 2 → ZMod p) (g : ModularForm (Gamma p) k)
    (hg : ∀ τ, (2 * π * Complex.I) ^ k * g τ = ∑' v : Fin 2 → ℤ,
      if (fun i => (v i : ZMod p)) = a then EisensteinSeries.eisSummand k v τ else 0) (m : ℕ) :
    (qExpansion p g).coeff m = eisensteinQCoeff p k a m := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hNonzero : (2 * π * Complex.I) ^ k ≠ 0 := pow_ne_zero _ (by simp [Real.pi_ne_zero, Complex.I_ne_zero])
  refine (ModularFormClass.qExpansion_coeff_unique hp (period_mem_strictPeriods_Gamma p) (fun τ => ?_) m).symm
  have hτ : g τ = ((2 * π * Complex.I) ^ k)⁻¹ * ∑' v : Fin 2 → ℤ,
      if (fun i => (v i : ZMod p)) = a then EisensteinSeries.eisSummand k v τ else 0 := by
    rw [← hg τ, inv_mul_cancel_left₀ hNonzero]
  rw [hτ]
  simpa only [smul_eq_mul] using hE p k a τ hk

end EisensteinFormsGaloisCoeffs

theorem eisenstein_forms_galois_coeffs : EisensteinFormsGaloisCoeffs := by
  intro hF hE hG p k _ hk
  choose g hg using hF p k hk
  refine ⟨g, hg, fun σ t ht a m => ?_⟩
  rw [EisensteinFormsGaloisCoeffs.qExpansion_coeff_eq_eisenstein_coeff hE hk a (g a) (hg a) m,
    EisensteinFormsGaloisCoeffs.qExpansion_coeff_eq_eisenstein_coeff hE hk _ (g _) (hg _) m]
  exact hG p k σ t ht a m

end ArithmeticCore.ExtendedVars.RationalPlaces
