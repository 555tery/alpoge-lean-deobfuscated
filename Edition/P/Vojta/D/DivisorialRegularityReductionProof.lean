/- Reading edition
Proves the divisorial regularity reduction by unpacking local generators of a form at each
prime and using the provided chart hypotheses to express the form with integral
coefficients.
-/

module
public import P.Vojta.G.GeneralTypeDegeneracyStatements

@[expose] public section

namespace ArithmeticCore.V.SchemeSetting2

theorem divisorial_regularity_reduction : DivisorialRegularityReduction := by
  intro hInputEstimate hDiv hRatCase hRepresentation11 k K _ _ _ _ n m A hA hStepError ω hω q
  obtain ⟨y, hBnd, hgen⟩ := hA.2.2.2 q
  by_cases hex : ∃ p : PrimeSpectrum A, p ≤ q ∧ p.asIdeal.height = 1
  · have key : ∀ p : PrimeSpectrum A, p ≤ q → p.asIdeal.height = 1 →
        ∃ h ∈ localizationSet A p,
          ω = h • (PiTensorProduct.tprod K fun _ => wedgeD2 k n y : PluriForm2 k K n m) := by
      intro p hpq hp
      obtain ⟨O, hO, hSphere⟩ := hDiv k K n A hA hStepError p hp
      have hreg := hω O hO
      rw [hSphere] at hreg
      exact hRatCase k K n m A q y hBnd hgen p hpq ω hreg
    obtain ⟨p₀, hpZeroMem2, hp₀⟩ := hex
    obtain ⟨h, -, hh⟩ := key p₀ hpZeroMem2 hp₀
    by_cases hW : (PiTensorProduct.tprod K fun _ => wedgeD2 k n y : PluriForm2 k K n m) = 0
    · refine ⟨0, Fin.elim0, Fin.elim0, fun a => a.elim0, fun a => a.elim0, ?_⟩
      rw [hh, hW, smul_zero, Finset.univ_eq_empty, Finset.sum_empty]
    · have hmem : h ∈ localizationSet A q := by
        refine hInputEstimate k K n A hA q h fun p hpq hp => ?_
        obtain ⟨h', hh', hOmega⟩ := key p hpq hp
        have heq : h' = h := smul_left_injective K hW (hOmega.symm.trans hh)
        exact heq ▸ hh'
      refine ⟨1, fun _ => h, fun _ _ => y, fun _ => hmem, fun _ _ i => hBnd i, ?_⟩
      rw [hh, Fin.sum_univ_one]
  · have imported_bound_spec : ∀ z : K, z ∈ localizationSet A q := fun z =>
      hInputEstimate k K n A hA q z fun p hpq hp => absurd ⟨p, hpq, hp⟩ hex
    obtain ⟨t, c, z, -, -, hrep⟩ := hRepresentation11 k K n m ω
    exact ⟨t, c, z, fun _ => imported_bound_spec _, fun _ _ _ => imported_bound_spec _, hrep⟩

end ArithmeticCore.V.SchemeSetting2
