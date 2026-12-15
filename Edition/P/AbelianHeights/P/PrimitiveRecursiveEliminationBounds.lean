/- Reading edition
Proves the explicit size and degree bounds such as (s+2)² and 8(s+2)³ are primitive
recursive, and uses them to produce computable bounds for effective polynomial
elimination.
-/

module
public import P.AbelianHeights.P.PolynomialEliminationInputs
public import P.AbelianHeights.Z.ZeroOffsetTowerCriterion

@[expose] public section

namespace ArithmeticCore.AbelianHeights2

theorem primrec_pow6 : Primrec₂ fun a b : ℕ => a ^ b :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem primrec_sq_add_two : Primrec ordinaryDeltaExponentBound :=
  primrec_pow6.comp (Primrec.nat_add.comp Primrec.id (Primrec.const 2)) (Primrec.const 2)

theorem primrec_eight_mul_cube : Primrec ordinaryMultiplierDegreeBound :=
  Primrec.nat_mul.comp (Primrec.const 8)
    (primrec_pow6.comp (Primrec.nat_add.comp Primrec.id (Primrec.const 2)) (Primrec.const 3))

theorem primrec_two_mul_pow : Primrec reductionDegreeBound :=
  Primrec.nat_mul.comp (Primrec.const 2)
    (primrec_pow6.comp (Primrec.nat_add.comp Primrec.id (Primrec.const 1)) (Primrec.const 4))

theorem primrec_combined_bound : Primrec₂ reducedPolynomialDegreeBound :=
  Primrec.nat_mul.comp Primrec.snd
    (Primrec.nat_add.comp (Primrec.nat_add.comp (primrec_two_mul_pow.comp Primrec.fst)
      Primrec.fst) (Primrec.const 1))

theorem primrec_degree_bound : Primrec₂ reductionMultiplierDegreeBound :=
  Primrec.nat_add.comp
    (Primrec.nat_add.comp Primrec.snd
      (Primrec.nat_mul.comp
        (Primrec.nat_add.comp
          (Primrec.nat_add.comp
            (Primrec.nat_add.comp
              (Primrec.nat_add.comp (primrec_two_mul_pow.comp Primrec.fst) Primrec.fst)
              (Primrec.const 1))
            primrec_combined_bound)
          Primrec.snd)
        Primrec.snd))
    (Primrec.nat_mul.comp Primrec.snd Primrec.fst)

theorem computable_sizeBound {T : ℕ → ℕ} (hT : Computable T) :
    Computable₂ (wittDeltaExponentBound T) :=
  Primrec.nat_add.to_comp.comp Computable.snd
    (Primrec.nat_mul.to_comp.comp (hT.comp Computable.fst)
      (Primrec.nat_add.to_comp.comp primrec_combined_bound.to_comp (Computable.const 1)))

theorem computable_degreeBound {T C : ℕ → ℕ} (hT : Computable T)
    (hC : Computable C) : Computable₂ (wittMultiplierWeightBound T C) :=
  Primrec.nat_add.to_comp.comp
    (Primrec.nat_add.to_comp.comp
      (Primrec.nat_add.to_comp.comp Computable.snd primrec_degree_bound.to_comp)
      Computable.fst)
    (Primrec.nat_mul.to_comp.comp
      (Primrec.nat_add.to_comp.comp primrec_combined_bound.to_comp (Computable.const 1))
      (Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp Computable.fst (hT.comp Computable.fst))
        (hC.comp Computable.fst)))

theorem elimination_bounds_hold (h₁ : substitutionEliminationBound)
    (h₂ : pseudoDivisionBound2) (h₃ : reducedRemainderVanishes) (h₄ : eliminationInputsImplyMain) :
    ordinaryVanishingBounds ordinaryDeltaExponentBound ordinaryMultiplierDegreeBound :=
  h₄ h₁ h₂ h₃

theorem exists_computable_elimination_bounds (h₁ : substitutionEliminationBound)
    (h₂ : pseudoDivisionBound2) (h₃ : reducedRemainderVanishes) (h₄ : eliminationInputsImplyMain) :
    hasComputableOrdinaryBounds :=
  ⟨ordinaryDeltaExponentBound, ordinaryMultiplierDegreeBound, primrec_sq_add_two.to_comp,
    primrec_eight_mul_cube.to_comp, elimination_bounds_hold h₁ h₂ h₃ h₄⟩

theorem elimination_bound_valid (h₁ : substitutionEliminationBound)
    (h₂ : pseudoDivisionBound2) (h₃ : reducedRemainderVanishes) (h₄ : eliminationInputsImplyMain)
    (h₅ : towerBoundZeroOffset) :
    wittVanishingBounds (wittDeltaExponentBound ordinaryDeltaExponentBound)
      (wittMultiplierWeightBound ordinaryDeltaExponentBound ordinaryMultiplierDegreeBound) (fun _ _ => 0) :=
  h₅ _ _ (elimination_bounds_hold h₁ h₂ h₃ h₄)

theorem exists_computable_effective_elimination (h₁ : substitutionEliminationBound)
    (h₂ : pseudoDivisionBound2) (h₃ : reducedRemainderVanishes) (h₄ : eliminationInputsImplyMain)
    (h₅ : towerBoundZeroOffset) : hasComputableWittBounds :=
  ⟨_, _, _, computable_sizeBound primrec_sq_add_two.to_comp,
    computable_degreeBound primrec_sq_add_two.to_comp
      primrec_eight_mul_cube.to_comp,
    (Primrec₂.const 0).to_comp,
    elimination_bound_valid h₁ h₂ h₃ h₄ h₅⟩

end ArithmeticCore.AbelianHeights2
