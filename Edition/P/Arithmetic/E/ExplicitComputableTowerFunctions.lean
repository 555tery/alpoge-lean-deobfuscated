/- Reading edition
Defines two explicit base-three tower functions, proves they satisfy the required rate
statements, and shows they and all derived explicit bounds are computable via primitive
recursion.
-/

import P.Arithmetic.E.ExplicitBoundsFromAbcModulus
import P.Arithmetic.T.TowerFunctionComputability
import P.Arithmetic.E.ExplicitBinaryFormTowerInequalities
import P.Arithmetic.E.ExplicitAbcTowerAndLogGap

namespace ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2

def baseTowerBound (n : ℕ) : ℕ := StatementData.expTower 3 (36 * n + 180)

def paramTowerBound (q t : ℕ) : ℕ := StatementData.expTower 3 (4 * (1 + 50 * (q + 6) ^ 2 * (t + 2)))

theorem baseTowerBound_valid : naturalInequalityFamily baseTowerBound := fun n => ArithmeticCore.abc_triple_tower_thirty_six n

theorem paramTowerBound_valid : squarefreeFormHeightFamily paramTowerBound := fun _ t hq =>
  ArithmeticCore.ExtendedVars.ExplicitInequalities2.BinaryFormBounds.CoordDual.binary_form_tower_three hq 1 t

private theorem primrec_pow4 : Primrec₂ fun a b : ℕ => a ^ b := Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem computable_baseTowerBound : Computable baseTowerBound :=
  (tower_computable.comp (Computable.const 3)
    (Primrec.to_comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 36) Primrec.id)
      (Primrec.const 180)))).of_eq fun _ => rfl

theorem computable_paramTowerBound : Computable₂ paramTowerBound := by
  have hp : Primrec₂ fun q t : ℕ => 4 * (1 + 50 * (q + 6) ^ 2 * (t + 2)) :=
    Primrec.nat_mul.comp (Primrec.const 4) (Primrec.nat_add.comp (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 50)
        (primrec_pow4.comp (Primrec.nat_add.comp Primrec.fst (Primrec.const 6)) (Primrec.const 2)))
        (Primrec.nat_add.comp Primrec.snd (Primrec.const 2))))
  exact (tower_computable.comp (Computable.const 3) hp.to_comp).of_eq fun _ => rfl

theorem all_explicit_inequalities :
    GapMomentLimitExists (intervalRadicalConstant paramTowerBound) ∧
        intervalProductBound (intervalProductConstantFromHeight paramTowerBound) ∧
      powerfulPairCountBound (powerfulPairCountConstant baseTowerBound) ∧ cubefullGapTwoBound (cubefullGapTwoConstant baseTowerBound) ∧
      PowerfulCubeFullNeighborBound (powerfulNeighborBound baseTowerBound) ∧
      shiftedFactorialPrimeBound (shiftedFactorialPrimeThreshold (baseTowerBound 0)) ∧
      shiftedPowerPrimeBound (shiftedPowerPrimeThreshold (baseTowerBound 0)) ∧
          polynomialSPartBound (polySPartConstantFromHeight paramTowerBound) ∧
      factorialFactorSpacing (factorialSpacingThreshold baseTowerBound) ∧
      fibPrimeLogCountBound 10 (fibPrimeCountThreshold (baseTowerBound 63)) :=
  explicit_bounds_of_abc baseTowerBound_valid paramTowerBound_valid

theorem all_bounds_computable :
    Computable₂ (gapMomentConstant (intervalRadicalConstant paramTowerBound)) ∧
        Computable₂ (intervalProductConstantFromHeight paramTowerBound) ∧
      Computable (powerfulPairCountConstant baseTowerBound) ∧ Computable (shiftedFactorialPrimeThreshold (baseTowerBound 0)) ∧
      Computable₂ (shiftedPowerPrimeThreshold (baseTowerBound 0)) ∧
      Computable (fun x : ℕ × ℕ × ℕ => polySPartConstantFromHeight paramTowerBound x.1 x.2.1 x.2.2) ∧
      Computable (factorialSpacingThreshold baseTowerBound) ∧ Computable fibPrimeCountThreshold :=
  explicit_bounds_computable2 computable_baseTowerBound computable_paramTowerBound

end ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2
