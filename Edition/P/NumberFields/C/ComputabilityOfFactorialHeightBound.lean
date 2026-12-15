/- Reading edition
Establishes computability of natural arithmetic operations and factorial, then combines
them to prove computability of a factorial expression built from a computable bound.
-/

import P.NumberFields.E.ExplicitPointBoundComputability
import P.Arithmetic.C.ComputableRootAuxiliaryFamilies

namespace ArithmeticCore.NumberFields.CoordDual
open ArithmeticCore.Gadget ArithmeticCore.Gadget.LocalCertificateExistence

namespace FactorialPointBoundComputable

theorem computable_id : Computable fun n : ℕ => n :=
  Computable.id

theorem computable_add6 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n + g n :=
  (Primrec.nat_add.to_comp : Computable₂ ((· + ·) : ℕ → ℕ → ℕ)).comp hf hg

theorem computable_mul8 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n * g n :=
  (Primrec.nat_mul.to_comp : Computable₂ ((· * ·) : ℕ → ℕ → ℕ)).comp hf hg

theorem computable_sub5 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n - g n :=
  (Primrec.nat_sub.to_comp : Computable₂ ((· - ·) : ℕ → ℕ → ℕ)).comp hf hg

theorem computable_div {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n / g n :=
  (Primrec.nat_div.to_comp : Computable₂ ((· / ·) : ℕ → ℕ → ℕ)).comp hf hg

theorem primrec_pow9 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem computable_pow6 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n ^ g n :=
  primrec_pow9.to_comp.comp hf hg

theorem primrec_factorial11 : Primrec Nat.factorial := by
  have hStep17 : Primrec₂ fun (k acc : ℕ) => (k + 1) * acc :=
    Primrec.nat_mul.comp₂ (Primrec.nat_add.comp₂ Primrec₂.left (Primrec₂.const 1)) Primrec₂.right
  refine (Primrec.nat_rec₁ 1 hStep17).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.factorial_succ, ← ih]

theorem computable_factorial {f : ℕ → ℕ} (hf : Computable f) : Computable fun n => (f n).factorial :=
  primrec_factorial11.to_comp.comp hf

end FactorialPointBoundComputable

open FactorialPointBoundComputable in
theorem computable_factorial_bound2 : FactorialPointBoundComputable := by
  intro B hB
  have hD := computable_certificate_depth 3
  have hK := computable_parameter_elimination_bound 3
  simp only [explicitBound2, certificateBound2, radicalBoundParameter, radicalInstanceSize, requiredInstanceSize, annihilatingPolynomialDegreeBound, auxiliaryLength, exponentR2, initialNumeratorDegree, numeratorPower,
    initialVanishingOrder, depthScaledWeightBound, auxiliaryDegreeAllowance, stageVanishingOrder, successorOrderBase, HeightElimination.baseMultiplicity, pointBoundInput, rescaledRuleBound, E.constantH2, E.importedConstantC, ConstantTuple2.importedConstantSizeC]
  repeat' with_reducible first
    | exact Computable.const _
    | exact computable_id
    | apply computable_factorial
    | apply computable_add6
    | apply computable_mul8
    | apply computable_sub5
    | apply computable_div
    | apply computable_pow6
    | apply Computable.comp hB
    | apply Computable.comp hD
    | apply Computable.comp hK

end ArithmeticCore.NumberFields.CoordDual
