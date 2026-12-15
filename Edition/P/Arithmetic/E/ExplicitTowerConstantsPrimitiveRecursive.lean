/- Reading edition
Defines three explicit constants via the power tower function, proves each satisfies its
corresponding natural, abc-variant, or sharp inequality, and shows all constants are
primitive recursive.
-/

import P.Arithmetic.E.ExplicitExponentialConstantBounds
import P.AdditionalResults.C.CombinedModuleDependencies
import P.Arithmetic.E.ExplicitTowerBoundForNumberFieldAbc
import P.Arithmetic.E.ExplicitAbcTowerAndLogGap
import P.Arithmetic.E.ExplicitMillionScaleTowerBounds
import P.Arithmetic.A.AdditiveMatrixHeightBound
import P.AdditionalResults.P.PairedModuleImportsPart3

namespace ArithmeticCore.ExplicitConstantsForm2
open StatementData

def importedIntegerConstant (n : ℕ) : ℕ := expTower 3 (12 * n + 90)

def abcVariantConstant (d n : ℕ) : ℕ := expTower 2 (2500 * 2 ^ d * (n + 2))

def importedSharpConstant (d n : ℕ) : ℕ := expTower (100 * (d + 1)) (d + n)

theorem natural_inequality_holds (n : ℕ) : AbcInequalityAt (1 / (n + 1)) (importedIntegerConstant n) := rational_abc n

theorem abc_variant_holds (d n : ℕ) : FieldInequalityAt d (1 / (n + 1)) (abcVariantConstant d n) := explicit_number_field_abc d n

theorem sharp_inequality_holds (d n : ℕ) : SharpInequalityAt2 d (1 / (n + 1)) (importedSharpConstant d n) :=
    UniformSelection.number_field_abc_degree_tower d n

theorem tower_primrec : Primrec₂ expTower := by
  have e : ∀ h x, (fun y => 2 ^ y)^[h] x = expTower h x := fun h x => by
    induction h with
    | zero => rfl
    | succ h ih => rw [Function.iterate_succ_apply', ih, expTower]
  exact (Primrec.nat_iterate (h := fun (_ : ℕ × ℕ) y => 2 ^ y) .fst .snd
    ((PrimeDefectBounds.tower_primrec2 1).comp .snd).to₂).of_eq fun p => e p.1 p.2

theorem natural_constant_primrec : Primrec importedIntegerConstant :=
  tower_primrec.comp (.const 3) (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 12) .id) (.const 90))

theorem abc_variant_constant_primrec : Primrec₂ abcVariantConstant :=
  have top (c : ℕ) : Primrec₂ fun d n : ℕ => expTower 2 (c * expTower 1 d * (n + 2)) :=
    tower_primrec.comp (.const 2) (Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const c)
      (tower_primrec.comp (.const 1) .fst)) (Primrec.nat_add.comp .snd (.const 2)))
  top 2500

theorem sharp_constant_primrec : Primrec₂ importedSharpConstant :=
  have top (c : ℕ) : Primrec₂ fun d n : ℕ => expTower (c * (d + 1)) (d + n) :=
    tower_primrec.comp (Primrec.nat_mul.comp (.const c) (Primrec.succ.comp .fst)) Primrec.nat_add
  top 100

end ArithmeticCore.ExplicitConstantsForm2
