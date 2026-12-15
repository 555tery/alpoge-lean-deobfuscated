/- Reading edition
The lower bound on the odd exponent applies x ↦ 2 ^ x six times, starting at 421.
-/

import Statements.FueterPolyaExplicit
import P.Arithmetic.S.SixfoldTowerRationalInjection

theorem FueterPolyaExplicit2.definitions_eq :
    @FueterPolyaExplicit.Arithmetic.Deduction.RationalValues.InjectiveFrom = @_root_.ArithmeticCore.Deduction2.RationalValues2.OddPowerInjectionFromTower :=
  rfl

theorem FueterPolyaExplicit2.target_matches : FueterPolyaExplicit.Statement = (type_of% @ArithmeticCore.Deduction2.RationalValues2.injectiveFromProof) :=
  congrFun FueterPolyaExplicit2.definitions_eq 421

theorem FueterPolyaExplicit2.published_result : FueterPolyaExplicit.Statement :=
  FueterPolyaExplicit2.target_matches.mpr ArithmeticCore.Deduction2.RationalValues2.injectiveFromProof
