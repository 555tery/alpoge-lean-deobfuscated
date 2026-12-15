/- Reading edition
Combine the degree-two result with the packing result for sectors.
-/

import Statements.PolynomialValues
import P.Arithmetic.S.SectorDegreeTwoAssembly

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace ArithmeticDeduction

theorem sector_packing_predicate_eq : @PolynomialValues.Arithmetic.Deduction.SectorPacking.SectorPacking = @_root_.ArithmeticCore.Deduction2.sourceSectorPacking.sourceSectorPacking := rfl
theorem sector_domain_eq : @PolynomialValues.Arithmetic.Deduction.AnySector.sector = @_root_.ArithmeticCore.Deduction2.SectorPacking2.sourceSector := rfl
theorem sector_degree_two_eq : @PolynomialValues.Arithmetic.Deduction.AnySector.DegreeTwo = @_root_.ArithmeticCore.Deduction2.SectorPacking2.sourceDegreeTwo := rfl

theorem target_matches : PolynomialValues.Sectors = (_root_.ArithmeticCore.Deduction2.SectorPacking2.sourceDegreeTwo ∧ _root_.ArithmeticCore.Deduction2.sourceSectorPacking.sourceSectorPacking) := rfl

theorem published_result : PolynomialValues.Sectors := Eq.mpr target_matches (⟨_root_.ArithmeticCore.Deduction2.SectorPacking2.degreeTwoProof, _root_.ArithmeticCore.Deduction2.sourceSectorPacking.packingProof⟩ : _root_.ArithmeticCore.Deduction2.SectorPacking2.sourceDegreeTwo ∧ _root_.ArithmeticCore.Deduction2.sourceSectorPacking.sourceSectorPacking)

end ArithmeticDeduction
