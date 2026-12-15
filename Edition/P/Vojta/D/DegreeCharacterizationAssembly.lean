/- Reading edition
Proves an equivalence characterizing elements via natural degree equalities and polynomial
witnesses, combining a degree lemma in both directions.
-/

import P.Vojta.C.CommonZeroPlaceExistence
import P.Vojta.P.PlaneCurveCoefficientDerivatives
noncomputable section
namespace ArithmeticCore.Vojta
open MvPolynomial ValuedFunctionFields PlaneCurveDerivatives

theorem degree_characterization_holds : minimalVectorStep := by
  intro hC hNatDegEq hP K _ _ _ u v D hu hWitness
  refine ⟨⟨fun ⟨P, h1, h2⟩ y hy => constant_coeff_zero_of_common_zero hC P h1 h2 D y hy,
    fun H => exists_common_zero_place hC hNatDegEq hP u v D hu hWitness H⟩, ?_⟩
  intro Φ ψ hx
  have hEst : Φ.D u = 1 := hx ▸ Φ.hD
  have fwd : ∀ y, aeval ![u, v] (coordinateForm D y) = 0 →
      aeval ![u, v] (coordinateForm D fun m => if m.1 < D then (m.1 + 1) * y (m.1 + 1, m.2) else 0) +
        aeval ![u, v] (coordinateForm D fun m => if m.2 < D then (m.2 + 1) * y (m.1, m.2 + 1) else 0) * Φ.D v = 0 := by
    intro y hy
    have := derivation_aeval_fin_two Φ.D ![u, v] (coordinateForm D y)
    rw [hy, map_zero] at this
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hEst, mul_one] at this
    rw [coeff_array_pderiv_zero, coeff_array_pderiv_one]
    exact this.symm
  constructor
  · rintro rfl; exact fwd
  · intro H
    have hu' : ∀ c : ℂ, u ≠ algebraMap ℂ K c := fun c h => by
      rw [h, Derivation.map_algebraMap] at hEst; exact zero_ne_one hEst
    obtain ⟨G, hG, hKer, hBasicBound, hdNonneg⟩ := exists_irreducible_relation hC hNatDegEq hP u v (Or.inl hu')
    let hyPos := fun m : ℕ × ℕ => G.coeff (Finsupp.equivFunOnFinite.symm ![m.1, m.2])
    have he : coordinateForm D hyPos = G := hP.jet_block_map_eq_top G D (fun j => by
      fin_cases j
      · exact hdNonneg.trans hWitness.le
      · exact hBasicBound.trans hu.le)
    have h0 : aeval ![u, v] (coordinateForm D hyPos) = 0 := by rw [he]; exact (hKer G).2 dvd_rfl
    have h1 := H hyPos h0
    have h2 := fwd hyPos h0
    rw [coeff_array_pderiv_one, he] at h1 h2
    have hNonzero := aeval_pderiv_one_ne_zero u v (transcendental_of_ne_const hu') hG hKer
    apply mul_left_cancel₀ hNonzero
    linear_combination h1 - h2

end ArithmeticCore.Vojta
