/- Reading edition
Uses a compatible derivation basis and extension hypotheses to transfer an assumed
estimate to polynomial data evaluated at a point.
-/

module

public import P.Vojta.P.PlaceSumCompatibilityAndHeightReductions
public import P.Vojta.D.DerivationBasesAndLogJacobians

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Main7.Compatibility
open StatementData MvPolynomial Module ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.ExplicitBoundsAndTwoVarietyInputs

theorem bound_of_compatible_derivation_basis : PeriodHeightOfAdmissibleCase := by
  intro hD hE G hV g P T m k N f 𝒞 p q hP h𝒞 hp hq F _ _ hF y hy
  obtain ⟨b, hbt, hb⟩ := PeriodHeightTruncatedCountBound.exists_dual_derivation_basis_and_expansion hD hE (PeriodHeightTruncatedCountBound.is_transcendence_basis_of_pair_bounded P T hP)
  have hδ := PeriodHeightTruncatedCountBound.chartMatrix_det_ne_zero P.shiftDerivation b hbt
  set δ := (Matrix.of fun l j => P.shiftDerivation j ((P.x ∘ T) l)).det
  let P' : Pair := { P with shiftDerivation := b }
  have hPFactor : ∀ u, P.logJacobian2 u = P'.logJacobian2 u * δ := fun u => PeriodHeightTruncatedCountBound.log_jacobian_det_change_basis P.shiftDerivation b hb u
  let 𝒞' : importedCharts.PeriodRepresentation P' m k fun i => f i / δ ^ m :=
    { hPair6 := 𝒞.hPair6, pairing_radical_bound := 𝒞.pairing_radical_bound, chart2 := 𝒞.chart2, s := 𝒞.s, r := 𝒞.r, den := 𝒞.den,
      den_pos := 𝒞.den_pos, partition := 𝒞.partition, c := 𝒞.c, u := 𝒞.u, unit := 𝒞.unit,
      expand := fun t i => by
        have h := 𝒞.expand t i
        simp only [hPFactor, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
        change importedCharts.chartEval2 P (𝒞.chart2 t) (𝒞.s t) * (f i / δ ^ m / P.x (𝒞.chart2 t) ^ k) = _
        rw [show importedCharts.chartEval2 P (𝒞.chart2 t) (𝒞.s t) * (f i / δ ^ m / P.x (𝒞.chart2 t) ^ k) =
          importedCharts.chartEval2 P (𝒞.chart2 t) (𝒞.s t) * (f i / P.x (𝒞.chart2 t) ^ k) / δ ^ m by ring, h, Finset.sum_div]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← mul_assoc, mul_div_assoc, div_self (pow_ne_zero _ hδ), mul_one]
        rfl }
  refine hV g P' T m k N _ 𝒞' p (q * δ ^ m) (fun i j => ?_) hP h𝒞 hp (fun i => ?_) F hF y hy
  · change b j (P.x (T i)) = _
    rw [show P.x (T i) = (P.x ∘ T) i from rfl, hbt]
    exact if_congr eq_comm rfl rfl
  · change q * δ ^ m * (f i / δ ^ m) = aeval P.x (p i)
    rw [← hq i]
    field_simp

end ArithmeticCore.V.Main7.Compatibility
