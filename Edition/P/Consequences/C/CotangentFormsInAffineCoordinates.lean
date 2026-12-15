/- Reading edition
Expresses a cotangent form evaluated on a derivation as a sum of polynomial coefficients
at normalized coordinates times derivatives of coordinate ratios.
-/

module
public import P.Consequences.R.RationalTangentChartFields
public import P.Consequences.R.RationalDerivationsOfFinitelyGeneratedFields
import P.AdditionalResults.H.HomogeneousPolynomialEvaluationScaling

@[expose] public section

noncomputable section
namespace ArithmeticResults.GeneratedCotangent2
open NumberField Height Module MvPolynomial

namespace NormalizedFunctionField
variable {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : NormalizedFunctionField k r)

private theorem tangent_of_derivation {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    (hρ : ∀ i, aeval Z.ξ (ρ i) = 0) (δ : Derivation ℚ Z.K Z.K) :
    ArithmeticCore.Specialization16.IsTangentData ρ Z.ξ (fun l => δ (Z.ξ l)) := by
  refine ⟨Z.xi_ne_zero, fun i => ⟨hρ i, ?_⟩⟩
  rw [← derivation_aeval_number_field, hρ i, map_zero]

private theorem tangent_self_of_homogeneous {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {deg : ι → ℕ}
    (hIndexWeightEq : ∀ i, (ρ i).IsHomogeneous (deg i)) (hρ : ∀ i, aeval Z.ξ (ρ i) = 0) :
    ArithmeticCore.Specialization16.IsTangentData ρ Z.ξ Z.ξ := by
  refine ⟨Z.xi_ne_zero, fun i => ⟨hρ i, ?_⟩⟩
  have h := congrArg (aeval Z.ξ) (hIndexWeightEq i).sum_X_mul_pderiv
  simpa only [map_sum, map_mul, aeval_X, map_nsmul, hρ i, nsmul_zero] using h

theorem triple_form_eq_sum_chart_derivatives {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {deg : ι → ℕ}
    (hρ : ∀ i, (ρ i).IsHomogeneous (deg i)) (ω : CotangentGenerators ρ) (hDataZ : ∀ i, aeval Z.ξ (ρ i) = 0)
    (a : Fin ω.g) (b : Fin (r + 1)) (hb : Z.ξ b ≠ 0) (δ : Derivation ℚ Z.K Z.K) :
    Z.tripleForm ω a δ = ∑ l, aeval (fun l' => Z.ξ l' / Z.ξ b) (ω.c a b l) * δ (Z.ξ l / Z.ξ b) := by
  have hg := ω.glue Z.K Z.ξ _ (Z.tangent_of_derivation hDataZ δ) a b Z.o
  rw [Z.one, one_pow, one_mul] at hg
  have hs := (ω.mvPolynomial_of_separately_polynomial Z.K Z.ξ Z.ξ (Z.tangent_self_of_homogeneous hρ hDataZ)).mpr ⟨1, by simp⟩ a b
  have hc : ∀ l, aeval (fun l' => Z.ξ l' / Z.ξ b) (ω.c a b l) =
      aeval Z.ξ (ω.c a b l) / Z.ξ b ^ ω.M := by
    intro l
    rw [eq_div_iff (pow_ne_zero _ hb), mul_comm,
      ← (ω.homogeneous a b l).aeval_const_mul]
    rw [show (fun i => Z.ξ b * (Z.ξ i / Z.ξ b)) = Z.ξ from funext fun i => by field_simp]
  have key : ∀ l, aeval Z.ξ (ω.c a b l) / Z.ξ b ^ ω.M * δ (Z.ξ l / Z.ξ b) =
      aeval Z.ξ (ω.c a b l) * δ (Z.ξ l) / Z.ξ b ^ (ω.M + 1) -
        aeval Z.ξ (ω.c a b l) * Z.ξ l * (δ (Z.ξ b) / Z.ξ b ^ (ω.M + 2)) := by
    intro l
    rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  simp_rw [hc]
  rw [Finset.sum_congr rfl fun l _ => key l, Finset.sum_sub_distrib, ← Finset.sum_div,
    ← Finset.sum_mul, hs, zero_mul, sub_zero, hg, mul_div_cancel_left₀ _ (pow_ne_zero _ hb)]
  rfl

end NormalizedFunctionField

end ArithmeticResults.GeneratedCotangent2
