/- Reading edition
Uses radial and derivation tangent vectors to express cotangent forms on affine charts and
establish the spanning and closedness properties of cotangent generators.
-/

module
public import P.Consequences.R.RationalTangentAndCotangentHeightPrinciples
public import P.Consequences.R.RationalDerivationsOfFinitelyGeneratedFields
import P.AdditionalResults.H.HomogeneousPolynomialEvaluationScaling
import P.Consequences.R.RationalTangentChartFields

@[expose] public section

noncomputable section
namespace ArithmeticResults.GeneratedCotangent2
open NumberField Height Module MvPolynomial

namespace NormalizedFunctionField
variable {k : Type} [Field k] [NumberField k] {r : ℕ} {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k} (Z : NormalizedFunctionField k r)

private theorem tangent_of_derivation (hρ : ∀ i, aeval Z.ξ (ρ i) = 0) (δ : Derivation ℚ Z.K Z.K) :
    ArithmeticCore.Specialization16.IsTangentData ρ Z.ξ (fun l => δ (Z.ξ l)) := by
  refine ⟨Z.xi_ne_zero, fun i => ⟨hρ i, ?_⟩⟩
  rw [← derivation_aeval_number_field, hρ i, map_zero]

private theorem radial_tangent_of_homogeneous {deg : ι → ℕ} (hIndexWeightEq : ∀ i, (ρ i).IsHomogeneous (deg i))
    (hρ : ∀ i, aeval Z.ξ (ρ i) = 0) : ArithmeticCore.Specialization16.IsTangentData ρ Z.ξ Z.ξ := by
  refine ⟨Z.xi_ne_zero, fun i => ⟨hρ i, ?_⟩⟩
  have h := congrArg (aeval Z.ξ) (hIndexWeightEq i).sum_X_mul_pderiv
  simpa only [map_sum, map_mul, aeval_X, map_nsmul, hρ i, nsmul_zero] using h

private theorem derivation_eq_zero_of_coords_eq_zero (δ : Derivation ℚ Z.K Z.K) (h : ∀ l, δ (Z.ξ l) = 0) : δ = 0 :=
  derivation_eq_zero_of_generators2 Z.ξ Z.adjoin δ h

private theorem triple_form_eq_sum_div_coord_pow {deg : ι → ℕ} (hIndexWeightEq : ∀ i, (ρ i).IsHomogeneous (deg i))
    (ω : CotangentGenerators ρ) (hρ : ∀ i, aeval Z.ξ (ρ i) = 0) (a : Fin ω.g) {b : Fin (r + 1)}
    (hb : Z.ξ b ≠ 0) (δ : Derivation ℚ Z.K Z.K) :
    Z.tripleForm ω a δ = ∑ l, aeval Z.ξ (ω.c a b l) / Z.ξ b ^ ω.M * δ (Z.ξ l / Z.ξ b) := by
  have hg := ω.glue Z.K Z.ξ _ (Z.tangent_of_derivation hρ δ) a b Z.o
  rw [Z.one, one_pow, one_mul] at hg
  have hs := (ω.mvPolynomial_of_separately_polynomial Z.K Z.ξ Z.ξ (Z.radial_tangent_of_homogeneous hIndexWeightEq hρ)).mpr ⟨1, by simp⟩ a b
  have hPointwise : ∀ l, aeval Z.ξ (ω.c a b l) / Z.ξ b ^ ω.M * δ (Z.ξ l / Z.ξ b) =
      aeval Z.ξ (ω.c a b l) * δ (Z.ξ l) / Z.ξ b ^ (ω.M + 1) -
        aeval Z.ξ (ω.c a b l) * Z.ξ l * (δ (Z.ξ b) / Z.ξ b ^ (ω.M + 2)) := by
    intro l
    rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  rw [Finset.sum_congr rfl fun l _ => hPointwise l, Finset.sum_sub_distrib, ← Finset.sum_div,
    ← Finset.sum_mul, hs, zero_mul, sub_zero, hg, mul_div_cancel_left₀ _ (pow_ne_zero _ hb)]
  rfl

end NormalizedFunctionField

theorem cotangent_generator_properties : CotangentGeneratorProperties := by
  intro k _ _ r ι ρ deg hIndexWeightEq ω Z hρ
  refine ⟨?_, ?_, ?_⟩
  · intro a b hb
    have hmem : ∀ l, aeval Z.ξ (ω.c a b l) / Z.ξ b ^ ω.M ∈ Z.chart2 b := by
      intro l
      have h : aeval Z.ξ (ω.c a b l) / Z.ξ b ^ ω.M =
          aeval (fun l => Z.ξ l / Z.ξ b) (ω.c a b l) := by
        rw [div_eq_iff (pow_ne_zero _ hb), mul_comm,
          ← (ω.homogeneous a b l).aeval_const_mul]
        rw [show (fun i => Z.ξ b * (Z.ξ i / Z.ξ b)) = Z.ξ from funext fun i => by field_simp]
      rw [h, NormalizedFunctionField.chart2, Algebra.adjoin_range_eq_range_aeval]
      exact ⟨_, rfl⟩
    have hu : ∀ l, Z.ξ l / Z.ξ b ∈ Z.chart2 b := fun l => Algebra.subset_adjoin ⟨l, rfl⟩
    have h : (fun i => Z.tripleForm ω a (Z.D i)) =
        ∑ l, (⟨_, hmem l⟩ : Z.chart2 b) • Z.derivationVector (Z.ξ l / Z.ξ b) := by
      funext i
      rw [Z.triple_form_eq_sum_div_coord_pow hIndexWeightEq ω hρ a hb]
      simp [NormalizedFunctionField.derivationVector, Finset.sum_apply, Subalgebra.smul_def]
    rw [h]
    exact Submodule.sum_mem _ fun l _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hu l, rfl⟩)
  · by_contra hNonzero
    obtain ⟨f, hfNeZero2, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hNonzero)
    set v : Fin Z.n → Z.K := fun i => f fun j => if i = j then 1 else 0
    have hf : ∀ w, f w = ∑ i, v i * w i := by
      intro w
      rw [LinearMap.pi_apply_eq_sum_univ f w]
      exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]
    have hδ : ∀ u, (∑ i, v i • Z.D i) u = ∑ i, v i * Z.D i u := by
      intro u
      simp
    have hEvalEq6 : ∀ a, Z.tripleForm ω a (∑ i, v i • Z.D i) = 0 := by
      intro a
      have h : Z.tripleForm ω a (∑ i, v i • Z.D i) = f (fun i => Z.tripleForm ω a (Z.D i)) := by
        rw [hf]
        simp only [NormalizedFunctionField.tripleForm, hδ, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
      rw [h]
      exact LinearMap.mem_ker.mp (hle (Submodule.subset_span ⟨a, rfl⟩))
    have hT := Z.tangent_of_derivation hρ (∑ i, v i • Z.D i)
    have imported_bound_spec : ∀ a b, ∑ l, aeval Z.ξ (ω.c a b l) * (∑ i, v i • Z.D i) (Z.ξ l) = 0 := by
      intro a b
      have hg := ω.glue Z.K Z.ξ _ hT a b Z.o
      rw [Z.one, one_pow, one_mul] at hg
      rw [hg]
      exact mul_eq_zero_of_right _ (hEvalEq6 a)
    obtain ⟨t, ht⟩ := (ω.mvPolynomial_of_separately_polynomial Z.K Z.ξ _ hT).mp imported_bound_spec
    have hPos12 : t = 0 := by
      have h := congrFun ht Z.o
      simp only [Z.one, Derivation.map_one_eq_zero, Pi.smul_apply, smul_eq_mul, mul_one] at h
      exact h.symm
    have hDeltaNonneg : ∑ i, v i • Z.D i = 0 :=
      Z.derivation_eq_zero_of_coords_eq_zero _ fun l => by simpa [hPos12] using congrFun ht l
    have hNz2 : ∀ i, v i = 0 := Fintype.linearIndependent_iff.mp Z.D.linearIndependent v hDeltaNonneg
    exact hfNeZero2 (LinearMap.ext fun w => by simp [hf, hNz2])
  · intro hClosed4 a δ δ'
    have hc := hClosed4 Z.K Z.ξ (fun l => δ (Z.ξ l)) (fun l => δ' (Z.ξ l)) (Z.tangent_of_derivation hρ δ)
      (Z.tangent_of_derivation hρ δ') a Z.o Z.one (by simp [Z.one]) (by simp [Z.one])
    rw [Finset.sum_comm] at hc
    have hExpansion23 : ∀ l, δ' (Z.ξ l) * ∑ j, δ (Z.ξ j) * aeval Z.ξ (pderiv j (ω.c a Z.o l)) -
        δ (Z.ξ l) * ∑ j, δ' (Z.ξ j) * aeval Z.ξ (pderiv j (ω.c a Z.o l)) =
        ∑ j, aeval Z.ξ (pderiv j (ω.c a Z.o l)) *
          (δ (Z.ξ j) * δ' (Z.ξ l) - δ (Z.ξ l) * δ' (Z.ξ j)) := by
      intro l
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [← sub_eq_zero, ← hc]
    simp only [NormalizedFunctionField.tripleForm, map_sum, Derivation.leibniz, smul_eq_mul, derivation_aeval_number_field,
      Derivation.commutator_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by linear_combination hExpansion23 l

end ArithmeticResults.GeneratedCotangent2
