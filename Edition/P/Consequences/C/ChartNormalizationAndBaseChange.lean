/- Reading edition
Shows that coordinate normalization preserves chart membership and logarithmic form
values, then derives a base change property using polynomial derivative expansion and
group law hypotheses.
-/

module
public import P.Consequences.L.LogarithmicFormsBaseChange
public import P.Consequences.P.ProjectivePointsAndInvariantFormEvaluation

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open MvPolynomial

namespace importedLogForms.baseChangeChartProperty

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

theorem in_chart_div_coord (hρ : Homogeneous2 ρ) (ω : importedLogForms ρ) {L : Type} [Field L] [Algebra k L] {o b : Fin (r + 1)}
    {ξ : Fin (r + 1) → L} (hξ : ω.InChart2 o ξ) (hb : ω.Λ b = ∅) (h0 : ξ b ≠ 0) :
    ω.InChart2 b fun j => ξ j / ξ b := by
  obtain ⟨P, hP⟩ := RationalPoint2.exists_point_of_equations (ω := ω) hρ hξ.2.2 ⟨o, hξ.1, by rw [hξ.2.1]; exact one_ne_zero⟩
  have hx : (fun j => ξ j / ξ b) = (ξ b)⁻¹ • ξ := funext fun j => by simp [div_eq_inv_mul]
  refine ⟨hb, div_self h0, fun i => ?_⟩
  rw [hx]
  exact RationalPoint2.Has2.satisfies_equations hρ (hP.smul (inv_ne_zero h0)) i

theorem value_normalize_eq (hρ : Homogeneous2 ρ) (ω : importedLogForms ρ) {L : Type} [Field L] [Algebra k L] {o b : Fin (r + 1)}
    {ξ : Fin (r + 1) → L} (hξ : ω.InChart2 o ξ) (hb : ω.Λ b = ∅) (h0 : ξ b ≠ 0) (a : Fin ω.g)
    (D : Derivation k L L) : ω.value2 a b (fun j => ξ j / ξ b) D = ω.value2 a o ξ D := by
  rw [value_eq_sum_chart_derivatives hρ hξ h0 a D]
  simp [importedLogForms.value2, hb]

end importedLogForms.baseChangeChartProperty

open importedLogForms.baseChangeChartProperty in
theorem importedLogForms.baseChangeChartProperty (derivExpansion : PolynomialDerivativeExpansion) {k : Type} [Field k] [NumberField k] {r : ℕ}
    {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (hρ : Homogeneous2 ρ) (ω : importedLogForms ρ) (G : ω.importedGroupLaw)
    (hSpanning5 : ω.Spanning2) (hClosed4 : ω.Closed2) (K : Type) [Field K] [Algebra k K] (o₁ : Fin (r + 1))
    (ζ : Fin (r + 1) → K) (hgen : ω.IsGenericPoint2 o₁ ζ) (hΛ : ∀ b, ω.Λ b = ∅) {k' : Type} [Field k'] (f : k →+* k')
    {K' : Type} [Field K'] [Algebra k' K'] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K')
    (hξ : (ω.baseChange2 f).InChart2 o ξ) : (ω.baseChange2 f).HasRegularRatioDerivatives o ξ := by
  intro D hD b l
  by_cases h0 : ξ b = 0
  · simp [h0]
  have hRhoBound2 : Homogeneous2 fun i => map f (ρ i) := fun i => ⟨_, ((hρ i).choose_spec).map f⟩
  set x : Fin (r + 1) → K' := fun j => ξ j / ξ b
  have hx' : (ω.baseChange2 f).InChart2 b x := in_chart_div_coord hRhoBound2 _ hξ (hΛ b) h0
  obtain ⟨d, hd⟩ := derivExpansion k r ι ρ hρ ω G hSpanning5 hClosed4 K o₁ ζ hgen b (hΛ b)
  letI : Algebra k k' := f.toAlgebra
  letI : Algebra k K' := ((algebraMap k' K').comp f).toAlgebra
  haveI : IsScalarTower k k' K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hf : ∀ a, algebraMap k' K' (f a) = algebraMap k K' a := fun _ => rfl
  have hx : ω.InChart2 b x := (importedLogForms.in_chart_base_change_iff f ω hf b x).1 hx'
  have h := hd K' x hx (D.restrictScalars k) l
  change D (ξ l / ξ b) = _ at h
  rw [h]
  refine Subalgebra.sum_mem _ fun a _ => Subalgebra.mul_mem _ ?_ ?_
  · have hWitness : ω.value2 a b x (D.restrictScalars k) = (ω.baseChange2 f).value2 a o ξ D := by
      rw [← value_normalize_eq hRhoBound2 _ hξ (hΛ b) h0 a D, importedLogForms.value_base_change f ω hf]
      rfl
    obtain ⟨c, hc⟩ := hD a
    rw [hWitness, ← hc]
    exact Subalgebra.algebraMap_mem _ c
  · rw [← aeval_map_of_compatible f hf, ← MvPolynomial.aeval_range]
    exact ⟨_, rfl⟩

end ArithmeticResults.LogCotangent2
