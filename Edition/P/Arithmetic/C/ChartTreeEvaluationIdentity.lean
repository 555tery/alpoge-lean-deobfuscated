/- Reading edition
Combines the inverse relation between chart factors with polynomial substitution
identities to establish the evaluation formula for iterated substitutions along a chart
tree.
-/

module
public import P.Arithmetic.A.AuxiliaryPolynomialChartRequirements

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.AuxVar
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

theorem ImplicitChartRelation.mul_inverse_factor_eq_one {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} {Φ : filtrationScore K R s H} {g : ℕ} {y : R}
    {ξ : Fin s → R} (E : ImplicitChartRelation p K Φ g y ξ) : E.M * E.M' = 1 := by
  have key : ∀ u u' a b : R, u * b = 1 → u' * a = 1 → -(u * a) * -(u' * b) = 1 :=
    fun u u' a b hb ha => by linear_combination (u' * a) * hb + ha
  exact key _ _ _ _ E.hu E.hu'

theorem eval_aeval_eq_eval_substitution {R A σ : Type} [CommRing R] [CommRing A] (φ : R →+* A)
    (g : σ → MvPolynomial σ R) (x : σ → A) (Q : MvPolynomial σ R) :
    eval₂ φ x (aeval g Q) = eval₂ φ (fun v => eval₂ φ x (g v)) Q := by
  refine MvPolynomial.induction_on (motive := fun Q =>
    eval₂ φ x (aeval g Q) = eval₂ φ (fun v => eval₂ φ x (g v)) Q) Q ?_ ?_ ?_
  · intro a
    simp [aeval_C, algebraMap_eq, eval₂_C]
  · intro P Q hP hQ
    simp only [map_add, eval₂_add, hP, hQ]
  · intro P v hP
    simp only [map_mul, eval₂_mul, aeval_X, eval₂_X, hP]

theorem eval_scaled_chart_substitution {R A : Type} [CommRing R] [CommRing A] (φ : R →+* A) {s m : ℕ} (i₀ : Fin s)
    (η : Fin m → ChartPolynomial R s m) (M' : R) (N : ℕ) (Q : ChartPolynomial R s m) (x : Fin s × Fin m → A) :
    eval₂ φ x (scaledRowSubstitution i₀ η M' N Q) =
      φ M' ^ N * eval₂ φ (fun v => if v.1 = i₀ then eval₂ φ x (η v.2) else x v) Q := by
  rw [scaledRowSubstitution, eval₂_mul, eval₂_C, map_pow, eval_aeval_eq_eval_substitution]
  congr 2
  funext v
  split_ifs <;> simp [eval₂_X]

end ArithmeticCore.UniformSelection.AuxVar

open MvPolynomial ArithmeticCore.UniformSelection.AuxVar in
theorem ArithmeticCore.UniformSelection.AuxVar.chart_tree_evaluation_identity : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    ArithmeticCore.UniformSelection.AuxVar.ChartTreeEvaluationIdentity p K := by
  intro p _ K _ _ s g H m N B R _ _ _ Φ 𝒯 η hη Q₀ A _ _ z β
  have key : ∀ n β, 𝒯.rk β ≤ n →
      eval₂ z.f.toRingHom (fun v => (z.x 𝒯.root v.1).coeff ((v.2 : ℕ) + 1)) Q₀ =
        z.f (𝒯.jac β) ^ N * eval₂ z.f.toRingHom (fun v => (z.x β v.1).coeff ((v.2 : ℕ) + 1))
          (iterateChartSubstitution p K 𝒯 η N Q₀ n β) := by
    intro n
    induction n with
    | zero =>
      intro β hβ
      have hr : β = 𝒯.root := by
        by_contra h
        have hlt := (𝒯.step β h).1
        omega
      subst hr
      simp [iterateChartSubstitution, 𝒯.hJacRoot]
    | succ n ih =>
      intro β hβ
      by_cases hr : β = 𝒯.root
      · subst hr
        simp [iterateChartSubstitution, 𝒯.hJacRoot]
      · have hlt := (𝒯.step β hr).1
        have hsub : (fun v : Fin s × Fin m => if v.1 = 𝒯.pos β then
              eval₂ z.f.toRingHom (fun v => (z.x β v.1).coeff ((v.2 : ℕ) + 1)) (η β v.2)
            else (z.x β v.1).coeff ((v.2 : ℕ) + 1)) =
            fun v => (z.x (𝒯.par β) v.1).coeff ((v.2 : ℕ) + 1) := by
          funext v
          split_ifs with hWitness
          · rw [hWitness]
            exact (hη β hr A z.f (z.x (𝒯.par β) (𝒯.pos β)) (z.x β) (z.level2 _ _) (z.level2 β) (z.rel β hr) v.2).symm
          · exact (z.target_matches β hr v.1 hWitness ((v.2 : ℕ) + 1) (by omega)).symm
        have hPowProductOne : z.f (𝒯.E β hr).M ^ N * z.f (𝒯.E β hr).M' ^ N = 1 := by
          rw [← mul_pow, ← map_mul, ImplicitChartRelation.mul_inverse_factor_eq_one, map_one, one_pow]
        have hfe : iterateChartSubstitution p K 𝒯 η N Q₀ (n + 1) β =
            scaledRowSubstitution (𝒯.pos β) (η β) (𝒯.E β hr).M' N (iterateChartSubstitution p K 𝒯 η N Q₀ n (𝒯.par β)) := by
          simp only [iterateChartSubstitution, dif_neg hr]
        rw [hfe, eval_scaled_chart_substitution, hsub, ih (𝒯.par β) (by omega), 𝒯.jacStep β hr, map_mul, mul_pow]
        linear_combination (-(z.f (𝒯.jac (𝒯.par β)) ^ N * eval₂ z.f.toRingHom
          (fun v => (z.x (𝒯.par β) v.1).coeff ((v.2 : ℕ) + 1)) (iterateChartSubstitution p K 𝒯 η N Q₀ n (𝒯.par β)))) * hPowProductOne
  exact key _ β le_rfl
