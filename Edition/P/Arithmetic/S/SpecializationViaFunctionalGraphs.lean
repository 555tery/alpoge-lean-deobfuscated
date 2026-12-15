/- Reading edition
Builds subrings of K × S whose second coordinate is determined by the first, and uses them
to show that a bounded field presentation admits a specialization sending coordinates and
generators to chosen values.
-/

module
public import P.Arithmetic.E.EliminationTreeFrameworkStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.PolyNorms.FunctionalGraphs
open ArithmeticCore.UniformSelection.Core MvPolynomial

section
variable {K S ι : Type} [CommRing K] [CommRing S] {Γ : Subring (K × S)}

theorem functional_graph_snd_unique (h : IsFunctionalGraph Γ) {a : K} {c c' : S} (h₁ : (a, c) ∈ Γ) (h₂ : (a, c') ∈ Γ) : c = c' :=
  sub_eq_zero.1 (h _ (by simpa using Γ.sub_mem h₁ h₂))

theorem aeval_pair_mem2 {x : ι → K} {y : ι → S} (h : ∀ i, (x i, y i) ∈ Γ) (P : MvPolynomial ι ℤ) :
    (aeval x P, aeval y P) ∈ Γ := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [eq_intCast, map_intCast, map_intCast]
    exact intCast_mem Γ a
  | add P Q hP hQ =>
    rw [map_add, map_add]
    exact Γ.add_mem hP hQ
  | mul_X P i hP =>
    rw [map_mul, map_mul, aeval_X, aeval_X]
    exact Γ.mul_mem hP (h i)

theorem exists_functional_graph_of_injective {A : Type} [CommRing A] (e : A →+* K) (he : Function.Injective e) (ρ : A →+* S) :
    ∃ Γ : Subring (K × S), IsFunctionalGraph Γ ∧ ∀ a, (e a, ρ a) ∈ Γ := by
  refine ⟨(e.prod ρ).range, ?_, fun a => ⟨a, rfl⟩⟩
  rintro c ⟨a, ha⟩
  obtain rfl : a = 0 := he ((congrArg Prod.fst ha).trans (map_zero e).symm)
  exact (congrArg Prod.snd ha).symm.trans (map_zero ρ)

theorem eval_comp_rename_inr_eq_aeval (T : ι → S) :
    (evalParameters Empty.elim T).comp (rename (Sum.inr : ι → Empty ⊕ ι)).toRingHom = (aeval T).toRingHom :=
  MvPolynomial.ringHom_ext (fun a => by rw [eq_intCast, map_intCast, map_intCast]) fun i => by simp [evalParameters]

theorem evalSum_rename_inr (T : ι → S) (P : MvPolynomial ι ℤ) : evalParameters Empty.elim T (rename .inr P) = aeval T P :=
  DFunLike.congr_fun (eval_comp_rename_inr_eq_aeval T) P

theorem evalConstraint_map_rename_inr (T : ι → S) (Θ : S) (q : Polynomial (MvPolynomial ι ℤ)) :
    evalConstraintExpr Empty.elim T Θ (q.map (rename .inr).toRingHom) = q.eval₂ (aeval T).toRingHom Θ := by
  rw [evalConstraintExpr, Polynomial.eval₂_map, eval_comp_rename_inr_eq_aeval]
end

theorem exists_functional_graph_of_presentation {X b s : ℕ} {Φ : Type} {Θ : IntegralFunctionRing s} {f : Φ → ThetaField Θ}
    (R : BoundedFieldPresentation X b Θ f) {S : Type} [CommRing S] {T : Fin s → S} {ϑ : S} {v : Φ → S}
    (h₁ : IsUnit (aeval T R.dl)) (h₂ : (minpoly (IntegerPolynomialRing s) Θ).eval₂ (aeval T).toRingHom ϑ = 0)
    (h₃ : ∀ φ, aeval T R.dl * v φ = (R.el φ).eval₂ (aeval T).toRingHom ϑ) :
    ∃ Γ : Subring (ThetaField Θ × S), IsFunctionalGraph Γ ∧ (∀ i, (coordinateVariable2 _ i, T i) ∈ Γ) ∧ ∀ φ, (f φ, v φ) ∈ Γ := by
  obtain ⟨-, -, ρ, hT, hWitness⟩ := R.spec S T ϑ v h₁ h₂ h₃
  obtain ⟨Γ, h, hΓ⟩ := @exists_functional_graph_of_injective _ _ _ _ R.A R.ring R.ι R.inj ρ
  exact ⟨Γ, h, fun i => R.lift.1 i ▸ hT i ▸ hΓ _, fun φ => R.lift.2 φ ▸ hWitness φ ▸ hΓ _⟩

end ArithmeticCore.UniformSelection.PolyNorms.FunctionalGraphs
