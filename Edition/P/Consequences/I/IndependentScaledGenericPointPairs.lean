/- Reading edition
Constructs two embeddings into a common field with independent scaled coordinates and
simultaneous specialization to pairs of points in specified charts.
-/

module
public import P.Consequences.A.AlgebraHomSpecializations

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open MvPolynomial

namespace GroupLawGeneratorBounds
variable (S : ProductCompatibility)

theorem exists_independent_scaled_pair {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
    {Z : S.G.RationalPoint2 K₀} (hDataZ : S.specialisations Z = Set.univ) {ζ : Fin (S.r + 1) → K₀} (hζ : Z.Has2 ζ)
    {T₀ : Finset (Fin (S.r + 1))} (hT : AlgebraicIndependent S.E fun t : T₀ => ζ t) :
    ∃ (K₂ : Type) (_ : Field K₂) (_ : Algebra S.k K₂) (_ : Algebra S.E K₂) (_ : IsScalarTower S.k S.E K₂)
      (i i' : K₀ →ₐ[S.E] K₂) (s s' : K₂),
      AlgebraicIndependent S.E (Sum.elim (Sum.elim (fun t : T₀ => i (ζ t)) fun _ : Unit => s)
        (Sum.elim (fun t : T₀ => i' (ζ t)) fun _ : Unit => s')) ∧
      ∀ b b' : Fin (S.r + 1), ζ b ≠ 0 → ζ b' ≠ 0 →
        (∀ j, aeval (fun l => s * (i (ζ l) / i (ζ b))) (S.ρ j) = 0) ∧
        (∀ j, aeval (fun l => s' * (i' (ζ l) / i' (ζ b'))) (S.ρ j) = 0) ∧
        ∀ (p q : S.G.RationalPoint2 S.E) (x y : Fin (S.r + 1) → S.E), p.Has2 x → q.Has2 y → x b ≠ 0 → y b' ≠ 0 →
          SpecializesPolynomialRelations S.E (Sum.elim (fun l => s * (i (ζ l) / i (ζ b))) fun l => s' * (i' (ζ l) / i' (ζ b')))
            (Sum.elim x y) := by
  classical
  have : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  let updatedFamily2 := FractionRing (MvPolynomial Unit S.E)
  let hNearlyUniform : updatedFamily2 := algebraMap (MvPolynomial Unit S.E) updatedFamily2 (X ())
  obtain ⟨L₁, _, _, _, _, i₀, j₀, h₀⟩ := SpecialisationsClosedUnderSubAdd.exists_compositum_injective S.k S.E K₀ updatedFamily2
  obtain ⟨K₂, _, _, _, _, i₁, i₁', h₁⟩ := SpecialisationsClosedUnderSubAdd.exists_compositum_injective S.k S.E L₁ L₁
  refine ⟨K₂, inferInstance, inferInstance, inferInstance, inferInstance, i₁.comp i₀, i₁'.comp i₀, i₁ (j₀ hNearlyUniform),
    i₁' (j₀ hNearlyUniform), ?_, fun b b' hb hb' => ?_⟩
  · have hs : AlgebraicIndependent S.E fun _ : Unit => hNearlyUniform :=
      (MvPolynomial.algebraicIndependent_X Unit S.E).map'
        (f := IsScalarTower.toAlgHom S.E (MvPolynomial Unit S.E) updatedFamily2) (IsFractionRing.injective _ _)
    have h1 := UsesStepsOfStabilizerClosure.algIndep_sum_of_productMap_inj i₀ j₀ h₀ hT hs
    have h2 := UsesStepsOfStabilizerClosure.algIndep_sum_of_productMap_inj i₁ i₁' h₁ h1 h1
    convert h2 using 1
    funext v
    rcases v with (t | u) | (t | u) <;> rfl
  have hSqrtBound3 : hNearlyUniform ≠ 0 := fun h => X_ne_zero (R := S.E) () (IsFractionRing.injective _ updatedFamily2
      (h.trans (map_zero _).symm))
  have thetaLevel : ∀ (f : K₀ →ₐ[S.E] K₂) (c : K₂), c ≠ 0 → ∀ (o : Fin (S.r + 1)), ζ o ≠ 0 →
      ∀ j, aeval (fun l => c * (f (ζ l) / f (ζ o))) (S.ρ j) = 0 := by
    intro f c hc o ho j
    have hm := S.G.map_has_coords S.homogeneous (f.restrictScalars S.k) hζ
    have hfo : f (ζ o) ≠ 0 := (map_ne_zero f).2 ho
    have h := hm.smul (div_ne_zero hc hfo)
    have e : (fun l => c * (f (ζ l) / f (ζ o))) = (c / f (ζ o)) • fun l => (f.restrictScalars S.k) (ζ l) := by
      funext l
      simp only [Pi.smul_apply, smul_eq_mul, AlgHom.coe_restrictScalars']
      ring
    rw [e]
    exact importedLogForms.RationalPoint2.Has2.satisfies_equations S.homogeneous h j
  refine ⟨thetaLevel _ _ ((map_ne_zero i₁).2 ((map_ne_zero j₀).2 hSqrtBound3)) b hb,
    thetaLevel _ _ ((map_ne_zero i₁').2 ((map_ne_zero j₀).2 hSqrtBound3)) b' hb', fun p q x y hp hq hx hy => ?_⟩
  have hBase4 : ∀ (p : S.G.RationalPoint2 S.E) (x : Fin (S.r + 1) → S.E) (o : Fin (S.r + 1)), p.Has2 x → x o ≠ 0 → ζ o ≠ 0 →
      Specializes3 S.E (fun l => i₀ ((ζ o)⁻¹ * ζ l) * j₀ hNearlyUniform) fun l => (x o)⁻¹ * x l * x o := by
    intro p x o hp hx ho
    have hZPow : Z.Specialises2 S.E p := DifferenceEquationsReduction.specialises_of_witt_subst_family_eq_univ S hDataZ S.E p
    have hξ := hζ.smul (inv_ne_zero ho)
    have hx' := hp.smul (inv_ne_zero hx)
    have hs1 := (importedLogForms.RationalPoint2.specialises_iff_normalized_aeval (b := o) hξ hx' (by simp [ho]) (by simp [hx])).1 hZPow
    have J := (specializes_of_relations hs1).pair2 i₀ j₀ h₀ (specializes_transcendental (x o))
    have J' := J.aeval (fun l : Fin (S.r + 1) => X (Sum.inl l) * X (Sum.inr ()))
    simpa using J'
  have J := (hBase4 p x b hp hx hb).pair2 i₁ i₁' h₁ (hBase4 q y b' hq hy hb')
  have e1 : (Sum.elim (fun l => i₁ (j₀ hNearlyUniform) * ((i₁.comp i₀) (ζ l) / (i₁.comp i₀) (ζ b)))
      fun l => i₁' (j₀ hNearlyUniform) * ((i₁'.comp i₀) (ζ l) / (i₁'.comp i₀) (ζ b'))) =
      Sum.elim (fun l => i₁ (i₀ ((ζ b)⁻¹ * ζ l) * j₀ hNearlyUniform)) fun l => i₁' (i₀ ((ζ b')⁻¹ * ζ l) * j₀ hNearlyUniform) := by
    funext v
    rcases v with l | l <;> simp only [Sum.elim_inl, Sum.elim_inr, AlgHom.comp_apply, map_mul, map_inv₀] <;> ring
  have e2 : Sum.elim x y = Sum.elim (fun l => (x b)⁻¹ * x l * x b) fun l => (y b')⁻¹ * y l * y b' := by
    funext v
    rcases v with l | l <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> field_simp
  rw [e1, e2]
  exact J.specializesPolynomialRelations

end GroupLawGeneratorBounds
end ArithmeticResults.LogCotangent2
