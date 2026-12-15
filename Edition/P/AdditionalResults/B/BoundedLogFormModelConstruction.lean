/- Reading edition
Combines projective models and cotangent presentations to construct bounded logarithmic
forms with empty boundary, compatible group laws and a generic point.
-/

import P.AdditionalResults.Q.QuantitativeAbelianChartConditions
import P.Consequences.C.ChangingEquationsForLogarithmicForms
import P.AdditionalResults.G.GenericPointsAndReducedDivisorBounds
import P.Vojta.B.BoundedIntegerPolynomialClosure
import P.Vojta.G.GrowthIterationAndJumpClosure

namespace AbelianSetting2

open CategoryTheory AlgebraicGeometry MonObj NumberField Module MvPolynomial ArithmeticResults.LogCotangent2 ArithmeticCore.V.Vojta

namespace BoundedLogFormModels

theorem aeval_smul_of_isHomogeneous19 {R S σ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : S) (x : σ → S) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  ring

theorem aeval_rep_eq_zero_iff_of_isHomogeneous5 {k : Type} [Field k] {r : ℕ} {κ : Type} {ρ : κ → MvPolynomial (Fin (r + 1)) k}
    {ω : importedLogForms ρ} {E L : Type} [Field E] [Field L] [Algebra k L] [Algebra E L] {P : ω.RationalPoint2 L}
    {x : Fin (r + 1) → L} (h : P.Has2 x) {q : MvPolynomial (Fin (r + 1)) E} {e : ℕ} (hq : q.IsHomogeneous e) :
    aeval P.1.rep q = 0 ↔ aeval x q = 0 := by
  obtain ⟨u, hu, hx⟩ := importedLogForms.RationalPoint2.Has2.exists_finite_approx_smul h (importedLogForms.RationalPoint2.has_rep P)
  rw [hx, aeval_smul_of_isHomogeneous19 hq, mul_eq_zero, or_iff_right (pow_ne_zero _ hu)]

theorem bounded_mono238 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) :
    Bounded2 g' P :=
  (polynomial_bound_properties2 σ σ g g' P P).1 h hP

theorem sized_mono {k : Type} [Field k] {r g g' : ℕ} {θ : k} {p : MvPolynomial (Fin (r + 1)) k} (h : g ≤ g')
    (hp : Sized2 g θ p) : Sized2 g' θ p := by
  obtain ⟨q, hq, rfl⟩ := hp
  exact ⟨q, bounded_mono238 h hq, rfl⟩

theorem laws_of_size_mono {k : Type} [Field k] {r : ℕ} {κ : Type} {ρ : κ → MvPolynomial (Fin (r + 1)) k}
    {ω : importedLogForms ρ} {G : ω.importedGroupLaw} {g g' : ℕ} {θ : k} (h : g ≤ g') (hG : G.LawsOfSize2 g θ) :
    G.LawsOfSize2 g' θ := fun j l => by
  obtain ⟨q, hq, e⟩ := hG j l
  exact ⟨q, bounded_mono238 h hq, e⟩

theorem le_self_of_iteratedLift {G G' : ℕ → ℕ} (hIndexJ : IteratedLift 1 G G') (g : ℕ) : g ≤ G g := (hIndexJ.1.lowerTail g).le

theorem double_apply_le_lift {G G' : ℕ → ℕ} (hIndexJ : IteratedLift 1 G G') (g : ℕ) : G (G g) ≤ G' g :=
  (IteratedLift.lift (i := 0) hIndexJ).le (i := 2) le_rfl (by norm_num)

theorem comp_add_le_of_iteratedLift {G G' : ℕ → ℕ} (hIndexJ : IteratedLift 1 G G') (g d : ℕ) : G (G g + d) ≤ G' (g + d) := by
  have hG := hIndexJ.1
  have h1 : G g ≤ G^[1] (g + d) := hG.1 (Nat.le_add_right g d)
  have h2 : d ≤ G^[1] (g + d) := hG.up (i := 0) (Nat.le_add_left d g) (by norm_num)
  exact (IteratedLift.lift (i := 0) hIndexJ).le (hG.growth_le_step (hG.val_add_le h1 h2)) (by norm_num)

theorem mul_nested_apply_le_lift {G G' : ℕ → ℕ} (hIndexJ : IteratedLift 1 G G') (g d : ℕ) : d * G (G g + d) ≤ G' (g + d) := by
  have hG := hIndexJ.1
  have h1 : G g ≤ G^[1] (g + d) := hG.1 (Nat.le_add_right g d)
  have h2 : d ≤ G^[1] (g + d) := hG.up (i := 0) (Nat.le_add_left d g) (by norm_num)
  have h3 : G (G g + d) ≤ G^[3] (g + d) := hG.growth_le_step (hG.val_add_le h1 h2)
  have h4 : d ≤ G^[3] (g + d) := hG.up (i := 0) (Nat.le_add_left d g) (by norm_num)
  exact (IteratedLift.lift (i := 0) hIndexJ).le (hG.val_prod_le_add h4 h3) (by norm_num)

variable {K : Ground2} {A : AbelianVariety2 K} {r : ℕ} {c : A.importedCharts (r + 1)}

theorem exists_bounded_log_form_model (projModel : ProjectiveGroupModel) (presentation : OrdinaryCotangentRealization) (closed_locus_and_inclusion_properties : ClosedLocusAndInclusionProperties)
    {G : ℕ → ℕ} (resize : BoundedLogFormReconstruction G) [NumberField K] {g : ℕ} {θ : K} (hc : c.DataAndLawsOfSize g θ) :
    ∃ (m : ℕ) (ρ : Fin m → MvPolynomial (Fin (r + 1)) K) (ω : importedLogForms ρ) (G₁ : ω.importedGroupLaw)
      (f : Additive (A.RationalPoint2 (algebraMap K Algebraic2)) ≃+ G₁.RationalPoint2 Algebraic2) (L : Type) (_ : Field L)
      (_ : Algebra K L) (o : Fin (r + 1)) (ζ : Fin (r + 1) → L), Homogeneous2 ρ ∧ ω.Spanning2 ∧ ω.Closed2 ∧
      (∀ b, ω.Λ b = ∅) ∧ DataOfSize2 (G g) θ ρ ω ∧ G₁.LawsOfSize2 g θ ∧ ω.IsGenericPoint2 o ζ ∧
      ∀ P x, (f (.ofMul P)).Has2 x ↔ c.RepresentsPoint P x := by
  obtain ⟨hadj, hErrorBound3, m, n, ρ, law, hsize, hρ, hRhoAux5, hLawAux, hDistEq, hExpansion⟩ := hc
  obtain ⟨n₀, ρ₀, pt2, G₀, f₀, hBoundAux, hRhoBase, hGBase, hLambdaLe, hf₀⟩ :=
    AbelianHeightBoundTransfer.exists_projective_group_model projModel presentation c
  have hirr := HomogeneousGenericPoints.irreducible_zero_locus_empty closed_locus_and_inclusion_properties hBoundAux hLambdaLe hf₀
  obtain ⟨L, _, _, o, ζ, hMkEq2, hZRelations, hExtensionAux9, hζ⟩ := HomogeneousGenericPoints.exists_limit_of_approx (E := Algebraic2) hBoundAux hirr
  have hgen : pt2.IsGenericPoint2 o ζ := HomogeneousGenericPoints.isGenericPoint_of_homogeneous_vanishing hBoundAux hLambdaLe hMkEq2 hZRelations hExtensionAux9
    fun q m hq => HomogeneousGenericPoints.generic_aeval_zero_iff_vanishes hBoundAux hirr hMkEq2 hζ hq
  haveI : IsAlgClosure K Algebraic2 := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) K⟩
  let S : ProductCompatibility := @ProductCompatibility.mk K _ _ r (Fin n₀) ρ₀ hBoundAux pt2 G₀ hRhoBase hGBase Algebraic2 _ _ _
  have hInvSmul : ∀ (p : G₀.RationalPoint2 Algebraic2) x, p.Has2 x → c.RepresentsPoint (f₀.symm p).toMul x := fun p x hp =>
    (hf₀ _ x).1 (by rw [ofMul_toMul, AddEquiv.apply_symm_apply]; exact hp)
  have hExpansionAux5 : S.DefinesVanishingIdeal ρ := fun q e hq => by
    rw [← hExpansion q e hq]
    constructor
    · intro h P y hy
      exact (aeval_rep_eq_zero_iff_of_isHomogeneous5 ((hf₀ P y).2 hy) hq).1 (h _)
    · intro h p
      exact h _ _ (hInvSmul p _ (importedLogForms.RationalPoint2.has_rep p))
  have hGrowthAux3 : ∀ (P Q : S.G.RationalPoint2 S.E) x y, P.Has2 x → Q.Has2 y → (∃ j l, aeval (Sum.elim x y) (law j l) ≠ 0) ∧
      ∀ j l, aeval (Sum.elim x y) (law j l) ≠ 0 → (P - Q).Has2 fun l => aeval (Sum.elim x y) (law j l) := by
    intro P Q x y hP hQ
    obtain ⟨h1, h2⟩ := hDistEq _ _ x y (Set.subset_univ _) (Set.subset_univ _) (hInvSmul P x hP) (hInvSmul Q y hQ)
    refine ⟨h1, fun j l hjl => ?_⟩
    have h3 := (hf₀ _ _).2 (h2 j l hjl)
    rwa [ofMul_mul, ofMul_inv, map_add, map_neg, ofMul_toMul, ofMul_toMul, AddEquiv.apply_symm_apply,
      AddEquiv.apply_symm_apply, ← sub_eq_add_neg] at h3
  obtain ⟨ω₁, G₁, e, hTypeZero, hBoxSpec, hDeriv5, hData4, hOmegaAux7, hGenusB, he⟩ :=
    resize S hLambdaLe L o ζ hgen g m n θ ρ law hadj hErrorBound3 hsize hρ hExpansionAux5 hRhoAux5 hLawAux hGrowthAux3
  exact ⟨m, ρ, ω₁, G₁, f₀.trans e, L, inferInstance, inferInstance, o, ζ, hρ, hTypeZero, hBoxSpec, hDeriv5, hData4, hOmegaAux7,
    hGenusB, fun P x => (he _ x).trans (hf₀ P x)⟩

end BoundedLogFormModels

end AbelianSetting2
