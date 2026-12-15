/- Reading edition
Combines specialization of invertible matrices with height comparisons and polynomial root
estimates to bound transformed coefficients over extensions of uniformly bounded degree.
-/

import P.Hypersurfaces.A.ArithmeticHeightAndDescentStatements
import P.Hypersurfaces.P.PolynomialSpecializationAndMatrixDescent

set_option autoImplicit false
noncomputable section
open MvPolynomial Module
namespace SmoothHypersurfaces2
theorem SpecializationAndDescent.map_form_of_coefficients {n d : ℕ} {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : degreeMonomials n d → A) : map f (formOfCoefficients x) = formOfCoefficients fun α => f (x α) := by
  simp only [formOfCoefficients, map_sum, map_monomial]
theorem SpecializationAndDescent.hom {n d : ℕ} {A : Type} [CommRing A] (x : degreeMonomials n d → A) : (formOfCoefficients x).IsHomogeneous d :=
  IsHomogeneous.sum _ _ _ fun α _ => isHomogeneous_monomial _ (SpecializationAndDescent.indexWeight.1 α.2)
theorem SpecializationAndDescent.transformed_coeffs_specialize (hDescent12 : SubstitutionLaws) {n d : ℕ} {K Ω F L : Type} [Field K] [Field Ω] [Field F] [Field L] (j : K →+* Ω) (f : F →+* L) (x : degreeMonomials n d → K) (y : degreeMonomials n d → F) (g : GL (Fin n) Ω)
    (A : Subring Ω) (ψ : A →+* L) (m1 : ∀ a b, g.val a b ∈ A) (hInvMem41 : ∀ a b, (g⁻¹).val a b ∈ A) (h : ∀ α, ∃ m : j (x α) ∈ A, ψ ⟨_, m⟩ = f (y α)) :
    ∃ (G : GL (Fin n) L) (z : MultiIndex n → A), ∀ α, (z α : Ω) = (subst g.val (map j (formOfCoefficients x))).coeff α ∧ (subst G.val (map f (formOfCoefficients y))).coeff α = ψ (z α) ∧ (α ∉ degreeMonomials n d → z α = 0) := by
  obtain ⟨G, hG⟩ := SpecializationAndDescent.size2 A g m1 hInvMem41
  choose m hm using h
  have e1 := ((hDescent12 n A (formOfCoefficients fun α => ⟨_, m α⟩)).2.2.2.2.2.1 _ A.subtype).1 G.val
  have e2 := ((hDescent12 n A (formOfCoefficients fun α => ⟨_, m α⟩)).2.2.2.2.2.1 _ ψ).1 G.val
  rw [hG, SpecializationAndDescent.map_form_of_coefficients] at e1
  rw [SpecializationAndDescent.map_form_of_coefficients, funext hm] at e2
  have e3 : (Matrix.GeneralLinearGroup.map ψ G).val = G.val.map ψ := rfl
  refine ⟨Matrix.GeneralLinearGroup.map ψ G, fun α => (subst G.val (formOfCoefficients fun α => (⟨_, m α⟩ : A))).coeff α, fun α => ⟨?_, ?_, fun a => ?_⟩⟩
  · rw [SpecializationAndDescent.map_form_of_coefficients]
    exact (coeff_map A.subtype _ α).symm.trans (congrArg (·.coeff α) e1)
  · rw [e3, SpecializationAndDescent.map_form_of_coefficients, ← e2, coeff_map]
  · exact ((hDescent12 n A _).2.2.1 G.val d (SpecializationAndDescent.hom _)).coeff_eq_zero (mt SpecializationAndDescent.indexWeight.2 a)
theorem SpecializationAndDescent.up {L : Type} [Field L] {H H' : ℝ} {x : L} (h : Size2 H x) (l : H ≤ H') : Size2 H' x :=
  ⟨h.1.imp fun _ b => ⟨b.1, b.2.1.trans l, b.2.2⟩, fun ι => (h.2 ι).trans l⟩
theorem SpecializationAndDescent.size_one_zero {L : Type} [Field L] : Size2 (1 : ℕ) (0 : L) :=
  ⟨⟨1, one_pos, le_rfl, by rw [mul_zero]; exact isIntegral_zero⟩, fun ι => by rw [map_zero, norm_zero]; exact Nat.cast_nonneg _⟩
theorem transformed_size_of_specialization : SubstitutionLaws → BoundedDegreeSpecializationLifts → SizeHeightComparison → SpecializedRootSizeBound → TransformedCoefficientSizeTransfer := by
  intro hDescent12 sp sh sr n d p K _ _ x τ g Q u₀ w gen hw hQ
  obtain ⟨u, r₀, u0, h⟩ := sp K (AlgebraicClosure K) (degreeMonomials n d) (Fin p ⊕ (Fin n × Fin n) ⊕ (Fin n × Fin n) ⊕ degreeMonomials n d) x
    (Sum.elim (fun a => algebraMap K _ (τ a)) (Sum.elim (fun q => g.val q.1 q.2) (Sum.elim (fun q => (g⁻¹).val q.1 q.2) fun α => algebraMap K _ (aeval τ (Q α).leadingCoeff)⁻¹))) gen
  generalize algebraMap K (AlgebraicClosure K) = j at hQ h
  refine ⟨u, u0, fun r => ?_⟩
  choose c hc using fun α => sr p (r * r₀) (Q α)
  refine ⟨r * r₀ + 1 + ∑ α ∈ degreeMonomials n d, c α, fun F _ _ y H hr H1 hy n0 sz => ?_⟩
  rw [map_mul] at n0
  obtain ⟨L, _, _, _, A, ψ, fr, hMeas4, hP⟩ := h F y hy (left_ne_zero_of_mul n0)
  have fL : finrank ℚ L ≤ r * r₀ := by
    rw [← finrank_mul_finrank ℚ F L, hr]
    exact Nat.mul_le_mul_left _ fr
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, Prod.forall, Subtype.forall] at hMeas4
  obtain ⟨G, z, hz⟩ := SpecializationAndDescent.transformed_coeffs_specialize hDescent12 j (algebraMap F L) x y g A ψ hMeas4.2.1 hMeas4.2.2.1 fun α => by
    have := hP (X α)
    rwa [aeval_X, aeval_X] at this
  refine ⟨L, inferInstance, inferInstance, inferInstance, G, fL.trans ((Nat.le_succ _).trans (Nat.le_add_right _ _)), fun α => ?_⟩
  rw [(hz α).2.1]
  by_cases a : α ∈ degreeMonomials n d
  · have k := SpecializationAndDescent.exists_specialized_polynomial_relation j (algebraMap F L) ψ hw (right_ne_zero_of_mul n0) hMeas4.1 hP (z α) (hQ α).1 (hMeas4.2.2.2 α a) (by
      rw [(hz α).1]
      exact (hQ α).2)
    exact SpecializationAndDescent.up (hc α L (fun i => algebraMap F L (aeval y (w i) / aeval y u₀)) (ψ (z α)) H fL H1 (fun i => ((sh F _).2.2 L H).1.2 (sz i)) k.1 k.2)
      (SpecializationAndDescent.mono H1 ((Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) a).trans (Nat.le_add_left _ (r * r₀ + 1))))
  · rw [(hz α).2.2 a, map_zero]
    exact SpecializationAndDescent.up SpecializationAndDescent.size_one_zero (SpecializationAndDescent.one2 H1 ((Nat.le_add_left 1 (r * r₀)).trans (Nat.le_add_right _ (∑ α ∈ degreeMonomials n d, c α))))
end SmoothHypersurfaces2
