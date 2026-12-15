/- Reading edition
Combines local smooth models, simultaneous matrix approximation and integral coefficient
bounds to control heights after global scaling and a change of variables.
-/

import P.Hypersurfaces.A.ArithmeticHeightAndDescentStatements
import P.Hypersurfaces.V.ValuationUnitsAndLogarithmicBounds
set_option autoImplicit false

namespace SmoothHypersurfaces2
open MvPolynomial NumberField IsDedekindDomain
namespace LocalEquivalenceHeightBounds
variable {n : ℕ}
theorem smooth_form_unit_mul {A : Type} [CommRing A] {u : A} (h : IsUnit u) {F : MvPolynomial (Fin n) A} (s : IsSmoothForm2 F) : IsSmoothForm2 (C u * F) :=
  fun k _ φ x a b => by
    simp only [pderiv_C_mul, eval₂_mul, eval₂_C, (h.map φ).mul_right_eq_zero] at a b
    exact s k φ x a b
theorem subst_const_mul {A : Type} [CommRing A] (g : Matrix (Fin n) (Fin n) A) (a : A) (F : MvPolynomial (Fin n) A) : subst g (C a * F) = C a * subst g F :=
  (map_mul _ _ _).trans (congrArg (· * subst g F) (aeval_C _ a))
variable (hSubstLaws2 : SubstitutionLaws) {K : Type} [Field K]
include hSubstLaws2
theorem smul_subst_eq_rescaled_subst (F : MvPolynomial (Fin n) K) (a α : Kˣ) (g γ : GL (Fin n) K) :
    C (α : K) * subst γ.val F = C ((α * a⁻¹ : Kˣ) : K) * subst (g⁻¹ * γ).val (C (a : K) * subst g.val F) := by
  rw [subst_const_mul, (hSubstLaws2 n K F).2.1, ← Units.val_mul, mul_inv_cancel_left, ← mul_assoc, ← C_mul, ← Units.val_mul, inv_mul_cancel_right]
theorem move (O : ValuationSubring K) {a : K} {m : GL (Fin n) K} {G : MvPolynomial (Fin n) K} (v : O.valuation a = 1)
    (h : ∀ i j, m.val i j ∈ O ∧ (m⁻¹).val i j ∈ O) (g : GoodReduction3 O G) : GoodReduction3 O (C a * subst m.val G) := by
  obtain ⟨F, rfl, s⟩ := g
  obtain ⟨m₀, e⟩ := LocalEquivalenceHeightBounds.lift O m h
  obtain ⟨a₀, rfl⟩ : ∃ a₀ : O, O.subtype a₀ = a := ⟨⟨a, (O.valuation_le_one_iff a).1 v.le⟩, rfl⟩
  exact ⟨C a₀ * subst m₀.val F, by rw [map_mul, map_C, ((hSubstLaws2 n O F).2.2.2.2.2.1 K O.subtype).1, e],
    smooth_form_unit_mul ((O.valuation_eq_one_iff a₀).2 v) ((hSubstLaws2 n O F).2.2.2.2.1 m₀ s)⟩
end LocalEquivalenceHeightBounds

theorem height_bound_of_local_equivalence : EliminationExists → SubstitutionLaws → GoodReductionCriterion → ValuationIntegralityCriteria → SizeHeightComparison → BoundedMatrixApproximation → IntegralCoefficientBound → Szpiro2 := by
  classical
  intro el hSubstLaws2 gi interleave2 sh exists_gl_conj_of_reindex hMeasA2 n d r d3
  obtain ⟨e⟩ := el n d
  obtain ⟨c₁, g1⟩ := exists_gl_conj_of_reindex n r
  obtain ⟨c₂, g2⟩ := exists_gl_conj_of_reindex 1 r
  obtain ⟨c, hc⟩ := hMeasA2 n d r d3
  refine ⟨r * (c * (1 + c₁ + c₂)), fun K _ _ hr S F hF inducedMap => ?_⟩
  obtain ⟨P0, D1, linearTerm⟩ := LocalEquivalenceHeightBounds.norm2 S
  obtain ⟨one_le_I_two, alpha_add_three_le_two_pow_I_two⟩ := interleave2.2 K
  have d0 : (d : K) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  obtain ⟨v₀, n0⟩ : ∃ v, v ∉ S := by_contra fun h => by
    obtain ⟨k, q⟩ := (interleave2.1 K _ ((∏ w ∈ S, Ideal.absNorm w.asIdeal + 1 : ℕ) : K)⁻¹ P0).1 fun O o => by
      obtain rfl | ⟨v, rfl⟩ := one_le_I_two O
      · exact ValuationSubring.mem_top _
      · exact (alpha_add_three_le_two_pow_I_two S v (not_not.1 (not_exists.1 h v)) o).elim
    exact P0.ne' (LocalEquivalenceHeightBounds.eq_zero_of_integral_pow_div_succ q)
  have rearrange : C ((1 : Kˣ) : K) * subst (1 : GL (Fin n) K).val F = F := by rw [Units.val_one, Units.val_one, C_1, one_mul, (hSubstLaws2 n K F).1]
  have scaleChain : ∀ (α : Kˣ) (γ : GL (Fin n) K), IsSmoothForm2 (C (α : K) * subst γ.val F) := fun α γ => by
    obtain ⟨a, g, G, q, s⟩ := inducedMap v₀ n0
    rw [LocalEquivalenceHeightBounds.smul_subst_eq_rescaled_subst hSubstLaws2 F a α g γ, ← q]
    exact LocalEquivalenceHeightBounds.smooth_form_unit_mul (Units.isUnit _) ((hSubstLaws2 n K _).2.2.2.2.1 _ (((hSubstLaws2 n _ G).2.2.2.2.2.1 K _).2.2.2.2 s))
  obtain ⟨l, coordGrading⟩ := e.ne K F d0 hF (rearrange ▸ scaleChain 1 1)
  obtain ⟨S₀, h₀⟩ := LocalEquivalenceHeightBounds.exists_finite_exceptional_primes (insert (val F (e.φ l)) (insert (val F (e.φ l))⁻¹ (insert (d : K)⁻¹ (insert 0 (F.support.image F.coeff)))))
  have ch : ∀ v : HeightOneSpectrum (𝓞 K), ∃ (a : Kˣ) (g : GL (Fin n) K), (v ∉ S₀ → a = 1 ∧ g = 1) ∧
      (v ∉ S → GoodReduction3 (v.valuation K).valuationSubring (C (a : K) * subst g.val F)) := fun v => by
    by_cases m : v ∈ S₀
    · by_cases m' : v ∈ S
      · exact ⟨1, 1, fun _ => ⟨rfl, rfl⟩, fun h => (h m').elim⟩
      · obtain ⟨a, g, h⟩ := inducedMap v m'
        exact ⟨a, g, fun h => (h m).elim, fun _ => h⟩
    · have k := h₀ v m
      simp only [Finset.forall_mem_insert, Finset.forall_mem_image] at k
      refine ⟨1, 1, fun _ => ⟨rfl, rfl⟩, fun _ => ?_⟩
      rw [rearrange]
      exact (gi n d e K _ F hF (LocalEquivalenceHeightBounds.valuation_eq_one_of_mem_of_inv_mem _ d0 (natCast_mem _ d) k.2.2.1)).2 ⟨fun α => (em (α ∈ F.support)).elim (fun h => k.2.2.2.2 h)
        fun h => (notMem_support_iff.1 h).symm ▸ k.2.2.2.1, l, LocalEquivalenceHeightBounds.valuation_eq_one_of_mem_of_inv_mem _ coordGrading k.1 k.2.1⟩
  choose a g hUnit20 hGSpec24 using ch
  obtain ⟨s, hs⟩ := LocalEquivalenceHeightBounds.exists_units_to_gl_one_with_ratio K
  obtain ⟨γ, b, prodB, shiftedVertexProduct, hb⟩ := g1 K hr S₀ g fun v m => (hUnit20 v m).2
  obtain ⟨γ', b', hbAux7, bl', hb'⟩ := g2 K hr S₀ (fun v => s (a v)) fun v m => (congrArg s (hUnit20 v m).1).trans (map_one s)
  obtain ⟨α, hα⟩ := hs γ'
  have hG : (C (α : K) * subst γ.val F).IsHomogeneous d := ((hSubstLaws2 n K F).2.2.1 _ d hF).C_mul _
  obtain ⟨h, hh⟩ := hc K hr (b * b' * ∏ w ∈ S, Ideal.absNorm w.asIdeal) _ (Nat.mul_pos (Nat.mul_pos prodB hbAux7) P0) hG fun O o => by
    obtain rfl | ⟨v, rfl⟩ := one_le_I_two O
    · have t : ∀ x : K, x ≠ 0 → (⊤ : ValuationSubring K).valuation x = 1 := fun x z =>
        LocalEquivalenceHeightBounds.valuation_eq_one_of_mem_of_inv_mem _ z (ValuationSubring.mem_top _) (ValuationSubring.mem_top _)
      exact (gi n d e K _ _ hG (t _ d0)).2 ⟨fun _ => ValuationSubring.mem_top _, (e.ne K _ d0 hG (scaleChain α γ)).imp fun _ => t _⟩
    obtain ⟨u, hLeU⟩ := LocalEquivalenceHeightBounds.valuation_nat_factors_eq_one _ o
    obtain ⟨u1, hLeMul3⟩ := LocalEquivalenceHeightBounds.valuation_nat_factors_eq_one _ u
    have mm := fun x => (Valuation.mem_valuationSubring_iff (v.valuation K) x).2
    have w := hb' v 0 0
    simp only [(hα (a v)).1, (hα (a v)).2] at w
    rw [LocalEquivalenceHeightBounds.smul_subst_eq_rescaled_subst hSubstLaws2 F (a v) α (g v) γ]
    refine LocalEquivalenceHeightBounds.move hSubstLaws2 _ (LocalEquivalenceHeightBounds.valuation_eq_one_of_mem_of_inv_mem _ (Units.ne_zero _) (mm _ w.1) (LocalEquivalenceHeightBounds.mem_of_unit_valuation_mul_mem _ hLeMul3 (mm _ w.2))) (fun i j => ⟨mm _ (hb v i j).1, ?_⟩) (hGSpec24 v fun m => alpha_add_three_le_two_pow_I_two S v m hLeU)
    rw [mul_inv_rev, inv_inv]
    exact LocalEquivalenceHeightBounds.mem_of_unit_valuation_mul_mem _ u1 (mm _ (hb v i j).2)
  obtain ⟨H, H1, H2, hFinalCond⟩ := LocalEquivalenceHeightBounds.discriminant_estimates_le_bound c D1 prodB hbAux7 P0 shiftedVertexProduct bl'
  refine ⟨α, γ * h, fun β => ?_⟩
  have y := (sh K _).2.1 H H1 ⟨(hh β).1, fun ι => ((hh β).2 ι).trans H2⟩
  rw [LocalEquivalenceHeightBounds.subst_const_mul, (hSubstLaws2 n K F).2.1, hr] at y
  rw [mul_assoc (r : ℝ), ← linearTerm]
  exact y.trans (mul_le_mul_of_nonneg_left hFinalCond r.cast_nonneg)

end SmoothHypersurfaces2
