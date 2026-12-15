/- Reading edition
Combines bounded integral representatives with finite matrix coset decompositions to prove
finiteness of smooth homogeneous forms up to invertible S-integral coordinate changes.
-/

import P.Hypersurfaces.A.ArithmeticHeightAndDescentStatements
import P.Hypersurfaces.F.FiniteHomogeneousFormsAndScaling

set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
namespace SmoothHypersurfaces2
open FiniteFormReduction

theorem FiniteFormReduction.good_reduction_map_of_smooth (hSubstLaws : SubstitutionLaws) {n : ℕ} {R K : Type} [CommRing R] [Field K] (f : R →+* K) (O : ValuationSubring K)
    (hO : ∀ x, f x ∈ O) (F : MvPolynomial (Fin n) R) (hF : IsSmoothForm2 F) : GoodReduction3 O (map f F) := by
  refine ⟨map (f.codRestrict O hO) F, ?_, ((hSubstLaws n R F).2.2.2.2.2.1 O _).2.2.2.2 hF⟩
  rw [map_map]; rfl

theorem FiniteFormReduction.exists_finite_representatives_of_size_bound (hSubstLaws : SubstitutionLaws) (hValIntegrality : ValuationIntegralityCriteria) (ta : IntegralScalingGradientBound) (hChangeVars : ValuationChangeOfVariablesBounds) (la : FiniteSIntegralMatrixCosets) {n d : ℕ} (hd : 3 ≤ d)
    {K : Type} [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K))) (H : ℝ) (G : MvPolynomial (Fin n) K) :
    ∃ U : Set (MvPolynomial (Fin n) K), U.Finite ∧ ∀ (F : MvPolynomial (Fin n) (S.integer K)) (g : GL (Fin n) K),
      F.IsHomogeneous d → IsSmoothForm2 F → subst g.val (map (algebraMap (S.integer K) K) F) = G →
      (∀ α, IntegralSize H (G.coeff α)) → ∃ u : GL (Fin n) (S.integer K), map (algebraMap (S.integer K) K) (subst (u⁻¹).val F) ∈ U := by
  obtain ⟨c', hc'⟩ := ta n d (Module.finrank ℚ K) (by omega)
  by_cases hG : G.IsHomogeneous d ∧ IsSmoothForm2 G ∧ ∀ α, IntegralSize H (G.coeff α)
  swap
  · refine ⟨∅, Set.finite_empty, fun F g h1 h2 h3 h4 => (hG ⟨?_, ?_, h4⟩).elim⟩
    · rw [← h3]; exact (hSubstLaws n K _).2.2.1 _ _ (h1.map _)
    · rw [← h3]; exact (hSubstLaws n K _).2.2.2.2.1 g (((hSubstLaws n (S.integer K) F).2.2.2.2.2.1 K _).2.2.2.2 h2)
  obtain ⟨b, D, hb, hD, -, t1, t2, -⟩ := hc' K G (max H 1) le_rfl (le_max_right _ _) hG.1 hG.2.1 fun α =>
    ⟨⟨1, one_pos, by rw [Nat.cast_one]; exact le_max_right _ _, by rw [Nat.cast_one, one_mul]; exact (hG.2.2 α).1⟩,
      fun ι => ((hG.2.2 α).2 ι).trans (le_max_left _ _)⟩
  obtain ⟨T, hT⟩ := la n (d * D) K S (Nat.mul_pos (by omega) hD)
  refine ⟨(fun g₀ : GL (Fin n) K => subst g₀.val (C ((b : K) ^ d) * G)) '' T, T.finite_toSet.image _,
    fun F g h1 h2 h3 _ => ?_⟩
  obtain ⟨g', hg'⟩ := exists_gl_val_eq_smul (b : K) (Nat.cast_ne_zero.2 hb.ne') g
  have hMapEq := h1.map (algebraMap (S.integer K) K)
  have e : subst g'.val (map (algebraMap (S.integer K) K) F) = C ((b : K) ^ d) * G := by
    rw [← h3, hg']; exact (hSubstLaws n K _).2.2.2.1 _ _ d hMapEq
  have loc : ∀ v ∉ S, ∀ i j, ((d * D : ℕ) : K) * g'.val i j ∈ (v.valuation K).valuationSubring ∧
      ((d * D : ℕ) : K) * (g'⁻¹).val i j ∈ (v.valuation K).valuationSubring := by
    intro v hWitness
    have hO : ∀ x : S.integer K, algebraMap (S.integer K) K x ∈ (v.valuation K).valuationSubring :=
      fun x => S.integer_valuation_le_one K x hWitness
    obtain ⟨n1, hn1Le, hEncodeSpec⟩ := hChangeVars n d K (v.valuation K).valuationSubring _ hMapEq
    refine hEncodeSpec g' _ hd (natCast_mem _ _) (fun α => ⟨?_, ?_⟩) ?_ ?_
    · rw [coeff_map]; exact hO _
    · rw [e]
      exact (hValIntegrality.1 K 1 _ one_pos).2 ⟨0, by rw [pow_zero, one_mul]; exact t1 α⟩ _ (by rw [Nat.cast_one, map_one])
    · rw [Nat.cast_mul]; exact hn1Le _ _ (natCast_mem _ _) (n1 (good_reduction_map_of_smooth hSubstLaws _ _ hO F h2))
    · rw [Nat.cast_mul, mul_comm]
      refine (hChangeVars n d K _ _ ((hSubstLaws n K _).2.2.1 _ _ hMapEq)).2.1 _ _ (natCast_mem _ _) ?_
      rw [e]; exact t2 _
  obtain ⟨g₀, hg₀, u, hu⟩ := hT g'⁻¹ fun i j =>
    ⟨fun v hWitness => (loc v hWitness i j).2, fun v hWitness => by rw [inv_inv]; exact (loc v hWitness i j).1⟩
  refine ⟨u, g₀, hg₀, ?_⟩
  show subst g₀.val (C ((b : K) ^ d) * G) = _
  rw [((hSubstLaws n (S.integer K) F).2.2.2.2.2.1 K _).1, ← e, (hSubstLaws n K _).2.1, mul_eq_map_inv_of_inv_eq_mul_map _ g' g₀ u hu]

theorem s_integral_orbit_finiteness : SubstitutionLaws → ValuationIntegralityCriteria → IntegralScalingGradientBound → ValuationChangeOfVariablesBounds → FiniteSIntegralMatrixCosets → IntegralCoefficientBound → SIntegralOrbitFiniteness := by
  intro hSubstLaws hValIntegrality ta hChangeVars la hAuxEncode n d hd K _ _ S hS
  have hN : 0 < ∏ w ∈ hS.toFinset, Ideal.absNorm w.asIdeal := Finset.prod_pos fun w _ =>
    Nat.pos_of_ne_zero fun h => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  have sub : ∀ O : ValuationSubring K, O.valuation ((∏ w ∈ hS.toFinset, Ideal.absNorm w.asIdeal : ℕ) : K) = 1 →
      ∀ x : S.integer K, algebraMap (S.integer K) K x ∈ O := by
    intro O hO x
    rcases (hValIntegrality.2 K).1 O with rfl | ⟨v, rfl⟩
    · exact ValuationSubring.mem_top _
    · exact S.integer_valuation_le_one K x fun hWitness => (hValIntegrality.2 K).2 hS.toFinset v (hS.mem_toFinset.2 hWitness) hO
  generalize (∏ w ∈ hS.toFinset, Ideal.absNorm w.asIdeal) = N at hN sub
  obtain ⟨c, hc⟩ := hAuxEncode n d (Module.finrank ℚ K) hd
  have hc := hc K rfl N
  generalize (c * ((N : ℝ) * |(discr K : ℝ)|) ^ c : ℝ) = H at hc
  choose U hU hU' using exists_finite_representatives_of_size_bound hSubstLaws hValIntegrality ta hChangeVars la (n := n) hd S H
  have hf := finite_homogeneous_with_coeffs_in_finite (n := n) d _ (NumberField.Embeddings.finite_of_norm_le K ℂ H)
  refine ⟨_, (hf.biUnion fun G _ => hU G).preimage
    (map_injective (algebraMap (S.integer K) K) Subtype.val_injective).injOn, fun F h1 h2 => ?_⟩
  obtain ⟨g, hg⟩ := hc (map (algebraMap (S.integer K) K) F) hN (h1.map _) fun O hO => good_reduction_map_of_smooth hSubstLaws _ O (sub O hO) F h2
  obtain ⟨u, hu⟩ := hU' _ F g h1 h2 rfl hg
  refine ⟨subst (u⁻¹).val F, Set.mem_iUnion₂.2 ⟨_, ⟨(hSubstLaws n K _).2.2.1 _ _ (h1.map _), hg⟩, hu⟩, u, ?_⟩
  rw [(hSubstLaws n (S.integer K) F).2.1, u.inv_mul, (hSubstLaws n (S.integer K) F).1]

end SmoothHypersurfaces2
