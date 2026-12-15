/- Reading edition
Combines point and subgroup estimates with a chart representative of the identity to
establish a bound for the lifted growth function.
-/

module
public import P.Consequences.S.SubgroupTranslationInvariance
public import P.Consequences.G.GrowthBoundsForIntegralPointTransfer

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open MvPolynomial ArithmeticCore.V.Vojta

open PolynomialQuotientMapStatement PointRelationConstruction IntegralApproximationReduction in
theorem lift_subgroup_bound_at_identity : PolynomialQuotientMapStatement := by
  intro G G' hIndexJ hT hG3 hSLe7 hConst S g θ hA L _ _ _ _ δ pivot2 b T H hδ hH o e he h0
  classical
  obtain ⟨Ω, _, _, _, _, Z, Φ, ζ, n, N, f, V, hDataZ, hMkEq2, hZNondeg, hn, hUpperBound11, hV, hStructure,
      hfh, hfe, hLinAll, hClosed4, hinv⟩ :=
    exists_translation_invariant_point hIndexJ.1 hT hG3 hSLe7 hConst S hA hδ hH he h0
  have hPow20 : G^[5] g + 15 ≤ G^[20] g := by
    have := hIndexJ.1.add_le_iterate 15 (G^[5] g)
    rwa [← Function.iterate_add_apply] at this
  have hbound : 3 * n + 30 ≤ G^[99] g := by
    have := three_mul_iterate_twenty_add_le hIndexJ.1 g
    omega
  have h5 : 5 ≤ G^[99] g := by omega
  refine ⟨n, f, V, hn.ne', hUpperBound11.trans (iterate_le_lift_of_le_iterate hIndexJ h5),
      hV.mono (iterate_le_lift_of_le_iterate hIndexJ hbound), hStructure, hfe,
    fun p x hx hxo hxSpec8 => ?_⟩
  have hZAux : Z.Specialises2 S.E p := by
    have : p ∈ S.specialisations Z := by rw [hZNondeg]; trivial
    exact this
  obtain ⟨J, hJ1, -, hJoint⟩ := exists_specialisation_correspondence S hDataZ hMkEq2 hx hxo hZAux
  obtain ⟨p', hp', hBaseMemJ⟩ := hJ1 Φ f hLinAll o he.1 hxSpec8
  refine ⟨p', hp', ?_, fun s hs y hy hyo hCoeffNe4 => ?_⟩
  · have hMemJ := pair_mem_of_closed hJ1 hDataZ hx he.1 hxo
    have := J.sub_mem hBaseMemJ (J.nsmul_mem hMemJ n)
    rw [Prod.smul_mk, Prod.mk_sub_mk] at this
    exact mem_subgroup_of_dominated_specializes hH hClosed4 (hJoint _ _ this)
  · obtain ⟨σ, hSigmaZ, hFixed3⟩ := hinv s hs
    obtain ⟨w', hwMem6, hwEq2⟩ := exists_coords_translate_specialises S hDataZ hMkEq2 hx hxo hZAux s
    have hConj6 := map_has_coords_bind S hDataZ (σ : Ω →ₐ[S.E] Ω) (by rw [hSigmaZ]; exact hwMem6) hfh hLinAll
    rw [hFixed3] at hConj6
    obtain ⟨v, hWitness, hvy⟩ := importedLogForms.RationalPoint2.Has2.exists_finite_approx_smul hy hwEq2
    have hRealization : ∀ l, eval x (bind₁ w' (f l)) = v ^ N * eval y (f l) := fun l => eval_bind1_of_homogeneous hvy (hfh l)
    obtain ⟨q, hq, hSpanLe⟩ := hJ1 Φ _ hConj6 o he.1 (by rw [hRealization]; exact mul_ne_zero (pow_ne_zero _ hWitness) hCoeffNe4)
    have h0q := J.sub_mem hSpanLe hBaseMemJ
    rw [Prod.mk_sub_mk, sub_self] at h0q
    have hqp : q = p' := sub_eq_zero.1 (eq_zero_of_zero_specialises S (hJoint _ _ h0q))
    have hq' := hq.smul (inv_ne_zero (pow_ne_zero N hWitness))
    have hFun : (fun l => eval y (f l)) = (v ^ N)⁻¹ • fun l => eval x (bind₁ w' (f l)) := by
      funext l
      simp only [hRealization, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ (pow_ne_zero N hWitness)]
    rw [← hqp, hFun]
    exact hq'

end ArithmeticResults.LogCotangent2
