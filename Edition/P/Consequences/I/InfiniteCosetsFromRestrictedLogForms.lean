/- Reading edition
Derives an infinite subgroup translate satisfying homogeneous equations from a condition
on restricted logarithmic forms and shows that the equations persist under field
embeddings.
-/

module
public import P.Consequences.P.ProjectivePointsAndInvariantFormEvaluation
public import P.Consequences.D.DifferentialImagesAndDenseSpecialisations
public import P.Consequences.R.RestrictLogFormsToAdditionalEquations
public import P.Consequences.L.LogFormValuesAtFullDifferentialRank
public import P.Consequences.I.InfiniteZeroLocusFromDifferentials

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open NumberField Module MvPolynomial

namespace SpecialisationClosureToGroupBound
variable {k : Type} [Field k] {r : ℕ} {ι ι' : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
  {σ : ι' → MvPolynomial (Fin (r + 1)) k} {ω : importedLogForms ρ}

theorem infinite_coset_of_height_left_tail [CharZero k] (hCoset : SpecialisationsClosedUnderSubAdd) (hρ : Homogeneous2 ρ)
    (hσ : Homogeneous2 σ) (G : ω.importedGroupLaw) (hω : ω.Spanning2) {E : Type} [Field E] [IsAlgClosed E] [Algebra k E]
    {z : Fin (r + 1) → E} {P : G.RationalPoint2 E} (hP : P.Has2 z) (hs : (restrict2 ω σ).HasFullRankDifferentialModel z) :
    ∃ H : AddSubgroup (G.RationalPoint2 E), Infinite H ∧ ∀ b ∈ H, (P + b).On2 σ := by
  classical
  obtain ⟨o, K, _, _, ξ, hΛ, hzEq, hXiBase, hadj, hSigmaSpec6, hspec, hpos, hrank⟩ := hs
  letI : Algebra k K := ((algebraMap E K).comp (algebraMap k E)).toAlgebra
  haveI : IsScalarTower k E K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hξ : ω.InChart2 o ξ :=
    ⟨hΛ, hXiBase, fun i => by simpa [aeval_map_algebraMap] using hSigmaSpec6 (Sum.inl i)⟩
  obtain ⟨Ξ, hXiSpec⟩ : ∃ Ξ : G.RationalPoint2 K, Ξ.Has2 ξ :=
    importedLogForms.RationalPoint2.exists_point_of_equations (ω := ω) hρ hξ.2.2 ⟨o, hΛ, by rw [hXiBase]; exact one_ne_zero⟩
  have hsub := hCoset k r ι ρ hρ ω G hω E K o ξ Ξ hξ hXiSpec hadj (log_form_values_of_full_rank hω hξ hadj hpos hrank)
  have hP1 : P.Has2 fun l => z l / z o := by
    convert hP.smul (inv_ne_zero hzEq) using 1
    funext l
    simp [div_eq_inv_mul]
  have hSpecialises6 : Ξ.Specialises2 E P :=
    (importedLogForms.RationalPoint2.specialises_iff_normalized_aeval hXiSpec hP1 hXiBase (div_self hzEq)).2 fun q hq => hspec q hq
  let H : AddSubgroup (G.RationalPoint2 E) :=
    { carrier := {b | Ξ.Specialises2 E (P + b)}
      zero_mem' := by
        simp only [Set.mem_setOf_eq, add_zero]
        exact hSpecialises6
      add_mem' := by
        intro a b ha hb
        simp only [Set.mem_setOf_eq] at ha hb ⊢
        have := hsub (P + a) P (P + b) ha hSpecialises6 hb
        rwa [show P + a - P + (P + b) = P + (a + b) by abel] at this
      neg_mem' := by
        intro a ha
        simp only [Set.mem_setOf_eq] at ha ⊢
        have := hsub P (P + a) P hSpecialises6 ha hSpecialises6
        rwa [show P - (P + a) + P = P + -a by abel] at this }
  refine ⟨H, ?_, fun b hb => ?_⟩
  ·
    have hS := zeroLocus_ker_aeval_infinite (E := E) hadj hpos
    set S := zeroLocus E (RingHom.ker (aeval ξ : MvPolynomial (Fin (r + 1)) E →ₐ[E] K)) with hS4
    have hmem : ∀ x ∈ S, ∀ q : MvPolynomial (Fin (r + 1)) E, aeval ξ q = 0 → aeval x q = 0 :=
      fun x hx q hq => hx q (RingHom.mem_ker.2 hq)
    have hex : ∀ x ∈ S, ∃ p : G.RationalPoint2 E, p.Has2 x ∧ Ξ.Specialises2 E p ∧ x o = 1 := by
      intro x hx
      have hxo : x o = 1 := by
        have := hmem x hx (X o - 1) (by simp [hXiBase])
        simpa [sub_eq_zero] using this
      obtain ⟨p, hp⟩ : ∃ p : G.RationalPoint2 E, p.Has2 x :=
        importedLogForms.RationalPoint2.exists_point_of_equations (ω := ω) hρ (fun i => by
          have := hmem x hx _ (hSigmaSpec6 (Sum.inl i))
          simpa [aeval_map_algebraMap] using this) ⟨o, hΛ, by rw [hxo]; exact one_ne_zero⟩
      exact ⟨p, hp, (importedLogForms.RationalPoint2.specialises_iff_normalized_aeval hXiSpec hp hXiBase hxo).2 (hmem x hx), hxo⟩
    choose! pt hPoint4 using hex
    have hinj : Set.InjOn pt S := by
      intro x hx y hy hxy
      obtain ⟨hpx, -, hxo⟩ := hPoint4 x hx
      obtain ⟨hpy, -, hyo⟩ := hPoint4 y hy
      rw [hxy] at hpx
      obtain ⟨u, -, hu⟩ := hpx.exists_finite_approx_smul hpy
      have hu1 : u = 1 := by simpa [hxo, hyo] using (congrFun hu o).symm
      simpa [hu1] using hu.symm
    have hDiffMem6 : ∀ x ∈ S, pt x - P ∈ H := fun x hx => by
      have h := (hPoint4 x hx).2.1
      rw [show pt x = P + (pt x - P) by abel] at h
      exact h
    haveI : Infinite S := hS.to_subtype
    exact Infinite.of_injective (fun x : S => (⟨pt x - P, hDiffMem6 x x.2⟩ : H)) fun x y hxy =>
      Subtype.ext (hinj x.2 y.2 (by simpa using congrArg Subtype.val hxy))
  ·
    have hSigmaVanish : ∀ i, aeval Ξ.1.rep (σ i) = 0 :=
      (hXiSpec.isOn_iff_of_chart_coordinates hσ).2 fun i => by simpa [aeval_map_algebraMap] using hSigmaSpec6 (Sum.inr i)
    have hb' : Ξ.Specialises2 E (P + b) := hb
    intro i
    obtain ⟨e, he⟩ := hσ i
    have := hb' (map (algebraMap k E) (σ i)) e (he.map _) (by rw [aeval_map_algebraMap]; exact hSigmaVanish i)
    rwa [aeval_map_algebraMap] at this

theorem on_map_of_on (hρ : Homogeneous2 ρ) (hσ : Homogeneous2 σ) (G : ω.importedGroupLaw) {L L' : Type} [Field L] [Field L']
    [Algebra k L] [Algebra k L'] (f : L →ₐ[k] L') {Q : G.RationalPoint2 L} (h : Q.On2 σ) : (G.map hρ f Q).On2 σ := by
  have hQ := importedLogForms.RationalPoint2.has_rep Q
  refine ((G.map_has_coords hρ f hQ).isOn_iff_of_chart_coordinates hσ).2 fun i => ?_
  rw [← MvPolynomial.comp_aeval_apply, (hQ.isOn_iff_of_chart_coordinates hσ).1 h i, map_zero]

end SpecialisationClosureToGroupBound

open SpecialisationClosureToGroupBound in
theorem extend_bound_using_infinite_cosets : SpecialisationClosureToGroupBound := by
  intro hCoset A B hoff g k _ _ θ r ι ι' _ _ ρ hρ ω G hω hClosed4 hsize σ hσ hcard hSigmaAux5 F E _ _ _ _ _ _ _ _ z P hP hSigmaAction3
  have hNormLe6 : ∀ i, aeval (fun l => algebraMap F E (z l)) (Sum.elim ρ σ i) = 0 := by
    rintro (i | i)
    · exact hP.satisfies_equations hρ i
    · exact (hP.isOn_iff_of_chart_coordinates hσ).1 hSigmaAction3 i
  have hz : ∀ i, aeval z (Sum.elim ρ σ i) = 0 := fun i => by
    have := hNormLe6 i
    rw [show (fun l => algebraMap F E (z l)) = algebraMap F E ∘ z from rfl, aeval_algebraMap_apply] at this
    exact (map_eq_zero_iff _ (algebraMap F E).injective).1 this
  obtain ⟨o, hΛ, ho⟩ := hP.has_open_chart
  have hzEq : z o ≠ 0 := fun h => ho (by simp [h])
  have hint : Interior2 ω.Λ z := ⟨o, hΛ, hzEq⟩
  by_cases hs : (restrict2 ω σ).HasFullRankDifferentialModel fun l => algebraMap F (AlgebraicClosure F) (z l)
  · left
    set z' : Fin (r + 1) → AlgebraicClosure F := fun l => algebraMap F (AlgebraicClosure F) (z l)
    have hz' : ∀ i, aeval z' (ρ i) = 0 := fun i => by
      rw [show z' = algebraMap F (AlgebraicClosure F) ∘ z from rfl, aeval_algebraMap_apply]
      exact (map_eq_zero_iff _ (algebraMap F (AlgebraicClosure F)).injective).2 (hz (Sum.inl i))
    obtain ⟨P', hP'⟩ : ∃ P' : G.RationalPoint2 (AlgebraicClosure F), P'.Has2 z' :=
      importedLogForms.RationalPoint2.exists_point_of_equations (ω := ω) hρ hz' ⟨o, hΛ, (map_ne_zero _).2 hzEq⟩
    obtain ⟨H', hSubgroupInfinite, hSubgroupSpec⟩ := infinite_coset_of_height_left_tail hCoset hρ hσ G hω hP' hs
    let f : AlgebraicClosure F →ₐ[k] E := (IsAlgClosure.equiv F (AlgebraicClosure F) E : _ →ₐ[F] E).restrictScalars k
    have hPf : G.map hρ f P' = P := by
      refine importedLogForms.RationalPoint2.Has2.ext (G.map_has_coords hρ f hP') ?_
      convert hP using 2 with l
      simp [f, z']
    refine ⟨H'.map (G.map hρ f), ?_, fun b hb => ?_⟩
    · haveI := hSubgroupInfinite
      exact Infinite.of_injective (AddSubgroup.equivMapOfInjective H' _ (G.map_injective3 hρ f))
        (AddSubgroup.equivMapOfInjective H' _ (G.map_injective3 hρ f)).injective
    · obtain ⟨b', hb', rfl⟩ := AddSubgroup.mem_map.1 hb
      rw [← hPf, ← map_add]
      exact on_map_of_on hρ hσ G f (hSubgroupSpec b' hb')
  · right
    exact hoff g k θ r (ι ⊕ ι') (Sum.elim ρ σ) (homogeneous_sum_elim hρ hσ) (restrict2 ω σ)
      (spanning_restrict σ hω) (closed_restrict σ hClosed4) (data_of_size_restrict hsize hcard hSigmaAux5) F z hz hint hs

end ArithmeticResults.LogCotangent2
