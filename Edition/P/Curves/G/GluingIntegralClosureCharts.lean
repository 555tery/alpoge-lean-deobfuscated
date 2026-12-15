/- Reading edition
Glues the spectra of integral closures associated with a parameter and its inverse by
taking a pushout along their common open subscheme.
-/

import P.Curves.C.CurveArithmeticDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData

open MilnorWood2

namespace presentation_exists

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

variable (R : Type) {K : Type} [CommRing R] [Field K] [Algebra R K] (φ : K)

abbrev hFixPair : Spec (.of ↥(integralClosureAdjoin R φ ⊔ integralClosureAdjoin R φ⁻¹)) ⟶ Spec (.of (integralClosureAdjoin R φ)) :=
  spec (Subalgebra.inclusion (le_sup_left (a := integralClosureAdjoin R φ) (b := integralClosureAdjoin R φ⁻¹))).toRingHom

abbrev overlapToInverseChart : Spec (.of ↥(integralClosureAdjoin R φ ⊔ integralClosureAdjoin R φ⁻¹)) ⟶ Spec (.of (integralClosureAdjoin R φ⁻¹)) :=
  spec (Subalgebra.inclusion (le_sup_right (a := integralClosureAdjoin R φ) (b := integralClosureAdjoin R φ⁻¹))).toRingHom

theorem sup_spec_maps_agree_over_base (A B : Subalgebra R K) :
    spec (Subalgebra.inclusion (le_sup_left (a := A) (b := B))).toRingHom ≫
      spec (algebraMap R A) =
    spec (Subalgebra.inclusion (le_sup_right (a := A) (b := B))).toRingHom ≫
      spec (algebraMap R B) := by
  rw [← Spec.map_comp, ← Spec.map_comp]
  rfl


theorem overlap_structure_maps_eq : hFixPair R φ ≫ spec (algebraMap R (integralClosureAdjoin R φ)) =
    overlapToInverseChart R φ ≫ spec (algebraMap R (integralClosureAdjoin R φ⁻¹)) :=
  sup_spec_maps_agree_over_base R _ _

theorem exists_gluing_of_open_immersions [IsOpenImmersion (hFixPair R φ)] [IsOpenImmersion (overlapToInverseChart R φ)] : Nonempty (Auxiliary3 R φ) := by
  have ha : IsOpenImmersion (pushout.inl (hFixPair R φ) (overlapToInverseChart R φ)) :=
    inferInstanceAs (IsOpenImmersion (colimit.ι (span (hFixPair R φ) (overlapToInverseChart R φ)) WalkingSpan.left))
  have hb : IsOpenImmersion (pushout.inr (hFixPair R φ) (overlapToInverseChart R φ)) :=
    inferInstanceAs (IsOpenImmersion (colimit.ι (span (hFixPair R φ) (overlapToInverseChart R φ)) WalkingSpan.right))
  refine ⟨{
    X := pushout (hFixPair R φ) (overlapToInverseChart R φ)
    t := pushout.desc (spec (algebraMap R (integralClosureAdjoin R φ))) (spec (algebraMap R (integralClosureAdjoin R φ⁻¹)))
      (overlap_structure_maps_eq R φ)
    a := pushout.inl (hFixPair R φ) (overlapToInverseChart R φ)
    b := pushout.inr (hFixPair R φ) (overlapToInverseChart R φ)
    openImmersionLeft := ha
    openImmersionRight := hb
    cover := ?_
    leftComp := pushout.inl_desc _ _ _
    rightComp := pushout.inr_desc _ _ _
    meet := ?_ }⟩
  · change Set.range (colimit.ι (span (hFixPair R φ) (overlapToInverseChart R φ)) WalkingSpan.left) ∪
      Set.range (colimit.ι (span (hFixPair R φ) (overlapToInverseChart R φ)) WalkingSpan.right) = Set.univ
    refine Set.eq_univ_of_forall fun x ↦ ?_
    obtain ⟨i, residue_partition_sum_mem, rfl⟩ :=
      Scheme.IsLocallyDirected.ι_jointly_surjective (span (hFixPair R φ) (overlapToInverseChart R φ)) x
    rcases i with _ | _ | _
    · refine Or.inl ⟨hFixPair R φ residue_partition_sum_mem, ?_⟩
      rw [← Scheme.Hom.comp_apply]
      exact congrArg (fun h ↦ h residue_partition_sum_mem) (colimit.w (span (hFixPair R φ) (overlapToInverseChart R φ))
        (WidePushoutShape.Hom.init WalkingPair.left))
    · exact Or.inl ⟨residue_partition_sum_mem, rfl⟩
    · exact Or.inr ⟨residue_partition_sum_mem, rfl⟩
  · refine IsOpenImmersion.isPullback (hFixPair R φ) (overlapToInverseChart R φ) _ _ pushout.condition.symm ?_
    ext x
    rw [SetLike.mem_coe, SetLike.mem_coe, Scheme.Hom.mem_preimage,
      Scheme.Hom.mem_opensRange, Scheme.Hom.mem_opensRange]
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨k, bounds_pull, fj, z, rfl, rfl⟩ := (Scheme.IsLocallyDirected.ι_eq_ι_iff
        (span (hFixPair R φ) (overlapToInverseChart R φ)) (i := WalkingSpan.left) (j := WalkingSpan.right)).mp hy
      rcases k with _ | _ | _
      · change WidePushoutShape.Hom _ _ at bounds_pull fj
        cases bounds_pull; cases fj; exact ⟨z, rfl⟩
      · change WidePushoutShape.Hom _ _ at fj
        cases fj
      · change WidePushoutShape.Hom _ _ at bounds_pull
        cases bounds_pull
    · rintro ⟨y, rfl⟩
      refine ⟨hFixPair R φ y, ?_⟩
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pushout.condition]

end presentation_exists

theorem presentation_exists : PresentationImplication := by
  intro closure_chart_facts R K _ _ _ φ hφ
  obtain ⟨-, h1, h2⟩ := closure_chart_facts R K φ hφ
  open ArithmeticCore.SmoothCurveData.presentation_exists in exact exists_gluing_of_open_immersions R φ

end ArithmeticCore.SmoothCurveData
