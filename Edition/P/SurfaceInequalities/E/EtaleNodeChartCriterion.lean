/- Reading edition
Computes how the ideal of an image point under a spectrum map arises as a comap. This is
used to prove a criterion relating étale node charts to vanishing coordinate conditions at
points.
-/

import P.SurfaceInequalities.A.ArithmeticCurveInputPropositions
noncomputable section
namespace ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2
open CategoryTheory AlgebraicGeometry SmoothCurveData

namespace node_chart_criterion_proof

lemma spec_map_asIdeal_eq_comap {R S : CommRingCat} (φ : R ⟶ S) (p : Spec S) :
    (Spec.map φ p).asIdeal = Ideal.comap φ.hom p.asIdeal := by
  rw [Spec.map_base]
  rfl

end node_chart_criterion_proof

open node_chart_criterion_proof in
theorem node_chart_criterion_proof : SchemeNodeInput := by
  intro A _ 𝒳 f U hU _ y b hf
  constructor
  · rintro ⟨Y, u, v, z, hu, hWitness, huv, hz, hX⟩
    have hzMem : z ∈ u ⁻¹ᵁ U := by
      change u z ∈ U
      rw [hz]; exact y.2
    obtain ⟨W, hW, hzMem3, hBasicOpenLe3⟩ := exists_isAffineOpen_mem_and_subset hzMem
    have hWU : W ≤ u ⁻¹ᵁ U := hBasicOpenLe3
    let appMap : Γ(𝒳, U) ⟶ Γ(Y, W) := u.appLE U W hWU
    let nodeMap : CommRingCat.of (nodeRing b) ⟶ Γ(Y, W) := Spec.preimage (hW.fromSpec ≫ v)
    have hvAux3 : Spec.map nodeMap = hW.fromSpec ≫ v := Spec.map_preimage _
    have huReal : Spec.map appMap ≫ hU.fromSpec = hW.fromSpec ≫ u := IsAffineOpen.SpecMap_appLE_fromSpec u hU hW hWU
    let zInW : W := ⟨z, hzMem3⟩
    let ad_decomp : Spec Γ(Y, W) := hW.primeIdealOf zInW
    have hpW : hW.fromSpec ad_decomp = z := hW.fromSpec_primeIdealOf zInW
    have e1 : Spec.map appMap ≫ spec (algebraMap A Γ(𝒳, U)) = hW.fromSpec ≫ u ≫ f := by
      rw [← hf, ← Category.assoc, huReal, Category.assoc]
    have key : Spec.map (CommRingCat.ofHom (appMap.hom.comp (algebraMap A Γ(𝒳, U)))) =
        Spec.map (CommRingCat.ofHom (nodeMap.hom.comp (algebraMap A (nodeRing b)))) := by
      rw [CommRingCat.ofHom_comp, CommRingCat.ofHom_comp, Spec.map_comp, Spec.map_comp,
        CommRingCat.ofHom_hom, CommRingCat.ofHom_hom, hvAux3, Category.assoc, ← huv]
      exact e1
    have h1 : Spec.map appMap ad_decomp = hU.primeIdealOf y := by
      apply hU.fromSpec.isOpenEmbedding.injective
      rw [hU.fromSpec_primeIdealOf, ← Scheme.Hom.comp_apply, huReal, Scheme.Hom.comp_apply, hpW]
      exact hz
    have h2 : v z = Spec.map nodeMap ad_decomp := by
      rw [hvAux3, Scheme.Hom.comp_apply, hpW]
    have := hu
    refine ⟨Γ(Y, W), inferInstance, appMap.hom, nodeMap.hom, ad_decomp.asIdeal,
      Etale.etale_appLE u hU hW hWU, ?_, ?_, inferInstance, ?_, ?_⟩
    · have := hWitness
      have : Etale (Spec.map nodeMap) := by rw [hvAux3]; infer_instance
      exact (HasRingHomProperty.Spec_iff (P := @Etale)).mp this
    · simpa using congrArg CommRingCat.Hom.hom (Spec.map_injective key)
    · exact (spec_map_asIdeal_eq_comap appMap ad_decomp).symm.trans (congrArg PrimeSpectrum.asIdeal h1)
    · intro j
      have h3 := spec_map_asIdeal_eq_comap nodeMap ad_decomp
      have := hX j
      rw [h2, h3] at this
      exact this
  · rintro ⟨B', _, appMap, nodeMap, q', hu, hWitness, huv, hq', hcomap, hX⟩
    let traceOrthogonalCenter : Spec (.of B') := (show PrimeSpectrum B' from ⟨q', hq'⟩)
    have hzAux : traceOrthogonalCenter.asIdeal = q' := rfl
    refine ⟨Spec (.of B'), spec appMap ≫ hU.fromSpec, spec nodeMap, traceOrthogonalCenter, ?_, ?_, ?_, ?_, ?_⟩
    · have : Etale (spec appMap) := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr hu
      infer_instance
    · exact (HasRingHomProperty.Spec_iff (P := @Etale)).mpr hWitness
    · rw [Category.assoc, hf]
      simp only [spec, ← Spec.map_comp]
      congr 1
      ext1
      exact huv
    · rw [Scheme.Hom.comp_apply]
      have : spec appMap traceOrthogonalCenter = hU.primeIdealOf y :=
        PrimeSpectrum.ext (by rw [spec, spec_map_asIdeal_eq_comap, hzAux]; exact hcomap)
      rw [this, hU.fromSpec_primeIdealOf]
    · intro j
      rw [spec, spec_map_asIdeal_eq_comap, hzAux]
      exact hX j

end ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2
