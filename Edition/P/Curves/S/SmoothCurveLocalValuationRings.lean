/- Reading edition
Uses Dedekind affine charts to identify each local ring with its dominating valuation ring
and show that every such proper valuation ring is a coatom.
-/

import P.Curves.C.CurveArithmeticDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData

open MilnorWood2

namespace CurveValuationProperties

open CategoryTheory AlgebraicGeometry Topology IntermediateField

variable {F : Type} [Field F] (C : SmoothCurveData F)

lemma chart2 (hXBound5 : EtaleImageProperties) (hScaled : ChartRingProperties) (hChartInv : LocalAffinePresentation) (x : C.X) :
    ∃ (U : C.X.Opens) (B : Subalgebra F C.field) (z : C.field), x ∈ U ∧
      (B : Set C.field) = regularFunctions U ∧ IsDedekindDomain B ∧ IsFractionRing B C.field ∧
      Transcendental F z ∧ FiniteDimensional F⟮z⟯ C.field := by
  obtain ⟨U, B, z, hx, -, hB, hc⟩ :=
    hChartInv F C.field C.X C.hom (RingEquiv.refl _) (fun _ => rfl) x
  have hCRealBound := hScaled F C.field B z hc
  obtain ⟨hfr, hz, het⟩ := hc
  have hBallData : IsFractionRing B.val.range C.field := by rw [Subalgebra.range_val]; exact hfr
  obtain ⟨hCongr, hsep, hfin, -⟩ := hXBound5 F B C.field ⟨z, hz⟩ B.val het hCRealBound.2.2.2 hBallData
  have hClosure19 := hCongr.isDedekind
  rw [Subalgebra.range_val] at hClosure19
  refine ⟨U, B, z, hx, ?_, hClosure19, hfr, hsep.1, hfin⟩
  rw [hB]
  ext f
  simp

lemma local_ring_le_of_specializes {x y : C.X} (h : x ⤳ y) : localRing2 y ≤ localRing2 x := by
  rintro f ⟨a, rfl⟩
  refine ⟨(C.X.presheaf.stalkSpecializes h).hom a, ?_⟩
  simp only [RingHom.algebraMap_toAlgebra]
  rw [← CommRingCat.comp_apply, TopCat.Presheaf.stalkSpecializes_comp]

lemma local_ring_generic_point_eq_top : localRing2 (genericPoint C.X) = ⊤ := by
  rw [eq_top_iff]
  intro f _
  refine ⟨f, ?_⟩
  simp only [RingHom.algebraMap_toAlgebra, TopCat.Presheaf.stalkSpecializes_refl]
  rfl

lemma dominating_valuation_eq_local_ring (hO : DedekindOverringProperties) (hXBound5 : EtaleImageProperties) (hScaled : ChartRingProperties) (hS : RegularFunctionsAndAffineCenters)
    (hChartInv : LocalAffinePresentation) (x : C.X) (W : ValuationSubring C.field) (hW : InvClosedOnUnits W (localRing2 x)) :
    W.toSubring = localRing2 x ∧ (W ≠ ⊤ → IsCoatom W) := by
  obtain ⟨U, B, z, hx, hB, hClosure19, hfr, -, -⟩ := chart2 C hXBound5 hScaled hChartInv x
  have hgen : genericPoint C.X ∈ U :=
    ((genericPoint_spec C.X).mem_open_set_iff U.isOpen).mpr ⟨x, trivial, hx⟩
  have hBEstimate : ∀ f ∈ B, f ∈ localRing2 x := fun f hf =>
    ((hS F C.X C.hom U hgen).2.1 f).1 (hB ▸ hf) x hx
  have hDedekind2 : IsDedekindDomain B.toSubring := hClosure19
  have hBallData : IsFractionRing B.toSubring C.field := hfr
  have hWMem : ((B.toSubring : Subring C.field) : Set C.field) ⊆ W := fun f hf => hW.1 (hBEstimate f hf)
  obtain ⟨hunit, hUnitSpec4⟩ := (hO C.field B.toSubring hDedekind2 hBallData).2.2 W hWMem
  refine ⟨?_, fun hNonzero => (hUnitSpec4 hNonzero).2⟩
  ext f
  constructor
  · intro hf
    obtain ⟨s, hs, hWitness, hMulEvalBound⟩ := hunit f hf
    have hs0 : s ≠ 0 := by rintro rfl; simp at hWitness
    have hinv : s⁻¹ ∈ localRing2 x := hW.2 s (hBEstimate s hs) hWitness
    have : f = s⁻¹ * (s * f) := by field_simp
    rw [this]
    exact (localRing2 x).mul_mem hinv (hBEstimate _ hMulEvalBound)
  · intro hf
    exact hW.1 hf

lemma exists_dominating_valuation_over_base (hS : RegularFunctionsAndAffineCenters) (x : C.X) :
    ∃ W : ValuationSubring C.field, InvClosedOnUnits W (localRing2 x) ∧ Over F W := by
  obtain ⟨W, hle, hloc⟩ :=
    (LocalSubring.range (algebraMap (C.X.presheaf.stalk x) C.field)).exists_le_valuationSubring
  have hdom : InvClosedOnUnits W (localRing2 x) := by
    refine ⟨fun f hf => hle hf, fun f hf hWitness => ?_⟩
    have hu : IsUnit (Subring.inclusion hle ⟨f, hf⟩) :=
      (ValuationSubring.valuation_eq_one_iff W _).mpr hWitness
    obtain ⟨b, hb⟩ := (hloc.map_nonunit _ hu).exists_right_inv
    have hb' : f * (b : C.field) = 1 := congrArg Subtype.val hb
    rw [← eq_inv_of_mul_eq_one_right hb']
    exact b.2
  refine ⟨W, hdom, fun c => hdom.1 ?_⟩
  have h1 := (hS F C.X C.hom ⊤ trivial).1 c
  exact ((hS F C.X C.hom ⊤ trivial).2.1 _).1 h1 x trivial

end CurveValuationProperties

theorem curve_valuation_properties_of_charts : CurveValuationsOfAffineCharts := by
  intro hO hXBound5 hScaled hCe hS hChartInv F _ C
  refine ⟨?_, ?_⟩
  · obtain ⟨-, -, z, -, -, -, -, hz, hfin⟩ :=
      CurveValuationProperties.chart2 C hXBound5 hScaled hChartInv (genericPoint C.X)
    exact ⟨z, hz, hfin⟩
  choose placeOf hWx hOver using CurveValuationProperties.exists_dominating_valuation_over_base C hS
  have heq : ∀ x, (placeOf x).toSubring = localRing2 x := fun x =>
    (CurveValuationProperties.dominating_valuation_eq_local_ring C hO hXBound5 hScaled hS hChartInv x (placeOf x) (hWx x)).1
  let g : C.X → {W : ValuationSubring C.field // Over F W} := fun x => ⟨placeOf x, hOver x⟩
  have hinj : Function.Injective g := by
    intro x y hxy
    have hValEq23 : placeOf x = placeOf y := congrArg Subtype.val hxy
    refine (hCe F C.X C.hom (placeOf x) (hOver x)).unique (hWx x) ?_
    rw [hValEq23]
    exact hWx y
  have hsurj : Function.Surjective g := by
    rintro ⟨W, hW⟩
    obtain ⟨x, hx, -⟩ := hCe F C.X C.hom W hW
    refine ⟨x, Subtype.ext (ValuationSubring.toSubring_injective ?_)⟩
    rw [heq, (CurveValuationProperties.dominating_valuation_eq_local_ring C hO hXBound5 hScaled hS hChartInv x W hx).1]
  refine ⟨Equiv.ofBijective g ⟨hinj, hsurj⟩, fun x => ⟨heq x, fun hNonzero => ?_⟩⟩
  change placeOf x ≠ ⊤ at hNonzero
  refine ⟨?_, ?_⟩
  · rw [← closure_subset_iff_isClosed]
    intro y hy
    rw [← specializes_iff_mem_closure] at hy
    have hle : placeOf y ≤ placeOf x := by
      intro f hf
      have hf' : f ∈ localRing2 y := by rw [← heq]; exact hf
      have := CurveValuationProperties.local_ring_le_of_specializes C hy hf'
      rw [← heq] at this
      exact this
    have hCoeff3 : placeOf y ≠ ⊤ := fun h => hNonzero (top_le_iff.mp (h ▸ hle))
    have hLocalSpec14 := (CurveValuationProperties.dominating_valuation_eq_local_ring C hO hXBound5 hScaled hS hChartInv y (placeOf y) (hWx y)).2 hCoeff3
    have : placeOf y = placeOf x := by
      rcases hle.lt_or_eq with hlt | h
      · exact absurd (hLocalSpec14.2 _ hlt) hNonzero
      · exact h
    exact hinj (Subtype.ext this)
  · rintro rfl
    apply hNonzero
    apply ValuationSubring.toSubring_injective
    rw [heq, CurveValuationProperties.local_ring_generic_point_eq_top]
    rfl

end ArithmeticCore.SmoothCurveData
