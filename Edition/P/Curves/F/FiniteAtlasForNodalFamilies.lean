/- Reading edition
Uses radical membership from basic open covers to equip charts with additional data and
compactness of the total space to extract a finite atlas.
-/

import P.Curves.W.WeightedCopyIngredientChain

noncomputable section

namespace ArithmeticCore.SmoothCurveData.WeightedCopyFamily



namespace FiniteChartCover
open AlgebraicGeometry CategoryTheory NodalFamily2 TopologicalSpace

lemma noetherianSpace_base (Φ : NodalFamily2) : NoetherianSpace Φ.T := by
  have : IsLocallyNoetherian Φ.T := LocallyOfFiniteType.isLocallyNoetherian Φ.b
  have : CompactSpace Φ.T := QuasiCompact.compactSpace_of_compactSpace Φ.b
  have : IsNoetherian Φ.T := {}
  infer_instance

lemma compactSpace_total (Φ : NodalFamily2) : CompactSpace Φ.X := by
  have : CompactSpace Φ.T := QuasiCompact.compactSpace_of_compactSpace Φ.b
  exact QuasiCompact.compactSpace_of_compactSpace Φ.π

lemma mem_radical_span_of_basic_open_cover {X : Scheme.{0}} {U : X.Opens} (hU : IsAffineOpen U) (x : Γ(X, U))
    (s : Set Γ(X, U)) (h : ∀ z ∈ X.basicOpen x, ∃ b ∈ s, z ∈ X.basicOpen b) :
    x ∈ (Ideal.span s).radical := by
  rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
  rintro p ⟨hp, hpp⟩
  by_contra hx
  let q : Spec Γ(X, U) := (⟨p, hpp⟩ : PrimeSpectrum Γ(X, U))
  have hq : q ∈ hU.fromSpec ⁻¹ᵁ X.basicOpen x := by
    rw [hU.fromSpec_preimage_basicOpen]; exact hx
  obtain ⟨b, hb, hz⟩ := h _ hq
  have hq' : q ∈ hU.fromSpec ⁻¹ᵁ X.basicOpen b := hz
  rw [hU.fromSpec_preimage_basicOpen] at hq'
  exact hq' (hp (Ideal.subset_span hb))

lemma exists_atlas_piece_with_same_open (hS : JacobianIdealSelfGenerated) (hC : SmoothLocusProperties) (Φ : NodalFamily2) (χ : Φ.GaussianRayAgreement) :
    ∃ P : Φ.SmoothChartsGiveLogCharts, P.U = χ.U := by
  have : NoetherianSpace Φ.T := noetherianSpace_base Φ
  have hft : Algebra.FiniteType χ.A χ.B := by
    obtain ⟨n, P, -⟩ := χ.dualising
    exact P.toGenerators.finiteType
  obtain ⟨n, u, hu, hIndexJ⟩ := hS _ _ χ.δ hft χ.nodal
  have hmem : ∀ b ∈ Ideal.span (Set.range χ.δ),
      ∃ c : Fin n → χ.B, ∑ l, c l * χ.δ (u l) = b := by
    intro b hb
    rw [← hIndexJ] at hb
    exact Ideal.mem_span_range_iff_exists_fun.mp hb
  choose γ hγ using fun l => hmem _ (hu l)
  let S : Set Φ.T := {τ | Φ.HasSmoothFiberAt τ}
  have hSo : IsOpen S := (hC Φ).2.1
  let G : Set χ.A := {a | (Φ.T.basicOpen (U := χ.V) a : Set Φ.T) ⊆ S ∧
    algebraMap χ.A χ.B a ∈ Ideal.span (Set.range χ.δ)}
  have hcov : S ∩ χ.V ⊆ ⋃ a ∈ G, (Φ.T.basicOpen (U := χ.V) a : Set Φ.T) := by
    rintro τ ⟨hScaledLe2, hResidue6⟩
    obtain ⟨f, hf, hτ⟩ :=
      χ.affineV.exists_basicOpen_le (V := χ.V ⊓ ⟨S, hSo⟩) ⟨τ, hResidue6, hScaledLe2⟩ hResidue6
    have hMapLe2 : (Φ.T.basicOpen f : Set Φ.T) ⊆ S := fun t ht => (hf ht).2
    have hMemRadical : algebraMap χ.A χ.B f ∈ (Ideal.span (Set.range χ.δ)).radical := by
      apply mem_radical_span_of_basic_open_cover χ.affine
      intro z hz
      change z ∈ Φ.X.basicOpen (Φ.π.appLE χ.V χ.U χ.le f) at hz
      rw [Scheme.basicOpen_appLE] at hz
      obtain ⟨hzMem, hzf⟩ := hz
      have hOff2 : Φ.IsSmoothAt2 z := hMapLe2 hzf z rfl
      obtain ⟨b, hb⟩ := ((hC Φ).2.2 χ z hzMem).mp hOff2
      exact ⟨_, ⟨b, rfl⟩, hb⟩
    obtain ⟨k, hk⟩ := hMemRadical
    refine Set.mem_biUnion (x := f ^ (k + 1)) ⟨?_, ?_⟩ ?_
    · rw [Scheme.basicOpen_pow _ _ k.succ_pos]; exact hMapLe2
    · convert Ideal.mul_mem_right (algebraMap χ.A χ.B f) _ hk using 1
      exact (map_pow (algebraMap χ.A χ.B) f (k + 1)).trans (pow_succ _ _)
    · rw [Scheme.basicOpen_pow _ _ k.succ_pos]; exact hτ
  obtain ⟨g, hgLe, hgf, hSign5⟩ := (NoetherianSpace.isCompact (S ∩ χ.V)).elim_finite_subcover_image
    (fun a _ => (Φ.T.basicOpen (U := χ.V) a).isOpen) hcov
  have hMem7 : ∀ a : χ.A, ∃ c : Fin n → χ.B,
      a ∈ G → ∑ l, c l * χ.δ (u l) = algebraMap χ.A χ.B a := by
    intro a
    by_cases ha : a ∈ G
    · obtain ⟨c, hc⟩ := hmem _ ha.2
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => (ha h).elim⟩
  choose h hh using hMem7
  refine ⟨{
    toGaussianRayAgreement := χ
    n := n
    u := u
    γ := γ
    g := g
    h := h
    finite := hgf
    eq := fun l => (hγ l).symm
    eq' := fun a ha => (hh a (hgLe ha)).symm
    smooth := ?_ }, rfl⟩
  intro τ hτ
  constructor
  · intro hs
    obtain ⟨a, ha, hTauZero⟩ := Set.mem_iUnion₂.mp (hSign5 ⟨hs, hτ⟩)
    exact ⟨a, ha, hTauZero⟩
  · rintro ⟨a, ha, hTauZero⟩
    exact (hgLe ha).1 hTauZero

end FiniteChartCover

theorem exists_finite_nodal_chart_cover : AtlasStep := by
  intro _ hS hC Φ
  have := FiniteChartCover.compactSpace_total Φ
  have hP : ∀ y : Φ.X, ∃ P : Φ.SmoothChartsGiveLogCharts, y ∈ P.U := by
    intro y
    obtain ⟨χ, hy⟩ := Φ.exists_chart_containing y
    obtain ⟨P, hP⟩ := FiniteChartCover.exists_atlas_piece_with_same_open hS hC Φ χ
    exact ⟨P, hP ▸ hy⟩
  choose P hP using hP
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun y => ((P y).U : Set Φ.X))
    (fun y => (P y).U.isOpen) (fun y _ => Set.mem_iUnion.mpr ⟨y, hP y⟩)
  refine ⟨t.card, fun j => P (t.equivFin.symm j), eq_top_iff.mpr fun z _ => ?_⟩
  obtain ⟨i, hi, hz⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ z))
  rw [TopologicalSpace.Opens.mem_iSup]
  exact ⟨t.equivFin ⟨i, hi⟩, by simpa using hz⟩

end ArithmeticCore.SmoothCurveData.WeightedCopyFamily
