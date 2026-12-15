/- Reading edition
Describes local rings by affine fractions and uses a unit criterion for linear
combinations to express the smooth locus locally as a union of basic opens.
-/

import P.Curves.W.WeightedCopyIngredientChain

noncomputable section

namespace ArithmeticCore.SmoothCurveData.WeightedCopyFamily



namespace nodal_chart_smooth_locus
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace KaehlerDifferential NodalFamily2

section
variable {X : Scheme.{0}} [IsIntegral X]

lemma algebraMap_germ_eq_generic_germ {V : X.Opens} {x : X} (hx : x ∈ V) (hη : genericPoint X ∈ V)
    (a : Γ(X, V)) : algebraMap (X.presheaf.stalk x) X.functionField (X.presheaf.germ V x hx a) =
      X.presheaf.germ V _ hη a := by
  have : Nonempty V := ⟨⟨x, hx⟩⟩
  exact Scheme.algebraMap_germ_eq_germToFunctionField X hx a

lemma generic_germ_ne_zero_of_not_mem_prime {V : X.Opens} (hη : genericPoint X ∈ V) (y : PrimeSpectrum Γ(X, V))
    (s : Γ(X, V)) (hs : s ∉ y.asIdeal) : X.presheaf.germ V _ hη s ≠ 0 := by
  intro h0
  apply hs
  have : s = 0 := germ_injective_of_isIntegral X _ hη (by rw [h0, map_zero])
  rw [this]
  exact y.asIdeal.zero_mem

lemma mem_local_ring_iff_exists_germ_fraction {V : X.Opens} (hV : IsAffineOpen V) (hη : genericPoint X ∈ V)
    (y : PrimeSpectrum Γ(X, V)) (hy : hV.fromSpec y ∈ V) (g : X.functionField) :
    g ∈ localRing2 (hV.fromSpec y) ↔ ∃ a s : Γ(X, V), s ∉ y.asIdeal ∧
      g = X.presheaf.germ V _ hη a * (X.presheaf.germ V _ hη s)⁻¹ := by
  let _ := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨hV.fromSpec y, hy⟩ : V)
  have : IsLocalization y.asIdeal.primeCompl (X.presheaf.stalk (hV.fromSpec y)) :=
    hV.isLocalization_stalk' y hy
  have key : ∀ a : Γ(X, V), algebraMap (X.presheaf.stalk (hV.fromSpec y)) X.functionField
      (algebraMap Γ(X, V) _ a) = X.presheaf.germ V _ hη a := fun a => algebraMap_germ_eq_generic_germ hy hη a
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective y.asIdeal.primeCompl z
    refine ⟨a, s, s.2, ?_⟩
    rw [eq_mul_inv_iff_mul_eq₀ (generic_germ_ne_zero_of_not_mem_prime hη y s s.2), ← key, ← key, ← map_mul,
      IsLocalization.mk'_spec]
  · rintro ⟨a, s, hs, rfl⟩
    refine ⟨IsLocalization.mk' _ a (⟨s, hs⟩ : y.asIdeal.primeCompl), ?_⟩
    rw [eq_mul_inv_iff_mul_eq₀ (generic_germ_ne_zero_of_not_mem_prime hη y s hs), ← key, ← key, ← map_mul,
      IsLocalization.mk'_spec]

lemma mul_unit2 {z : X} {a b : X.functionField} (ha : IsUnitAt2 z a) (hb : IsUnitAt2 z b) :
    IsUnitAt2 z (a * b) :=
  ⟨mul_ne_zero ha.1 hb.1, mul_mem ha.2.1 hb.2.1, by rw [mul_inv]; exact mul_mem ha.2.2 hb.2.2⟩

lemma isUnit_of_valuation_eq_one3 {z : X} {a : X.functionField} (ha : IsUnitAt2 z a) : IsUnitAt2 z a⁻¹ :=
  ⟨inv_ne_zero ha.1, ha.2.2, by rw [inv_inv]; exact ha.2.1⟩

lemma isUnitAt_or_of_sub_mul_unit (hl : LocalRingProperties) {z : X} {u v p q : X.functionField} (hu : u ∈ localRing2 z)
    (hWitness : v ∈ localRing2 z) (hp : p ∈ localRing2 z) (hq : q ∈ localRing2 z)
    (hw : IsUnitAt2 z (u * p - v * q)) : IsUnitAt2 z p ∨ IsUnitAt2 z q := by
  by_contra h
  rw [not_or] at h
  have vp : VanishesAt2 z p := by
    by_contra H
    exact h.1 ((((hl X).1 p).2.2 z hp).2 H)
  have levelThetaCoord : VanishesAt2 z q := by
    by_contra H
    exact h.2 ((((hl X).1 q).2.2 z hq).2 H)
  obtain ⟨m, hm, rfl⟩ := vp
  obtain ⟨n, hn, rfl⟩ := levelThetaCoord
  obtain ⟨u', rfl⟩ := RingHom.mem_range.1 hu
  obtain ⟨v', rfl⟩ := RingHom.mem_range.1 hWitness
  have hEvalZero : VanishesAt2 z (algebraMap _ X.functionField u' * algebraMap _ _ m -
      algebraMap _ _ v' * algebraMap _ _ n) :=
    ⟨u' * m - v' * n, Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hm) (Ideal.mul_mem_left _ _ hn),
      by rw [map_sub, map_mul, map_mul]⟩
  exact (((hl X).1 _).2.2 z hw.2.1).1 hw hEvalZero

end

lemma is_smooth_at_iff_exists_basic_open (hl : LocalRingProperties) (Φ : NodalFamily2) (χ : Φ.GaussianRayAgreement) (z : Φ.X) (hz : z ∈ χ.U) :
    Φ.IsSmoothAt2 z ↔ ∃ a, z ∈ Φ.X.basicOpen (U := χ.U) (χ.δ a) := by
  have hce := χ.unit z hz
  have hcz : Φ.c z ≠ 0 := (div_ne_zero_iff.1 hce.1).2
  have he : χ.e ≠ 0 := (div_ne_zero_iff.1 hce.1).1
  have hGerm3 : ∀ a : Γ(Φ.X, χ.U), _ := fun a => (hl Φ.X).2.2 χ.U χ.mem a z hz
  constructor
  · rintro ⟨f, hf, e₀, hFactor, he₀⟩
    set y := χ.affine.primeIdealOf ⟨z, hz⟩
    have hp : χ.affine.fromSpec y = z := χ.affine.fromSpec_primeIdealOf ⟨z, hz⟩
    rw [← hp] at hf
    obtain ⟨b, s, hs, rfl⟩ := (mem_local_ring_iff_exists_germ_fraction χ.affine χ.mem y (hp ▸ hz) _).1 hf
    have hzs : z ∈ Φ.X.basicOpen s := by
      have : y ∈ χ.affine.fromSpec ⁻¹ᵁ Φ.X.basicOpen s := by
        rw [χ.affine.fromSpec_preimage_basicOpen]
        exact (PrimeSpectrum.mem_basicOpen _ _).2 hs
      rw [← hp]
      exact this
    have hS := (hGerm3 s).2.2 hzs
    have hb : D (Base Φ.π) Φ.K (Φ.X.presheaf.germ χ.U _ χ.mem b) =
        (Φ.X.presheaf.germ χ.U _ χ.mem (χ.δ b) * χ.e) • Φ.θ := χ.slope b
    have hs' : D (Base Φ.π) Φ.K (Φ.X.presheaf.germ χ.U _ χ.mem s) =
        (Φ.X.presheaf.germ χ.U _ χ.mem (χ.δ s) * χ.e) • Φ.θ := χ.slope s
    unfold WittWeightAtLeast at hFactor
    rw [← div_eq_mul_inv, Derivation.leibniz_div] at hFactor
    rw [hb, hs', smul_smul, smul_smul, ← sub_smul, smul_smul] at hFactor
    have heq := smul_left_injective Φ.K Φ.ne hFactor
    simp only at heq
    have hw : IsUnitAt2 z (Φ.X.presheaf.germ χ.U _ χ.mem s * Φ.X.presheaf.germ χ.U _ χ.mem (χ.δ b) -
        Φ.X.presheaf.germ χ.U _ χ.mem b * Φ.X.presheaf.germ χ.U _ χ.mem (χ.δ s)) := by
      have hVal2 : Φ.X.presheaf.germ χ.U _ χ.mem s * Φ.X.presheaf.germ χ.U _ χ.mem (χ.δ b) -
          Φ.X.presheaf.germ χ.U _ χ.mem b * Φ.X.presheaf.germ χ.U _ χ.mem (χ.δ s) =
          e₀ * (Φ.X.presheaf.germ χ.U _ χ.mem s * Φ.X.presheaf.germ χ.U _ χ.mem s) *
            (χ.e / Φ.c z)⁻¹ := by
        have hs0 := hS.1
        field_simp at heq ⊢
        linear_combination heq
      rw [hVal2]
      exact mul_unit2 (mul_unit2 he₀ (mul_unit2 hS hS)) (isUnit_of_valuation_eq_one3 hce)
    rcases isUnitAt_or_of_sub_mul_unit hl (hGerm3 s).1 (hGerm3 b).1 (hGerm3 _).1 (hGerm3 _).1 hw with h | h
    · exact ⟨b, (hGerm3 _).2.1 h⟩
    · exact ⟨s, (hGerm3 _).2.1 h⟩
  · rintro ⟨a, ha⟩
    refine ⟨_, (hGerm3 a).1, Φ.X.presheaf.germ χ.U _ χ.mem (χ.δ a) * (χ.e / Φ.c z), ?_,
      mul_unit2 ((hGerm3 _).2.2 ha) hce⟩
    have h : D (Base Φ.π) Φ.K (Φ.X.presheaf.germ χ.U _ χ.mem a) =
        (Φ.X.presheaf.germ χ.U _ χ.mem (χ.δ a) * χ.e) • Φ.θ := χ.slope a
    unfold WittWeightAtLeast
    rw [h]
    congr 1
    field_simp

end nodal_chart_smooth_locus

theorem nodal_chart_smooth_locus : SmoothLocusStep := by
  intro _ hl _ Φ
  have h3 := _root_.ArithmeticCore.SmoothCurveData.WeightedCopyFamily.nodal_chart_smooth_locus.is_smooth_at_iff_exists_basic_open hl Φ
  have h1 : IsOpen {z | Φ.IsSmoothAt2 z} := by
    rw [isOpen_iff_forall_mem_open]
    intro z hz
    obtain ⟨χ, hChi2⟩ := Φ.exists_chart_containing z
    obtain ⟨a, ha⟩ := (h3 χ z hChi2).1 hz
    exact ⟨Φ.X.basicOpen (U := χ.U) (χ.δ a),
      fun w hw => (h3 χ w (Φ.X.basicOpen_le _ hw)).2 ⟨a, hw⟩, (Φ.X.basicOpen _).isOpen, ha⟩
  refine ⟨h1, ?_, h3⟩
  have hc : IsClosed (Φ.π '' {z | ¬ Φ.IsSmoothAt2 z}) := Φ.π.isClosedMap _ h1.isClosed_compl
  convert hc.isOpen_compl using 1
  ext τ
  simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_image, not_exists, not_and,
    NodalFamily2.HasSmoothFiberAt]
  constructor
  · intro h z hz hzt
    exact hz (h z hzt)
  · intro h z hzt
    by_contra hz
    exact h z hz hzt

end ArithmeticCore.SmoothCurveData.WeightedCopyFamily
