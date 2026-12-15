/- Reading edition
Shows that flat base change preserves effective Cartier ideals and blowups, and constructs
a pullback square for any blowup of the extended center ideal.
-/

import Mathlib
import R.AdditionalResults.B.BlowupUniversalPropertyBasics
import R.AdditionalResults.B.BlowupExistenceByAffineGluing
import R.AdditionalResults.I.IdealSheafPullbacksAndSupports
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

namespace SchemeGeometry

private theorem map_nonZeroDivisors_of_flat {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (hφ : φ.Flat) {s : R} (hs : s ∈ nonZeroDivisors R) :
    φ s ∈ nonZeroDivisors S := by
  let _ : Algebra R S := φ.toAlgebra
  have : Module.Flat R S := hφ
  have hmul : ∀ x : S, φ s * x = s • x := by
    intro x
    rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra]
  have hs1 : ∀ x : R, s * x = 0 → x = 0 := (mem_nonZeroDivisors_iff.mp hs).1
  have hL : Function.Injective (LinearMap.mulLeft R s) := by
    intro a b hab
    have h1 : s * a = s * b := by
      simpa only [LinearMap.mulLeft_apply] using hab
    have h2 : s * (a - b) = 0 := by rw [mul_sub, h1, sub_self]
    exact sub_eq_zero.mp (hs1 _ h2)
  have hinj : Function.Injective ((LinearMap.mulLeft R s).rTensor S) :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := S) _ hL
  have key : ∀ t : S, φ s * t = 0 → t = 0 := by
    intro t ht
    have hSmulCompat : s • t = 0 := by rw [← hmul t]; exact ht
    have e1 : TensorProduct.tmul R s t = (0 : TensorProduct R R S) := by
      have h3 : TensorProduct.tmul R s t = TensorProduct.tmul R (1 : R) (s • t) := by
        rw [← TensorProduct.smul_tmul, smul_eq_mul, mul_one]
      rw [h3, hSmulCompat, TensorProduct.tmul_zero]
    have e0 : ((LinearMap.mulLeft R s).rTensor S) (TensorProduct.tmul R (1 : R) t)
        = ((LinearMap.mulLeft R s).rTensor S) 0 := by
      rw [LinearMap.rTensor_tmul, map_zero, LinearMap.mulLeft_apply, mul_one]
      exact e1
    have h1 : TensorProduct.tmul R (1 : R) t = (0 : TensorProduct R R S) := hinj e0
    have h2 : (TensorProduct.lid R S) (TensorProduct.tmul R (1 : R) t)
        = (TensorProduct.lid R S) 0 := by rw [h1]
    rwa [TensorProduct.lid_tmul, one_smul, map_zero] at h2
  exact mem_nonZeroDivisors_iff.mpr
    ⟨key, fun t ht => key t (by rw [mul_comm]; exact ht)⟩

private theorem exists_affine_neighborhood_le {Y : Scheme.{u}} (y : Y) (W : Y.Opens) (hy : y ∈ W) :
    ∃ V : Y.affineOpens, y ∈ (V : Y.Opens) ∧ (V : Y.Opens) ≤ W := by
  obtain ⟨V, hNotSupp, hyV, hVLeRange⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens hy
  exact ⟨⟨V, hNotSupp⟩, hyV, hVLeRange⟩

theorem isEffectiveCartierIdeal.comap_of_flat2 {X Y : Scheme.{u}} {D : X.IdealSheafData}
    (hD : isEffectiveCartierIdeal D) (f : Y ⟶ X) [AlgebraicGeometry.Flat f] :
    isEffectiveCartierIdeal (D.comap f) := by
  unfold isEffectiveCartierIdeal at hD ⊢
  intro y
  obtain ⟨U, s, hxU, hs, hUs⟩ := hD (f.base y)
  obtain ⟨V, hyV, hVLeRange⟩ :=
    exists_affine_neighborhood_le y (f ⁻¹ᵁ (U : X.Opens))
      (show y ∈ f ⁻¹ᵁ (U : X.Opens) from hxU)
  have hScaledSum4 : IsAffineOpen (U : X.Opens) := U.2
  have hV2 : IsAffineOpen (V : Y.Opens) := V.2
  have hFlat3 : (Scheme.Hom.appLE f (U : X.Opens) (V : Y.Opens) hVLeRange).hom.Flat := by
    apply AlgebraicGeometry.Scheme.Hom.flat_appLE <;> assumption
  refine ⟨V, (Scheme.Hom.appLE f (U : X.Opens) (V : Y.Opens) hVLeRange).hom s, hyV, ?_, ?_⟩
  · exact map_nonZeroDivisors_of_flat _ hFlat3 hs
  · rw [Scheme.IdealSheafData.comap_ideal_eq_map D f U V hVLeRange, hUs, Ideal.map_span,
      Set.image_singleton]

theorem isBlowup.pullback_snd_of_flat {X Y B : Scheme.{u}} {π : B ⟶ X}
    {J : X.IdealSheafData} (h : isBlowup π J) (g : Y ⟶ X) [AlgebraicGeometry.Flat g] :
    isBlowup (pullback.snd π g) (J.comap g) := by
  have e1 : (J.comap g).comap (pullback.snd π g)
      = (J.comap π).comap (pullback.fst π g) := by
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      pullback.condition]
  refine ⟨?_, ?_⟩
  · rw [e1]
    exact h.1.comap_of_flat2 (pullback.fst π g)
  · intro W m hm
    have hm' : isEffectiveCartierIdeal (J.comap (m ≫ g)) := by
      rw [Scheme.IdealSheafData.comap_comp]
      exact hm
    obtain ⟨b, hb, hbComp⟩ := h.2 W (m ≫ g) hm'
    refine ⟨pullback.lift b m hb, ?_, ?_⟩
    · exact pullback.lift_snd b m hb
    · intro a ha
      refine pullback.hom_ext ?_ ?_
      · rw [pullback.lift_fst]
        refine hbComp _ ?_
        show (a ≫ pullback.fst π g) ≫ π = m ≫ g
        rw [Category.assoc, pullback.condition, ← Category.assoc, ha]
      · rw [pullback.lift_snd, ha]

theorem isBlowup.of_isPullback_of_flat {X Y B P : Scheme.{u}} {π : B ⟶ X}
    {J : X.IdealSheafData} (h : isBlowup π J) (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    {p : P ⟶ B} {q : P ⟶ Y} (hsq : IsPullback p q π g) :
    isBlowup q (J.comap g) := by
  have h3 : isBlowup (pullback.snd π g) (J.comap g) := h.pullback_snd_of_flat g
  have h4 := h3.comp_iso hsq.isoPullback
  rwa [hsq.isoPullback_hom_snd] at h4

theorem isBlowup.exists_isPullback_of_flat {X Y B B' : Scheme.{u}} {π : B ⟶ X}
    {J : X.IdealSheafData} (h : isBlowup π J) (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    {π' : B' ⟶ Y} (h' : isBlowup π' (J.comap g)) :
    ∃ q : B' ⟶ B, q ≫ π = π' ≫ g ∧ IsPullback q π' π g := by
  obtain ⟨e, he⟩ := h'.exists_bijective_of_openImmersion (h.pullback_snd_of_flat g)
  have hc : (e.hom ≫ pullback.fst π g) ≫ π = π' ≫ g := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, he]
  exact ⟨e.hom ≫ pullback.fst π g, hc, IsPullback.of_iso_pullback ⟨hc⟩ e rfl he⟩

end SchemeGeometry
