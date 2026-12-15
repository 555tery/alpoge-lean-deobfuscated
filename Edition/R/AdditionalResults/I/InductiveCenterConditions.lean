/- Reading edition
Defines two inductive conditions on centers, each satisfied when the center support lies
in a prescribed set or the multiplicity is at least two.
-/

import Mathlib
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace SchemeGeometry

mutual

inductive CenterCondition {k : Type u} [Field k] :
    ∀ (W : Scheme.{u}), (W ⟶ Spec (CommRingCat.of k)) → W.IdealSheafData → ℕ →
      Set ↥W → W.IdealSheafData → Prop
  | basic2 {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
      {Mem : Set ↥W} {Z : W.IdealSheafData}
      (h : (Z.support : Set ↥W) ⊆ Mem) :
      CenterCondition W p I m Mem Z
  | exists_cubic_dominant {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
      {Mem : Set ↥W} {Z : W.IdealSheafData}
      (hm : 2 ≤ m) :
      CenterCondition W p I m Mem Z
  | decompose2 {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
      {Mem : Set ↥W} {Z : W.IdealSheafData}
      (M N : W.IdealSheafData) (μ : ℕ)
      (hI : I = M * N)
      (hM : (M.support : Set ↥W) ⊆ Mem)
      (hMultLe3 : m ≤ μ)
      (hDataZ : (Z.support : Set ↥W) ⊆ orderLocus N μ)
      (hStageHyp2 : AuxiliaryCenterCondition W p N μ Mem Z) :
      CenterCondition W p I m Mem Z
  | localize {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
      {Mem : Set ↥W} {Z : W.IdealSheafData}
      (U : ∀ z : ↥W, z ∈ Z.support → W.Opens)
      (hU : ∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz)
      (hStageHyp2 : ∀ (z : ↥W) (hz : z ∈ Z.support),
        CenterCondition (U z hz).toScheme ((U z hz).ι ≫ p) (I.comap (U z hz).ι) m
          ((U z hz).ι.base ⁻¹' Mem) (Z.comap (U z hz).ι)) :
      CenterCondition W p I m Mem Z

inductive AuxiliaryCenterCondition {k : Type u} [Field k] :
    ∀ (W : Scheme.{u}), (W ⟶ Spec (CommRingCat.of k)) → W.IdealSheafData → ℕ →
      Set ↥W → W.IdealSheafData → Prop
  | basic2 {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
      {Mem : Set ↥W} {Z : W.IdealSheafData}
      (h : (Z.support : Set ↥W) ⊆ Mem) :
      AuxiliaryCenterCondition W p N μ Mem Z
  | exists_cubic_dominant {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
      {Mem : Set ↥W} {Z : W.IdealSheafData}
      (hMultLe3 : 2 ≤ μ) :
      AuxiliaryCenterCondition W p N μ Mem Z
  | ofLocal {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
      {Mem : Set ↥W} {Z : W.IdealSheafData}
      (U : ∀ z : ↥W, z ∈ Z.support → W.Opens)
      (hU : ∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz)
      (hStageHyp2 : ∀ (z : ↥W) (hz : z ∈ Z.support),
        AuxiliaryCenterCondition (U z hz).toScheme ((U z hz).ι ≫ p) (N.comap (U z hz).ι) μ
          ((U z hz).ι.base ⁻¹' Mem) (Z.comap (U z hz).ι)) :
      AuxiliaryCenterCondition W p N μ Mem Z
  | exists_factor_of_surjective {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
      {Mem : Set ↥W} {Z : W.IdealSheafData}
      (U : ∀ z : ↥W, z ∈ Z.support → W.Opens)
      (hU : ∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz)
      (H : ∀ (z : ↥W) (hz : z ∈ Z.support), (U z hz).toScheme.IdealSheafData)
      (hH : ∀ (z : ↥W) (hz : z ∈ Z.support),
        IsSmoothEffectiveCartierDivisor ((U z hz).ι ≫ p) (H z hz))
      (hSupportSub4 : ∀ (z : ↥W) (hz : z ∈ Z.support),
        (((N.comap (U z hz).ι).support : Set ↥(U z hz).toScheme)) ⊆
          ((H z hz).support : Set ↥(U z hz).toScheme))
      (hSubset56 : ∀ (z : ↥W) (hz : z ∈ Z.support),
        (((Z.comap (U z hz).ι).support : Set ↥(U z hz).toScheme)) ⊆
          ((H z hz).support : Set ↥(U z hz).toScheme))
      (J : ∀ (z : ↥W) (hz : z ∈ Z.support), Option ((H z hz).subscheme.IdealSheafData))
      (hNone : ∀ (z : ↥W) (hz : z ∈ Z.support), J z hz = none →
        IsOpen ((H z hz).subschemeι.base ⁻¹'
          (((Z.comap (U z hz).ι).support : Set ↥(U z hz).toScheme))))
      (hSome : ∀ (z : ↥W) (hz : z ∈ Z.support) (localIdeal : (H z hz).subscheme.IdealSheafData),
        J z hz = some localIdeal → SupportContainsNoComponent localIdeal)
      (hJLocal : ∀ (z : ↥W) (hz : z ∈ Z.support) (localIdeal : (H z hz).subscheme.IdealSheafData),
        J z hz = some localIdeal →
        ∀ x : ↥(H z hz).subscheme,
          ((H z hz).subschemeι ≫ (U z hz).ι).base x ∉ Mem →
          ∃ V : (H z hz).subscheme.Opens, x ∈ V ∧
            localIdeal.comap V.ι =
              (((N.comap (U z hz).ι).comap (H z hz).subschemeι)).comap V.ι)
      (hStep27 : ∀ (z : ↥W) (hz : z ∈ Z.support) (localIdeal : (H z hz).subscheme.IdealSheafData),
        J z hz = some localIdeal →
        CenterCondition (H z hz).subscheme ((H z hz).subschemeι ≫ (U z hz).ι ≫ p) localIdeal μ
          (((H z hz).subschemeι ≫ (U z hz).ι).base ⁻¹' Mem)
          ((Z.comap (U z hz).ι).comap (H z hz).subschemeι)) :
      AuxiliaryCenterCondition W p N μ Mem Z

end

theorem CenterCondition.of_support_subset {k : Type u} [Field k] (W : Scheme.{u})
    (p : W ⟶ Spec (CommRingCat.of k)) (I : W.IdealSheafData) (m : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) (h : (Z.support : Set ↥W) ⊆ Mem) :
    CenterCondition W p I m Mem Z :=
  CenterCondition.basic2 h

theorem CenterCondition.of_two_le_mult {k : Type u} [Field k] (W : Scheme.{u})
    (p : W ⟶ Spec (CommRingCat.of k)) (I : W.IdealSheafData) (m : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) (hm : 2 ≤ m) :
    CenterCondition W p I m Mem Z :=
  CenterCondition.exists_cubic_dominant hm

theorem AuxiliaryCenterCondition.of_support_subset {k : Type u} [Field k] (W : Scheme.{u})
    (p : W ⟶ Spec (CommRingCat.of k)) (N : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) (h : (Z.support : Set ↥W) ⊆ Mem) :
    AuxiliaryCenterCondition W p N μ Mem Z :=
  AuxiliaryCenterCondition.basic2 h

theorem AuxiliaryCenterCondition.of_two_le_mult {k : Type u} [Field k] (W : Scheme.{u})
    (p : W ⟶ Spec (CommRingCat.of k)) (N : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) (hMultLe3 : 2 ≤ μ) :
    AuxiliaryCenterCondition W p N μ Mem Z :=
  AuxiliaryCenterCondition.exists_cubic_dominant hMultLe3

end SchemeGeometry
