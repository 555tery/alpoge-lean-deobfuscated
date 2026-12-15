/- Reading edition
Splits polynomials in ι ⊕ κ variables as κ-polynomials over ι-polynomials, then shows that
a formally étale map from k[ι] to S extends to a formally étale map from k[ι ⊕ κ] to S[κ].
-/

import Mathlib
import R.AdditionalResults.C.CoordinateDifferentialsAndDerivations

namespace SchemeGeometry
namespace CoordinateDerivations2

open MvPolynomial

section Localization3

variable (k : Type*) [CommRing k] (ι κ : Type*)

@[reducible] noncomputable def sumInlAlgebra :
    Algebra (MvPolynomial ι k) (MvPolynomial (ι ⊕ κ) k) :=
  (MvPolynomial.rename (Sum.inl : ι → ι ⊕ κ) :
      MvPolynomial ι k →ₐ[k] MvPolynomial (ι ⊕ κ) k).toRingHom.toAlgebra

attribute [local instance] sumInlAlgebra

theorem sumInl_isScalarTower :
    IsScalarTower k (MvPolynomial ι k) (MvPolynomial (ι ⊕ κ) k) :=
  IsScalarTower.of_algebraMap_eq fun x => by
    simp [RingHom.algebraMap_toAlgebra, MvPolynomial.algebraMap_eq]

noncomputable def sumToIterated :
    MvPolynomial (ι ⊕ κ) k →ₐ[k] MvPolynomial κ (MvPolynomial ι k) :=
  aeval (Sum.elim (fun i : ι => (C (X i) : MvPolynomial κ (MvPolynomial ι k)))
    (fun j : κ => (X j : MvPolynomial κ (MvPolynomial ι k))))

@[reducible] noncomputable def sumToIteratedAlgebra :
    Algebra (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ (MvPolynomial ι k)) :=
  (sumToIterated k ι κ).toRingHom.toAlgebra

end Localization3

section BaseChange3

variable (k : Type*) [CommRing k] (ι κ : Type*)

private noncomputable def iteratedToSum :
    MvPolynomial κ (MvPolynomial ι k) →+* MvPolynomial (ι ⊕ κ) k :=
  eval₂Hom (eval₂Hom (C : k →+* MvPolynomial (ι ⊕ κ) k)
      (fun i : ι => (X (Sum.inl i) : MvPolynomial (ι ⊕ κ) k)))
    (fun j : κ => (X (Sum.inr j) : MvPolynomial (ι ⊕ κ) k))

private theorem iteratedToSum_C_C (a : k) :
    iteratedToSum k ι κ (C (C a)) = C a := by
  simp [iteratedToSum]

private theorem iteratedToSum_C_X (i : ι) :
    iteratedToSum k ι κ (C (X i)) = X (Sum.inl i) := by
  simp [iteratedToSum]

private theorem iteratedToSum_X (j : κ) :
    iteratedToSum k ι κ (X j) = X (Sum.inr j) := by
  simp [iteratedToSum]

private theorem sumToIterated_C (a : k) :
    sumToIterated k ι κ (C a) = C (C a) := by
  simp only [sumToIterated, MvPolynomial.aeval_C]
  rfl

private theorem sumToIterated_X_inl (i : ι) :
    sumToIterated k ι κ (X (Sum.inl i)) = C (X i) := by
  simp [sumToIterated]

private theorem sumToIterated_X_inr (j : κ) :
    sumToIterated k ι κ (X (Sum.inr j)) = X j := by
  simp [sumToIterated]

private theorem iteratedToSum_sumToIterated (p : MvPolynomial (ι ⊕ κ) k) :
    iteratedToSum k ι κ (sumToIterated k ι κ p) = p := by
  induction p using MvPolynomial.induction_on
  next a => rw [sumToIterated_C, iteratedToSum_C_C]
  next q r hq hr => simp only [map_add, hq, hr]
  next q v hq =>
    rcases v with i | j
    · simp only [map_mul, hq, sumToIterated_X_inl, iteratedToSum_C_X]
    · simp only [map_mul, hq, sumToIterated_X_inr, iteratedToSum_X]

private theorem sumToIterated_iteratedToSum_C (r : MvPolynomial ι k) :
    sumToIterated k ι κ (iteratedToSum k ι κ (C r)) = C r := by
  induction r using MvPolynomial.induction_on
  next a => rw [iteratedToSum_C_C, sumToIterated_C]
  next p q hp hq => simp only [map_add, hp, hq]
  next p i hp => simp only [map_mul, hp, iteratedToSum_C_X, sumToIterated_X_inl]

private theorem sumToIterated_iteratedToSum (q : MvPolynomial κ (MvPolynomial ι k)) :
    sumToIterated k ι κ (iteratedToSum k ι κ q) = q := by
  induction q using MvPolynomial.induction_on
  next r => exact sumToIterated_iteratedToSum_C k ι κ r
  next p p' hp hp' => simp only [map_add, hp, hp']
  next p j hp => simp only [map_mul, hp, iteratedToSum_X, sumToIterated_X_inr]

private theorem sumToIterated_bijective :
    Function.Bijective (sumToIterated k ι κ) := by
  constructor
  · exact Function.LeftInverse.injective (iteratedToSum_sumToIterated k ι κ)
  · exact fun q => ⟨iteratedToSum k ι κ q, sumToIterated_iteratedToSum k ι κ q⟩

attribute [local instance] sumToIteratedAlgebra

private theorem sumToIterated_formallyEtale :
    Algebra.FormallyEtale (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ (MvPolynomial ι k)) := by
  have hb : Function.Bijective
      (algebraMap (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ (MvPolynomial ι k))) :=
    sumToIterated_bijective k ι κ
  exact Algebra.FormallyEtale.of_equiv
    (AlgEquiv.ofBijective
      (Algebra.ofId (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ (MvPolynomial ι k))) hb)

end BaseChange3

section HeightBounds14

variable (k : Type*) [CommRing k] (ι κ : Type*) (S : Type*) [CommRing S]
  [Algebra (MvPolynomial ι k) S]

@[reducible] noncomputable def mapCoeffAlgebra :
    Algebra (MvPolynomial κ (MvPolynomial ι k)) (MvPolynomial κ S) :=
  (MvPolynomial.map (algebraMap (MvPolynomial ι k) S)).toAlgebra

attribute [local instance] mapCoeffAlgebra

theorem mapCoeffAlgebra_algebraMap_apply (p : MvPolynomial κ (MvPolynomial ι k)) :
    algebraMap (MvPolynomial κ (MvPolynomial ι k)) (MvPolynomial κ S) p
      = MvPolynomial.map (algebraMap (MvPolynomial ι k) S) p := rfl

end HeightBounds14

section PullbackSequence

universe u v

private theorem map_formallyEtale_of_formallyEtale (R : Type u) [CommRing R] (A : Type v) [CommRing A]
    [Algebra R A] [Algebra.FormallyEtale R A] (σ : Type*) :
    @Algebra.FormallyEtale (MvPolynomial σ R) (MvPolynomial σ A) _ _
      (RingHom.toAlgebra (MvPolynomial.map (algebraMap R A))) := by
  let : Algebra (MvPolynomial σ R) (MvPolynomial σ A) :=
    RingHom.toAlgebra (MvPolynomial.map (algebraMap R A))
  have : Algebra.FormallyEtale (MvPolynomial σ R)
      (TensorProduct R (MvPolynomial σ R) A) := inferInstance
  have e : TensorProduct R (MvPolynomial σ R) A ≃ₐ[MvPolynomial σ R] MvPolynomial σ A :=
    AlgEquiv.ofRingEquiv
      (f := (Algebra.TensorProduct.comm R (MvPolynomial σ R) A).toRingEquiv.trans
        (MvPolynomial.algebraTensorAlgEquiv R A).toRingEquiv)
      (fun p => by
        have hp : algebraMap (MvPolynomial σ R) (TensorProduct R (MvPolynomial σ R) A) p
            = p ⊗ₜ[R] (1 : A) := rfl
        have hq : algebraMap (MvPolynomial σ R) (MvPolynomial σ A) p
            = MvPolynomial.map (algebraMap R A) p := rfl
        rw [hp, hq]
        simp)
  exact Algebra.FormallyEtale.of_equiv e

end PullbackSequence

section AuxiliaryLemmas6

variable (k : Type*) [CommRing k] (ι κ : Type*) (S : Type*) [CommRing S]
  [Algebra (MvPolynomial ι k) S] [Algebra k S]

noncomputable def extendCoordsAlgHom : MvPolynomial (ι ⊕ κ) k →ₐ[k] MvPolynomial κ S :=
  aeval (Sum.elim (fun i : ι => (C (coord2 k ι S i) : MvPolynomial κ S))
    (fun j : κ => (X j : MvPolynomial κ S)))

@[reducible] noncomputable def extendCoordsAlgebra :
    Algebra (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ S) :=
  (extendCoordsAlgHom k ι κ S).toRingHom.toAlgebra

attribute [local instance] extendCoordsAlgebra
attribute [local instance] sumToIteratedAlgebra
attribute [local instance] mapCoeffAlgebra

theorem extendCoords_isScalarTower :
    IsScalarTower k (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ S) :=
  IsScalarTower.of_algebraMap_eq fun x => ((extendCoordsAlgHom k ι κ S).commutes x).symm

theorem extendCoords_algebraMap_apply (p : MvPolynomial (ι ⊕ κ) k) :
    algebraMap (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ S) p = extendCoordsAlgHom k ι κ S p := rfl

@[simp] theorem extendCoords_algebraMap_X_inl (i : ι) :
    algebraMap (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ S) (X (Sum.inl i))
      = C (coord2 k ι S i) := by
  simp [extendCoords_algebraMap_apply, extendCoordsAlgHom]

@[simp] theorem extendCoords_algebraMap_X_inr (j : κ) :
    algebraMap (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ S) (X (Sum.inr j))
      = (X j : MvPolynomial κ S) := by
  simp [extendCoords_algebraMap_apply, extendCoordsAlgHom]

@[simp] theorem coord_sum_inl (i : ι) :
    coord2 k (ι ⊕ κ) (MvPolynomial κ S) (Sum.inl i) = C (coord2 k ι S i) :=
  (coord_def k (ι ⊕ κ) (MvPolynomial κ S) (Sum.inl i)).trans (extendCoords_algebraMap_X_inl k ι κ S i)

theorem coord_sum_inl_eq_algebraMap (i : ι) :
    coord2 k (ι ⊕ κ) (MvPolynomial κ S) (Sum.inl i)
      = algebraMap S (MvPolynomial κ S) (coord2 k ι S i) := by
  rw [MvPolynomial.algebraMap_eq]
  exact coord_sum_inl k ι κ S i

@[simp] theorem coord_sum_inr (j : κ) :
    coord2 k (ι ⊕ κ) (MvPolynomial κ S) (Sum.inr j) = (X j : MvPolynomial κ S) :=
  (coord_def k (ι ⊕ κ) (MvPolynomial κ S) (Sum.inr j)).trans (extendCoords_algebraMap_X_inr k ι κ S j)

private theorem sumToIterated_algebraMap_apply (p : MvPolynomial (ι ⊕ κ) k) :
    algebraMap (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ (MvPolynomial ι k)) p
      = sumToIterated k ι κ p := rfl

theorem iterated_isScalarTower_base [IsScalarTower k (MvPolynomial ι k) S] :
    IsScalarTower k (MvPolynomial κ (MvPolynomial ι k)) (MvPolynomial κ S) :=
  IsScalarTower.of_algebraMap_eq fun x => by
    have h1 : algebraMap k (MvPolynomial κ (MvPolynomial ι k)) x
        = C (algebraMap k (MvPolynomial ι k) x) := rfl
    have h2 : algebraMap k (MvPolynomial κ S) x = C (algebraMap k S x) := rfl
    rw [h2, h1, mapCoeffAlgebra_algebraMap_apply, MvPolynomial.map_C,
      IsScalarTower.algebraMap_apply k (MvPolynomial ι k) S]

theorem iterated_isScalarTower_sum [IsScalarTower k (MvPolynomial ι k) S] :
    IsScalarTower (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ (MvPolynomial ι k))
      (MvPolynomial κ S) := by
  have := iterated_isScalarTower_base k ι κ S
  refine IsScalarTower.of_algebraMap_eq' ?_
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun v => ?_)
  · simp only [extendCoords_algebraMap_apply, RingHom.comp_apply, sumToIterated_algebraMap_apply,
      extendCoordsAlgHom, sumToIterated, MvPolynomial.aeval_C]
    exact IsScalarTower.algebraMap_apply k (MvPolynomial κ (MvPolynomial ι k)) (MvPolynomial κ S) r
  · rcases v with i | j <;>
      simp [RingHom.comp_apply, extendCoords_algebraMap_apply, sumToIterated_algebraMap_apply,
        extendCoordsAlgHom, sumToIterated, mapCoeffAlgebra_algebraMap_apply, coord_def]

theorem extendCoords_formallyEtale [IsScalarTower k (MvPolynomial ι k) S]
    [Algebra.FormallyEtale (MvPolynomial ι k) S] :
    Algebra.FormallyEtale (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ S) := by
  have := iterated_isScalarTower_base k ι κ S
  have := iterated_isScalarTower_sum k ι κ S
  have h1 : Algebra.FormallyEtale (MvPolynomial (ι ⊕ κ) k)
      (MvPolynomial κ (MvPolynomial ι k)) := sumToIterated_formallyEtale k ι κ
  have h2 : Algebra.FormallyEtale (MvPolynomial κ (MvPolynomial ι k)) (MvPolynomial κ S) :=
    map_formallyEtale_of_formallyEtale (MvPolynomial ι k) S κ
  exact Algebra.FormallyEtale.comp (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ (MvPolynomial ι k))
    (MvPolynomial κ S)

variable (T : Type*) [CommRing T]

theorem algebraMap_coord_eq_coord_inl [Algebra S T] [Algebra (MvPolynomial κ S) T]
    [IsScalarTower S (MvPolynomial κ S) T] [Algebra (MvPolynomial (ι ⊕ κ) k) T]
    [IsScalarTower (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ S) T] (i : ι) :
    algebraMap S T (coord2 k ι S i) = coord2 k (ι ⊕ κ) T (Sum.inl i) := by
  rw [coord_def k (ι ⊕ κ) T (Sum.inl i),
    IsScalarTower.algebraMap_apply (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ S) T,
    ← coord_def k (ι ⊕ κ) (MvPolynomial κ S) (Sum.inl i),
    coord_sum_inl_eq_algebraMap k ι κ S i,
    ← IsScalarTower.algebraMap_apply S (MvPolynomial κ S) T]

theorem formallyEtale_comp_extendCoords [IsScalarTower k (MvPolynomial ι k) S]
    [Algebra (MvPolynomial κ S) T] [Algebra (MvPolynomial (ι ⊕ κ) k) T]
    [IsScalarTower (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ S) T]
    [Algebra.FormallyEtale (MvPolynomial ι k) S]
    [Algebra.FormallyEtale (MvPolynomial κ S) T] :
    Algebra.FormallyEtale (MvPolynomial (ι ⊕ κ) k) T := by
  have := extendCoords_formallyEtale k ι κ S
  exact Algebra.FormallyEtale.comp (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ S) T

end AuxiliaryLemmas6

end CoordinateDerivations2
end SchemeGeometry
