/- Reading edition
Uses coordinate derivations to prove that derivative ideals and their iterates commute
with coordinate-preserving algebra maps between formally étale charts.
-/

import Mathlib
import R.AdditionalResults.C.CoordinateDifferentialsAndDerivations
import R.AdditionalResults.D.DerivativeIdealsOfCommutativeAlgebras
import R.AdditionalResults.E.EtaleCoordinateDerivationsAndExtension

namespace SchemeGeometry
namespace CoordinateChange

open CoordinateDerivations2

private theorem derivation_mem_of_coord_deriv_mem {k : Type*} [CommRing k] {ι : Type*} [Finite ι]
    {S : Type*} [CommRing S] [Algebra k S] [Algebra (MvPolynomial ι k) S]
    [IsScalarTower k (MvPolynomial ι k) S] [Algebra.FormallyEtale (MvPolynomial ι k) S]
    (X : Set S) (K : Ideal S)
    (h : ∀ i : ι, ∀ x ∈ X, partialDerivation2 k ι S i x ∈ K)
    (D : Derivation k S S) {x : S} (hx : x ∈ X) : D x ∈ K := by
  classical
  let N : Submodule S (Derivation k S S) :=
    { carrier := {D : Derivation k S S | ∀ y ∈ X, D y ∈ K}
      add_mem' := by
        intro a b ha hb
        show ∀ y ∈ X, (a + b) y ∈ K
        intro y hy
        have hab : (a + b) y = a y + b y := rfl
        rw [hab]
        exact Ideal.add_mem K (ha y hy) (hb y hy)
      zero_mem' := by
        show ∀ y ∈ X, (0 : Derivation k S S) y ∈ K
        intro y _
        have h0 : (0 : Derivation k S S) y = 0 := rfl
        rw [h0]
        exact Ideal.zero_mem K
      smul_mem' := by
        intro c a ha
        show ∀ y ∈ X, (c • a) y ∈ K
        intro y hy
        have hc : (c • a) y = c * a y := rfl
        rw [hc]
        exact Ideal.mul_mem_left K _ (ha y hy) }
  have hSpan : (⊤ : Submodule S (Derivation k S S)) ≤ N := by
    rw [← span_partial_derivations_eq_top k ι S, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact h i
  have hDN : D ∈ N := hSpan Submodule.mem_top
  exact hDN x hx

section

variable (k : Type*) [CommRing k] (L : Type*) [CommRing L] [Algebra k L]
  (ι : Type*) [DecidableEq ι]
  (S : Type*) [CommRing S] [Algebra k S] [Algebra (MvPolynomial ι k) S]
  [IsScalarTower k (MvPolynomial ι k) S] [Algebra.FormallyEtale (MvPolynomial ι k) S]
  (S' : Type*) [CommRing S'] [Algebra L S'] [Algebra (MvPolynomial ι L) S']
  [IsScalarTower L (MvPolynomial ι L) S'] [Algebra.FormallyEtale (MvPolynomial ι L) S']
  [Algebra k S'] [IsScalarTower k L S']

theorem coord_deriv_map (φ : S →ₐ[k] S')
    (hφ : ∀ i : ι, φ (coord2 k ι S i) = coord2 L ι S' i) (i : ι) (f : S) :
    partialDerivation2 L ι S' i (φ f) = φ (partialDerivation2 k ι S i f) := by
  let _ : Algebra S S' := φ.toRingHom.toAlgebra
  have hFinrankTower : IsScalarTower k S S' := IsScalarTower.of_algebraMap_eq fun c => (φ.commutes c).symm
  have hSmulCompat : ∀ (s : S) (x : S'), s • x = φ s * x := fun _ _ => rfl
  have hPhiSmul2 : ∀ (c : k) (x : S), φ (c • x) = c • φ x := by
    intro c x
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, φ.commutes]
  have hcomp : ∀ (c : k) (y : S'), c • y = (algebraMap k L c) • y := by
    intro c y
    rw [Algebra.smul_def, Algebra.smul_def, IsScalarTower.algebraMap_apply k L S']
  have hUnitBound4 : ∀ x y : S', partialDerivation2 L ι S' i (x + y)
      = partialDerivation2 L ι S' i x + partialDerivation2 L ι S' i y :=
    fun x y => (partialDerivation2 L ι S' i).toLinearMap.map_add x y
  have hAddEq3 : ∀ x y : S, partialDerivation2 k ι S i (x + y)
      = partialDerivation2 k ι S i x + partialDerivation2 k ι S i y :=
    fun x y => (partialDerivation2 k ι S i).toLinearMap.map_add x y
  have hLiftSmulL : ∀ (c : L) (y : S'), partialDerivation2 L ι S' i (c • y) = c • partialDerivation2 L ι S' i y :=
    fun c y => (partialDerivation2 L ι S' i).toLinearMap.map_smul c y
  have hMapProperty : ∀ (c : k) (x : S), partialDerivation2 k ι S i (c • x) = c • partialDerivation2 k ι S i x :=
    fun c x => (partialDerivation2 k ι S i).toLinearMap.map_smul c x
  have hLiftSmulK : ∀ (c : k) (y : S'),
      partialDerivation2 L ι S' i (c • y) = c • partialDerivation2 L ι S' i y := by
    intro c y
    rw [hcomp c y, hLiftSmulL, ← hcomp]
  let F₁ : S →ₗ[k] S' :=
    { toFun := fun s => partialDerivation2 L ι S' i (φ s)
      map_add' := by
        intro x y
        show partialDerivation2 L ι S' i (φ (x + y))
            = partialDerivation2 L ι S' i (φ x) + partialDerivation2 L ι S' i (φ y)
        rw [map_add, hUnitBound4]
      map_smul' := by
        intro c x
        show partialDerivation2 L ι S' i (φ (c • x)) = c • partialDerivation2 L ι S' i (φ x)
        rw [hPhiSmul2, hLiftSmulK] }
  let F₂ : S →ₗ[k] S' :=
    { toFun := fun s => φ (partialDerivation2 k ι S i s)
      map_add' := by
        intro x y
        show φ (partialDerivation2 k ι S i (x + y))
            = φ (partialDerivation2 k ι S i x) + φ (partialDerivation2 k ι S i y)
        rw [hAddEq3, map_add]
      map_smul' := by
        intro c x
        show φ (partialDerivation2 k ι S i (c • x)) = c • φ (partialDerivation2 k ι S i x)
        rw [hMapProperty, hPhiSmul2] }
  let D₁ : Derivation k S S' := Derivation.mk' F₁ (by
    intro a b
    show partialDerivation2 L ι S' i (φ (a * b))
        = a • partialDerivation2 L ι S' i (φ b) + b • partialDerivation2 L ι S' i (φ a)
    rw [map_mul, (partialDerivation2 L ι S' i).leibniz]
    simp only [hSmulCompat, smul_eq_mul])
  let D₂ : Derivation k S S' := Derivation.mk' F₂ (by
    intro a b
    show φ (partialDerivation2 k ι S i (a * b))
        = a • φ (partialDerivation2 k ι S i b) + b • φ (partialDerivation2 k ι S i a)
    rw [(partialDerivation2 k ι S i).leibniz]
    simp only [hSmulCompat, smul_eq_mul, map_add, map_mul])
  have hCoordAux2 : ∀ j : ι, D₁ (coord2 k ι S j) = D₂ (coord2 k ι S j) := by
    intro j
    show partialDerivation2 L ι S' i (φ (coord2 k ι S j)) = φ (partialDerivation2 k ι S i (coord2 k ι S j))
    rw [hφ j, partial_derivation_coord, partial_derivation_coord]
    split_ifs with hij
    · exact (map_one φ).symm
    · exact (map_zero φ).symm
  have hD : D₁ = D₂ := derivation_ext_on_coords k ι S S' D₁ D₂ hCoordAux2
  exact DFunLike.congr_fun hD f

theorem map_derivIdeal_le [Fintype ι] (φ : S →ₐ[k] S')
    (hφ : ∀ i : ι, φ (coord2 k ι S i) = coord2 L ι S' i) (J : Ideal S) :
    Ideal.map φ (derivIdeal k J) ≤ derivIdeal L (Ideal.map φ J) := by
  rw [Ideal.map_le_iff_le_comap, derivIdeal_le_iff]
  constructor
  · intro y hy
    rw [Ideal.mem_comap]
    exact le_derivIdeal L (Ideal.map φ J) (Ideal.mem_map_of_mem φ hy)
  · intro D x hx
    have key : ∀ i : ι, ∀ y ∈ (J : Set S),
        partialDerivation2 k ι S i y ∈ Ideal.comap φ (derivIdeal L (Ideal.map φ J)) := by
      intro i y hy
      rw [Ideal.mem_comap,
        ← coord_deriv_map (k := k) (L := L) (ι := ι) (S := S) (S' := S') φ hφ i y]
      exact deriv_mem_derivIdeal L (Ideal.map φ J) (partialDerivation2 L ι S' i)
        (Ideal.mem_map_of_mem φ (show y ∈ J from hy))
    exact derivation_mem_of_coord_deriv_mem (ι := ι) (J : Set S)
      (Ideal.comap φ (derivIdeal L (Ideal.map φ J))) key D (show x ∈ (J : Set S) from hx)

theorem coord_deriv_mem_map_derivIdeal (φ : S →ₐ[k] S')
    (hφ : ∀ i : ι, φ (coord2 k ι S i) = coord2 L ι S' i) (i : ι) (J : Ideal S)
    {g : S'} (hg : g ∈ Ideal.map φ J) :
    partialDerivation2 L ι S' i g ∈ Ideal.map φ (derivIdeal k J) := by
  have hle : Ideal.map φ J ≤ Ideal.span (⇑φ '' (J : Set S)) := by
    rw [Ideal.map_le_iff_le_comap]
    intro y hy
    rw [Ideal.mem_comap]
    exact Ideal.subset_span ⟨y, hy, rfl⟩
  have hG4 : Ideal.span (⇑φ '' (J : Set S)) ≤ Ideal.map φ (derivIdeal k J) := by
    rw [Ideal.span_le]
    rintro _ ⟨y, hy, rfl⟩
    exact Ideal.mem_map_of_mem φ (le_derivIdeal k J (show y ∈ J from hy))
  have hD : ∀ z ∈ (⇑φ '' (J : Set S)),
      partialDerivation2 L ι S' i z ∈ Ideal.map φ (derivIdeal k J) := by
    rintro _ ⟨y, hy, rfl⟩
    rw [coord_deriv_map (k := k) (L := L) (ι := ι) (S := S) (S' := S') φ hφ i y]
    exact Ideal.mem_map_of_mem φ
      (deriv_mem_derivIdeal k J (partialDerivation2 k ι S i) (show y ∈ J from hy))
  exact deriv_mem_of_mem_span (partialDerivation2 L ι S' i) hG4 hD (hle hg)

theorem derivIdeal_map_le [Fintype ι] (φ : S →ₐ[k] S')
    (hφ : ∀ i : ι, φ (coord2 k ι S i) = coord2 L ι S' i) (J : Ideal S) :
    derivIdeal L (Ideal.map φ J) ≤ Ideal.map φ (derivIdeal k J) := by
  rw [derivIdeal_le_iff]
  refine ⟨Ideal.map_mono (le_derivIdeal k J), ?_⟩
  intro D g hg
  have key : ∀ i : ι, ∀ y ∈ ((Ideal.map φ J : Ideal S') : Set S'),
      partialDerivation2 L ι S' i y ∈ Ideal.map φ (derivIdeal k J) := by
    intro i y hy
    exact coord_deriv_mem_map_derivIdeal (k := k) (L := L) (ι := ι) (S := S) (S' := S')
      φ hφ i J (show y ∈ Ideal.map φ J from hy)
  exact derivation_mem_of_coord_deriv_mem (ι := ι) ((Ideal.map φ J : Ideal S') : Set S')
    (Ideal.map φ (derivIdeal k J)) key D
    (show g ∈ ((Ideal.map φ J : Ideal S') : Set S') from hg)

theorem map_deriv_ideal [Fintype ι] (φ : S →ₐ[k] S')
    (hφ : ∀ i : ι, φ (coord2 k ι S i) = coord2 L ι S' i) (J : Ideal S) :
    Ideal.map φ (derivIdeal k J) = derivIdeal L (Ideal.map φ J) :=
  le_antisymm
    (map_derivIdeal_le (k := k) (L := L) (ι := ι) (S := S) (S' := S') φ hφ J)
    (derivIdeal_map_le (k := k) (L := L) (ι := ι) (S := S) (S' := S') φ hφ J)

theorem map_iterated_deriv_ideal [Fintype ι] (φ : S →ₐ[k] S')
    (hφ : ∀ i : ι, φ (coord2 k ι S i) = coord2 L ι S' i) (r : ℕ) (J : Ideal S) :
    Ideal.map φ (iteratedDerivIdeal k r J) = iteratedDerivIdeal L r (Ideal.map φ J) := by
  induction r with
  | zero => rfl
  | succ r ih =>
      rw [iteratedDerivIdeal_succ, iteratedDerivIdeal_succ, ← ih,
        CoordinateChange.map_deriv_ideal (k := k) (L := L) (ι := ι) (S := S) (S' := S') φ hφ]

end

end CoordinateChange
end SchemeGeometry
