/- Reading edition
Tracks how coordinate derivations transform under a blowup chart map where coordinates in
T become multiples of the exceptional coordinate, showing derivative ideals of strict
transforms lose one exceptional factor per derivative.
-/

import Mathlib
import R.AdditionalResults.C.CoordinateDifferentialsAndDerivations
import R.AdditionalResults.D.DerivativeIdealsOfCommutativeAlgebras
import R.AdditionalResults.E.EtaleCoordinateDerivationsAndExtension

namespace SchemeGeometry
namespace CoordinateDerivations2

variable (k : Type*) [CommRing k] (ι : Type*) [DecidableEq ι]
  (S : Type*) [CommRing S] [Algebra k S] [Algebra (MvPolynomial ι k) S]
  [IsScalarTower k (MvPolynomial ι k) S] [Algebra.FormallyEtale (MvPolynomial ι k) S]
  (S₁ : Type*) [CommRing S₁] [Algebra k S₁] [Algebra (MvPolynomial ι k) S₁]
  [IsScalarTower k (MvPolynomial ι k) S₁] [Algebra.FormallyEtale (MvPolynomial ι k) S₁]
  (φ : S →ₐ[k] S₁) (T : Finset ι) (s : ι)

theorem chartDeriv_map_of_mem_ne
    (hSmoothEtale : ∀ i ∈ T, i ≠ s → φ (coord2 k ι S i) = coord2 k ι S₁ i * coord2 k ι S₁ s)
    (hs : φ (coord2 k ι S s) = coord2 k ι S₁ s)
    (hout : ∀ i ∉ T, φ (coord2 k ι S i) = coord2 k ι S₁ i)
    (i : ι) (hMemT11 : i ∈ T) (his : i ≠ s) (f : S) :
    partialDerivation2 k ι S₁ i (φ f)
      = coord2 k ι S₁ s * φ (partialDerivation2 k ι S i f) := by
  let _ : Algebra S S₁ := φ.toRingHom.toAlgebra
  have : IsScalarTower k S S₁ := by
    refine IsScalarTower.of_algebraMap_eq fun x => ?_
    show algebraMap k S₁ x = φ (algebraMap k S x)
    exact (φ.commutes x).symm
  have hSmulEq12 : ∀ (a : S) (z : S₁), a • z = φ a * z := fun _ _ => rfl
  let L₁ : S →ₗ[k] S₁ := (partialDerivation2 k ι S₁ i).toLinearMap.comp φ.toLinearMap
  let L₂ : S →ₗ[k] S₁ :=
    (LinearMap.mulLeft k (coord2 k ι S₁ s)).comp
      (φ.toLinearMap.comp (partialDerivation2 k ι S i).toLinearMap)
  have h₁ : ∀ a b : S, L₁ (a * b) = a • L₁ b + b • L₁ a := by
    intro a b
    show partialDerivation2 k ι S₁ i (φ (a * b))
        = a • partialDerivation2 k ι S₁ i (φ b) + b • partialDerivation2 k ι S₁ i (φ a)
    simp only [hSmulEq12, map_mul, (partialDerivation2 k ι S₁ i).leibniz, smul_eq_mul]
  have h₂ : ∀ a b : S, L₂ (a * b) = a • L₂ b + b • L₂ a := by
    intro a b
    show coord2 k ι S₁ s * φ (partialDerivation2 k ι S i (a * b))
        = a • (coord2 k ι S₁ s * φ (partialDerivation2 k ι S i b))
          + b • (coord2 k ι S₁ s * φ (partialDerivation2 k ι S i a))
    simp only [hSmulEq12, (partialDerivation2 k ι S i).leibniz, smul_eq_mul, map_add, map_mul]
    ring
  have hD : Derivation.mk' L₁ h₁ = Derivation.mk' L₂ h₂ := by
    refine derivation_ext_on_coords k ι S S₁ _ _ ?_
    intro j
    show partialDerivation2 k ι S₁ i (φ (coord2 k ι S j))
        = coord2 k ι S₁ s * φ (partialDerivation2 k ι S i (coord2 k ι S j))
    by_cases hjT : j ∈ T
    · by_cases hjs : j = s
      · subst hjs
        rw [hs]
        simp only [partial_derivation_coord, if_neg his, map_zero, mul_zero]
      · rw [hSmoothEtale j hjT hjs, (partialDerivation2 k ι S₁ i).leibniz]
        simp only [smul_eq_mul, partial_derivation_coord, if_neg his, mul_zero, zero_add]
        by_cases hij : i = j
        · simp [hij]
        · simp [hij]
    · rw [hout j hjT]
      have hij : i ≠ j := by rintro rfl; exact hjT hMemT11
      simp only [partial_derivation_coord, if_neg hij, map_zero, mul_zero]
  exact DFunLike.congr_fun hD f

theorem chartDeriv_map_of_not_mem
    (hSmoothEtale : ∀ i ∈ T, i ≠ s → φ (coord2 k ι S i) = coord2 k ι S₁ i * coord2 k ι S₁ s)
    (hs : φ (coord2 k ι S s) = coord2 k ι S₁ s)
    (hout : ∀ i ∉ T, φ (coord2 k ι S i) = coord2 k ι S₁ i)
    (hsMem19 : s ∈ T) (i : ι) (hMemT11 : i ∉ T) (f : S) :
    partialDerivation2 k ι S₁ i (φ f) = φ (partialDerivation2 k ι S i f) := by
  let _ : Algebra S S₁ := φ.toRingHom.toAlgebra
  have halg : ∀ x : S, algebraMap S S₁ x = φ x := fun x => rfl
  have : IsScalarTower k S S₁ :=
    IsScalarTower.of_algebraMap_eq fun x => by rw [halg]; exact (φ.commutes x).symm
  have hSmulEq12 : ∀ (a : S) (x : S₁), a • x = φ a * x := by
    intro a x
    rw [Algebra.smul_def, halg]
  have his : i ≠ s := fun h => hMemT11 (by rw [h]; exact hsMem19)
  have h₁ : ∀ a b : S,
      ((partialDerivation2 k ι S₁ i).toLinearMap.comp (φ.toLinearMap : S →ₗ[k] S₁)) (a * b)
        = a • ((partialDerivation2 k ι S₁ i).toLinearMap.comp (φ.toLinearMap : S →ₗ[k] S₁)) b
          + b • ((partialDerivation2 k ι S₁ i).toLinearMap.comp (φ.toLinearMap : S →ₗ[k] S₁)) a := by
    intro a b
    show partialDerivation2 k ι S₁ i (φ (a * b))
        = a • partialDerivation2 k ι S₁ i (φ b) + b • partialDerivation2 k ι S₁ i (φ a)
    rw [map_mul, Derivation.leibniz]
    simp only [hSmulEq12, smul_eq_mul]
  have h₂ : ∀ a b : S,
      ((φ.toLinearMap : S →ₗ[k] S₁).comp (partialDerivation2 k ι S i).toLinearMap) (a * b)
        = a • ((φ.toLinearMap : S →ₗ[k] S₁).comp (partialDerivation2 k ι S i).toLinearMap) b
          + b • ((φ.toLinearMap : S →ₗ[k] S₁).comp (partialDerivation2 k ι S i).toLinearMap) a := by
    intro a b
    show φ (partialDerivation2 k ι S i (a * b))
        = a • φ (partialDerivation2 k ι S i b) + b • φ (partialDerivation2 k ι S i a)
    rw [Derivation.leibniz]
    simp only [smul_eq_mul, map_add, map_mul, hSmulEq12]
  have key :
      Derivation.mk' ((partialDerivation2 k ι S₁ i).toLinearMap.comp (φ.toLinearMap : S →ₗ[k] S₁)) h₁
        = Derivation.mk' ((φ.toLinearMap : S →ₗ[k] S₁).comp
            (partialDerivation2 k ι S i).toLinearMap) h₂ := by
    refine derivation_ext_on_coords k ι S S₁ _ _ ?_
    intro j
    show partialDerivation2 k ι S₁ i (φ (coord2 k ι S j)) = φ (partialDerivation2 k ι S i (coord2 k ι S j))
    by_cases hj : j ∈ T
    · by_cases hjs : j = s
      · rw [hjs, hs, partial_derivation_coord_of_ne k ι S₁ i s his,
          partial_derivation_coord_of_ne k ι S i s his, map_zero]
      · have hij : i ≠ j := fun h => hMemT11 (by rw [h]; exact hj)
        rw [hSmoothEtale j hj hjs, Derivation.leibniz, partial_derivation_coord_of_ne k ι S₁ i s his,
          partial_derivation_coord_of_ne k ι S₁ i j hij, partial_derivation_coord_of_ne k ι S i j hij,
          smul_zero, smul_zero, add_zero, map_zero]
    · rw [hout j hj, partial_derivation_coord, partial_derivation_coord]
      split_ifs with h
      · exact (map_one φ).symm
      · exact (map_zero φ).symm
  exact DFunLike.congr_fun key f

theorem centerDeriv_map_sum
    (hSmoothEtale : ∀ i ∈ T, i ≠ s → φ (coord2 k ι S i) = coord2 k ι S₁ i * coord2 k ι S₁ s)
    (hs : φ (coord2 k ι S s) = coord2 k ι S₁ s)
    (hout : ∀ i ∉ T, φ (coord2 k ι S i) = coord2 k ι S₁ i)
    (hsMem19 : s ∈ T) (f : S) :
    coord2 k ι S₁ s * partialDerivation2 k ι S₁ s (φ f)
      = φ (∑ i ∈ T, coord2 k ι S i * partialDerivation2 k ι S i f) := by
  let _ : Algebra S S₁ := φ.toRingHom.toAlgebra
  have : IsScalarTower k S S₁ :=
    IsScalarTower.of_algebraMap_eq fun c => (φ.commutes c).symm
  have hSmulEq12 : ∀ (a : S) (z : S₁), a • z = φ a * z := fun a z => Algebra.smul_def a z
  have combo_add : ∀ x y : S,
      (∑ i ∈ T, coord2 k ι S i * partialDerivation2 k ι S i (x + y))
        = (∑ i ∈ T, coord2 k ι S i * partialDerivation2 k ι S i x)
          + (∑ i ∈ T, coord2 k ι S i * partialDerivation2 k ι S i y) := by
    intro x y
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_add, mul_add]
  have combo_smul : ∀ (c : k) (x : S),
      (∑ i ∈ T, coord2 k ι S i * partialDerivation2 k ι S i (c • x))
        = c • (∑ i ∈ T, coord2 k ι S i * partialDerivation2 k ι S i x) := by
    intro c x
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Derivation.map_smul, mul_smul_comm]
  have hLeibniz3 : ∀ a b : S,
      (∑ i ∈ T, coord2 k ι S i * partialDerivation2 k ι S i (a * b))
        = a * (∑ i ∈ T, coord2 k ι S i * partialDerivation2 k ι S i b)
          + b * (∑ i ∈ T, coord2 k ι S i * partialDerivation2 k ι S i a) := by
    intro a b
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Derivation.leibniz]
    simp only [smul_eq_mul]
    ring
  let L₁ : S →ₗ[k] S₁ :=
    { toFun := fun x => coord2 k ι S₁ s * partialDerivation2 k ι S₁ s (φ x)
      map_add' := by
        intro x y
        show coord2 k ι S₁ s * partialDerivation2 k ι S₁ s (φ (x + y))
          = coord2 k ι S₁ s * partialDerivation2 k ι S₁ s (φ x)
            + coord2 k ι S₁ s * partialDerivation2 k ι S₁ s (φ y)
        rw [map_add, map_add, mul_add]
      map_smul' := by
        intro c x
        show coord2 k ι S₁ s * partialDerivation2 k ι S₁ s (φ (c • x))
          = c • (coord2 k ι S₁ s * partialDerivation2 k ι S₁ s (φ x))
        rw [map_smul, Derivation.map_smul, mul_smul_comm] }
  let L₂ : S →ₗ[k] S₁ :=
    { toFun := fun x => φ (∑ i ∈ T, coord2 k ι S i * partialDerivation2 k ι S i x)
      map_add' := by
        intro x y
        show φ (∑ i ∈ T, coord2 k ι S i * partialDerivation2 k ι S i (x + y))
          = φ (∑ i ∈ T, coord2 k ι S i * partialDerivation2 k ι S i x)
            + φ (∑ i ∈ T, coord2 k ι S i * partialDerivation2 k ι S i y)
        rw [combo_add, map_add]
      map_smul' := by
        intro c x
        show φ (∑ i ∈ T, coord2 k ι S i * partialDerivation2 k ι S i (c • x))
          = c • φ (∑ i ∈ T, coord2 k ι S i * partialDerivation2 k ι S i x)
        rw [combo_smul, map_smul] }
  have hDerivL1 : ∀ a b : S, L₁ (a * b) = a • L₁ b + b • L₁ a := by
    intro a b
    show coord2 k ι S₁ s * partialDerivation2 k ι S₁ s (φ (a * b))
      = a • (coord2 k ι S₁ s * partialDerivation2 k ι S₁ s (φ b))
        + b • (coord2 k ι S₁ s * partialDerivation2 k ι S₁ s (φ a))
    rw [map_mul, Derivation.leibniz, hSmulEq12 a, hSmulEq12 b]
    simp only [smul_eq_mul]
    ring
  have hDerivL2 : ∀ a b : S, L₂ (a * b) = a • L₂ b + b • L₂ a := by
    intro a b
    show φ (∑ i ∈ T, coord2 k ι S i * partialDerivation2 k ι S i (a * b))
      = a • φ (∑ i ∈ T, coord2 k ι S i * partialDerivation2 k ι S i b)
        + b • φ (∑ i ∈ T, coord2 k ι S i * partialDerivation2 k ι S i a)
    rw [hLeibniz3, map_add, map_mul, map_mul, hSmulEq12 a, hSmulEq12 b]
  have hD : Derivation.mk' L₁ hDerivL1 = Derivation.mk' L₂ hDerivL2 := by
    refine derivation_ext_on_coords k ι S S₁ _ _ fun j => ?_
    show coord2 k ι S₁ s * partialDerivation2 k ι S₁ s (φ (coord2 k ι S j))
      = φ (∑ i ∈ T, coord2 k ι S i * partialDerivation2 k ι S i (coord2 k ι S j))
    have hsum : (∑ i ∈ T, coord2 k ι S i * partialDerivation2 k ι S i (coord2 k ι S j))
        = if j ∈ T then coord2 k ι S j else 0 := by
      have hPointwise : ∀ i ∈ T, coord2 k ι S i * partialDerivation2 k ι S i (coord2 k ι S j)
          = if i = j then coord2 k ι S j else 0 := by
        intro i _
        rw [partial_derivation_coord]
        by_cases h : i = j
        · subst h
          simp
        · simp [h]
      rw [Finset.sum_congr rfl hPointwise]
      by_cases hj : j ∈ T
      · rw [Finset.sum_eq_single j]
        · simp [hj]
        · intro i _ hij
          rw [if_neg hij]
        · intro h
          exact absurd hj h
      · rw [if_neg hj]
        refine Finset.sum_eq_zero fun i hi => ?_
        have hij : i ≠ j := by
          rintro rfl
          exact hj hi
        rw [if_neg hij]
    rw [hsum]
    by_cases hjs : j = s
    · subst hjs
      rw [hs, if_pos hsMem19, hs, partial_derivation_coord_self, mul_one]
    · by_cases hjT : j ∈ T
      · have h1 : partialDerivation2 k ι S₁ s (coord2 k ι S₁ s) = 1 :=
          partial_derivation_coord_self k ι S₁ s
        have h2 : partialDerivation2 k ι S₁ s (coord2 k ι S₁ j) = 0 :=
          partial_derivation_coord_of_ne k ι S₁ s j (Ne.symm hjs)
        rw [if_pos hjT, hSmoothEtale j hjT hjs, Derivation.leibniz, h1, h2]
        simp only [smul_eq_mul]
        ring
      · have hNonzero : s ≠ j := by
          rintro rfl
          exact hjT hsMem19
        rw [if_neg hjT, map_zero, hout j hjT,
          partial_derivation_coord_of_ne k ι S₁ s j hNonzero, mul_zero]
  exact DFunLike.congr_fun hD f

theorem centerDeriv_map_split
    (hSmoothEtale : ∀ i ∈ T, i ≠ s → φ (coord2 k ι S i) = coord2 k ι S₁ i * coord2 k ι S₁ s)
    (hs : φ (coord2 k ι S s) = coord2 k ι S₁ s)
    (hout : ∀ i ∉ T, φ (coord2 k ι S i) = coord2 k ι S₁ i)
    (hsMem19 : s ∈ T) (f : S) :
    coord2 k ι S₁ s * partialDerivation2 k ι S₁ s (φ f)
      = φ (coord2 k ι S s * partialDerivation2 k ι S s f
          + ∑ i ∈ T.erase s, coord2 k ι S i * partialDerivation2 k ι S i f) := by
  rw [centerDeriv_map_sum k ι S S₁ φ T s hSmoothEtale hs hout hsMem19 f]
  refine congrArg φ ?_
  exact (Finset.add_sum_erase T (fun i => coord2 k ι S i * partialDerivation2 k ι S i f) hsMem19).symm

theorem map_deriv_of_mem_ne_factor
    (hSmoothEtale : ∀ i ∈ T, i ≠ s → φ (coord2 k ι S i) = coord2 k ι S₁ i * coord2 k ι S₁ s)
    (hs : φ (coord2 k ι S s) = coord2 k ι S₁ s)
    (hout : ∀ i ∉ T, φ (coord2 k ι S i) = coord2 k ι S₁ i)
    (hnzd : coord2 k ι S₁ s ∈ nonZeroDivisors S₁)
    (i : ι) (hMemT11 : i ∈ T) (his : i ≠ s)
    (f : S) (g : S₁) (e : ℕ) (hfg : φ f = coord2 k ι S₁ s ^ (e + 1) * g) :
    φ (partialDerivation2 k ι S i f) = coord2 k ι S₁ s ^ e * partialDerivation2 k ι S₁ i g := by
  have h1 : partialDerivation2 k ι S₁ i (φ f)
      = coord2 k ι S₁ s * φ (partialDerivation2 k ι S i f) :=
    chartDeriv_map_of_mem_ne k ι S S₁ φ T s hSmoothEtale hs hout i hMemT11 his f
  have hy : partialDerivation2 k ι S₁ i (coord2 k ι S₁ s) = 0 :=
    partial_derivation_coord_of_ne k ι S₁ i s his
  have hDerivPow2 : partialDerivation2 k ι S₁ i (coord2 k ι S₁ s ^ (e + 1)) = 0 := by
    rw [Derivation.leibniz_pow, hy, smul_zero, smul_zero]
  rw [hfg, Derivation.leibniz, hDerivPow2, smul_zero, add_zero, smul_eq_mul] at h1
  have key : (φ (partialDerivation2 k ι S i f)
      - coord2 k ι S₁ s ^ e * partialDerivation2 k ι S₁ i g) * coord2 k ι S₁ s = 0 := by
    linear_combination -h1
  have h3 : φ (partialDerivation2 k ι S i f)
      - coord2 k ι S₁ s ^ e * partialDerivation2 k ι S₁ i g = 0 :=
    (mem_nonZeroDivisors_iff.mp hnzd).2 _ key
  linear_combination h3

theorem map_deriv_of_not_mem_factor
    (hSmoothEtale : ∀ i ∈ T, i ≠ s → φ (coord2 k ι S i) = coord2 k ι S₁ i * coord2 k ι S₁ s)
    (hs : φ (coord2 k ι S s) = coord2 k ι S₁ s)
    (hout : ∀ i ∉ T, φ (coord2 k ι S i) = coord2 k ι S₁ i)
    (hsMem19 : s ∈ T) (i : ι) (hMemT11 : i ∉ T)
    (f : S) (g : S₁) (e : ℕ) (hfg : φ f = coord2 k ι S₁ s ^ (e + 1) * g) :
    φ (partialDerivation2 k ι S i f) = coord2 k ι S₁ s ^ (e + 1) * partialDerivation2 k ι S₁ i g := by
  have his : i ≠ s := fun h => hMemT11 (by rw [h]; exact hsMem19)
  have hz : partialDerivation2 k ι S₁ i (coord2 k ι S₁ s) = 0 :=
    partial_derivation_coord_of_ne k ι S₁ i s his
  have hDerivPow2 : partialDerivation2 k ι S₁ i (coord2 k ι S₁ s ^ (e + 1)) = 0 := by
    rw [Derivation.leibniz_pow, hz, smul_zero, smul_zero]
  rw [← chartDeriv_map_of_not_mem k ι S S₁ φ T s hSmoothEtale hs hout hsMem19 i hMemT11 f, hfg,
    Derivation.leibniz, hDerivPow2, smul_zero, add_zero, smul_eq_mul]

theorem map_deriv_center_factor
    (hSmoothEtale : ∀ i ∈ T, i ≠ s → φ (coord2 k ι S i) = coord2 k ι S₁ i * coord2 k ι S₁ s)
    (hs : φ (coord2 k ι S s) = coord2 k ι S₁ s)
    (hout : ∀ i ∉ T, φ (coord2 k ι S i) = coord2 k ι S₁ i)
    (hsMem19 : s ∈ T) (hnzd : coord2 k ι S₁ s ∈ nonZeroDivisors S₁)
    (f : S) (g : S₁) (e : ℕ) (hfg : φ f = coord2 k ι S₁ s ^ (e + 1) * g) :
    φ (partialDerivation2 k ι S s f)
      = coord2 k ι S₁ s ^ e
        * (coord2 k ι S₁ s * partialDerivation2 k ι S₁ s g + ((e + 1 : ℕ) : S₁) * g
            - ∑ i ∈ T.erase s, coord2 k ι S₁ i * partialDerivation2 k ι S₁ i g) := by
  have hDerivPow2 : partialDerivation2 k ι S₁ s (coord2 k ι S₁ s ^ (e + 1))
      = ((e + 1 : ℕ) : S₁) * coord2 k ι S₁ s ^ e := by
    rw [Derivation.leibniz_pow, partial_derivation_coord_self, Nat.add_sub_cancel]
    simp only [smul_eq_mul, mul_one, nsmul_eq_mul]
  have h2 : partialDerivation2 k ι S₁ s (φ f)
      = coord2 k ι S₁ s ^ (e + 1) * partialDerivation2 k ι S₁ s g
        + ((e + 1 : ℕ) : S₁) * coord2 k ι S₁ s ^ e * g := by
    rw [hfg, Derivation.leibniz, hDerivPow2]
    simp only [smul_eq_mul]
    ring
  have hCancelSum : ∑ i ∈ T.erase s, φ (coord2 k ι S i * partialDerivation2 k ι S i f)
      = coord2 k ι S₁ s ^ (e + 1)
        * ∑ i ∈ T.erase s, coord2 k ι S₁ i * partialDerivation2 k ι S₁ i g := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hMemT11 : i ∈ T := Finset.mem_of_mem_erase hi
    have his : i ≠ s := Finset.ne_of_mem_erase hi
    rw [map_mul, hSmoothEtale i hMemT11 his,
      map_deriv_of_mem_ne_factor k ι S S₁ φ T s hSmoothEtale hs hout hnzd i hMemT11 his f g e hfg]
    ring
  have h1 : coord2 k ι S₁ s * partialDerivation2 k ι S₁ s (φ f)
      = coord2 k ι S₁ s * φ (partialDerivation2 k ι S s f)
        + coord2 k ι S₁ s ^ (e + 1)
          * ∑ i ∈ T.erase s, coord2 k ι S₁ i * partialDerivation2 k ι S₁ i g := by
    rw [centerDeriv_map_split k ι S S₁ φ T s hSmoothEtale hs hout hsMem19 f, map_add, map_mul, hs, map_sum, hCancelSum]
  rw [h2] at h1
  have h0 : (φ (partialDerivation2 k ι S s f)
      - coord2 k ι S₁ s ^ e
        * (coord2 k ι S₁ s * partialDerivation2 k ι S₁ s g + ((e + 1 : ℕ) : S₁) * g
            - ∑ i ∈ T.erase s, coord2 k ι S₁ i * partialDerivation2 k ι S₁ i g))
      * coord2 k ι S₁ s = 0 := by
    linear_combination -h1
  have h3 := (mem_nonZeroDivisors_iff.mp hnzd).2 _ h0
  linear_combination h3

private theorem mul_mem_span_mul {R : Type*} [CommRing R] (a : R) (I : Ideal R)
    {g : R} (hg : g ∈ I) : a * g ∈ Ideal.span ({a} : Set R) * I :=
  Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton_iff.mpr rfl)) hg

private theorem sum_smul_derivations_apply {k : Type*} [CommRing k] {S : Type*} [CommRing S]
    [Algebra k S] {ι : Type*} (t : Finset ι) (c : ι → S) (D : ι → Derivation k S S) (x : S) :
    (∑ i ∈ t, c i • D i) x = ∑ i ∈ t, c i * D i x := by
  refine Finset.cons_induction_on t ?_ ?_
  · simp
  · intro a u ha ih
    rw [Finset.sum_cons, Finset.sum_cons]
    simp [ih]

theorem map_derivIdeal_le_span_pow [Fintype ι]
    (hSmoothEtale : ∀ i ∈ T, i ≠ s → φ (coord2 k ι S i) = coord2 k ι S₁ i * coord2 k ι S₁ s)
    (hs : φ (coord2 k ι S s) = coord2 k ι S₁ s)
    (hout : ∀ i ∉ T, φ (coord2 k ι S i) = coord2 k ι S₁ i)
    (hsMem19 : s ∈ T) (hnzd : coord2 k ι S₁ s ∈ nonZeroDivisors S₁)
    (J : Ideal S) (J₁ : Ideal S₁) (m : ℕ) (hm : 1 ≤ m)
    (hIndexJ : Ideal.map φ J ≤ Ideal.span {coord2 k ι S₁ s ^ m} * J₁) :
    Ideal.map φ (derivIdeal k J)
      ≤ Ideal.span {coord2 k ι S₁ s ^ (m - 1)} * derivIdeal k J₁ := by
  obtain ⟨e, rfl⟩ : ∃ e : ℕ, m = e + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hmem : ∀ x ∈ J, ∃ g ∈ J₁, φ x = coord2 k ι S₁ s ^ (e + 1) * g := by
    intro x hx
    obtain ⟨g, hg, hgx⟩ := Ideal.mem_span_singleton_mul.1 (hIndexJ (Ideal.mem_map_of_mem φ hx))
    exact ⟨g, hg, hgx.symm⟩
  have hAux : ∀ x ∈ J, ∀ i : ι,
      φ (partialDerivation2 k ι S i x) ∈ Ideal.span {coord2 k ι S₁ s ^ e} * derivIdeal k J₁ := by
    intro x hx i
    obtain ⟨g, hg, hgx⟩ := hmem x hx
    by_cases hMemT11 : i ∈ T
    · by_cases his : i = s
      · have hSumBound : coord2 k ι S₁ s * partialDerivation2 k ι S₁ s g + ((e + 1 : ℕ) : S₁) * g
            - ∑ j ∈ T.erase s, coord2 k ι S₁ j * partialDerivation2 k ι S₁ j g
              ∈ derivIdeal k J₁ := by
          refine sub_mem (add_mem ?_ ?_) ?_
          · exact Ideal.mul_mem_left _ _
              (deriv_mem_derivIdeal k J₁ (partialDerivation2 k ι S₁ s) hg)
          · exact Ideal.mul_mem_left _ _ (le_derivIdeal k J₁ hg)
          · refine sum_mem fun j _ => ?_
            exact Ideal.mul_mem_left _ _
              (deriv_mem_derivIdeal k J₁ (partialDerivation2 k ι S₁ j) hg)
        rw [his, map_deriv_center_factor k ι S S₁ φ T s hSmoothEtale hs hout hsMem19 hnzd x g e hgx]
        exact mul_mem_span_mul _ _ hSumBound
      · rw [map_deriv_of_mem_ne_factor k ι S S₁ φ T s hSmoothEtale hs hout hnzd i hMemT11 his x g e hgx]
        exact mul_mem_span_mul _ _
          (deriv_mem_derivIdeal k J₁ (partialDerivation2 k ι S₁ i) hg)
    · rw [map_deriv_of_not_mem_factor k ι S S₁ φ T s hSmoothEtale hs hout hsMem19 i hMemT11 x g e hgx,
        pow_succ, mul_assoc]
      exact mul_mem_span_mul _ _
        (Ideal.mul_mem_left _ _
          (deriv_mem_derivIdeal k J₁ (partialDerivation2 k ι S₁ i) hg))
  rw [Ideal.map_le_iff_le_comap, derivIdeal_le_iff]
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨g, hg, hgx⟩ := hmem x hx
    refine Ideal.mem_comap.mpr ?_
    rw [hgx, pow_succ, mul_assoc]
    exact mul_mem_span_mul _ _
      (Ideal.mul_mem_left _ _ (le_derivIdeal k J₁ hg))
  · intro D x hx
    refine Ideal.mem_comap.mpr ?_
    have h1 : D x = (∑ i : ι, D (coord2 k ι S i) • partialDerivation2 k ι S i) x :=
      congrArg (fun E : Derivation k S S => E x) (derivation_eq_sum_partials k ι S D)
    have hCoeff2 : D x = ∑ i : ι, D (coord2 k ι S i) * partialDerivation2 k ι S i x := by
      rw [h1]
      exact sum_smul_derivations_apply Finset.univ (fun i => D (coord2 k ι S i))
        (fun i => partialDerivation2 k ι S i) x
    rw [hCoeff2, map_sum]
    refine sum_mem fun i _ => ?_
    rw [map_mul]
    exact Ideal.mul_mem_left _ _ (hAux x hx i)

theorem map_iteratedDerivIdeal_le_span_pow [Fintype ι]
    (hSmoothEtale : ∀ i ∈ T, i ≠ s → φ (coord2 k ι S i) = coord2 k ι S₁ i * coord2 k ι S₁ s)
    (hs : φ (coord2 k ι S s) = coord2 k ι S₁ s)
    (hout : ∀ i ∉ T, φ (coord2 k ι S i) = coord2 k ι S₁ i)
    (hsMem19 : s ∈ T) (hnzd : coord2 k ι S₁ s ∈ nonZeroDivisors S₁)
    (J : Ideal S) (J₁ : Ideal S₁) (m : ℕ)
    (hIndexJ : Ideal.map φ J ≤ Ideal.span {coord2 k ι S₁ s ^ m} * J₁)
    (j : ℕ) (hj : j ≤ m) :
    Ideal.map φ (iteratedDerivIdeal k j J)
      ≤ Ideal.span {coord2 k ι S₁ s ^ (m - j)} * iteratedDerivIdeal k j J₁ := by
  have key : ∀ r : ℕ, r ≤ m → Ideal.map φ (iteratedDerivIdeal k r J)
      ≤ Ideal.span {coord2 k ι S₁ s ^ (m - r)} * iteratedDerivIdeal k r J₁ := by
    intro r
    induction r with
    | zero =>
        intro _
        rw [iteratedDerivIdeal_zero k J, iteratedDerivIdeal_zero k J₁, Nat.sub_zero]
        exact hIndexJ
    | succ r ih =>
        intro hr
        have hrm : r ≤ m := Nat.le_of_succ_le hr
        have h1 : 1 ≤ m - r := by omega
        have hStep17 := map_derivIdeal_le_span_pow k ι S S₁ φ T s hSmoothEtale hs hout hsMem19 hnzd
          (iteratedDerivIdeal k r J) (iteratedDerivIdeal k r J₁) (m - r) h1 (ih hrm)
        have hmm : m - r - 1 = m - (r + 1) := by omega
        rw [hmm] at hStep17
        rw [iteratedDerivIdeal_succ k r J, iteratedDerivIdeal_succ k r J₁]
        exact hStep17
  exact key j hj

end CoordinateDerivations2
end SchemeGeometry
