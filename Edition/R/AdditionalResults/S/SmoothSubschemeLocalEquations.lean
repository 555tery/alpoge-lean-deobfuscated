/- Reading edition
Proves that a smooth closed subscheme of a smooth étale-coordinatized algebra is locally
cut out by part of a coordinate system with unit Jacobian determinant, giving formally
étale coordinates after localization.
-/

import Mathlib
import R.AdditionalResults.C.CoordinateDifferentialsAndDerivations
import R.AdditionalResults.E.EtaleCoordinatesFromDifferentialsPart2
import R.AdditionalResults.I.IndependentDifferentialsLocalGenerators
import R.AdditionalResults.P.PrimeSpanProductRadicality

open scoped TensorProduct

namespace SchemeGeometry
namespace CoordinateDerivations2

section EtaleCoordinates

private theorem repr_mem_maxIdeal_of_tmul_zero {A : Type*} [CommRing A] [IsLocalRing A]
    {M : Type*} [AddCommGroup M] [Module A M] {n : Type*} [Fintype n]
    (vecs2 : Module.Basis n A M) (x : M)
    (h : (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] x = 0) (i : n) :
    vecs2.repr x i ∈ IsLocalRing.maximalIdeal A := by
  classical
  obtain ⟨residueBasis2, hBasisRepr2⟩ : ∃ residueBasis2 : Module.Basis n (IsLocalRing.ResidueField A)
      (IsLocalRing.ResidueField A ⊗[A] M),
      ∀ j, residueBasis2 j = (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] vecs2 j :=
    ⟨Algebra.TensorProduct.basis (IsLocalRing.ResidueField A) vecs2, fun j => by simp⟩
  have hFactorEq19 : ∀ (c : A) (m : M), (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] (c • m)
      = IsLocalRing.residue A c • ((1 : IsLocalRing.ResidueField A) ⊗ₜ[A] m) := by
    intro c m
    have hA1 : (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] (c • m)
        = (c • (1 : IsLocalRing.ResidueField A)) ⊗ₜ[A] m := (TensorProduct.smul_tmul c 1 m).symm
    have hA2 : c • (1 : IsLocalRing.ResidueField A) = IsLocalRing.residue A c := by
      rw [Algebra.smul_def, mul_one, IsLocalRing.ResidueField.algebraMap_eq]
    have hSmulEq13 : IsLocalRing.residue A c • ((1 : IsLocalRing.ResidueField A) ⊗ₜ[A] m)
        = (IsLocalRing.residue A c * 1) ⊗ₜ[A] m := rfl
    rw [hA1, hA2, hSmulEq13, mul_one]
  have hxSum : (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] x
      = ∑ j : n, IsLocalRing.residue A (vecs2.repr x j) • residueBasis2 j := by
    conv_lhs => rw [← vecs2.sum_repr x]
    rw [TensorProduct.tmul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [hFactorEq19, hBasisRepr2 j]
  have h2 : residueBasis2.repr ((1 : IsLocalRing.ResidueField A) ⊗ₜ[A] x) i = 0 := by
    rw [h]
    simp
  rw [hxSum, Module.Basis.repr_sum_self] at h2
  rw [← IsLocalRing.residue_eq_zero_iff]
  exact h2

private theorem residue_det_ne_zero_aux {A : Type*} [CommRing A] [IsLocalRing A]
    {M : Type*} [AddCommGroup M] [Module A M] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (liftBasis : Module.Basis ι A M) (G : ι → M)
    (B' : Module.Basis ι (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A ⊗[A] M))
    (hB' : ∀ i, B' i = (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] G i) :
    IsLocalRing.residue A (liftBasis.det G) ≠ 0 := by
  classical
  obtain ⟨residueBasis2, hBasisRepr2⟩ : ∃ residueBasis2 : Module.Basis ι (IsLocalRing.ResidueField A)
      (IsLocalRing.ResidueField A ⊗[A] M),
      ∀ i, residueBasis2 i = (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] liftBasis i :=
    ⟨Algebra.TensorProduct.basis (IsLocalRing.ResidueField A) liftBasis, fun i => by simp⟩
  have hFactorEq19 : ∀ (c : A) (m : M), (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] (c • m)
      = IsLocalRing.residue A c • ((1 : IsLocalRing.ResidueField A) ⊗ₜ[A] m) := by
    intro c m
    have hA1 : (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] (c • m)
        = (c • (1 : IsLocalRing.ResidueField A)) ⊗ₜ[A] m := (TensorProduct.smul_tmul c 1 m).symm
    have hA2 : c • (1 : IsLocalRing.ResidueField A) = IsLocalRing.residue A c := by
      rw [Algebra.smul_def, mul_one, IsLocalRing.ResidueField.algebraMap_eq]
    have hSmulEq13 : IsLocalRing.residue A c • ((1 : IsLocalRing.ResidueField A) ⊗ₜ[A] m)
        = (IsLocalRing.residue A c * 1) ⊗ₜ[A] m := rfl
    rw [hA1, hA2, hSmulEq13, mul_one]
  have hReprEq : ∀ i j : ι, residueBasis2.repr (B' j) i = IsLocalRing.residue A (liftBasis.toMatrix G i j) := by
    intro i j
    have hBExpand : B' j = ∑ l : ι, IsLocalRing.residue A (liftBasis.repr (G j) l) • residueBasis2 l := by
      rw [hB' j]
      conv_lhs => rw [← liftBasis.sum_repr (G j)]
      rw [TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hFactorEq19, hBasisRepr2 l]
    rw [hBExpand, Module.Basis.repr_sum_self, Module.Basis.toMatrix_apply]
  have hDetEq22 : residueBasis2.det (⇑B') = IsLocalRing.residue A (liftBasis.det G) := by
    rw [Module.Basis.det_apply, Module.Basis.det_apply, RingHom.map_det]
    congr 1
    ext i j
    simp only [Module.Basis.toMatrix_apply]
    exact hReprEq i j
  rw [← hDetEq22]
  exact (residueBasis2.isUnit_det B').ne_zero

private theorem mem_max_mul_of_residue_diff_zero (k : Type*) [CommRing k] (A : Type*)
    [CommRing A] [Algebra k A] [IsLocalRing A] {n : Type*} [Fintype n]
    (vecs2 : Module.Basis n A (KaehlerDifferential k A))
    (J : Ideal A) (hJMax : J ≤ IsLocalRing.maximalIdeal A)
    [Algebra.FormallySmooth k (A ⧸ J)] (z : A) (hz : z ∈ J)
    (h0 : (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] KaehlerDifferential.D k A z = 0) :
    z ∈ IsLocalRing.maximalIdeal A * J := by
  classical
  obtain ⟨evalSup, hProductIdealEq⟩ : ∃ evalSup : Ideal A, evalSup = IsLocalRing.maximalIdeal A * J := ⟨_, rfl⟩
  have hMulMemProduct : ∀ c ∈ IsLocalRing.maximalIdeal A, ∀ u ∈ J, c * u ∈ evalSup := by
    intro c hc u hu
    rw [hProductIdealEq]
    exact Ideal.mul_mem_mul hc hu
  have hProductLe2 : evalSup ≤ J := by
    rw [hProductIdealEq]
    exact Ideal.mul_le_right
  have hSmulQuotient : ∀ (c : A) (x : A ⧸ evalSup), c • x = Ideal.Quotient.mk evalSup c * x := by
    intro c x
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq]
  have hSmulMk : ∀ c u : A,
      c • (Ideal.Quotient.mk evalSup u) = Ideal.Quotient.mk evalSup (c * u) := by
    intro c u
    rw [hSmulQuotient, ← map_mul]
  have hRhoPos : ∀ a ∈ evalSup, (Ideal.Quotient.mkₐ A J) a = 0 := by
    intro a ha
    show Ideal.Quotient.mk J a = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hProductLe2 ha)
  let quotientMap3 : (A ⧸ evalSup) →ₐ[A] (A ⧸ J) :=
    Ideal.Quotient.liftₐ evalSup (Ideal.Quotient.mkₐ A J) hRhoPos
  let ρ : (A ⧸ evalSup) →ₐ[k] (A ⧸ J) := quotientMap3.restrictScalars k
  have hQuotientMapMk : ∀ a : A, quotientMap3 (Ideal.Quotient.mk evalSup a) = Ideal.Quotient.mk J a := fun _ => rfl
  have hRhoMk : ∀ a : A, ρ (Ideal.Quotient.mk evalSup a) = Ideal.Quotient.mk J a := fun _ => rfl
  have hSurj : Function.Surjective ρ := by
    intro c
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
    exact ⟨Ideal.Quotient.mk evalSup a, hRhoMk a⟩
  have hKerComap : RingHom.ker (ρ : (A ⧸ evalSup) →+* (A ⧸ J)) ^ 2 = ⊥ := by
    rw [pow_two]
    refine le_antisymm (Ideal.mul_le.mpr ?_) bot_le
    intro u hu v hWitness
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective u
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective v
    have ha : a ∈ J := by
      have h1 : Ideal.Quotient.mk J a = 0 := by
        rw [← hRhoMk a]
        exact RingHom.mem_ker.mp hu
      exact Ideal.Quotient.eq_zero_iff_mem.mp h1
    have hb : b ∈ J := by
      have h1 : Ideal.Quotient.mk J b = 0 := by
        rw [← hRhoMk b]
        exact RingHom.mem_ker.mp hWitness
      exact Ideal.Quotient.eq_zero_iff_mem.mp h1
    refine (Submodule.mem_bot _).mpr ?_
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact hMulMemProduct a (hJMax ha) b hb
  have hProdBound : ∀ u v : A ⧸ evalSup, quotientMap3 u = 0 → quotientMap3 v = 0 → u * v = 0 := by
    intro u v hu hWitness
    have hmem : u * v ∈ RingHom.ker (ρ : (A ⧸ evalSup) →+* (A ⧸ J)) ^ 2 := by
      rw [pow_two]
      exact Ideal.mul_mem_mul (RingHom.mem_ker.mpr hu) (RingHom.mem_ker.mpr hWitness)
    rw [hKerComap] at hmem
    simpa using hmem
  obtain ⟨σ, hσ⟩ : ∃ σ : (A ⧸ J) →ₐ[k] (A ⧸ evalSup), ∀ c, ρ (σ c) = c := by
    refine ⟨Algebra.FormallySmooth.liftOfSurjective
      (AlgHom.id k (A ⧸ J)) ρ hSurj ⟨2, hKerComap⟩, fun c => ?_⟩
    have h := Algebra.FormallySmooth.comp_liftOfSurjective
      (AlgHom.id k (A ⧸ J)) ρ hSurj ⟨2, hKerComap⟩
    have h2 := DFunLike.congr_fun h c
    simpa using h2
  have hSigmaSpec6 : ∀ c : A ⧸ J, quotientMap3 (σ c) = c := fun c => hσ c
  have hMapSubZero : ∀ a : A,
      quotientMap3 (Ideal.Quotient.mk evalSup a - σ (Ideal.Quotient.mk J a)) = 0 := by
    intro a
    rw [map_sub, hQuotientMapMk a, hSigmaSpec6 (Ideal.Quotient.mk J a), sub_self]
  have hMkSmulMJ : ∀ (c : k) (a : A),
      Ideal.Quotient.mk evalSup (c • a) = c • Ideal.Quotient.mk evalSup a := by
    intro c a
    rw [Algebra.smul_def, map_mul, Algebra.smul_def, ← Ideal.Quotient.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply k A (A ⧸ evalSup)]
  have hMkSmulJ : ∀ (c : k) (a : A),
      Ideal.Quotient.mk J (c • a) = c • Ideal.Quotient.mk J a := by
    intro c a
    rw [Algebra.smul_def, map_mul, Algebra.smul_def, ← Ideal.Quotient.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply k A (A ⧸ J)]
  have hAdd2 : ∀ a b : A,
      Ideal.Quotient.mk evalSup (a + b) - σ (Ideal.Quotient.mk J (a + b))
        = (Ideal.Quotient.mk evalSup a - σ (Ideal.Quotient.mk J a))
          + (Ideal.Quotient.mk evalSup b - σ (Ideal.Quotient.mk J b)) := by
    intro a b
    simp only [map_add]
    ring
  have hDiffSmul : ∀ (c : k) (a : A),
      Ideal.Quotient.mk evalSup (c • a) - σ (Ideal.Quotient.mk J (c • a))
        = (RingHom.id k) c • (Ideal.Quotient.mk evalSup a - σ (Ideal.Quotient.mk J a)) := by
    intro c a
    show Ideal.Quotient.mk evalSup (c • a) - σ (Ideal.Quotient.mk J (c • a))
      = c • (Ideal.Quotient.mk evalSup a - σ (Ideal.Quotient.mk J a))
    rw [hMkSmulMJ c a, hMkSmulJ c a, map_smul, smul_sub]
  have hDiffMul : ∀ a b : A,
      Ideal.Quotient.mk evalSup (a * b) - σ (Ideal.Quotient.mk J (a * b))
        = a • (Ideal.Quotient.mk evalSup b - σ (Ideal.Quotient.mk J b))
          + b • (Ideal.Quotient.mk evalSup a - σ (Ideal.Quotient.mk J a)) := by
    intro a b
    have hz2 := hProdBound (Ideal.Quotient.mk evalSup a - σ (Ideal.Quotient.mk J a))
      (Ideal.Quotient.mk evalSup b - σ (Ideal.Quotient.mk J b)) (hMapSubZero a) (hMapSubZero b)
    rw [hSmulQuotient a, hSmulQuotient b]
    simp only [map_mul]
    linear_combination -hz2
  obtain ⟨derivJ, hDerivDef⟩ : ∃ D : Derivation k A (A ⧸ evalSup),
      ∀ a : A, D a = Ideal.Quotient.mk evalSup a - σ (Ideal.Quotient.mk J a) :=
    ⟨Derivation.mk'
      { toFun := fun a => Ideal.Quotient.mk evalSup a - σ (Ideal.Quotient.mk J a)
        map_add' := hAdd2
        map_smul' := hDiffSmul } hDiffMul, fun _ => rfl⟩
  have hLocalAux2 : ∀ a : A,
      derivJ.liftKaehlerDifferential (KaehlerDifferential.D k A a) = derivJ a := by
    intro a
    simp [Derivation.liftKaehlerDifferential_comp_D]
  have hcomp : ∀ ω : KaehlerDifferential k A,
      quotientMap3 (derivJ.liftKaehlerDifferential ω) = 0 := by
    have hKer : (⊤ : Submodule A (KaehlerDifferential k A)) ≤
        LinearMap.ker (quotientMap3.toLinearMap.comp derivJ.liftKaehlerDifferential) := by
      rw [← KaehlerDifferential.span_range_derivation, Submodule.span_le]
      rintro y ⟨a, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply]
      show quotientMap3 (derivJ.liftKaehlerDifferential (KaehlerDifferential.D k A a)) = 0
      rw [hLocalAux2 a, hDerivDef a]
      exact hMapSubZero a
    intro ω
    have h2 := hKer (Submodule.mem_top : ω ∈ ⊤)
    rw [LinearMap.mem_ker, LinearMap.comp_apply] at h2
    exact h2
  have hCoeffBound : ∀ i : n,
      vecs2.repr (KaehlerDifferential.D k A z) i ∈ IsLocalRing.maximalIdeal A :=
    fun i => repr_mem_maxIdeal_of_tmul_zero vecs2 (KaehlerDifferential.D k A z) h0 i
  have hLUpper : ∀ i : n, ∃ u : A, u ∈ J ∧
      derivJ.liftKaehlerDifferential (vecs2 i) = Ideal.Quotient.mk evalSup u := by
    intro i
    obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (derivJ.liftKaehlerDifferential (vecs2 i))
    refine ⟨u, ?_, hu.symm⟩
    have h1 : quotientMap3 (Ideal.Quotient.mk evalSup u) = 0 := by
      rw [hu]
      exact hcomp (vecs2 i)
    rw [hQuotientMapMk u] at h1
    exact Ideal.Quotient.eq_zero_iff_mem.mp h1
  have hsum : derivJ.liftKaehlerDifferential (KaehlerDifferential.D k A z) = 0 := by
    conv_lhs => rw [← vecs2.sum_repr (KaehlerDifferential.D k A z)]
    rw [map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    obtain ⟨u, huMem3, hu⟩ := hLUpper i
    rw [map_smul, hu, hSmulMk, Ideal.Quotient.eq_zero_iff_mem]
    exact hMulMemProduct _ (hCoeffBound i) u huMem3
  have hzVal : Ideal.Quotient.mk evalSup z
      = derivJ.liftKaehlerDifferential (KaehlerDifferential.D k A z) := by
    rw [hLocalAux2 z, hDerivDef z, Ideal.Quotient.eq_zero_iff_mem.mpr hz, map_zero, sub_zero]
  have hIneq : Ideal.Quotient.mk evalSup z = 0 := by
    rw [hzVal, hsum]
  rw [← hProductIdealEq]
  exact Ideal.Quotient.eq_zero_iff_mem.mp hIneq

private theorem ideal_eq_span_of_differentials_span_aux (k : Type*) [CommRing k] (A : Type*) [CommRing A]
    [Algebra k A] [IsLocalRing A] {n : Type*} [Fintype n]
    (vecs2 : Module.Basis n A (KaehlerDifferential k A))
    (J : Ideal A) (hJFG : J.FG)
    (hJMax : J ≤ IsLocalRing.maximalIdeal A) [Algebra.FormallySmooth k (A ⧸ J)] (r : ℕ)
    (x : Fin r → A) (hxJ : ∀ i : Fin r, x i ∈ J)
    (hSpanTop17 : ∀ y ∈ J,
      (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] KaehlerDifferential.D k A y ∈
        Submodule.span (IsLocalRing.ResidueField A)
          (Set.range fun i : Fin r =>
            (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] KaehlerDifferential.D k A (x i))) :
    J = Ideal.span (Set.range x) := by
  classical
  have hSmulIdeal : (IsLocalRing.maximalIdeal A • J : Ideal A)
      = IsLocalRing.maximalIdeal A * J := by
    rw [Ideal.smul_eq_mul]
  refine le_antisymm ?_ ?_
  · have hStep17 : J ≤ Ideal.span (Set.range x) ⊔ IsLocalRing.maximalIdeal A • J := by
      rw [hSmulIdeal]
      intro y hy
      have hy' := hSpanTop17 y hy
      rw [Submodule.mem_span_range_iff_exists_fun] at hy'
      obtain ⟨c, hc⟩ := hy'
      obtain ⟨c', hc'⟩ : ∃ c' : Fin r → A, ∀ i, IsLocalRing.residue A (c' i) = c i := by
        have hsurj : Function.Surjective (IsLocalRing.residue A) :=
          Ideal.Quotient.mk_surjective
        choose c' hc' using fun i => hsurj (c i)
        exact ⟨c', hc'⟩
      have hsum : (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
          KaehlerDifferential.D k A (∑ i, c' i * x i)
          = ∑ i, c i • ((1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
            KaehlerDifferential.D k A (x i)) := by
        rw [map_sum, TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_comm (c' i) (x i),
          KaehlerDifferential.residue_tmul_d_mul_of_mem_maximal, hc' i]
        exact hJMax (hxJ i)
      have h0 : (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
          KaehlerDifferential.D k A (y - ∑ i, c' i * x i) = 0 := by
        rw [map_sub, TensorProduct.tmul_sub, hsum, hc, sub_self]
      have hMemIff2 : y - ∑ i, c' i * x i ∈ J :=
        Submodule.sub_mem _ hy
          (Submodule.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hxJ i))
      have hsq := mem_max_mul_of_residue_diff_zero k A vecs2 J hJMax _ hMemIff2 h0
      have hrw : y = (y - ∑ i, c' i * x i) + ∑ i, c' i * x i := by ring
      rw [hrw]
      refine Submodule.add_mem _ (Submodule.mem_sup_right hsq) (Submodule.mem_sup_left ?_)
      exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
    have hBotNeTop : (⊥ : Ideal A) ≠ ⊤ := by
      intro hcon
      have hOneMem : (1 : A) ∈ (⊥ : Ideal A) := by
        rw [hcon]; exact Submodule.mem_top
      have hz : (1 : A) = 0 := by simp at hOneMem
      exact one_ne_zero hz
    exact Submodule.le_of_le_smul_of_le_jacobson_bot hJFG
      (IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal A) hBotNeTop).ge hStep17
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact hxJ i

private theorem map_eq_of_localization_refine {S : Type*} [CommRing S] {T₁ T₂ : Type*}
    [CommRing T₁] [CommRing T₂] [Algebra S T₁] [Algebra S T₂] (g₁ d : S)
    [IsLocalization (Submonoid.powers g₁) T₁]
    [IsLocalization (Submonoid.powers (g₁ * d)) T₂] (I J : Ideal S)
    (h : Ideal.map (algebraMap S T₁) I = Ideal.map (algebraMap S T₁) J) :
    Ideal.map (algebraMap S T₂) I = Ideal.map (algebraMap S T₂) J := by
  have hgu : IsUnit (algebraMap S T₂ (g₁ * d)) :=
    IsLocalization.map_units (M := Submonoid.powers (g₁ * d)) T₂
      ⟨g₁ * d, Submonoid.mem_powers _⟩
  rw [map_mul] at hgu
  have hUnitG1 : IsUnit (algebraMap S T₂ g₁) := isUnit_of_mul_isUnit_left hgu
  have hNondegF : ∀ y : Submonoid.powers g₁, IsUnit (algebraMap S T₂ (y : S)) := by
    rintro ⟨y, m, rfl⟩
    show IsUnit (algebraMap S T₂ (g₁ ^ m))
    rw [map_pow]
    exact hUnitG1.pow m
  obtain ⟨F, hF⟩ : ∃ F : T₁ →+* T₂, F.comp (algebraMap S T₁) = algebraMap S T₂ :=
    ⟨IsLocalization.lift (M := Submonoid.powers g₁) (S := T₁) hNondegF,
      RingHom.ext fun x => IsLocalization.lift_eq hNondegF x⟩
  calc Ideal.map (algebraMap S T₂) I
      = Ideal.map F (Ideal.map (algebraMap S T₁) I) := by rw [Ideal.map_map, hF]
    _ = Ideal.map F (Ideal.map (algebraMap S T₁) J) := by rw [h]
    _ = Ideal.map (algebraMap S T₂) J := by rw [Ideal.map_map, hF]

private theorem formallyEtale_of_det_unit (k : Type*) [CommRing k] (ι : Type*) [Fintype ι]
    [DecidableEq ι] (S : Type*) [CommRing S] [Algebra k S] [Algebra (MvPolynomial ι k) S]
    [IsScalarTower k (MvPolynomial ι k) S] [Algebra.FormallyEtale (MvPolynomial ι k) S]
    (g : S) (T : Type*) [CommRing T] [Algebra S T] [IsLocalization (Submonoid.powers g) T]
    (w : ι → S)
    (hDetEq22 : IsUnit (algebraMap S T
      ((differentialBasis k ι S).det fun i : ι => KaehlerDifferential.D k S (w i)))) :
    @Algebra.FormallyEtale (MvPolynomial ι k) T _ _
      (RingHom.toAlgebra
        (MvPolynomial.eval₂Hom ((algebraMap S T).comp (algebraMap k S))
          (fun j : ι => algebraMap S T (w j)))) := by
  classical
  let algKT : Algebra k T := ((algebraMap S T).comp (algebraMap k S)).toAlgebra
  let algPolyT : Algebra (MvPolynomial ι k) T :=
    ((algebraMap S T).comp (algebraMap (MvPolynomial ι k) S)).toAlgebra
  have towerKST : IsScalarTower k S T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have towerPolyST : IsScalarTower (MvPolynomial ι k) S T :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have towerKPolyT : IsScalarTower k (MvPolynomial ι k) T :=
    IsScalarTower.of_algebraMap_eq fun x => by
      rw [IsScalarTower.algebraMap_apply k S T x,
        IsScalarTower.algebraMap_apply k (MvPolynomial ι k) S x]
      rfl
  have etaleST : Algebra.FormallyEtale S T :=
    Algebra.FormallyEtale.of_isLocalization (M := Submonoid.powers g)
  have etalePolyT : Algebra.FormallyEtale (MvPolynomial ι k) T :=
    Algebra.FormallyEtale.comp (MvPolynomial ι k) S T
  have smoothKT : Algebra.FormallySmooth k T :=
    Algebra.FormallySmooth.comp k (MvPolynomial ι k) T
  have hdet' : IsUnit ((differentialBasis k ι T).det
      fun i : ι => KaehlerDifferential.D k T (algebraMap S T (w i))) := by
    rw [← algebraMap_differential_det k ι S T w]
    exact hDetEq22
  have h := formallyEtale_coords_of_det_isUnit (differentialBasis k ι T)
    (fun i : ι => algebraMap S T (w i)) hdet'
  exact h

end EtaleCoordinates

section Criterion

theorem ideal_eq_span_of_differentials_span (k : Type*) [CommRing k] (A : Type*) [CommRing A] [Algebra k A]
    [IsLocalRing A] [Algebra.FormallySmooth k A] (n : Type*) [Fintype n]
    (b : Module.Basis n A (KaehlerDifferential k A)) (J : Ideal A) (hJFG : J.FG)
    (hJMax : J ≤ IsLocalRing.maximalIdeal A) [Algebra.FormallySmooth k (A ⧸ J)] (r : ℕ)
    (x : Fin r → A) (hxJ : ∀ i : Fin r, x i ∈ J)
    (hSpanTop17 : ∀ y ∈ J,
      (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] KaehlerDifferential.D k A y ∈
        Submodule.span (IsLocalRing.ResidueField A)
          (Set.range fun i : Fin r =>
            (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] KaehlerDifferential.D k A (x i))) :
    J = Ideal.span (Set.range x) :=
  ideal_eq_span_of_differentials_span_aux k A b J hJFG hJMax r x hxJ hSpanTop17

end Criterion

section NormalForm

variable (k : Type*) [CommRing k] (ι : Type*) [Fintype ι] [DecidableEq ι]
  (S : Type*) [CommRing S] [Algebra k S] [Algebra (MvPolynomial ι k) S]
  [IsScalarTower k (MvPolynomial ι k) S] [Algebra.FormallyEtale (MvPolynomial ι k) S]
  [IsNoetherianRing S] (I q : Ideal S) [q.IsPrime]

theorem exists_local_equations_det_unit
    (A : Type*) [CommRing A] [Algebra S A] [Algebra k A] [IsScalarTower k S A]
    [IsLocalization q.primeCompl A] [IsLocalRing A] [IsNoetherianRing A]
    [Algebra.FormallySmooth k (A ⧸ Ideal.map (algebraMap S A) I)]
    (hIq : I ≤ q) :
    ∃ (g : S) (w : ι → S) (T : Finset ι),
      g ∉ q ∧
      (∀ j ∈ T, w j ∈ I) ∧
      Ideal.map (algebraMap S (Localization.Away g)) (Ideal.span (w '' (↑T : Set ι))) =
        Ideal.map (algebraMap S (Localization.Away g)) I ∧
      (∀ j ∉ T, ∃ i : ι, w j = coord2 k ι S i) ∧
      IsUnit (algebraMap S (Localization.Away g)
        ((differentialBasis k ι S).det fun i : ι => KaehlerDifferential.D k S (w i))) := by
  classical
  have hEtale : Algebra.FormallyEtale S A :=
    Algebra.FormallyEtale.of_isLocalization (M := q.primeCompl)
  let algInst : Algebra (MvPolynomial ι k) A :=
    ((algebraMap S A).comp (algebraMap (MvPolynomial ι k) S)).toAlgebra
  have hScalarTower : IsScalarTower (MvPolynomial ι k) S A :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hScalarTowerK : IsScalarTower k (MvPolynomial ι k) A :=
    IsScalarTower.of_algebraMap_eq fun x => by
      rw [IsScalarTower.algebraMap_apply k S A x,
        IsScalarTower.algebraMap_apply k (MvPolynomial ι k) S x]
      rfl
  have hEtaleComp : Algebra.FormallyEtale (MvPolynomial ι k) A :=
    Algebra.FormallyEtale.comp (MvPolynomial ι k) S A
  have hMapMax : Ideal.map (algebraMap S A) q = IsLocalRing.maximalIdeal A :=
    IsLocalization.AtPrime.map_eq_maximalIdeal q A
  have hMapLeMax : Ideal.map (algebraMap S A) I ≤ IsLocalRing.maximalIdeal A := by
    rw [← hMapMax]
    exact Ideal.map_mono hIq
  obtain ⟨hTendstoF, htF⟩ : I.FG := IsNoetherian.noetherian I
  have hSpanIdeal : Ideal.span (↑(hTendstoF.image (algebraMap S A)) : Set A)
      = Ideal.map (algebraMap S A) I := by
    rw [Finset.coe_image, ← htF, Ideal.map_span]
  obtain ⟨GenIdx, hSubfamily, hSpanAux8, hIndep10⟩ :=
    exists_linearIndependent (K := IsLocalRing.ResidueField A)
      (t := ((fun a : A => (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
        KaehlerDifferential.D k A a) '' (↑(hTendstoF.image (algebraMap S A)) : Set A)))
  have hbFinite : GenIdx.Finite :=
    Set.Finite.subset (Set.Finite.image _ (Finset.finite_toSet _)) hSubfamily
  let _ : Fintype GenIdx := hbFinite.fintype
  choose pre hPreMem2 hStepTwoRes using fun v : GenIdx => hSubfamily v.2
  have hLiftPre : ∀ v : GenIdx, ∃ t : S, t ∈ hTendstoF ∧ algebraMap S A t = pre v := by
    intro v
    have hWitness := hPreMem2 v
    rw [Finset.mem_coe, Finset.mem_image] at hWitness
    obtain ⟨t, ht, htSpec⟩ := hWitness
    exact ⟨t, ht, htSpec⟩
  choose lift19 hMemGens hLiftEq14 using hLiftPre
  obtain ⟨s, hs⟩ : ∃ s : Fin (Fintype.card GenIdx) → S,
      ∀ i, s i = lift19 ((Fintype.equivFin GenIdx).symm i) := ⟨_, fun _ => rfl⟩
  have hISpec : ∀ i, s i ∈ I := by
    intro i
    rw [hs i, ← htF]
    exact Submodule.subset_span (Finset.mem_coe.mpr (hMemGens _))
  have hFun : (fun i : Fin (Fintype.card GenIdx) => (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
      KaehlerDifferential.D k A (algebraMap S A (s i)))
      = fun i : Fin (Fintype.card GenIdx) =>
        (((Fintype.equivFin GenIdx).symm i : GenIdx) :
          IsLocalRing.ResidueField A ⊗[A] KaehlerDifferential k A) := by
    funext i
    rw [hs i, hLiftEq14]
    exact hStepTwoRes _
  have hind : LinearIndependent (IsLocalRing.ResidueField A)
      (fun i : Fin (Fintype.card GenIdx) => (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
        KaehlerDifferential.D k A (algebraMap S A (s i))) := by
    rw [hFun]
    exact hIndep10.comp _ (Fintype.equivFin GenIdx).symm.injective
  have hrange : Set.range (fun i : Fin (Fintype.card GenIdx) =>
      (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
        KaehlerDifferential.D k A (algebraMap S A (s i))) = GenIdx := by
    rw [hFun]
    ext v
    constructor
    · rintro ⟨i, rfl⟩
      exact ((Fintype.equivFin GenIdx).symm i).2
    · intro hWitness
      exact ⟨(Fintype.equivFin GenIdx) ⟨v, hWitness⟩, by simp⟩
  have hxJ : ∀ i, algebraMap S A (s i) ∈ Ideal.map (algebraMap S A) I := fun i =>
    Ideal.mem_map_of_mem _ (hISpec i)
  have hgen : ∀ y ∈ Ideal.map (algebraMap S A) I,
      (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] KaehlerDifferential.D k A y ∈
        Submodule.span (IsLocalRing.ResidueField A)
          ((fun a : A => (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
            KaehlerDifferential.D k A a) '' (↑(hTendstoF.image (algebraMap S A)) : Set A)) := by
    intro y hy
    rw [← hSpanIdeal] at hy
    obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.mp hy
    rw [← hf, map_sum, TensorProduct.tmul_sum]
    refine Submodule.sum_mem _ fun a ha => ?_
    have ham : a ∈ IsLocalRing.maximalIdeal A := by
      refine hMapLeMax ?_
      rw [← hSpanIdeal]
      exact Submodule.subset_span (Finset.mem_coe.mpr ha)
    have heq : (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] KaehlerDifferential.D k A (f a • a)
        = IsLocalRing.residue A (f a) •
          ((1 : IsLocalRing.ResidueField A) ⊗ₜ[A] KaehlerDifferential.D k A a) := by
      rw [smul_eq_mul, mul_comm,
        KaehlerDifferential.residue_tmul_d_mul_of_mem_maximal]
      exact ham
    rw [heq]
    exact Submodule.smul_mem _ _
      (Submodule.subset_span ⟨a, Finset.mem_coe.mpr ha, rfl⟩)
  have hMapMem8 : ∀ y ∈ Ideal.map (algebraMap S A) I,
      (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] KaehlerDifferential.D k A y ∈
        Submodule.span (IsLocalRing.ResidueField A)
          (Set.range fun i : Fin (Fintype.card GenIdx) =>
            (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
              KaehlerDifferential.D k A (algebraMap S A (s i))) := by
    intro y hy
    rw [hrange, hSpanAux8]
    exact hgen y hy
  have hMapSpan2 : Ideal.map (algebraMap S A) I
      = Ideal.span (Set.range fun i : Fin (Fintype.card GenIdx) => algebraMap S A (s i)) :=
    ideal_eq_span_of_differentials_span_aux k A (differentialBasis k ι A) (Ideal.map (algebraMap S A) I)
      (IsNoetherian.noetherian _) hMapLeMax
      (Fintype.card GenIdx) (fun i => algebraMap S A (s i)) hxJ hMapMem8
  obtain ⟨hIndep30, hBasisRepr2⟩ : ∃ hIndep30 : Module.Basis ι (IsLocalRing.ResidueField A)
      (IsLocalRing.ResidueField A ⊗[A] KaehlerDifferential k A),
      ∀ i, hIndep30 i = (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] (differentialBasis k ι A i) :=
    ⟨Algebra.TensorProduct.basis (IsLocalRing.ResidueField A) (differentialBasis k ι A),
      fun i => by simp⟩
  obtain ⟨goodSet, B, hAbsLogLe, hBAux4⟩ := exists_basis_extending_linearIndependent hIndep30 (Fintype.card GenIdx)
    (fun i : Fin (Fintype.card GenIdx) => (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
      KaehlerDifferential.D k A (algebraMap S A (s i))) hind
  have hFinrank : Module.finrank (IsLocalRing.ResidueField A)
      (IsLocalRing.ResidueField A ⊗[A] KaehlerDifferential k A)
      = Fintype.card (Fin (Fintype.card GenIdx) ⊕ {j : ι // j ∈ goodSet}) :=
    Module.finrank_eq_card_basis B
  have hFinrankCard : Module.finrank (IsLocalRing.ResidueField A)
      (IsLocalRing.ResidueField A ⊗[A] KaehlerDifferential k A) = Fintype.card ι :=
    Module.finrank_eq_card_basis hIndep30
  have hCardSum : Fintype.card {j : ι // j ∈ goodSet} + Fintype.card {j : ι // ¬ (j ∈ goodSet)}
      = Fintype.card ι := by
    rw [← Fintype.card_sum]
    exact Fintype.card_congr (Equiv.sumCompl (fun j : ι => j ∈ goodSet))
  rw [Fintype.card_sum, Fintype.card_fin] at hFinrank
  have hCardAux7 : Fintype.card {j : ι // ¬ (j ∈ goodSet)} = Fintype.card GenIdx := by omega
  have e : {j : ι // ¬ (j ∈ goodSet)} ≃ Fin (Fintype.card GenIdx) := Fintype.equivFinOfCardEq hCardAux7
  obtain ⟨τ, hTauCoord, hrAux7⟩ : ∃ τ : Fin (Fintype.card GenIdx) ⊕ {j : ι // j ∈ goodSet} ≃ ι,
      (∀ l : Fin (Fintype.card GenIdx), τ (Sum.inl l) = ((e.symm l : ι))) ∧
      (∀ j : {j : ι // j ∈ goodSet}, τ (Sum.inr j) = (j : ι)) :=
    ⟨(Equiv.sumCongr e.symm (Equiv.refl {j : ι // j ∈ goodSet})).trans
      ((Equiv.sumComm _ _).trans (Equiv.sumCompl (fun j : ι => j ∈ goodSet))),
      fun l => rfl, fun j => rfl⟩
  obtain ⟨w, hWGood, hwn⟩ : ∃ w : ι → S, (∀ j, j ∈ goodSet → w j = coord2 k ι S j) ∧
      (∀ x : {j : ι // ¬ (j ∈ goodSet)}, w (x : ι) = s (e x)) := by
    refine ⟨fun j => if hj : j ∈ goodSet then coord2 k ι S j else s (e ⟨j, hj⟩),
      fun j hj => ?_, fun x => ?_⟩
    · exact dif_pos hj
    · exact dif_neg x.2
  have hLeG : ∀ x : Fin (Fintype.card GenIdx) ⊕ {j : ι // j ∈ goodSet},
      B x = (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
        KaehlerDifferential.D k A (algebraMap S A (w (τ x))) := by
    rintro (l | j)
    · rw [hAbsLogLe l, hTauCoord l, hwn (e.symm l), Equiv.apply_symm_apply]
    · rw [hBAux4 j, hrAux7 j, hWGood (j : ι) j.2, hBasisRepr2 (j : ι), differential_basis_apply,
        algebraMap_coord]
  have hReindex : ∀ i : ι, (B.reindex τ) i = (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
      KaehlerDifferential.D k A (algebraMap S A (w i)) := by
    intro i
    rw [Module.Basis.reindex_apply, hLeG (τ.symm i), Equiv.apply_symm_apply]
  have hDetNe16 := residue_det_ne_zero_aux (differentialBasis k ι A)
    (fun i : ι => KaehlerDifferential.D k A (algebraMap S A (w i))) (B.reindex τ) hReindex
  have hDetMap : algebraMap S A ((differentialBasis k ι S).det
      (fun i : ι => KaehlerDifferential.D k S (w i)))
      = (differentialBasis k ι A).det
        (fun i : ι => KaehlerDifferential.D k A (algebraMap S A (w i))) :=
    algebraMap_differential_det k ι S A w
  have hDetNotMem : ((differentialBasis k ι S).det fun i : ι => KaehlerDifferential.D k S (w i)) ∉ q := by
    intro hgq
    apply hDetNe16
    rw [← hDetMap, IsLocalRing.residue_eq_zero_iff, ← hMapMax]
    exact Ideal.mem_map_of_mem _ hgq
  have hSpanAux7 : Ideal.map (algebraMap S A) (Ideal.span (w '' (↑(goodSetᶜ) : Set ι)))
      = Ideal.map (algebraMap S A) I := by
    rw [Ideal.map_span, hMapSpan2]
    congr 1
    ext v
    constructor
    · rintro ⟨u, ⟨j, hj, rfl⟩, rfl⟩
      have hj' : ¬ (j ∈ goodSet) := Finset.mem_compl.mp (Finset.mem_coe.mp hj)
      have hWEq19 : w j = s (e ⟨j, hj'⟩) := hwn ⟨j, hj'⟩
      exact ⟨e ⟨j, hj'⟩, by rw [hWEq19]⟩
    · rintro ⟨i, rfl⟩
      refine ⟨w ((e.symm i : ι)), ⟨(e.symm i : ι), ?_, rfl⟩, ?_⟩
      · exact Finset.mem_coe.mpr (Finset.mem_compl.mpr (e.symm i).2)
      · have hWEq19 : w ((e.symm i : ι)) = s (e (e.symm i)) := hwn (e.symm i)
        rw [hWEq19, Equiv.apply_symm_apply]
  obtain ⟨g₁, hg1Mem, hg1Spec⟩ := exists_away_eq_of_eq_at_prime q A
    (Ideal.span (w '' (↑(goodSetᶜ) : Set ι))) I
    (Submodule.fg_span (Set.Finite.image w (Finset.finite_toSet _)))
    (IsNoetherian.noetherian I) hSpanAux7
  refine ⟨g₁ * ((differentialBasis k ι S).det fun i : ι => KaehlerDifferential.D k S (w i)), w,
    goodSetᶜ, ?_, ?_, ?_, ?_, ?_⟩
  · intro hmem
    rcases Ideal.IsPrime.mem_or_mem ‹q.IsPrime› hmem with h1 | h2
    · exact hg1Mem h1
    · exact hDetNotMem h2
  · intro j hj
    have hj' : ¬ (j ∈ goodSet) := Finset.mem_compl.mp hj
    have hWEq19 : w j = s (e ⟨j, hj'⟩) := hwn ⟨j, hj'⟩
    rw [hWEq19]
    exact hISpec _
  · exact map_eq_of_localization_refine g₁
      ((differentialBasis k ι S).det fun i : ι => KaehlerDifferential.D k S (w i)) _ _ hg1Spec
  · intro j hj
    have hj' : j ∈ goodSet := by
      by_contra hc
      exact hj (Finset.mem_compl.mpr hc)
    exact ⟨j, hWGood j hj'⟩
  · have hu : IsUnit (algebraMap S
        (Localization.Away (g₁ *
          ((differentialBasis k ι S).det fun i : ι => KaehlerDifferential.D k S (w i))))
        (g₁ * ((differentialBasis k ι S).det fun i : ι => KaehlerDifferential.D k S (w i)))) :=
      IsLocalization.map_units _ ⟨_, Submonoid.mem_powers _⟩
    rw [map_mul] at hu
    exact isUnit_of_mul_isUnit_right hu

theorem exists_local_equations_etale
    (A : Type*) [CommRing A] [Algebra S A] [Algebra k A] [IsScalarTower k S A]
    [IsLocalization q.primeCompl A] [IsLocalRing A] [IsNoetherianRing A]
    [Algebra.FormallySmooth k (A ⧸ Ideal.map (algebraMap S A) I)]
    (hIq : I ≤ q) :
    ∃ (g : S) (w : ι → S) (T : Finset ι),
      g ∉ q ∧
      (∀ j ∈ T, w j ∈ I) ∧
      Ideal.map (algebraMap S (Localization.Away g)) (Ideal.span (w '' (↑T : Set ι))) =
        Ideal.map (algebraMap S (Localization.Away g)) I ∧
      (∀ j ∉ T, ∃ i : ι, w j = coord2 k ι S i) ∧
      @Algebra.FormallyEtale (MvPolynomial ι k) (Localization.Away g) _ _
        (RingHom.toAlgebra
          (MvPolynomial.eval₂Hom
            ((algebraMap S (Localization.Away g)).comp (algebraMap k S))
            (fun j : ι => algebraMap S (Localization.Away g) (w j)))) := by
  classical
  obtain ⟨g, w, T, hgq, hwI, hMapEq12, hCoord, hDetEq22⟩ :=
    exists_local_equations_det_unit k ι S I q A hIq
  exact ⟨g, w, T, hgq, hwI, hMapEq12, hCoord,
    formallyEtale_of_det_unit k ι S g (Localization.Away g) w hDetEq22⟩

end NormalForm

end CoordinateDerivations2
end SchemeGeometry
