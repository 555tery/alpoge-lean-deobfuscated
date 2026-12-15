/- Reading edition
Uses rational weight scalings of a weighted-homogeneous prime quotient and its fraction
field, which preserve integrality and the conductor, to decompose integral elements into
integral homogeneous fractions.
-/

module
public import P.AbelianHeights.W.WeightedNormalizationStatements

@[expose] public section

namespace ArithmeticCore.AbelianHeights2.Growth4

open MvPolynomial DirectSum IsLocalization

attribute [local instance] MvPolynomial.weightedGradedAlgebra

variable {σ : Type} (w : σ → ℕ)

private noncomputable def weightScaling (c : ℚ) : MvPolynomial σ ℚ →ₐ[ℚ] MvPolynomial σ ℚ :=
  (toAlgebra ℚ (fun m ↦ weightedHomogeneousSubmodule ℚ w m)
    (fun m ↦ c ^ m • (weightedHomogeneousSubmodule ℚ w m).subtype)
    (by simp [SetLike.coe_gOne])
    (fun a b ↦ by
      simp only [LinearMap.smul_apply, Submodule.subtype_apply, SetLike.coe_gMul, pow_add]
      rw [smul_mul_smul_comm])).comp
    (decomposeAlgEquiv (weightedHomogeneousSubmodule ℚ w)).toAlgHom

private lemma weightScaling_homogeneous (c : ℚ) {m : ℕ} {P : MvPolynomial σ ℚ}
    (hP : P.IsWeightedHomogeneous w m) : weightScaling w c P = c ^ m • P := by
  have hmem : P ∈ weightedHomogeneousSubmodule ℚ w m := hP
  simp only [weightScaling, AlgHom.coe_comp, Function.comp_apply, AlgEquiv.coe_toAlgHom,
    decomposeAlgEquiv_apply, decompose_of_mem _ hmem, toAlgebra_apply]
  exact toSemiring_of
    (fun i ↦ (c ^ i • (weightedHomogeneousSubmodule ℚ w i).subtype).toAddMonoidHom) _ _ m _

private lemma sum_weightedComponents (P : MvPolynomial σ ℚ) :
    ∑ m ∈ P.support.image (Finsupp.weight w), weightedHomogeneousComponent w m P = P := by
  classical
  conv_rhs => rw [← sum_weightedHomogeneousComponent w P]
  refine (finsum_eq_sum_of_support_subset _ fun m hm ↦ ?_).symm
  by_contra h
  refine hm (weightedHomogeneousComponent_eq_zero' m P fun d hd hdm ↦ h ?_)
  exact Finset.mem_image.2 ⟨d, hd, hdm⟩

private lemma weightScaling_eq_sum (c : ℚ) (P : MvPolynomial σ ℚ) :
    weightScaling w c P = ∑ m ∈ P.support.image (Finsupp.weight w),
      c ^ m • weightedHomogeneousComponent w m P := by
  conv_lhs => rw [← sum_weightedComponents w P]
  rw [map_sum]
  exact Finset.sum_congr rfl fun m _ ↦ weightScaling_homogeneous w c
    (weightedHomogeneousComponent_isWeightedHomogeneous m P)

private lemma weightScaling_inv_cancel {c : ℚ} (hc : c ≠ 0) (P : MvPolynomial σ ℚ) :
    weightScaling w c (weightScaling w c⁻¹ P) = P := by
  have h : (weightScaling w c).comp (weightScaling w c⁻¹) = AlgHom.id ℚ _ := by
    ext s
    have hX := isWeightedHomogeneous_X ℚ w s
    simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_id, id_eq,
      weightScaling_homogeneous w _ hX, map_smul, smul_smul, ← mul_pow,
      inv_mul_cancel₀ hc, one_pow, one_smul]
  exact DFunLike.congr_fun h P

variable (𝔭 : Ideal (MvPolynomial σ ℚ)) in
private def normalizationConductorPreimage : Ideal (MvPolynomial σ ℚ) where
  carrier := {P | ∀ y : FractionRing (MvPolynomial σ ℚ ⧸ 𝔭), IsIntegral (MvPolynomial σ ℚ ⧸ 𝔭) y →
    IsInteger (MvPolynomial σ ℚ ⧸ 𝔭) (algebraMap _ _ (Ideal.Quotient.mk 𝔭 P) * y)}
  add_mem' {P Q} hP hQ y hy := by
    simpa [add_mul] using isInteger_add (hP y hy) (hQ y hy)
  zero_mem' y _ := by simpa using isInteger_zero
  smul_mem' Q P hP y hy := by
    rw [smul_eq_mul, map_mul, map_mul, mul_assoc]
    exact isInteger_mul ⟨_, rfl⟩ (hP y hy)

private lemma algebraMap_mk_C (𝔭 : Ideal (MvPolynomial σ ℚ)) (q : ℚ) :
    algebraMap _ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) (Ideal.Quotient.mk 𝔭 (C q)) =
      algebraMap ℚ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) q := by
  rw [IsScalarTower.algebraMap_apply ℚ (MvPolynomial σ ℚ ⧸ 𝔭)]
  rfl

private lemma components_mem_of_scaled_sums (hV : ScaledSumComponentMembership) {V : Type} [AddCommGroup V]
    [Module ℚ V] (U : Submodule ℚ V) (T : Finset ℕ) (x : ℕ → V)
    (hx : ∀ c : ℚ, c ≠ 0 → ∑ m ∈ T, c ^ m • x m ∈ U) : ∀ m ∈ T, x m ∈ U := by
  intro m hm
  have := hV ℚ V U (T.image (↑)) (fun i ↦ x i.toNat) (fun c hc ↦ by
    rw [Finset.sum_image fun _ _ _ _ h ↦ Nat.cast_injective h]
    simpa using hx c hc) m (Finset.mem_image_of_mem _ hm)
  simpa using this

section WeightedIdeals

variable {w} {𝔭 : Ideal (MvPolynomial σ ℚ)}
  (hHomogeneous13 : ∀ P ∈ 𝔭, ∀ m, weightedHomogeneousComponent w m P ∈ 𝔭)
include hHomogeneous13

private lemma weightScaling_mem (c : ℚ) {P : MvPolynomial σ ℚ} (hP : P ∈ 𝔭) :
    weightScaling w c P ∈ 𝔭 := by
  rw [weightScaling_eq_sum]
  exact Ideal.sum_mem _ fun m _ ↦ Submodule.smul_of_tower_mem _ _ (hHomogeneous13 P hP m)

private noncomputable def quotientScaling (c : ℚ) :
    MvPolynomial σ ℚ ⧸ 𝔭 →ₐ[ℚ] MvPolynomial σ ℚ ⧸ 𝔭 :=
  Ideal.quotientMapₐ 𝔭 (weightScaling w c) fun _ hP ↦ weightScaling_mem hHomogeneous13 c hP

private lemma quotientScaling_mk (c : ℚ) (P : MvPolynomial σ ℚ) :
    quotientScaling hHomogeneous13 c (Ideal.Quotient.mk 𝔭 P) = Ideal.Quotient.mk 𝔭 (weightScaling w c P) :=
  rfl

private lemma quotientScaling_inv_cancel {c : ℚ} (hc : c ≠ 0) (a : MvPolynomial σ ℚ ⧸ 𝔭) :
    quotientScaling hHomogeneous13 c (quotientScaling hHomogeneous13 c⁻¹ a) = a := by
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [quotientScaling_mk, quotientScaling_mk, weightScaling_inv_cancel w hc]

private lemma quotientScaling_injective {c : ℚ} (hc : c ≠ 0) :
    Function.Injective (quotientScaling hHomogeneous13 c) := by
  refine Function.LeftInverse.injective (g := quotientScaling hHomogeneous13 c⁻¹) fun a ↦ ?_
  simpa using quotientScaling_inv_cancel hHomogeneous13 (inv_ne_zero hc) a

variable [𝔭.IsPrime]

private noncomputable def fracScaling {c : ℚ} (hc : c ≠ 0) :
    FractionRing (MvPolynomial σ ℚ ⧸ 𝔭) →+* FractionRing (MvPolynomial σ ℚ ⧸ 𝔭) :=
  IsFractionRing.lift (g := (algebraMap _ _).comp (quotientScaling hHomogeneous13 c).toRingHom)
    fun _ _ hab ↦ quotientScaling_injective hHomogeneous13 hc (IsFractionRing.injective _
      (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) hab)

private lemma fracScaling_algebraMap {c : ℚ} (hc : c ≠ 0) (a : MvPolynomial σ ℚ ⧸ 𝔭) :
    fracScaling hHomogeneous13 hc (algebraMap _ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) a) =
      algebraMap _ _ (quotientScaling hHomogeneous13 c a) :=
  IsFractionRing.lift_algebraMap _ _

private lemma fracScaling_inv_cancel {c : ℚ} (hc : c ≠ 0) (y : FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) :
    fracScaling hHomogeneous13 hc (fracScaling hHomogeneous13 (inv_ne_zero hc) y) = y := by
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial σ ℚ ⧸ 𝔭) y
  simp only [map_div₀, fracScaling_algebraMap, quotientScaling_inv_cancel hHomogeneous13 hc]

private lemma fracScaling_isIntegral {c : ℚ} (hc : c ≠ 0)
    {y : FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)} (hy : IsIntegral (MvPolynomial σ ℚ ⧸ 𝔭) y) :
    IsIntegral (MvPolynomial σ ℚ ⧸ 𝔭) (fracScaling hHomogeneous13 hc y) :=
  hy.map_of_comp_eq (quotientScaling hHomogeneous13 c).toRingHom (fracScaling hHomogeneous13 hc)
    (RingHom.ext fun a ↦ (fracScaling_algebraMap hHomogeneous13 hc a).symm)

private lemma conductor_scaling_mem {c : ℚ} (hc : c ≠ 0) {P : MvPolynomial σ ℚ}
    (hP : P ∈ normalizationConductorPreimage 𝔭) : weightScaling w c P ∈ normalizationConductorPreimage 𝔭 := by
  intro y hy
  obtain ⟨s, hs⟩ := hP _ (fracScaling_isIntegral hHomogeneous13 (inv_ne_zero hc) hy)
  refine ⟨quotientScaling hHomogeneous13 c s, ?_⟩
  have := congrArg (fracScaling hHomogeneous13 hc) hs
  rwa [fracScaling_algebraMap, map_mul, fracScaling_algebraMap, fracScaling_inv_cancel,
    quotientScaling_mk] at this

end WeightedIdeals

theorem integral_homogeneous_decomposition : HomogeneousDecompositionOfPrereqs := by
  intro hMain hV σ _ w 𝔭 _ hHomogeneous13 x hx
  have : Algebra.FiniteType ℚ (MvPolynomial σ ℚ ⧸ 𝔭) :=
    .of_surjective (Ideal.Quotient.mkₐ ℚ 𝔭) (Ideal.Quotient.mkₐ_surjective ℚ 𝔭)
  have hfin := (hMain ℚ (MvPolynomial σ ℚ ⧸ 𝔭) (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭))
    (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭))).1
  obtain ⟨t, ht⟩ := hfin.fg_top
  obtain ⟨⟨b, hb⟩, hbt⟩ := exist_integer_multiples (nonZeroDivisors (MvPolynomial σ ℚ ⧸ 𝔭)) t
    (fun y : integralClosure (MvPolynomial σ ℚ ⧸ 𝔭) (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) ↦
      (y : FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)))
  have hbIntegral (y : integralClosure (MvPolynomial σ ℚ ⧸ 𝔭) (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭))) :
      IsInteger (MvPolynomial σ ℚ ⧸ 𝔭)
        (algebraMap _ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) b * (y : FractionRing _)) := by
    have hy : y ∈ Submodule.span _ (t : Set _) := ht ▸ Submodule.mem_top
    induction hy using Submodule.span_induction with
    | mem z hz => simpa [Algebra.smul_def] using hbt z hz
    | zero => simpa using isInteger_zero
    | add z z' _ _ h h' => simpa [mul_add] using isInteger_add h h'
    | smul r z _ h =>
      rw [Subalgebra.coe_smul, mul_smul_comm]
      exact isInteger_smul h
  obtain ⟨B, rfl⟩ := Ideal.Quotient.mk_surjective b
  have hB : B ∈ normalizationConductorPreimage 𝔭 := fun y hy ↦ hbIntegral ⟨y, hy⟩
  have hBNotMem : B ∉ 𝔭 := fun h ↦
    nonZeroDivisors.ne_zero hb (Ideal.Quotient.eq_zero_iff_mem.2 h)
  have hcomp := components_mem_of_scaled_sums hV ((normalizationConductorPreimage 𝔭).restrictScalars ℚ)
    (B.support.image (Finsupp.weight w)) (fun m ↦ weightedHomogeneousComponent w m B)
    fun c hc ↦ by
      rw [← weightScaling_eq_sum]
      exact conductor_scaling_mem hHomogeneous13 hc hB
  obtain ⟨d, hdMem, hNotMem14⟩ : ∃ d ∈ B.support.image (Finsupp.weight w),
      weightedHomogeneousComponent w d B ∉ 𝔭 := by
    by_contra! h
    exact hBNotMem (sum_weightedComponents w B ▸ Ideal.sum_mem _ h)
  set h := weightedHomogeneousComponent w d B
  have hHomog : h.IsWeightedHomogeneous w d := weightedHomogeneousComponent_isWeightedHomogeneous _ _
  have ha0 : algebraMap _ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) (Ideal.Quotient.mk 𝔭 h) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2
      fun h0 ↦ hNotMem14 (Ideal.Quotient.eq_zero_iff_mem.1 h0)
  obtain ⟨s₀, hs₀⟩ := hcomp d hdMem x hx
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective s₀
  have hxe : x = ∑ m ∈ P.support.image (Finsupp.weight w),
      algebraMap _ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭))
        (Ideal.Quotient.mk 𝔭 (weightedHomogeneousComponent w m P)) /
      algebraMap _ _ (Ideal.Quotient.mk 𝔭 h) := by
    rw [← Finset.sum_div, ← map_sum, ← map_sum, sum_weightedComponents, hs₀,
      mul_div_cancel_left₀ _ ha0]
  refine ⟨h, d, hHomog, hNotMem14, P.support.image (Finsupp.weight w),
    fun m ↦ weightedHomogeneousComponent w m P,
    fun m ↦ weightedHomogeneousComponent_isWeightedHomogeneous _ _, hxe, ?_⟩
  let U : Submodule ℚ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) :=
    { carrier := {z | IsIntegral (MvPolynomial σ ℚ ⧸ 𝔭) z}
      add_mem' := IsIntegral.add
      zero_mem' := isIntegral_zero
      smul_mem' := fun q z hz ↦ by
        change IsIntegral _ (q • z)
        rw [Algebra.smul_def, IsScalarTower.algebraMap_apply ℚ (MvPolynomial σ ℚ ⧸ 𝔭)]
        exact isIntegral_algebraMap.mul hz }
  refine components_mem_of_scaled_sums hV U _ _ fun c hc ↦ ?_
  have key : ∑ m ∈ P.support.image (Finsupp.weight w), c ^ m •
      (algebraMap _ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭))
        (Ideal.Quotient.mk 𝔭 (weightedHomogeneousComponent w m P)) /
      algebraMap _ _ (Ideal.Quotient.mk 𝔭 h)) = c ^ d • fracScaling hHomogeneous13 hc x := by
    have hc' : algebraMap ℚ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) c ≠ 0 := (map_ne_zero _).2 hc
    rw [hxe, map_sum]
    simp only [Algebra.smul_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_div₀, fracScaling_algebraMap, fracScaling_algebraMap, quotientScaling_mk,
      quotientScaling_mk, weightScaling_homogeneous w c hHomog,
      weightScaling_homogeneous w c
        (weightedHomogeneousComponent_isWeightedHomogeneous m P), smul_eq_C_mul, smul_eq_C_mul]
    simp only [map_mul, algebraMap_mk_C, map_pow]
    field_simp
  exact key ▸ U.smul_mem _ (fracScaling_isIntegral hHomogeneous13 hc hx)

end ArithmeticCore.AbelianHeights2.Growth4
