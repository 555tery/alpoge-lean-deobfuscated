/- Reading edition
Computes the covolume of the embedded integral lattice and combines denominator clearing
with local determinant estimates to bound subgroup indices and covolumes.
-/

import P.Arithmetic.S.SuccessiveMinimaAndLocalLatticeIndices

noncomputable section
namespace ArithmeticCore.FixedDegree2
open NumberField NumberField.mixedEmbedding Matrix MeasureTheory
open ArithmeticCore.Roth2.Subspace2 (mixedEmbeddingCoords mixed_coordinates_apply)
open scoped Classical Kronecker

namespace MixedEmbeddingCovolumeBound

variable (F : Type) [Field F] [NumberField F] (n : ℕ)

def basisIndexEquiv : Module.Free.ChooseBasisIndex ℤ (𝓞 F) ≃ index F :=
  Fintype.equivOfCardEq (by
    rw [← Module.finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank,
      ← NumberField.mixedEmbedding.finrank (K := F),
      Module.finrank_eq_card_basis (mixedEmbedding.stdBasis F)])

def stdBasisMatrix : Matrix (index F) (index F) ℝ :=
  (mixedEmbedding.stdBasis F).toMatrix ((latticeBasis F).reindex (basisIndexEquiv F))

theorem abs_det_stdBasis :
    |(stdBasisMatrix F).det| = (2⁻¹ : ℝ) ^ InfinitePlace.nrComplexPlaces F * Real.sqrt |(discr F : ℝ)| := by
  have h := ZSpan.measure_fundamentalDomain ((latticeBasis F).reindex (basisIndexEquiv F))
    volume (mixedEmbedding.stdBasis F)
  rw [ZSpan.fundamentalDomain_reindex, volume_fundamentalDomain_latticeBasis,
    volume_fundamentalDomain_stdBasis, mul_one] at h
  have h2 := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofReal (abs_nonneg _)] at h2
  rw [stdBasisMatrix, ← Module.Basis.det_apply, ← h2, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, ENNReal.coe_toReal, Real.coe_sqrt, coe_nnnorm,
    Int.norm_eq_abs]

theorem stdBasisMatrix_det_ne_zero : (stdBasisMatrix F).det ≠ 0 := by
  intro h
  have h1 := abs_det_stdBasis F
  rw [h, abs_zero] at h1
  have hD : (0 : ℝ) < |(discr F : ℝ)| :=
    abs_pos.2 (by exact_mod_cast NumberField.discr_ne_zero (K := F))
  have h2 : 0 < (2⁻¹ : ℝ) ^ InfinitePlace.nrComplexPlaces F * Real.sqrt |(discr F : ℝ)| :=
    mul_pos (pow_pos (by norm_num) _) (Real.sqrt_pos.2 hD)
  linarith

def embeddedIntegralBasis (p : index F × Fin n) : index F × Fin n → ℝ :=
  mixedEmbeddingCoords F n (Pi.single p.2 (integralBasis F ((basisIndexEquiv F).symm p.1)))

theorem basisMatrix_eq_kronecker :
    Matrix.of (embeddedIntegralBasis F n) = (stdBasisMatrix F)ᵀ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext ⟨τ, k⟩ ⟨τ', k'⟩
  simp only [Matrix.of_apply, embeddedIntegralBasis, mixed_coordinates_apply, Matrix.kroneckerMap_apply,
    Matrix.transpose_apply, Matrix.one_apply, stdBasisMatrix, Module.Basis.toMatrix_apply,
    Module.Basis.reindex_apply, latticeBasis_apply, Pi.single_apply]
  by_cases h : k' = k
  · subst h
    simp
  · simp [h, Ne.symm h]

theorem det_blockMatrix_eq_pow : (Matrix.of (embeddedIntegralBasis F n)).det = (stdBasisMatrix F).det ^ n := by
  rw [basisMatrix_eq_kronecker, det_kronecker, det_transpose, det_one, one_pow, mul_one, Fintype.card_fin]

def embeddingBasis : Module.Basis (index F × Fin n) ℝ (index F × Fin n → ℝ) :=
  (Pi.basisFun ℝ _).map (Matrix.toLinearEquiv' (Matrix.of (embeddedIntegralBasis F n))ᵀ
    (Matrix.invertibleOfIsUnitDet _ (by
      rw [det_transpose, det_blockMatrix_eq_pow]
      exact (pow_ne_zero _ (stdBasisMatrix_det_ne_zero F)).isUnit)))

theorem basis_eq_matrix (p : index F × Fin n) : embeddingBasis F n p = embeddedIntegralBasis F n p := by
  rw [embeddingBasis, Module.Basis.map_apply, Pi.basisFun_apply]
  change Matrix.toLin' (Matrix.of (embeddedIntegralBasis F n))ᵀ (Pi.single p 1) = _
  rw [Matrix.toLin'_apply, Matrix.mulVec_single_one]
  simp

theorem covolume_span_eq_det_pow :
    ZLattice.covolume (Submodule.span ℤ (Set.range (embeddingBasis F n))) = |(stdBasisMatrix F).det| ^ n := by
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ volume
    (ZSpan.isAddFundamentalDomain (embeddingBasis F n) volume), ZSpan.volume_real_fundamentalDomain]
  have h : Matrix.of ⇑(embeddingBasis F n) = Matrix.of (embeddedIntegralBasis F n) := by
    ext p q
    rw [Matrix.of_apply, Matrix.of_apply, basis_eq_matrix]
  rw [h, det_blockMatrix_eq_pow, abs_pow]

def integerLatticeEmbedding : (Fin n → 𝓞 F) →ₗ[ℤ] (index F × Fin n → ℝ) :=
  ((mixedEmbeddingCoords F n).comp ((algebraMap (𝓞 F) F).toAddMonoidHom.compLeft (Fin n))).toIntLinearMap

theorem embed_eq_apply (y : Fin n → 𝓞 F) :
    integerLatticeEmbedding F n y = mixedEmbeddingCoords F n fun k => algebraMap (𝓞 F) F (y k) := rfl

omit [NumberField F] in
theorem algebraMap_single (k : Fin n) (x : 𝓞 F) :
    (fun j => algebraMap (𝓞 F) F ((Pi.single k x : Fin n → 𝓞 F) j)) =
      Pi.single k (algebraMap (𝓞 F) F x) := by
  funext j
  by_cases h : j = k
  · subst h; simp
  · simp [h]

theorem range_integer_embedding_eq_span :
    LinearMap.range (integerLatticeEmbedding F n) = Submodule.span ℤ (Set.range (embeddingBasis F n)) := by
  apply le_antisymm
  · rintro _ ⟨y, rfl⟩
    let integralBasis2 := Pi.basis fun _ : Fin n => RingOfIntegers.basis F
    rw [← integralBasis2.sum_repr y, map_sum]
    refine Submodule.sum_mem _ fun q _ => ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨(basisIndexEquiv F q.2, q.1), ?_⟩)
    rw [basis_eq_matrix, embeddedIntegralBasis, embed_eq_apply, Pi.basis_apply, algebraMap_single,
      Equiv.symm_apply_apply, integralBasis_apply]
  · rw [Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    refine ⟨Pi.single p.2 (RingOfIntegers.basis F ((basisIndexEquiv F).symm p.1)), ?_⟩
    rw [basis_eq_matrix, embeddedIntegralBasis, embed_eq_apply, algebraMap_single, integralBasis_apply]

theorem mixed_embedding_coords_injective : Function.Injective (mixedEmbeddingCoords F n) := by
  refine (injective_iff_map_eq_zero (mixedEmbeddingCoords F n)).2 fun z hz => ?_
  funext k
  have hIdentity2 : mixedEmbedding F (z k) = 0 := by
    apply (mixedEmbedding.stdBasis F).repr.injective
    ext τ
    have := congrFun hz (τ, k)
    simpa [mixed_coordinates_apply] using this
  simpa using (map_eq_zero_iff _ (mixedEmbedding F).injective).1 hIdentity2

theorem mixed_lattice_span_eq_map :
    (Submodule.span ℤ (Set.range (embeddingBasis F n))).toAddSubgroup =
      (integralVectorSubgroup F n).map (mixedEmbeddingCoords F n) := by
  rw [← range_integer_embedding_eq_span]
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨fun k => algebraMap (𝓞 F) F (x k), fun k => (x k).isIntegral_coe, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨fun k => ⟨z k, hz k⟩, rfl⟩

end MixedEmbeddingCovolumeBound

open MixedEmbeddingCovolumeBound in
theorem mixed_embedding_covolume_bound : MixedEmbeddingCovolumeBound := by
  intro F _ _ n Λ N hN hle hden
  set L₀ := Submodule.span ℤ (Set.range (embeddingBasis F n)) with hLogEstimate
  set L := (Λ.map (mixedEmbeddingCoords F n)).toIntSubmodule with hL
  have hSubfieldLe2 : L₀ ≤ L := by
    intro y hy
    have hy' : y ∈ L₀.toAddSubgroup := hy
    rw [hLogEstimate, mixed_lattice_span_eq_map] at hy'
    exact AddSubgroup.map_mono hle hy'
  have hmul : ∀ y ∈ L, (N : ℤ) • y ∈ L₀ := by
    rintro _ ⟨z, hz, rfl⟩
    have h : (N : ℤ) • mixedEmbeddingCoords F n z ∈ L₀.toAddSubgroup := by
      rw [hLogEstimate, mixed_lattice_span_eq_map, ← map_zsmul]
      refine ⟨(N : ℤ) • z, fun k => ?_, rfl⟩
      simpa [Pi.smul_apply, zsmul_eq_mul] using hden z hz k
    exact h
  have : DiscreteTopology L := by
    refine DiscreteTopology.of_continuous_injective
      (f := fun y : L => (⟨(N : ℤ) • (y : index F × Fin n → ℝ), hmul y y.2⟩ : L₀))
      ((continuous_const_smul _).comp continuous_subtype_val |>.subtype_mk _) ?_
    intro y y' h
    have h' : (N : ℤ) • (y : index F × Fin n → ℝ) = (N : ℤ) • (y' : index F × Fin n → ℝ) :=
      congrArg Subtype.val h
    exact Subtype.ext (smul_right_injective _ (by exact_mod_cast hN.ne') h')
  have : IsZLattice ℝ L := ⟨by
    refine eq_top_iff.2 ?_
    rw [← (IsZLattice.span_top : Submodule.span ℝ (L₀ : Set (index F × Fin n → ℝ)) = ⊤)]
    exact Submodule.span_mono hSubfieldLe2⟩
  refine ⟨L, inferInstance, inferInstance, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, hz, rfl⟩
  · have hrel : L₀.toAddSubgroup.relIndex L.toAddSubgroup =
        ((integralVectorSubgroup F n).addSubgroupOf Λ).index := by
      rw [mixed_lattice_span_eq_map]
      exact AddSubgroup.relIndex_map_map_of_injective _ _ (mixed_embedding_coords_injective F n)
    have hcov := ZLattice.covolume_div_covolume_eq_relIndex L₀ L hSubfieldLe2
    rw [hrel, div_eq_iff (ZLattice.covolume_pos L volume).ne'] at hcov
    rw [mul_comm, ← hcov, covolume_span_eq_det_pow, abs_det_stdBasis]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))

end ArithmeticCore.FixedDegree2

end

noncomputable section
namespace ArithmeticCore.FixedDegree2
open NumberField Matrix

namespace LocalLatticeDenominatorBound

variable {F : Type} [Field F] [NumberField F]

theorem finite_place_le_one_of_is_integral13 (w : FinitePlace F) {u : F} (hu : IsIntegral ℤ u) : w u ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one F (FinitePlace.maximalIdeal w) (⟨u, hu⟩ : 𝓞 F)

theorem is_integral_of_finite_places_le_one2 {u : F} (hu : ∀ w : FinitePlace F, w u ≤ 1) :
    IsIntegral ℤ u := by
  obtain ⟨a, rfl⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one F u
    fun v => by
      have h := hu (FinitePlace.mk v)
      rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', NNReal.coe_le_one] at h
      exact (WithZeroMulInt.toNNReal_le_one_iff
        (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)).1 h
  exact RingOfIntegers.isIntegral_coe a

theorem finite_place_nat_cast_le_one13 (w : FinitePlace F) (n : ℕ) : w (n : F) ≤ 1 := by
  simpa using finite_place_le_one_of_is_integral13 w (isIntegral_algebraMap (R := ℤ) (A := F) (x := (n : ℤ)))

theorem finite_place_sum_le_one {κ : Type} (w : FinitePlace F) (t : Finset κ) (f : κ → F)
    (hf : ∀ j ∈ t, w (f j) ≤ 1) : w (∑ j ∈ t, f j) ≤ 1 := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert j t hj ih =>
    rw [Finset.sum_insert hj]
    refine (FinitePlace.add_le w _ _).trans (max_le (hf j (Finset.mem_insert_self j t)) ?_)
    exact ih fun i hi => hf i (Finset.mem_insert_of_mem hi)

theorem exists_common_integral_multiplier2 (t : Finset F) :
    ∃ N : ℕ, 0 < N ∧ ∀ x ∈ t, IsIntegral ℤ ((N : F) * x) := by
  obtain ⟨y, hy, h⟩ := exists_integral_multiples ℤ ℚ t
  refine ⟨y.natAbs, Int.natAbs_pos.2 hy, fun x hx => ?_⟩
  have hyx : IsIntegral ℤ ((y : F) * x) := by simpa [zsmul_eq_mul] using h x hx
  rcases Int.natAbs_eq y with e | e
  · rw [e] at hyx
    simpa using hyx
  · rw [e] at hyx
    simpa using hyx.neg

omit [NumberField F] in
theorem exists_left_inverse_matrix {ι : Type} [Fintype ι] [DecidableEq ι] {s : ℕ} (V : Matrix ι (Fin s) F)
    (hV : Function.Injective V.mulVec) : ∃ U : Matrix (Fin s) ι F, ∀ a, U *ᵥ (V *ᵥ a) = a := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Matrix.toLin' V)
    (LinearMap.ker_eq_bot.2 fun x y h => hV (by simpa [Matrix.toLin'_apply] using h))
  refine ⟨LinearMap.toMatrix' g, fun a => ?_⟩
  rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  simpa [Matrix.toLin'_apply] using LinearMap.congr_fun hg a

theorem scaled_mul_vec_place_le_one {ι : Type} [Fintype ι] [DecidableEq ι] {s : ℕ}
    {V : Matrix ι (Fin s) F} {Φ : FinitePlace F → Matrix ι ι F} {S : Finset (FinitePlace F)}
    (hst : isAdmissibleLocalData V Φ S) {N : ℕ} (hN : ∀ w ∈ S, ∀ i j, IsIntegral ℤ ((N : F) * (Φ w)⁻¹ i j))
    {a : Fin s → F} (ha : a ∈ integralLattice2 V Φ) (w : FinitePlace F) (l : ι) :
    w ((N : F) * (V *ᵥ a) l) ≤ 1 := by
  have ha' : ∀ (w : FinitePlace F) l, w (((Φ w * V) *ᵥ a) l) ≤ 1 := ha
  obtain ⟨hDetAux4, -, hS⟩ := hst.2 w
  by_cases hw : w ∈ S
  · have e : V *ᵥ a = (Φ w)⁻¹ *ᵥ ((Φ w * V) *ᵥ a) := by
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hDetAux4), Matrix.one_mul]
    have hb : ∀ j, w (((Φ w * V) *ᵥ a) j) ≤ 1 := ha' w
    rw [e]
    generalize (Φ w * V) *ᵥ a = b at hb ⊢
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine finite_place_sum_le_one w _ _ fun j _ => ?_
    rw [← mul_assoc, map_mul]
    simpa using mul_le_mul (finite_place_le_one_of_is_integral13 w (hN w hw l j)) (hb j) (apply_nonneg w _)
      zero_le_one
  · have h1 := ha' w l
    rw [hS hw, Matrix.one_mul] at h1
    rw [map_mul]
    simpa using mul_le_mul (finite_place_nat_cast_le_one13 w N) h1 (apply_nonneg w _) zero_le_one

end LocalLatticeDenominatorBound

open LocalLatticeDenominatorBound in
theorem local_lattice_denominator_bound : LocalLatticeDenominatorBound := by
  intro F ι _ _ _ _ s V Φ S hst
  classical
  obtain ⟨U, hU⟩ := exists_left_inverse_matrix V hst.1
  obtain ⟨N, hNBound, hN⟩ := exists_common_integral_multiplier2
    (Finset.univ.image (fun p : Fin s × ι => U p.1 p.2) ∪
      S.biUnion fun w => Finset.univ.image fun p : ι × ι => (Φ w)⁻¹ p.1 p.2)
  refine ⟨N * N, Nat.mul_pos hNBound hNBound, fun a ha k => ?_⟩
  have extended_coordinate_height_bounds : ∀ l, IsIntegral ℤ ((N : F) * (V *ᵥ a) l) := fun l =>
    is_integral_of_finite_places_le_one2 fun w => scaled_mul_vec_place_le_one hst
      (fun w hw i j => hN _ (Finset.mem_union_right _ (Finset.mem_biUnion.2
        ⟨w, hw, Finset.mem_image.2 ⟨(i, j), Finset.mem_univ _, rfl⟩⟩))) ha w l
  have hNondegX2 : ∀ l, IsIntegral ℤ ((N : F) * U k l) := fun l =>
    hN _ (Finset.mem_union_left _ (Finset.mem_image.2 ⟨(k, l), Finset.mem_univ _, rfl⟩))
  have e : ((N * N : ℕ) : F) * a k = ∑ l, ((N : F) * U k l) * ((N : F) * (V *ᵥ a) l) := by
    conv_lhs => rw [← hU a]
    generalize V *ᵥ a = b
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Nat.cast_mul]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [e]
  exact IsIntegral.sum _ fun l _ => (hNondegX2 l).mul (extended_coordinate_height_bounds l)

end ArithmeticCore.FixedDegree2

end

namespace ArithmeticCore.FixedDegree2
open NumberField Module

private lemma log_abs_discr_nonneg37 (F : Type) [Field F] [NumberField F] :
    0 ≤ Real.log |(NumberField.discr F : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |NumberField.discr F| := Int.one_le_abs (NumberField.discr_ne_zero F)
  rw [← Int.cast_abs]
  exact_mod_cast h

private lemma log_two_mul_sq_mul_pow_le {n : ℕ} (hn : 0 < n) :
    Real.log (2 * n * n * 2 ^ n) ≤ 2 * n + 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; norm_num at this ⊢; linarith
  have h2' : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLogLe : Real.log n ≤ n / 2 - 1 + Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n / 2 by positivity)
    rw [Real.log_div hn'.ne' (by norm_num)] at h
    linarith
  have hLogExpand : Real.log (2 * n * n * 2 ^ n) =
      Real.log 2 + Real.log n + Real.log n + n * Real.log 2 := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hn'.ne',
      Real.log_mul (by norm_num) hn'.ne', Real.log_pow]
  rw [hLogExpand]
  nlinarith

theorem discriminant_log_quadratic_bound : DiscriminantErrorBound := by
  intro F _ _ n m hn hnm
  set d : ℝ := ((finrank ℚ F : ℕ) : ℝ) with hdDef
  set logDisc : ℝ := Real.log |(NumberField.discr F : ℝ)| with hLD
  have hd : (1 : ℝ) ≤ d := by
    have : 0 < finrank ℚ F := finrank_pos
    rw [hdDef]; exact_mod_cast this
  have hLogDNonneg : 0 ≤ Real.log d := Real.log_nonneg hd
  have hD : 0 ≤ logDisc := log_abs_discr_nonneg37 F
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnm' : (n : ℝ) ≤ m := by exact_mod_cast hnm
  have hBase := log_two_mul_sq_mul_pow_le hn
  have hK : (n : ℝ) * Real.log (2 * n * n * 2 ^ n) ≤ 2 * ((m : ℝ) + 1) ^ 2 := by
    have : (n : ℝ) * Real.log (2 * n * n * 2 ^ n) ≤ n * (2 * n + 1) :=
      mul_le_mul_of_nonneg_left hBase (by linarith)
    nlinarith
  have hA : (n : ℝ) / 2 * logDisc ≤ 2 * ((m : ℝ) + 1) ^ 2 * logDisc :=
    mul_le_mul_of_nonneg_right (by nlinarith) hD
  have hB : d * ((n : ℝ) * Real.log (2 * n * n * 2 ^ n)) ≤ d * (2 * ((m : ℝ) + 1) ^ 2) :=
    mul_le_mul_of_nonneg_left hK (by linarith)
  have hC : 0 ≤ 2 * ((m : ℝ) + 1) ^ 2 * (d * Real.log d) := by positivity
  have hrhs : d * (2 * ((m : ℝ) + 1) ^ 2 * ArithmeticCore.NumberFields.fieldConstant2 F) =
      d * (2 * ((m : ℝ) + 1) ^ 2) + 2 * ((m : ℝ) + 1) ^ 2 * (d * Real.log d) +
        2 * ((m : ℝ) + 1) ^ 2 * logDisc := by
    simp only [ArithmeticCore.NumberFields.fieldConstant2, ArithmeticCore.NumberFields.logRootDiscriminant]
    rw [← hdDef, ← hLD]
    field_simp
  rw [hrhs]
  linarith

end ArithmeticCore.FixedDegree2

noncomputable section
namespace ArithmeticCore.FixedDegree2
open NumberField Module Matrix
open scoped Classical

namespace LocalMinorCovolumeReduction

variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] {n : ℕ}

theorem place_entry_le_one_of_unit_mem {M : Matrix ι (Fin n) F} {Φ : FinitePlace F → Matrix ι ι F}
    (hunit : ∀ k, Pi.single k 1 ∈ integralLattice2 M Φ) (w : FinitePlace F) (i : ι)
    (l : Fin n) : w ((Φ w * M) i l) ≤ 1 := by
  have h := hunit l w i
  simpa [mulVec_single_one] using h

variable [DecidableEq ι]

omit [NumberField F] in
theorem relative_index_ne_zero_of_le {G G' : AddSubgroup (Fin n → F)} (hle : G' ≤ G)
    (hNonzero : ((integralVectorSubgroup F n).addSubgroupOf G).index ≠ 0) :
    ((integralVectorSubgroup F n).addSubgroupOf G').index ≠ 0 :=
  fun h => hNonzero (AddSubgroup.relIndex_eq_zero_of_le_right hle h)

theorem exp_neg_sum_le_local_index (hExistsBound5 : AdmissibleSetsAreSubgroups) (hfin : AdmissibleSubgroupIndexProperties)
    (hLocalStep3 : SinglePlaceIndexLowerBound) (hCombine13 : IndexProductBoundOnInsert) {M : Matrix ι (Fin n) F}
    {Φ : FinitePlace F → Matrix ι ι F} {S : Finset (FinitePlace F)} (hst : isAdmissibleLocalData M Φ S)
    (hunit : ∀ k, Pi.single k 1 ∈ integralLattice2 M Φ) (G : AddSubgroup (Fin n → F))
    (hG : (G : Set (Fin n → F)) = integralLattice2 M Φ) (o : FinitePlace F → ℝ) :
    ∀ T : Finset (FinitePlace F),
      (∀ w ∈ T, ∀ τ : Fin n → ι, w ((Φ w * M).submatrix τ id).det ≤ Real.exp (o w)) →
      ∀ G' : AddSubgroup (Fin n → F), (G' : Set (Fin n → F)) = restrictedAdmissibleVectors M Φ T →
        Real.exp (-∑ w ∈ T, o w) ≤ ((integralVectorSubgroup F n).addSubgroupOf G').index := by
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _ G' hG'
    obtain ⟨_, hle', hNonzero⟩ := hfin F ι n M Φ S ∅ G G' hst hunit hG hG'
    have h1 : (1 : ℝ) ≤ ((integralVectorSubgroup F n).addSubgroupOf G').index := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (relative_index_ne_zero_of_le hle' hNonzero)
    simpa using h1
  | insert w T hw ih =>
    intro ho G₃ hOneLeG
    obtain ⟨G₁, hG₁⟩ := (hExistsBound5 F ι n M Φ T).2
    obtain ⟨G₂, hG₂⟩ := (hExistsBound5 F ι n M Φ {w}).2
    have h₁ := ih (fun v hWitness => ho v (Finset.mem_insert_of_mem hWitness)) G₁ hG₁
    have h₂ := hLocalStep3 F ι n M Φ G₂ w (o w) hG₂ hst.1 (hst.2 w).1 (place_entry_le_one_of_unit_mem hunit w)
      (ho w (Finset.mem_insert_self w T))
    obtain ⟨_, hle', hNonzero⟩ := hfin F ι n M Φ S (insert w T) G G₃ hst hunit hG hOneLeG
    have h₃ := hCombine13 F ι n M Φ T w G₁ G₂ G₃ hw (fun v _ => place_entry_le_one_of_unit_mem hunit v) hG₁ hG₂
      hOneLeG (relative_index_ne_zero_of_le hle' hNonzero)
    have h₃' : (((integralVectorSubgroup F n).addSubgroupOf G₁).index : ℝ) *
        ((integralVectorSubgroup F n).addSubgroupOf G₂).index ≤ ((integralVectorSubgroup F n).addSubgroupOf G₃).index := by
      exact_mod_cast h₃
    rw [Finset.sum_insert hw, neg_add, Real.exp_add, mul_comm]
    exact (mul_le_mul h₁ h₂ (Real.exp_pos _).le (Nat.cast_nonneg _)).trans h₃'

end LocalMinorCovolumeReduction

open LocalMinorCovolumeReduction in
theorem local_minor_covolume_reduction : LocalMinorCovolumeReduction := by
  intro hden hExistsBound5 hfin hLocalStep3 hCombine13 hcov F ι _ _ _ _ n M Φ S hst hunit T o ho
  obtain ⟨⟨G, hG⟩, G', hG'⟩ := hExistsBound5 F ι n M Φ T
  obtain ⟨N, hN, hIsIntegral3⟩ := hden F ι n M Φ S hst
  obtain ⟨hint, hle', hNonzero⟩ := hfin F ι n M Φ S T G G' hst hunit hG hG'
  obtain ⟨L, hdisc, hM4, hmem, hvol⟩ := hcov F n G N hN (hint.trans hle')
    (fun a ha k => hIsIntegral3 a (hG ▸ ha) k)
  refine ⟨L, hdisc, hM4, fun y hy => ?_, ?_⟩
  · obtain ⟨z, hz, rfl⟩ := hmem y hy
    exact ⟨z, hG ▸ hz, rfl⟩
  · have hloc := exp_neg_sum_le_local_index hExistsBound5 hfin hLocalStep3 hCombine13 hst hunit G hG o T ho G' hG'
    have hmono : (((integralVectorSubgroup F n).addSubgroupOf G').index : ℝ) ≤
        ((integralVectorSubgroup F n).addSubgroupOf G).index := by
      exact_mod_cast AddSubgroup.relIndex_le_of_le_right hle' hNonzero
    have hpos := ZLattice.covolume_pos L
    have hs := Real.exp_pos (∑ w ∈ T, o w)
    have key : ZLattice.covolume L * Real.exp (-∑ w ∈ T, o w) ≤
        Real.sqrt |(NumberField.discr F : ℝ)| ^ n :=
      (mul_le_mul_of_nonneg_left (hloc.trans hmono) hpos.le).trans hvol
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hs] at key
    exact key

end ArithmeticCore.FixedDegree2

end
