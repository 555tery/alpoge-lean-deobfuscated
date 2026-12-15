/- Reading edition
Combines the core estimate, the torsion order bound and restriction of adic absolute
values to establish the large discriminant prime sum bound.
-/

import Mathlib
import P.AdditionalResults.P.PrimeSumsOverEmbeddingComposita
import P.AdditionalResults.P.PrimeTransferForConjugateCoordinates
import P.AdditionalResults.L.LocalEstimatesForLambdaRadicals
import P.AdditionalResults.E.EliminatingTheIsogenyHeightTerm
import P.AdditionalResults.A.AuxiliaryGaloisFieldAndSubgroupDescent
import P.AdditionalResults.D.DiscriminantPrimesAndInertia
import P.AdditionalResults.L.LegendreFrameCoordinateEquivalence
import P.AdditionalResults.S.SubgroupCoordinateResultsAssembly
import P.AdditionalResults.S.SubgroupCoordinateHeightBoundInstance
import P.AdditionalResults.A.AdicRamificationAndRadicalMonotonicity

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.F.PrimeSumReduction

open NumberField IsDedekindDomain Polynomial WeierstrassCurve.Affine

noncomputable section


def IsSpecialPrime {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L] (ι τ : E →+* L)
    (hyPos : Fin 5 → E) (CombinedMaskIndex p : ℕ) : Prop :=
  τ (hyPos 0) ≠ ι (hyPos 0) ∧ ∃ w0 : HeightOneSpectrum (𝓞 (AuxVar2 ι τ)), (p : 𝓞 (AuxVar2 ι τ)) ∈ w0.asIdeal ∧
    Real.log p ≤ Real.log (Core.adicAbs2 w0 (AuxVar2.right ι τ (hyPos 0) - AuxVar2.left ι τ (hyPos 0)))⁻¹ ∧
    ∀ k ≤ CombinedMaskIndex, Core.TaylorCongruence w0 (fun i => AuxVar2.left ι τ (hyPos i)) (fun i => AuxVar2.right ι τ (hyPos i)) k

theorem subgroup_coordinate_mem_subfield {SampleDomain : Type} [Field SampleDomain] [CharZero SampleDomain] [DecidableEq SampleDomain] (S : Subfield SampleDomain) (l : SampleDomain)
    (C : AddSubgroup (legendreCurveAt l).toAffine.Point) (hl : l ∈ S) (hsx : subgroupXSum l C ∈ S) (mem_one_of_forall_height_one_localization : subgroupDerivativeSum l C ∈ S)
    (hMemImage6 : subgroupCubicMoment l C ∈ S) (i : Fin 5) : legendreFiveTuple l C i ∈ S := by
  have hn : ∀ n : ℕ, (n : SampleDomain) ∈ S := fun n => natCast_mem S n
  have hMem : legendreA2Coeff l ∈ S := by unfold legendreA2Coeff; exact neg_mem (add_mem (one_mem S) hl)
  fin_cases i
  · exact hl
  · show a l ∈ S
    unfold a
    exact div_mem (one_mem S) (mul_mem (mul_mem (by exact_mod_cast hn 2) hl) (sub_mem hl (one_mem S)))
  · show P l C ∈ S
    unfold P p
    exact add_mem (div_mem (sub_mem (div_mem hMem (by exact_mod_cast hn 3)) hsx) (hn _)) hl
  · show Q l C ∈ S
    unfold Q
    refine div_mem (sub_mem (pow_mem hMem 2) (mul_mem (by exact_mod_cast hn 3)
      (sub_mem hl (mul_mem (by exact_mod_cast hn 5) mem_one_of_forall_height_one_localization)))) (mul_mem (by exact_mod_cast hn 9) (pow_mem (hn _) 2))
  · show R l C ∈ S
    unfold R
    have h2 : (2 : SampleDomain) ∈ S := by exact_mod_cast hn 2
    have h3 : (3 : SampleDomain) ∈ S := by exact_mod_cast hn 3
    have h4 : (4 : SampleDomain) ∈ S := by exact_mod_cast hn 4
    have h5 : (5 : SampleDomain) ∈ S := by exact_mod_cast hn 5
    have h7 : (7 : SampleDomain) ∈ S := by exact_mod_cast hn 7
    have h27Mem : (27 : SampleDomain) ∈ S := by exact_mod_cast hn 27
    have hSubMem : l - 5 * subgroupDerivativeSum l C ∈ S := sub_mem hl (mul_mem h5 mem_one_of_forall_height_one_localization)
    refine div_mem (add_mem (sub_mem (div_mem (mul_mem h2 (pow_mem hMem 3)) h27Mem)
      (div_mem (mul_mem hMem hSubMem) h3)) (sub_mem (mul_mem (mul_mem (neg_mem h4) hMem) mem_one_of_forall_height_one_localization) (mul_mem h7 hMemImage6)))
      (mul_mem h2 (pow_mem (hn _) 3))

theorem prime_sum_bound_of_adic_restriction (core7 : Core.Core) (hEstimates9 : CyclicIsogenyBounds.L.hCoordBounds) (hGalois5 : G.ExistsPlaceBelow) : LargeDiscriminantPrimeSumBound := by
  intro K _ _ W _ N T hS hPowerBound fr label hTorsion
  by_cases h1 : affineHeight2 fr.lam ≤ (Core.towerBound4 label : ℝ)
  · exact Or.inl h1
  by_cases h2 : (N : ℝ) ≤ 16 * (Core.towerBound4 label : ℝ) ^ 9
  · exact Or.inr (Or.inl h2)
  refine Or.inr (Or.inr ?_)
  intro Ps hPs
  have hN : 0 < N := hS.1
  obtain ⟨hNF, hField, hsub, hfr⟩ := CyclicIsogenyBounds.F.auxiliary_galois_field_properties K W N T hS fr
  obtain ⟨hl, point, hPointOrder, hx, hy⟩ := hfr fr (Set.mem_insert _ _)
  let _ : NumberField (HasCompatibleGaloisLift fr T) := hNF
  have _ : IsGalois ℚ (HasCompatibleGaloisLift fr T) := hField
  let ι : PrimeFieldClosure2 W →+* HasCompatibleGaloisLift fr T :=
    (algebraMap (PrimeFieldClosure2 W) (AlgebraicClosure K)).codRestrict (HasCompatibleGaloisLift fr T) (fun x => hsub x x.2)
  let φ : HasCompatibleGaloisLift fr T →+* AlgebraicClosure K := algebraMap (HasCompatibleGaloisLift fr T) (AlgebraicClosure K)
  have hAddHom : ∀ P Q : CoordinateFamily W, fr.point2 (P + Q) = fr.point2 P + fr.point2 Q := (CyclicIsogenyBounds.C.frame_model_additive_bijection K W fr).2.1
  let pointHom : CoordinateFamily W →+ (legendreCurveAt fr.lam).toAffine.Point := AddMonoidHom.mk' fr.point2 hAddHom
  have hInj : Function.Injective fr.point2 := (CyclicIsogenyBounds.C.frame_model_additive_bijection K W fr).2.2.1
  have hOrderEqN : addOrderOf (fr.point2 T) = N := by
    have := addOrderOf_injective pointHom hInj T
    rw [← hS.2.1]; exact this
  obtain ⟨m, hm, hms⟩ := CyclicIsogenyBounds.C.exists_injective_legendre_point_map (HasCompatibleGaloisLift fr T) (AlgebraicClosure K) φ ⟨fr.lam, hl⟩
  have hImage : m point = fr.point2 T := by
    have hOrderEq11 : addOrderOf (m point) = N := by rw [addOrderOf_injective m hm point, hPointOrder]
    revert hx hy hOrderEq11
    rcases point with _ | ⟨x, y, hxy⟩
    · intro _ _ hOrderEq11
      change addOrderOf (m 0) = N at hOrderEq11
      change m 0 = fr.point2 T
      rw [map_zero] at hOrderEq11 ⊢
      have hN1 : N = 1 := by rw [← hOrderEq11, addOrderOf_zero]
      rw [hN1] at hOrderEqN
      exact (AddMonoid.addOrderOf_eq_one_iff.mp hOrderEqN).symm
    · intro hx hy _
      obtain ⟨h', hm'⟩ := hms x y hxy
      rw [hm']
      revert hx hy hOrderEqN
      rcases fr.point2 T with _ | ⟨x', y', hxy'⟩
      · intro hOrderEqN _ _
        exfalso
        change addOrderOf (0 : (legendreCurveAt fr.lam).toAffine.Point) = N at hOrderEqN
        rw [addOrderOf_zero] at hOrderEqN
        rw [← hOrderEqN] at hPointOrder
        exact Point.some_ne_zero hxy (AddMonoid.addOrderOf_eq_one_iff.mp hPointOrder)
      · intro _ hx hy
        have hx' : φ x = x' := hx
        have hy' : φ y = y' := hy
        subst hx' hy'
        rfl
  rcases point with _ | ⟨x1, theta_mem_projective_cone, h⟩
  · exfalso
    change addOrderOf (0 : (legendreCurveAt (⟨fr.lam, hl⟩ : HasCompatibleGaloisLift fr T)).toAffine.Point) = N at hPointOrder
    rw [addOrderOf_zero] at hPointOrder
    omega
  let lL : HasCompatibleGaloisLift fr T := ⟨fr.lam, hl⟩
  let C := AddSubgroup.zmultiples (Point.some x1 theta_mem_projective_cone h)
  have hCard : Nat.card C = N := by rw [Nat.card_zmultiples, hPointOrder]
  have : Finite C := Nat.finite_of_card_ne_zero (by omega)
  have hlNeZero : lL ≠ 0 := fun h0 => (CyclicIsogenyBounds.C.frame_lambda_nondegenerate K W fr).1 (congrArg Subtype.val h0)
  have hlNeOne : lL ≠ 1 := fun h0 => (CyclicIsogenyBounds.C.frame_lambda_nondegenerate K W fr).2 (congrArg Subtype.val h0)
  have hPolyEq : ∀ i, φ (legendreFiveTuple lL C i) = legendreFiveTuple fr.lam (fr.natSmulCancels N T N) i := by
    intro i
    have := (CyclicIsogenyBounds.F.subgroup_data_map_compatibility (HasCompatibleGaloisLift fr T) (AlgebraicClosure K) φ lL m hms C).2.1 i
    rw [AddMonoidHom.map_zmultiples, hImage] at this
    rw [← this]
    show _ = legendreFiveTuple fr.lam (AddSubgroup.zmultiples (fr.point2 ((N / N) • T))) i
    rw [Nat.div_self hN, one_smul]
    rfl
  have hCoeffMem : ∀ hStepAux5 : (PrimeFieldClosure2 W)[X], ∀ i, (hStepAux5.map (algebraMap (PrimeFieldClosure2 W) (AlgebraicClosure K))).coeff i ∈ PrimeFieldClosure2 W :=
    fun hStepAux5 i => by rw [Polynomial.coeff_map]; exact (hStepAux5.coeff i).2
  have hf : f fr.lam = (f fr.lambdaInSplittingField).map (algebraMap (PrimeFieldClosure2 W) (AlgebraicClosure K)) := by
    unfold f
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.map_one]
    rfl
  have hsym := CyclicIsogenyBounds.F.subgroup_polynomial_sum_descent K W N T hS fr N dvd_rfl
  have hsx : subgroupXSum fr.lam (fr.natSmulCancels N T N) ∈ PrimeFieldClosure2 W := by
    have := hsym X (fun i => by
      rw [show (X : (AlgebraicClosure K)[X]) = (X : (PrimeFieldClosure2 W)[X]).map (algebraMap _ _) by simp]
      exact hCoeffMem _ i)
    simpa [subgroupXSum] using this
  have mem_one_of_forall_height_one_localization : subgroupDerivativeSum fr.lam (fr.natSmulCancels N T N) ∈ PrimeFieldClosure2 W := by
    have := hsym (derivative (f fr.lam)) (fun i => by
      rw [hf, Polynomial.derivative_map]; exact hCoeffMem _ i)
    simpa [subgroupDerivativeSum] using this
  have hMemImage6 : subgroupCubicMoment fr.lam (fr.natSmulCancels N T N) ∈ PrimeFieldClosure2 W := by
    have := hsym (2 * f fr.lam + X * derivative (f fr.lam)) (fun i => by
      rw [hf, Polynomial.derivative_map, show (2 * (f fr.lambdaInSplittingField).map (algebraMap (PrimeFieldClosure2 W) (AlgebraicClosure K)) +
          X * ((derivative (f fr.lambdaInSplittingField)).map (algebraMap (PrimeFieldClosure2 W) (AlgebraicClosure K)))) =
          (2 * f fr.lambdaInSplittingField + X * derivative (f fr.lambdaInSplittingField)).map (algebraMap (PrimeFieldClosure2 W) (AlgebraicClosure K)) by
        simp [Polynomial.map_add, Polynomial.map_mul]]
      exact hCoeffMem _ i)
    simpa [subgroupCubicMoment] using this
  have hDivCoeffMem : ∀ i, legendreFiveTuple fr.lam (fr.natSmulCancels N T N) i ∈ PrimeFieldClosure2 W := fun i =>
    subgroup_coordinate_mem_subfield (PrimeFieldClosure2 W).toSubfield fr.lam _ fr.lambdaInSplittingField.2 hsx mem_one_of_forall_height_one_localization hMemImage6 i
  let hyPos : Fin 5 → PrimeFieldClosure2 W := fun i => ⟨legendreFiveTuple fr.lam (fr.natSmulCancels N T N) i, hDivCoeffMem i⟩
  have hy0 : ∀ i, ι (hyPos i) = legendreFiveTuple lL C i := fun i => Subtype.ext (hPolyEq i).symm
  have hGenZero : hyPos 0 = fr.lambdaInSplittingField := Subtype.ext rfl
  have hLiftEq7 : ι fr.lambdaInSplittingField = lL := Subtype.ext rfl

  have hyv : (fun i => ι (hyPos i)) = legendreFiveTuple lL C := funext hy0
  have hGenAlg : Good hyPos := (CyclicIsogenyBounds.G.coordinate_conditions_embedding_iff (PrimeFieldClosure2 W) (HasCompatibleGaloisLift fr T) ι hyPos 0).1.mp (by
    rw [hyv]; exact CyclicIsogenyBounds.V.subgroup_coordinate_growth_proof _ lL hlNeZero hlNeOne C)
  have hNotLe : ¬ affineHeight2 (hyPos 0) ≤ (Core.towerBound4 label : ℝ) := by
    rw [hGenZero, LocalRadicalEstimates.affine_height_splitting_lambda]; exact h1
  have hNotCore : ¬ Core.holdsAfterForwardStep hyPos (Core.towerBound4 label) := by
    intro hL
    have hL' := (CyclicIsogenyBounds.G.coordinate_conditions_embedding_iff (PrimeFieldClosure2 W) (HasCompatibleGaloisLift fr T) ι hyPos (Core.towerBound4 label)).2.mpr hL
    rw [hyv] at hL'
    have := hEstimates9 (HasCompatibleGaloisLift fr T) N (Core.towerBound4 label) lL x1 theta_mem_projective_cone h hlNeZero hlNeOne hPowerBound hPointOrder hL'
    exact h2 (by exact_mod_cast this)
  have hHeightEq : affineHeight2 lL = affineHeight2 fr.lam := (CyclicIsogenyBounds.G.affine_height_embedding_invariance (HasCompatibleGaloisLift fr T) (AlgebraicClosure K) φ lL).symm
  have hB : Height.logHeight (G.affineHeightCoordinates hyPos) / (Module.finrank ℚ (PrimeFieldClosure2 W) : ℝ) ≤
      5 * affineHeight2 fr.lam + 25 * Real.log (6 * N) := by
    have h3 := CyclicIsogenyBounds.G.normalized_height_embedding_invariant (PrimeFieldClosure2 W) (HasCompatibleGaloisLift fr T) ι (Fin 6) (G.affineHeightCoordinates hyPos) (affine_height_coordinates_ne_zero hyPos)
    rw [map_affine_height_coordinates, hyv, coordinate_expression_eq_subgroup_value] at h3
    rw [← h3]
    have hV := CyclicIsogenyBounds.V.subgroup_coordinate_height_bound_proof (HasCompatibleGaloisLift fr T) lL hlNeZero hlNeOne C
    have hCardEq : legendreSubgroupCard lL C = N := hCard
    rw [hCardEq, hHeightEq] at hV
    exact hV
  have key : ∀ p ∈ Ps, ∃ τ : PrimeFieldClosure2 W →+* HasCompatibleGaloisLift fr T, IsSpecialPrime ι τ hyPos (Core.towerBound4 label) p := by
    intro p hp
    obtain ⟨hpp, hMp, hNotDvd, hpd, hunit⟩ := hPs p hp
    have hp2 : p ≠ 2 := by rintro rfl; exact hNotDvd ⟨3 * N, by ring⟩
    rcases CyclicIsogenyBounds.F.galois_discriminant_prime_dichotomy (PrimeFieldClosure2 W) fr.lambdaInSplittingField (HasCompatibleGaloisLift fr T) ι p hpp hp2 hpd with
      ⟨v, hvAux6, hCases15⟩ | ⟨s, hs, w, hPMem9, hcong, hBounds2⟩
    · exfalso
      obtain ⟨w0, c, hc, hwc⟩ := hGalois5 (PrimeFieldClosure2 W) (HasCompatibleGaloisLift fr T) ι v
      have hmem := prime_mem_of_adic_abs_restriction ι v w0 c hc hwc p hvAux6
      obtain ⟨hu1, hu2⟩ := hunit w0 hmem
      obtain ⟨hA1, -⟩ := CyclicIsogenyBounds.G.adic_absolute_value_properties (PrimeFieldClosure2 W) w0
      have e1 : Core.adicAbs2 v (ι fr.lambdaInSplittingField) = 1 := by rw [hwc, (hA1 _).mpr hu1, one_pow]
      have e2 : Core.adicAbs2 v (1 - ι fr.lambdaInSplittingField) = 1 := by
        rw [show (1 : HasCompatibleGaloisLift fr T) - ι fr.lambdaInSplittingField = ι (1 - fr.lambdaInSplittingField) by rw [map_sub, map_one], hwc,
          (hA1 _).mpr hu2, one_pow]
      rcases hCases15 with hb | hb
      · exact hb e1
      · exact hb e2
    · rw [hLiftEq7] at hs hcong
      obtain ⟨w0, hRed, hUnit, hBound⟩ := conjugate_coordinate_local_conditions hGalois5 ι hyPos lL x1 theta_mem_projective_cone h N hPowerBound hPointOrder hy0 p hpp hNotDvd
        (Core.towerBound4 label) hMp s hs w hPMem9 hcong hBounds2
      refine ⟨(s : HasCompatibleGaloisLift fr T →+* HasCompatibleGaloisLift fr T).comp ι, ?_, w0, hRed, hUnit, hBound⟩
      rw [hGenZero]
      show s (ι fr.lambdaInSplittingField) ≠ ι fr.lambdaInSplittingField
      rw [hLiftEq7]
      exact hs
  classical
  let embedAt : ℕ → (PrimeFieldClosure2 W →+* HasCompatibleGaloisLift fr T) := fun p => if hp : p ∈ Ps then Classical.choose (key p hp) else ι
  have hKey : ∀ p (hp : p ∈ Ps), IsSpecialPrime ι (embedAt p) hyPos (Core.towerBound4 label) p := by
    intro p hp
    have : embedAt p = Classical.choose (key p hp) := dif_pos hp
    rw [this]
    exact Classical.choose_spec (key p hp)
  have hHeightNonneg : 0 ≤ affineHeight2 fr.lam := HeightElimination2.affineHeight_nonneg _
  have hLogNonneg : 0 ≤ Real.log (6 * N) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith)
  have hK : (0 : ℝ) < label := by exact_mod_cast (show (0 : ℕ) < label by omega)
  have hBoundNonneg : 0 ≤ (10 * fr.H + 50 * Real.log (6 * N)) / label + (Core.towerBound4 label : ℝ) := by
    have : 0 ≤ fr.H := by unfold Frame.H; linarith
    positivity
  have hcard : (Ps.image embedAt).card ≤ Module.finrank ℚ (PrimeFieldClosure2 W) := by
    have := Finset.card_le_card_of_injOn (s := Ps.image embedAt)
      (t := (Finset.univ : Finset (PrimeFieldClosure2 W →+* AlgebraicClosure (HasCompatibleGaloisLift fr T))))
      (fun τ => (algebraMap (HasCompatibleGaloisLift fr T) (AlgebraicClosure (HasCompatibleGaloisLift fr T))).comp τ)
      (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) (by
        intro a _ b _ hab
        exact RingHom.ext fun x =>
          (algebraMap (HasCompatibleGaloisLift fr T) (AlgebraicClosure (HasCompatibleGaloisLift fr T))).injective (DFunLike.congr_fun hab x))
    rw [Finset.card_univ, NumberField.Embeddings.card] at this
    exact this
  have hfin := sum_log_le_card_mul Ps embedAt (Module.finrank ℚ (PrimeFieldClosure2 W)) hcard
    ((Module.finrank ℚ (PrimeFieldClosure2 W) : ℝ) ^ 2 * ((10 * fr.H + 50 * Real.log (6 * N)) / label + (Core.towerBound4 label : ℝ)))
    (by positivity) (by
      intro τ hτ
      obtain ⟨p0, hp0, hImageEq6⟩ := Finset.mem_image.mp hτ
      have hspec : ∀ p ∈ Ps.filter (fun p => embedAt p = τ), IsSpecialPrime ι τ hyPos (Core.towerBound4 label) p := by
        intro p hpf
        obtain ⟨hp, hpτ⟩ := Finset.mem_filter.mp hpf
        have := hKey p hp
        rw [hpτ] at this
        exact this
      have hp0Mem : p0 ∈ Ps.filter (fun p => embedAt p = τ) := Finset.mem_filter.mpr ⟨hp0, hImageEq6⟩
      let primeIdeal : ℕ → HeightOneSpectrum (𝓞 (AuxVar2 ι τ)) := fun p =>
        if hpf : p ∈ Ps.filter (fun p => embedAt p = τ) then Classical.choose (hspec p hpf).2
        else Classical.choose (hspec p0 hp0Mem).2
      have hw : ∀ p (hpf : p ∈ Ps.filter (fun p => embedAt p = τ)),
          (p : 𝓞 (AuxVar2 ι τ)) ∈ (primeIdeal p).asIdeal ∧
          Real.log p ≤ Real.log (Core.adicAbs2 (primeIdeal p) (AuxVar2.right ι τ (hyPos 0) - AuxVar2.left ι τ (hyPos 0)))⁻¹ ∧
          ∀ k ≤ Core.towerBound4 label, Core.TaylorCongruence (primeIdeal p) (fun i => AuxVar2.left ι τ (hyPos i))
            (fun i => AuxVar2.right ι τ (hyPos i)) k := by
        intro p hpf
        have : primeIdeal p = Classical.choose (hspec p hpf).2 := dif_pos hpf
        rw [this]
        exact Classical.choose_spec (hspec p hpf).2
      have hinj : Set.InjOn primeIdeal (Ps.filter (fun p => embedAt p = τ) : Finset ℕ) := by
        intro a ha b hb hab
        have ha' := (hw a ha).1
        have hb' := (hw b hb).1
        rw [hab] at ha'
        have hpa := (hPs a (Finset.mem_filter.mp ha).1).1
        have hpb := (hPs b (Finset.mem_filter.mp hb).1).1
        obtain ⟨-, -, -, -, hRank, -⟩ := CyclicIsogenyBounds.G.adic_absolute_value_properties (AuxVar2 ι τ) (primeIdeal b)
        have := ((hRank b hpb hb').2 a).mp (by simpa using ha')
        have hba : b ∣ a := by exact_mod_cast this
        exact ((Nat.prime_dvd_prime_iff_eq hpb hpa).mp hba).symm
      have hb := prime_log_sum_le_for_embedding_pair core7 CyclicIsogenyBounds.G.joint_height_bound CyclicIsogenyBounds.G.coordinate_conditions_embedding_iff ι τ hyPos hGenAlg (hspec p0 hp0Mem).1 label
        hTorsion hNotLe hNotCore _ hB _ primeIdeal hinj (fun p hp => (hw p hp).2.1) (fun p hp => (hw p hp).2.2)
      have hRankLe : (Module.finrank ℚ (AuxVar2 ι τ) : ℝ) ≤ (Module.finrank ℚ (PrimeFieldClosure2 W) : ℝ) ^ 2 := by
        exact_mod_cast compositum_finrank_le_sq ι τ
      have h2B : 2 * (5 * affineHeight2 fr.lam + 25 * Real.log (6 * N)) / label + (Core.towerBound4 label : ℝ) ≤
          (10 * fr.H + 50 * Real.log (6 * N)) / label + (Core.towerBound4 label : ℝ) := by
        have : 2 * (5 * affineHeight2 fr.lam + 25 * Real.log (6 * N)) ≤ 10 * fr.H + 50 * Real.log (6 * N) := by
          unfold Frame.H; linarith
        have := div_le_div_of_nonneg_right this hK.le
        linarith
      calc _ ≤ _ := hb
        _ ≤ (Module.finrank ℚ (AuxVar2 ι τ) : ℝ) *
            ((10 * fr.H + 50 * Real.log (6 * N)) / label + (Core.towerBound4 label : ℝ)) :=
          mul_le_mul_of_nonneg_left h2B (Nat.cast_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_right hRankLe hBoundNonneg)
  calc _ ≤ _ := hfin
    _ = _ := by ring


end

end CyclicIsogenyBounds.F.PrimeSumReduction

namespace CyclicIsogenyBounds.F

theorem large_discriminant_prime_sum_bound (core7 : Core.Core) (hEstimates9 : CyclicIsogenyBounds.L.hCoordBounds) : LargeDiscriminantPrimeSumBound :=
  PrimeSumReduction.prime_sum_bound_of_adic_restriction core7 hEstimates9 CyclicIsogenyBounds.G.adic_abs_restriction

end CyclicIsogenyBounds.F
