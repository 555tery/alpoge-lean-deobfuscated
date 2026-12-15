/- Reading edition
Bounds denominators and houses of polynomial evaluations at roots of monic polynomials and
combines these estimates to obtain uniform splitting bounds.
-/

module
public import P.Arithmetic.L.LocalSplittingAndAuxiliaryValueBounds
public import P.Arithmetic.R.RingFiltrationsAndPolynomialBounds
public import P.Arithmetic.N.NumberFieldRootHeightEstimates
public import P.Arithmetic.D.DenominatorClearingAndHouseBounds

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.UniformSelection.Loc.Sized2
open Polynomial NumberField IsDedekindDomain ArithmeticCore.UniformSelection.Core TranscendenceBasisAlgSize

def ScaledRootEvaluationBound {γ ι : Type} (m a : (MvPolynomial (γ ⊕ ι) ℤ)[X]) (k e : ℕ) : Prop :=
  ∀ (J : ℝ) (c : γ → ℤ) (t : ι → ℚ), 1 ≤ J → (∀ g, integerLogHeight (c g) ≤ J) → (∀ l, Height.logHeight₁ (t l) ≤ k * J) →
    ∃ V : ℕ, 0 < V ∧ Real.log V ≤ e * J ∧ ∀ (L : Type) [Field L] [NumberField L] (x : L),
      evalConstraintExpr c (fun l => (t l : L)) x m = 0 → IsIntegral ℤ (V * evalConstraintExpr c (fun l => (t l : L)) x a) ∧
        house (V * evalConstraintExpr c (fun l => (t l : L)) x a) ≤ Real.exp (e * J)

def rootEvaluationExponent (G : ℕ) : ℕ := denominatorClearingExponent G G G G G (2 ^ G) (2 ^ G)

theorem scaled_root_evaluation_bound {γ ι : Type} [Fintype γ] [Fintype ι] {m a : (MvPolynomial (γ ⊕ ι) ℤ)[X]} {k G : ℕ} (hm : m.Monic)
    (h₁ : Height4.BoundedCoeffPoly G m) (h₂ : Height4.BoundedCoeffPoly G a) (hk : k ≤ G) (hι : Fintype.card ι ≤ G) :
    ScaledRootEvaluationBound m a k (rootEvaluationExponent G) := by
  intro J c t hIndexJ hc ht
  obtain ⟨V, h0, hl, h⟩ := exists_bounded_clearing_factor γ ι m a k G (2 ^ G) (2 ^ G) hm (fun i => (h₁.2 i).1) (fun i => (h₂.2 i).1)
    (fun i => (h₁.2 i).2) (fun i => (h₂.2 i).2) J c t hIndexJ hc ht
  have le : (denominatorClearingExponent (Fintype.card ι) k G m.natDegree a.natDegree (2 ^ G) (2 ^ G) : ℝ) * J ≤ rootEvaluationExponent G * J := by
    refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) (zero_le_one.trans hIndexJ)
    have := h₁.1
    have := h₂.1
    unfold rootEvaluationExponent denominatorClearingExponent
    gcongr
  exact ⟨V, h0, hl.trans le, fun L _ _ x hx => ⟨(h L x hx).1, (h L x hx).2.trans (Real.exp_le_exp.2 le)⟩⟩

theorem splitting_bounds_of_root_evaluations (hNB : conjugateLowerBound) (hValuationAux11 : integralScaledValuationBound) {γ σ ν η ζ φ : Type} [Fintype η] [Fintype ζ]
    (𝒜 : MonicPolynomialData γ (σ ⊕ ν) η ζ φ) (δ k : ℕ) (g : φ) {firstStandardForm hDEq2 eB E e : ℕ} {secondStandardForm : η → ℕ} {inverseStageScale eZ : ζ → ℕ}
    (hX : ScaledRootEvaluationBound 𝒜.W X k firstStandardForm) (hD : ScaledRootEvaluationBound 𝒜.W (C 𝒜.D) k hDEq2) (hB : ScaledRootEvaluationBound 𝒜.W (𝒜.be g) k eB)
    (hY : ∀ j, ScaledRootEvaluationBound 𝒜.W (𝒜.y g j) k (secondStandardForm j)) (hR : ∀ i, ScaledRootEvaluationBound (𝒜.secondaryRate g i) X k (inverseStageScale i))
    (hDataZ : ∀ i, ScaledRootEvaluationBound (𝒜.secondaryRate g i) (𝒜.extraSets g i) k (eZ i)) (hE : E = firstStandardForm + hDEq2 + eB + ∑ j, secondStandardForm j + ∑ i, inverseStageScale i + ∑ i, eZ i)
    (he : E + (3 + δ ^ 2 + Fintype.card ζ * δ ^ 2) * δ * (E + 1) ≤ e) : splittingWithHeightBounds 𝒜 δ k g e := by
  classical
  intro J c t L _ _ _ ϑ hPoint4
  obtain ⟨hIndexJ, hc, ht⟩ := hPoint4.size
  obtain ⟨hAutCard2, hWs, hFamilySplits, hComparisonStep⟩ := hPoint4.field
  obtain ⟨htSpec7, hD0, hsep⟩ := hPoint4.published_result
  have hfin : Module.finrank ℚ L ≤ δ := by rw [← IsGalois.card_aut_eq_finrank ℚ L]; exact hAutCard2
  have hJNonneg : (0 : ℝ) ≤ J := by linarith
  obtain ⟨VX, hVXPos, hVXBound, hIndepAux3⟩ := hX J c t hIndexJ hc ht
  obtain ⟨commRelation, hDiscrProdNe, hVDBound, hVBound⟩ := hD J c t hIndexJ hc ht
  obtain ⟨transformedGrowthSum, hVBPos, hVBBound, hAvoid3⟩ := hB J c t hIndexJ hc ht
  choose hInj2 hFactorJPos hFactorJBound hYAux4 using fun j => hY j J c t hIndexJ hc ht
  choose vol hVolPos2 hVolBound2 hLocal26 using fun i => hR i J c t hIndexJ hc ht
  choose hDvd3 hFactorIPos hFactorIBound hValBound2 using fun i => hDataZ i J c t hIndexJ hc ht
  have hDegreeBound : evalParameters c (MonicPolynomialData.point2 t L) 𝒜.D = ((evalParameters c t 𝒜.D : ℚ) : L) := eval_specialize_rat_cast c t 𝒜.D
  have hdAux5 : ((evalParameters c t 𝒜.D : ℚ) : L) ≠ 0 := Rat.cast_ne_zero.2 hD0
  have iX : ∀ y : L, evalConstraintExpr c (MonicPolynomialData.point2 t L) y 𝒜.W = 0 →
      IsIntegral ℤ ((VX : L) * y) ∧ house ((VX : L) * y) ≤ Real.exp (firstStandardForm * J) := by
    intro y hy
    have h := hIndepAux3 L y hy
    rwa [show evalConstraintExpr c (fun l => (t l : L)) y (X : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) = y from eval₂_X _ _] at h
  have iR : ∀ i (y : L), evalConstraintExpr c (MonicPolynomialData.point2 t L) y (𝒜.secondaryRate g i) = 0 →
      IsIntegral ℤ ((vol i : L) * y) ∧ house ((vol i : L) * y) ≤ Real.exp (inverseStageScale i * J) := by
    intro i y hy
    have h := hLocal26 i L y hy
    rwa [show evalConstraintExpr c (fun l => (t l : L)) y (X : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) = y from eval₂_X _ _] at h
  have totalDepth : IsIntegral ℤ ((commRelation : L) * ((evalParameters c t 𝒜.D : ℚ) : L)) ∧
      house ((commRelation : L) * ((evalParameters c t 𝒜.D : ℚ) : L)) ≤ Real.exp (hDEq2 * J) := by
    have h := hVBound L ϑ hComparisonStep
    rwa [show evalConstraintExpr c (fun l => (t l : L)) ϑ (C 𝒜.D) = ((evalParameters c t 𝒜.D : ℚ) : L) from
      (eval₂_C _ _).trans (eval_specialize_rat_cast c t 𝒜.D)] at h
  obtain ⟨hasCubeInputSize, hPBound2⟩ : ∃ P : L[X], P = 𝒜.W.map (evalParameters c (MonicPolynomialData.point2 t L)) := ⟨_, rfl⟩
  obtain ⟨BoundedEntries, hTwoPLe⟩ : ∃ P : ζ → L[X], P = fun i => (𝒜.secondaryRate g i).map (evalParameters c (MonicPolynomialData.point2 t L)) := ⟨_, rfl⟩
  have hMonic16 : hasCubeInputSize.Monic := by rw [hPBound2]; exact 𝒜.monic.1.map _
  have hMappedMonic3 : ∀ i, (BoundedEntries i).Monic := fun i => by rw [hTwoPLe]; exact (𝒜.monic.2 g i).map _
  have hWSplits : hasCubeInputSize.Splits := by rw [hPBound2]; exact hWs
  have hMappedSplits : ∀ i, (BoundedEntries i).Splits := fun i => by rw [hTwoPLe]; exact hFamilySplits g i
  have hMemRootsW : ∀ y, y ∈ hasCubeInputSize.roots ↔ evalConstraintExpr c (MonicPolynomialData.point2 t L) y 𝒜.W = 0 := by
    intro y; rw [mem_roots hMonic16.ne_zero, IsRoot.def, hPBound2, eval_map]; rfl
  have hMemRootsFamily : ∀ i y, y ∈ (BoundedEntries i).roots ↔ evalConstraintExpr c (MonicPolynomialData.point2 t L) y (𝒜.secondaryRate g i) = 0 := by
    intro i y; rw [mem_roots (hMappedMonic3 i).ne_zero, IsRoot.def, hTwoPLe, eval_map]; rfl
  have hEvalDUnit : IsUnit (evalParameters c (MonicPolynomialData.point2 t L) 𝒜.D) := by rw [hDegreeBound]; exact isUnit_iff_ne_zero.2 hdAux5
  have hRootsWNodup : hasCubeInputSize.roots.Nodup := by
    refine roots_nodup_of_derivative_ne_zero hMonic16.ne_zero fun y hy => ?_
    have hy' : evalConstraintExpr c (MonicPolynomialData.point2 t L) y 𝒜.W = 0 := (hMemRootsW y).1 ((mem_roots hMonic16.ne_zero).2 hy)
    rw [hPBound2, derivative_map, eval_map]
    exact ((htSpec7 L (MonicPolynomialData.point2 t L) y hEvalDUnit hy').1).ne_zero
  have hRootsFamilyNodup : ∀ i, (BoundedEntries i).roots.Nodup := by
    intro i
    refine nodup_roots ?_
    have h := Polynomial.Separable.map (f := algebraMap ℚ L) (hsep g i)
    rw [map_specialize_rat_cast] at h
    rw [hTwoPLe]; exact h
  obtain ⟨A, hA⟩ : ∃ s : Finset L, s = hasCubeInputSize.roots.toFinset := ⟨_, rfl⟩
  obtain ⟨updatedFamily2, hSpecialized⟩ : ∃ s : ζ → Finset L, s = fun i => (BoundedEntries i).roots.toFinset := ⟨_, rfl⟩
  have hMemAlgebra : ∀ y, y ∈ A ↔ evalConstraintExpr c (MonicPolynomialData.point2 t L) y 𝒜.W = 0 := by
    intro y; simp only [hA, Multiset.mem_toFinset, hMemRootsW]
  have hMemE2 : ∀ i y, y ∈ updatedFamily2 i ↔ evalConstraintExpr c (MonicPolynomialData.point2 t L) y (𝒜.secondaryRate g i) = 0 := by
    intro i y; simp only [hSpecialized, Multiset.mem_toFinset, hMemRootsFamily]
  have hCard15 : Fintype.card A ≤ δ := by
    rw [Fintype.card_coe, hA]
    refine (card_distinct_roots_le_nat_degree hasCubeInputSize).trans ?_
    rw [hPBound2]; exact natDegree_map_le.trans hPoint4.deg.1
  have hCardE : ∀ i, Fintype.card (updatedFamily2 i) ≤ δ := by
    intro i
    rw [Fintype.card_coe, hSpecialized]
    refine (card_distinct_roots_le_nat_degree (BoundedEntries i)).trans ?_
    rw [hTwoPLe]; exact natDegree_map_le.trans (hPoint4.deg.2 g i)
  have hImageBound7 : ∀ i (a : A), evalConstraintExpr c (MonicPolynomialData.point2 t L) (a : L) (𝒜.exceptionRateNNReal g i) ∈ updatedFamily2 i := fun i a =>
    (hMemE2 i _).2 ((htSpec7 L (MonicPolynomialData.point2 t L) a hEvalDUnit ((hMemAlgebra a).1 a.2)).2 g i)
  obtain ⟨S, hThetaStep, hSAux12⟩ : ∃ S : (specializeLocalPolynomialData 𝒜 g c t).SplittingData (algebraMap ℚ L) A (fun i => updatedFamily2 i),
      (∀ a, S.Θ a = a) ∧ (∀ i σ', S.ρ i σ' = σ') := by
    refine ⟨⟨(fun a => (a : L)), (fun i σ' => (σ' : L)), (fun i a => ⟨_, hImageBound7 i a⟩),
      ⟨Subtype.val_injective, fun i => Subtype.val_injective⟩, ⟨?_, fun i => ?_⟩,
      (fun i a => eval_map_eval_parameters2 c t (𝒜.exceptionRateNNReal g i) (a : L))⟩, fun _ => rfl, fun _ _ => rfl⟩
    · exact ((map_specialize_rat_cast c t 𝒜.W).trans hPBound2.symm).trans (by subst hA; exact eq_prod_roots_of_monic_split_nodup hMonic16 hWSplits hRootsWNodup)
    · exact ((map_specialize_rat_cast c t (𝒜.secondaryRate g i)).trans (congrFun hTwoPLe i).symm).trans
        (by subst hSpecialized; exact eq_prod_roots_of_monic_split_nodup (hMappedMonic3 i) (hMappedSplits i) (hRootsFamilyNodup i))
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H = ((E : ℝ) + 1) * J := ⟨_, rfl⟩
  have hHNonneg : 0 ≤ H := by rw [hH]; exact mul_nonneg (by positivity) hJNonneg
  have hK0 : 0 ≤ (δ : ℝ) * H := mul_nonneg (Nat.cast_nonneg _) hHNonneg
  have hDisjoint2 : ∀ a : ℕ, a ≤ E → (a : ℝ) * J ≤ E * J := fun a ha =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast ha) hJNonneg
  have hExpAddLe : ∀ a : ℕ, a ≤ E → Real.exp (a * J) + Real.exp (a * J) ≤ Real.exp H := by
    intro a ha
    have h2 : (2 : ℝ) ≤ Real.exp J := by linarith [Real.add_one_le_exp J]
    have h3 : Real.exp (a * J) * Real.exp J ≤ Real.exp H := by
      rw [← Real.exp_add, Real.exp_le_exp, hH]; linarith [hDisjoint2 a ha]
    nlinarith [Real.exp_pos (a * J)]
  have hExpLe16 : ∀ a : ℕ, a ≤ E → Real.exp (a * J) ≤ Real.exp H := fun a ha =>
    le_trans (by linarith [Real.exp_pos (a * J)]) (hExpAddLe a ha)
  have hYE : ∀ j, secondStandardForm j + hDEq2 ≤ E := fun j => by
    have h : secondStandardForm j ≤ ∑ j, secondStandardForm j := Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ j)
    omega
  have hRE : ∀ i, inverseStageScale i ≤ E := fun i => by
    have h : inverseStageScale i ≤ ∑ i, inverseStageScale i := Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have hAddOneLeExp2 : ∀ i, eZ i + hDEq2 ≤ E := fun i => by
    have h : eZ i ≤ ∑ i, eZ i := Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have hControl : ∀ p : A × A, ∃ N : ℕ, 0 < N ∧ Real.log N ≤ δ * H ∧ (p.1 ≠ p.2 →
      IsIntegral ℤ ((N : L) / ((VX : L) * ((p.1 : L) - p.2))) ∧
      ∀ τ : L →+* ℂ, Real.exp (-(δ * H)) ≤ ‖τ ((VX : L) * ((p.1 : L) - p.2))‖) := by
    intro p
    by_cases hp : p.1 = p.2
    · exact ⟨1, one_pos, by rw [Nat.cast_one, Real.log_one]; exact hK0, fun h => absurd hp h⟩
    · have h1 := iX p.1 ((hMemAlgebra _).1 p.1.2)
      have h2 := iX p.2 ((hMemAlgebra _).1 p.2.2)
      have hint : IsIntegral ℤ ((VX : L) * ((p.1 : L) - p.2)) := by rw [mul_sub]; exact h1.1.sub h2.1
      have hNonzero : (VX : L) * ((p.1 : L) - p.2) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.2 hVXPos.ne') (sub_ne_zero.2 fun h => hp (Subtype.ext h))
      have hLocalBound23 : house ((VX : L) * ((p.1 : L) - p.2)) ≤ Real.exp H := by
        refine house_le_of_forall_norm_le2 (Real.exp_pos _).le fun φ => ?_
        rw [mul_sub, map_sub]
        refine (norm_sub_le _ _).trans ((add_le_add ((norm_embedding_le_house7 _ φ).trans h1.2)
          ((norm_embedding_le_house7 _ φ).trans h2.2)).trans (hExpAddLe firstStandardForm (by omega)))
      obtain ⟨N, hNBound, hNPos3, hRewrite12, hTauSize2⟩ := hNB L δ _ H hfin hint hNonzero hHNonneg hLocalBound23
      exact ⟨N, hNBound, hNPos3, fun _ => ⟨hRewrite12, hTauSize2⟩⟩
  choose levelCount hIdealNormNe hPairBound11 hControl using hControl
  have hNReal : ∀ i (p : updatedFamily2 i × updatedFamily2 i), ∃ N : ℕ, 0 < N ∧ Real.log N ≤ δ * H ∧ (p.1 ≠ p.2 →
      IsIntegral ℤ ((N : L) / ((vol i : L) * ((p.1 : L) - p.2))) ∧
      ∀ τ : L →+* ℂ, Real.exp (-(δ * H)) ≤ ‖τ ((vol i : L) * ((p.1 : L) - p.2))‖) := by
    intro i p
    by_cases hp : p.1 = p.2
    · exact ⟨1, one_pos, by rw [Nat.cast_one, Real.log_one]; exact hK0, fun h => absurd hp h⟩
    · have h1 := iR i p.1 ((hMemE2 i _).1 p.1.2)
      have h2 := iR i p.2 ((hMemE2 i _).1 p.2.2)
      have hint : IsIntegral ℤ ((vol i : L) * ((p.1 : L) - p.2)) := by rw [mul_sub]; exact h1.1.sub h2.1
      have hNonzero : (vol i : L) * ((p.1 : L) - p.2) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.2 (hVolPos2 i).ne') (sub_ne_zero.2 fun h => hp (Subtype.ext h))
      have hLocalBound23 : house ((vol i : L) * ((p.1 : L) - p.2)) ≤ Real.exp H := by
        refine house_le_of_forall_norm_le2 (Real.exp_pos _).le fun φ => ?_
        rw [mul_sub, map_sub]
        refine (norm_sub_le _ _).trans ((add_le_add ((norm_embedding_le_house7 _ φ).trans h1.2)
          ((norm_embedding_le_house7 _ φ).trans h2.2)).trans (hExpAddLe (inverseStageScale i) (hRE i)))
      obtain ⟨N, hNBound, hNPos3, hRewrite12, hTauSize2⟩ := hNB L δ _ H hfin hint hNonzero hHNonneg hLocalBound23
      exact ⟨N, hNBound, hNPos3, fun _ => ⟨hRewrite12, hTauSize2⟩⟩
  choose reducedFiltrationStepEstimate hProductNonneg5 hIndexedPairBound hNReal using hNReal
  obtain ⟨IsGenericPair, hNormDPos, hNormDBound, hNormDAux, hNormDSpec⟩ := hNB L δ _ H hfin totalDepth.1
    (mul_ne_zero (Nat.cast_ne_zero.2 hDiscrProdNe.ne') hdAux5) hHNonneg (totalDepth.2.trans (hExpLe16 hDEq2 (by omega)))
  have hBIndepPair := hAvoid3 L ϑ hComparisonStep
  have hBeAux : evalConstraintExpr c (MonicPolynomialData.point2 t L) ϑ (𝒜.be g) ≠ 0 := fun h => hPoint4.ne g (by
    show evalConstraintExpr c (MonicPolynomialData.point2 t L) ϑ (𝒜.be g) / evalParameters c (MonicPolynomialData.point2 t L) 𝒜.D = 0
    rw [h, zero_div])
  have hVDLeExp : (commRelation : ℝ) ≤ Real.exp (hDEq2 * J) := nat_cast_le_exp_of_log_le hDiscrProdNe hVDBound
  have hVBLeExp : (transformedGrowthSum : ℝ) ≤ Real.exp (eB * J) := nat_cast_le_exp_of_log_le hVBPos hVBBound
  have hEmbeddingBound2 : ∀ φ : L →+* ℂ, ‖φ ((commRelation : L) * ((transformedGrowthSum : L) * evalConstraintExpr c (MonicPolynomialData.point2 t L) ϑ (𝒜.be g)))‖ ≤
      Real.exp ((hDEq2 + eB : ℕ) * J) := by
    intro φ
    rw [norm_embedding_nat_mul, Nat.cast_add, add_mul, Real.exp_add]
    exact mul_le_mul hVDLeExp ((norm_embedding_le_house7 _ φ).trans hBIndepPair.2) (norm_nonneg _) (Real.exp_pos _).le
  obtain ⟨RepSubgroupConjAndIndex, hTermNonneg7, hNormBeBound, hNormBeAux, hNormBeSpec⟩ := hNB L δ _ H hfin ((isIntegral_natCast commRelation : IsIntegral ℤ (commRelation : L)).mul hBIndepPair.1)
    (mul_ne_zero (Nat.cast_ne_zero.2 hDiscrProdNe.ne') (mul_ne_zero (Nat.cast_ne_zero.2 hVBPos.ne') hBeAux)) hHNonneg
    (house_le_of_forall_norm_le2 (Real.exp_pos _).le fun φ => (hEmbeddingBound2 φ).trans (hExpLe16 _ (by omega)))
  obtain ⟨V, hV⟩ : ∃ V : ℕ, V = VX * commRelation * transformedGrowthSum * (∏ j, hInj2 j) * (∏ i, vol i) * (∏ i, hDvd3 i) *
      (IsGenericPair * RepSubgroupConjAndIndex * (∏ p, levelCount p) * ∏ i, ∏ p, reducedFiltrationStepEstimate i p) := ⟨_, rfl⟩
  have hOrth3 : 0 < ∏ j, hInj2 j := Finset.prod_pos fun j _ => hFactorJPos j
  have hRBound7 : 0 < ∏ i, vol i := Finset.prod_pos fun i _ => hVolPos2 i
  have hProdAux11 : 0 < ∏ i, hDvd3 i := Finset.prod_pos fun i _ => hFactorIPos i
  have hAll2 : 0 < ∏ p, levelCount p := Finset.prod_pos fun p _ => hIdealNormNe p
  have hInnerProdPos : ∀ i, 0 < ∏ p, reducedFiltrationStepEstimate i p := fun i => Finset.prod_pos fun p _ => hProductNonneg5 i p
  have hDoubleProdPos : 0 < ∏ i, ∏ p, reducedFiltrationStepEstimate i p := Finset.prod_pos fun i _ => hInnerProdPos i
  have p1 : 0 < VX * commRelation := Nat.mul_pos hVXPos hDiscrProdNe
  have p2 : 0 < VX * commRelation * transformedGrowthSum := Nat.mul_pos p1 hVBPos
  have hStep16 : 0 < VX * commRelation * transformedGrowthSum * (∏ j, hInj2 j) := Nat.mul_pos p2 hOrth3
  have hSucc : 0 < VX * commRelation * transformedGrowthSum * (∏ j, hInj2 j) * (∏ i, vol i) := Nat.mul_pos hStep16 hRBound7
  have hAux12 : 0 < VX * commRelation * transformedGrowthSum * (∏ j, hInj2 j) * (∏ i, vol i) * (∏ i, hDvd3 i) := Nat.mul_pos hSucc hProdAux11
  have hFirstProduct : 0 < IsGenericPair * RepSubgroupConjAndIndex := Nat.mul_pos hNormDPos hTermNonneg7
  have hSecondProduct : 0 < IsGenericPair * RepSubgroupConjAndIndex * (∏ p, levelCount p) := Nat.mul_pos hFirstProduct hAll2
  have hDeltaLe4 : 0 < IsGenericPair * RepSubgroupConjAndIndex * (∏ p, levelCount p) * ∏ i, ∏ p, reducedFiltrationStepEstimate i p := Nat.mul_pos hSecondProduct hDoubleProdPos
  have hV0 : 0 < V := by rw [hV]; exact Nat.mul_pos hAux12 hDeltaLe4
  have dX : VX ∣ V := ⟨commRelation * transformedGrowthSum * (∏ j, hInj2 j) * (∏ i, vol i) * (∏ i, hDvd3 i) *
      (IsGenericPair * RepSubgroupConjAndIndex * (∏ p, levelCount p) * ∏ i, ∏ p, reducedFiltrationStepEstimate i p), by rw [hV]; ring⟩
  have hMAux : transformedGrowthSum * IsGenericPair ∣ V := ⟨VX * commRelation * (∏ j, hInj2 j) * (∏ i, vol i) * (∏ i, hDvd3 i) *
      (RepSubgroupConjAndIndex * (∏ p, levelCount p) * ∏ i, ∏ p, reducedFiltrationStepEstimate i p), by rw [hV]; ring⟩
  have hNormBeDvd : RepSubgroupConjAndIndex ∣ V := ⟨VX * commRelation * transformedGrowthSum * (∏ j, hInj2 j) * (∏ i, vol i) * (∏ i, hDvd3 i) *
      (IsGenericPair * (∏ p, levelCount p) * ∏ i, ∏ p, reducedFiltrationStepEstimate i p), by rw [hV]; ring⟩
  have hDependsY : ∀ j, hInj2 j * IsGenericPair ∣ V := fun j => by
    obtain ⟨m, hm⟩ : hInj2 j ∣ ∏ j, hInj2 j := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    exact ⟨VX * commRelation * transformedGrowthSum * m * (∏ i, vol i) * (∏ i, hDvd3 i) * (RepSubgroupConjAndIndex * (∏ p, levelCount p) * ∏ i, ∏ p, reducedFiltrationStepEstimate i p),
      by rw [hV, hm]; ring⟩
  have minScale : ∀ i, vol i ∣ V := fun i => by
    obtain ⟨m, hm⟩ : vol i ∣ ∏ i, vol i := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    exact ⟨VX * commRelation * transformedGrowthSum * (∏ j, hInj2 j) * m * (∏ i, hDvd3 i) * (IsGenericPair * RepSubgroupConjAndIndex * (∏ p, levelCount p) * ∏ i, ∏ p, reducedFiltrationStepEstimate i p),
      by rw [hV, hm]; ring⟩
  have hZDepends : ∀ i, hDvd3 i * IsGenericPair ∣ V := fun i => by
    obtain ⟨m, hm⟩ : hDvd3 i ∣ ∏ i, hDvd3 i := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    exact ⟨VX * commRelation * transformedGrowthSum * (∏ j, hInj2 j) * (∏ i, vol i) * m * (RepSubgroupConjAndIndex * (∏ p, levelCount p) * ∏ i, ∏ p, reducedFiltrationStepEstimate i p),
      by rw [hV, hm]; ring⟩
  have hPairDvd : ∀ p, levelCount p ∣ V := fun p => by
    obtain ⟨m, hm⟩ : levelCount p ∣ ∏ p, levelCount p := Finset.dvd_prod_of_mem _ (Finset.mem_univ p)
    exact ⟨VX * commRelation * transformedGrowthSum * (∏ j, hInj2 j) * (∏ i, vol i) * (∏ i, hDvd3 i) * (IsGenericPair * RepSubgroupConjAndIndex * m * ∏ i, ∏ p, reducedFiltrationStepEstimate i p),
      by rw [hV, hm]; ring⟩
  have hIndexedPairDvd : ∀ i p, reducedFiltrationStepEstimate i p ∣ V := fun i p => by
    obtain ⟨m₁, hm₁⟩ : (∏ p, reducedFiltrationStepEstimate i p) ∣ ∏ i, ∏ p, reducedFiltrationStepEstimate i p := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    obtain ⟨m₂, hm₂⟩ : reducedFiltrationStepEstimate i p ∣ ∏ p, reducedFiltrationStepEstimate i p := Finset.dvd_prod_of_mem _ (Finset.mem_univ p)
    exact ⟨VX * commRelation * transformedGrowthSum * (∏ j, hInj2 j) * (∏ i, vol i) * (∏ i, hDvd3 i) * (IsGenericPair * RepSubgroupConjAndIndex * (∏ p, levelCount p) * (m₂ * m₁)),
      by rw [hV, hm₁, hm₂]; ring⟩
  have hsq : ∀ s : Finset L, Fintype.card s ≤ δ → ∑ _p : s × s, (δ : ℝ) * H ≤ δ ^ 2 * (δ * H) := by
    intro s hs
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hK0
    rw [sq]; exact_mod_cast Nat.mul_le_mul hs hs
  have hTwoLe : ∑ i, ∑ _p : updatedFamily2 i × updatedFamily2 i, (δ : ℝ) * H ≤ Fintype.card ζ * δ ^ 2 * (δ * H) := by
    calc ∑ i, ∑ _p : updatedFamily2 i × updatedFamily2 i, (δ : ℝ) * H ≤ ∑ _i : ζ, (δ : ℝ) ^ 2 * (δ * H) :=
          Finset.sum_le_sum fun i _ => hsq (updatedFamily2 i) (hCardE i)
      _ = Fintype.card ζ * δ ^ 2 * (δ * H) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hMulVec2 : (E : ℝ) * J = firstStandardForm * J + hDEq2 * J + eB * J + ∑ j, (secondStandardForm j : ℝ) * J + ∑ i, (inverseStageScale i : ℝ) * J +
      ∑ i, (eZ i : ℝ) * J := by
    rw [hE, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]; push_cast; ring
  have hLogV : Real.log V ≤ E * J + (2 + δ ^ 2 + Fintype.card ζ * δ ^ 2) * (δ * H) := by
    have l1 := log_nat_mul_le_add hSucc hProdAux11 (log_nat_mul_le_add hStep16 hRBound7 (log_nat_mul_le_add p2 hOrth3 (log_nat_mul_le_add p1 hVBPos
      (log_nat_mul_le_add hVXPos hDiscrProdNe hVXBound hVDBound) hVBBound) (log_nat_prod_le_sum Finset.univ hFactorJPos hFactorJBound))
      (log_nat_prod_le_sum Finset.univ hVolPos2 hVolBound2)) (log_nat_prod_le_sum Finset.univ hFactorIPos hFactorIBound)
    have routing_lower_bound := log_nat_mul_le_add hSecondProduct hDoubleProdPos (log_nat_mul_le_add hFirstProduct hAll2 (log_nat_mul_le_add hNormDPos hTermNonneg7 hNormDBound hNormBeBound)
      (log_nat_prod_le_sum Finset.univ hIdealNormNe hPairBound11))
      (log_nat_prod_le_sum Finset.univ hInnerProdPos fun i => log_nat_prod_le_sum Finset.univ (hProductNonneg5 i) (hIndexedPairBound i))
    have l := log_nat_mul_le_add hAux12 hDeltaLe4 l1 routing_lower_bound
    rw [← hV] at l
    have hA2 := hsq A hCard15
    linarith
  have heJBound : E * J + (3 + δ ^ 2 + Fintype.card ζ * δ ^ 2) * (δ * H) ≤ (e : ℝ) * J := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (Nat.cast_le.2 he) hJNonneg)
    rw [hH]; push_cast; ring
  have hCoeffBound : (1 : ℝ) ≤ 3 + δ ^ 2 + Fintype.card ζ * δ ^ 2 := by
    have h1 : (0 : ℝ) ≤ Fintype.card ζ * δ ^ 2 := by positivity
    nlinarith [sq_nonneg (δ : ℝ)]
  have hMainBound : ∀ a : ℕ, a ≤ E → (a : ℝ) * J + δ * H ≤ e * J := by
    intro a ha
    have := mul_le_mul_of_nonneg_right hCoeffBound hK0
    linarith [hDisjoint2 a ha]
  have hDLower4 : ∀ τ : L →+* ℂ, Real.exp (-(δ * H + hDEq2 * J)) ≤ ‖τ ((evalParameters c t 𝒜.D : ℚ) : L)‖ :=
    fun τ => exp_le_norm_of_scaled_lower hVDLeExp τ (hNormDSpec τ)
  refine ⟨A, fun i => updatedFamily2 i, inferInstance, fun i => inferInstance, fun i => inferInstance, S,
    ⟨ϑ, (hMemAlgebra ϑ).2 hComparisonStep⟩, V, hThetaStep _, hCard15, hCardE, hV0, ?_, ?_, ?_⟩
  · linarith [hLogV]
  · intro w q hw
    dsimp only [specializeLocalPolynomialData, Bounded2]
    simp only [hThetaStep, hSAux12, aeval_specialize_eq_eval_constraint]
    refine ⟨⟨fun a => ?_, fun a a' haLePrime => ?_⟩, fun i => ⟨fun σ' => ?_, fun σ' σ'' hσ => ?_⟩,
      fun a => ⟨?_, fun j => ?_⟩, fun i σ' => ?_, ?_⟩
    · exact hValuationAux11 L w q V _ hw hV0 (integral_scaled_of_dvd dX (iX a ((hMemAlgebra _).1 a.2)).1)
    · exact (valuation_prime_pow_le_of_integral_div hw (hIdealNormNe (a, a')) hV0 (hPairDvd (a, a'))
        (mul_ne_zero (Nat.cast_ne_zero.2 hVXPos.ne') (sub_ne_zero.2 fun h => haLePrime (Subtype.ext h)))
        (hControl (a, a') haLePrime).1).trans (valuation_mul_le_of_is_integral (isIntegral_natCast VX : IsIntegral ℤ (VX : L)) _)
    · exact hValuationAux11 L w q V _ hw hV0 (integral_scaled_of_dvd (minScale i) (iR i σ' ((hMemE2 i _).1 σ'.2)).1)
    · exact (valuation_prime_pow_le_of_integral_div hw (hProductNonneg5 i (σ', σ'')) hV0 (hIndexedPairDvd i (σ', σ''))
        (mul_ne_zero (Nat.cast_ne_zero.2 (hVolPos2 i).ne') (sub_ne_zero.2 fun h => hσ (Subtype.ext h)))
        (hNReal i (σ', σ'') hσ).1).trans
        (valuation_mul_le_of_is_integral (isIntegral_natCast (vol i) : IsIntegral ℤ (vol i : L)) _)
    · exact hValuationAux11 L w q V _ hw hV0 (integral_scaled_of_dvd hMAux
        (integral_scaled_div hDiscrProdNe hdAux5 (hAvoid3 L a ((hMemAlgebra _).1 a.2)).1 hNormDAux))
    · exact hValuationAux11 L w q V _ hw hV0 (integral_scaled_of_dvd (hDependsY j)
        (integral_scaled_div hDiscrProdNe hdAux5 (hYAux4 j L a ((hMemAlgebra _).1 a.2)).1 hNormDAux))
    · exact hValuationAux11 L w q V _ hw hV0 (integral_scaled_of_dvd (hZDepends i)
        (integral_scaled_div hDiscrProdNe hdAux5 (hValBound2 i L σ' ((hMemE2 i _).1 σ'.2)).1 hNormDAux))
    · have h := valuation_prime_pow_le_of_integral_div hw hTermNonneg7 hV0 hNormBeDvd
        (mul_ne_zero (Nat.cast_ne_zero.2 hDiscrProdNe.ne') (mul_ne_zero (Nat.cast_ne_zero.2 hVBPos.ne') hBeAux)) hNormBeAux
      have e1 : (commRelation : L) * ((transformedGrowthSum : L) * evalConstraintExpr c (MonicPolynomialData.point2 t L) ϑ (𝒜.be g)) =
          ((transformedGrowthSum : L) * ((commRelation : L) * ((evalParameters c t 𝒜.D : ℚ) : L))) *
            (evalConstraintExpr c (MonicPolynomialData.point2 t L) ϑ (𝒜.be g) / ((evalParameters c t 𝒜.D : ℚ) : L)) := by
        rw [mul_div_assoc', eq_div_iff hdAux5]; ring
      rw [e1] at h
      exact h.trans (valuation_mul_le_of_is_integral ((isIntegral_natCast transformedGrowthSum : IsIntegral ℤ (transformedGrowthSum : L)).mul totalDepth.1) _)
  · intro τ
    dsimp only [specializeLocalPolynomialData]
    simp only [hThetaStep, hSAux12, aeval_specialize_eq_eval_constraint]
    refine ⟨fun a => ⟨?_, ?_, fun j => ?_, fun a' ha' => ?_⟩, fun i σ' => ⟨?_, ?_, fun σ'' hσ => ?_⟩, ?_⟩
    · exact (norm_embedding_le_of_scaled_house hVXPos (iX a ((hMemAlgebra _).1 a.2)).2 τ).trans
        (Real.exp_le_exp.2 ((le_add_of_nonneg_right hK0).trans (hMainBound firstStandardForm (by omega))))
    · rw [map_div₀, norm_div]
      refine (div_le_exp_add (norm_embedding_le_of_scaled_house hVBPos (hAvoid3 L a ((hMemAlgebra _).1 a.2)).2 τ) (hDLower4 τ)).trans
        (Real.exp_le_exp.2 ?_)
      have := hMainBound (eB + hDEq2) (by omega); push_cast at this; linarith
    · rw [map_div₀, norm_div]
      refine (div_le_exp_add (norm_embedding_le_of_scaled_house (hFactorJPos j) (hYAux4 j L a ((hMemAlgebra _).1 a.2)).2 τ)
        (hDLower4 τ)).trans (Real.exp_le_exp.2 ?_)
      have := hMainBound (secondStandardForm j + hDEq2) (hYE j); push_cast at this; linarith
    · have hNonzero : a ≠ a' := fun h => ha' h.symm
      refine le_trans (Real.exp_le_exp.2 ?_)
        (exp_le_norm_of_scaled_lower (nat_cast_le_exp_of_log_le hVXPos hVXBound) τ ((hControl (a, a') hNonzero).2 τ))
      have := hMainBound firstStandardForm (by omega); linarith
    · exact (norm_embedding_le_of_scaled_house (hVolPos2 i) (iR i σ' ((hMemE2 i _).1 σ'.2)).2 τ).trans
        (Real.exp_le_exp.2 ((le_add_of_nonneg_right hK0).trans (hMainBound (inverseStageScale i) (hRE i))))
    · rw [map_div₀, norm_div]
      refine (div_le_exp_add (norm_embedding_le_of_scaled_house (hFactorIPos i) (hValBound2 i L σ' ((hMemE2 i _).1 σ'.2)).2 τ)
        (hDLower4 τ)).trans (Real.exp_le_exp.2 ?_)
      have := hMainBound (eZ i + hDEq2) (hAddOneLeExp2 i); push_cast at this; linarith
    · have hNonzero : σ' ≠ σ'' := fun h => hσ h.symm
      refine le_trans (Real.exp_le_exp.2 ?_)
        (exp_le_norm_of_scaled_lower (nat_cast_le_exp_of_log_le (hVolPos2 i) (hVolBound2 i)) τ ((hNReal i (σ', σ'') hNonzero).2 τ))
      have := hMainBound (inverseStageScale i) (hRE i); linarith
    · have hden : (transformedGrowthSum : L) * ((commRelation : L) * ((evalParameters c t 𝒜.D : ℚ) : L)) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.2 hVBPos.ne') (mul_ne_zero (Nat.cast_ne_zero.2 hDiscrProdNe.ne') hdAux5)
      have hNz2 : 0 < ‖τ ((transformedGrowthSum : L) * ((commRelation : L) * ((evalParameters c t 𝒜.D : ℚ) : L)))‖ :=
        norm_pos_iff.2 ((map_ne_zero τ).2 hden)
      have hWitness : ‖τ ((transformedGrowthSum : L) * ((commRelation : L) * ((evalParameters c t 𝒜.D : ℚ) : L)))‖ ≤ Real.exp ((eB + hDEq2 : ℕ) * J) := by
        rw [norm_embedding_nat_mul, Nat.cast_add, add_mul, Real.exp_add]
        exact mul_le_mul hVBLeExp ((norm_embedding_le_house7 _ τ).trans totalDepth.2) (norm_nonneg _) (Real.exp_pos _).le
      have e2 : evalConstraintExpr c (MonicPolynomialData.point2 t L) ϑ (𝒜.be g) / ((evalParameters c t 𝒜.D : ℚ) : L) =
          (commRelation : L) * ((transformedGrowthSum : L) * evalConstraintExpr c (MonicPolynomialData.point2 t L) ϑ (𝒜.be g)) /
            ((transformedGrowthSum : L) * ((commRelation : L) * ((evalParameters c t 𝒜.D : ℚ) : L))) := by
        rw [div_eq_div_iff hdAux5 hden]; ring
      show Real.exp (-(e * J)) ≤ ‖τ (evalConstraintExpr c (MonicPolynomialData.point2 t L) ϑ (𝒜.be g) / ((evalParameters c t 𝒜.D : ℚ) : L))‖
      rw [e2, map_div₀, norm_div]
      refine le_trans (Real.exp_le_exp.2 ?_) (exp_neg_add_le_div (hNormBeSpec τ) hNz2 hWitness)
      have := hMainBound (eB + hDEq2) (by omega); push_cast at this ⊢; linarith

def uniformSplittingExponent (G : ℕ) : ℕ :=
  (3 + 3 * G) * rootEvaluationExponent (G + 1) + (3 + G ^ 2 + G * G ^ 2) * G * ((3 + 3 * G) * rootEvaluationExponent (G + 1) + 1)

theorem uniform_splitting_bounds (hNB : conjugateLowerBound) (hValuationAux11 : integralScaledValuationBound) : uniformSplittingBounds uniformSplittingExponent := by
  rintro γ σ ν η ζ φ _ _ _ _ _ 𝒜 δ k G g ⟨scaledDeriv, exponentialParameterOffset, hDataAux4, hYBound23, -, hFamilySpec17, hFamilyLift⟩ hG
  have up : ∀ {q : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]}, Height4.BoundedCoeffPoly G q → Height4.BoundedCoeffPoly (G + 1) q := fun h =>
    ⟨h.1.trans G.le_succ, fun i => (intMvPolynomialFiltration _).mono (h.2 i) G.le_succ⟩
  have bounded_X7 : Height4.BoundedCoeffPoly (G + 1) (X : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) :=
    ⟨natDegree_X_le.trans (by omega), fun i => (intMvPolynomialFiltration _).mono ((intMvPolynomialFiltration _).poly_X.2 i) (by omega)⟩
  have baseOffset : Height4.BoundedCoeffPoly G (C 𝒜.D) := ⟨by simp, fun i => by
    rw [coeff_C]
    split_ifs
    exacts [scaledDeriv, (intMvPolynomialFiltration _).topPath G]⟩
  have val : ∀ {m a : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]}, m.Monic → Height4.BoundedCoeffPoly G m → Height4.BoundedCoeffPoly (G + 1) a →
      ScaledRootEvaluationBound m a k (rootEvaluationExponent (G + 1)) := fun hm h₁ h₂ =>
    scaled_root_evaluation_bound hm (up h₁) h₂ (by omega) (by rw [Fintype.card_sum]; omega)
  refine splitting_bounds_of_root_evaluations hNB hValuationAux11 𝒜 δ k g (val 𝒜.monic.1 exponentialParameterOffset bounded_X7) (val 𝒜.monic.1 exponentialParameterOffset (up baseOffset)) (val 𝒜.monic.1 exponentialParameterOffset (up (hDataAux4 g)))
    (fun j => val 𝒜.monic.1 exponentialParameterOffset (up (hYBound23 g j))) (fun i => val (𝒜.monic.2 g i) (hFamilySpec17 g i) bounded_X7)
    (fun i => val (𝒜.monic.2 g i) (hFamilySpec17 g i) (up (hFamilyLift g i))) rfl ?_
  have h₁ : δ ≤ G := by omega
  have h₂ : Fintype.card ζ ≤ G := by omega
  have h₃ := Nat.mul_le_mul_right (rootEvaluationExponent (G + 1)) h₂
  have h₄ := Nat.mul_le_mul_right (rootEvaluationExponent (G + 1)) (by omega : Fintype.card η ≤ G)
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, uniformSplittingExponent]
  gcongr <;> linarith

end ArithmeticCore.UniformSelection.Loc.Sized2
