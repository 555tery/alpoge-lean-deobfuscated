/- Reading edition
Combines a place sum identity, local Jacobian estimates, and explicit error bounds to
transfer sharp and uniform pair inequalities to ideal sheaf atlases.
-/

module
public import P.Arithmetic.L.LocalAtlasJacobianInequality
public import P.Arithmetic.A.AtlasPlaceSumAndHeightEstimates

@[expose] public section

noncomputable section
namespace ArithmeticCore.Complete2.IdealSheafHeightBounds
open StatementData NumberField Height Module ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticCore.V.Main7.HeightTransfer2 ArithmeticCore.V.SchemeSetting2 Variety2

namespace AtlasInequalityTransfer
open ArithmeticCore.Complete2.AtlasInequalityTransfer

section Sum
variable {F : Type} [Field F] [NumberField F]

open Classical in
def adjustedPlaceDefect {ι : Type} (κ : ι → F) (φ : F) (c : IndexSet F → ι) (T : Finset (IndexSet F)) (x : T → ℝ) (R : ℕ+)
    (w : IndexSet F) : ℝ :=
  placeJacobianDefect κ φ c T (fun _ => 1) R w + if hw : w ∈ T then x ⟨w, hw⟩ else 0

theorem finite_support_and_atlas_finsum (hPL : ProductFormulaProperties) {ι : Type} [Finite ι] (κ : ι → F) (hκ : ∀ i, κ i ≠ 0) (φ : F) (hφ : φ ≠ 0)
    (c : IndexSet F → ι) (T : Finset (IndexSet F)) (x : T → ℝ) (R : ℕ+) :
    (adjustedPlaceDefect κ φ c T x R).support.Finite ∧ ∑ᶠ w, adjustedPlaceDefect κ φ c T x R w =
      (∑ᶠ w : IndexSet F, -Real.log (w.norm (κ (c w)))) + ∑ w : T, (x w - w.1.logNorm2) -
        2 * finrank ℚ F * Real.log (R : ℕ) := by
  classical
  obtain ⟨hfin, hsum⟩ := finite_support_and_sum_local_terms hPL κ hκ φ hφ c T (fun _ => 1) (fun _ => one_ne_zero) R
  set X : IndexSet F → ℝ := fun w => if hw : w ∈ T then x ⟨w, hw⟩ else 0 with hX
  have hXZeroOff : ∀ w, w ∉ T → X w = 0 := fun w hw => by simp only [hX, hw, ↓reduceDIte]
  have hDep : X.support.Finite := T.finite_toSet.subset fun w hw => by
    by_contra hT
    exact hw (hXZeroOff w (Finset.mem_coe.not.mp hT))
  have hXs : ∑ᶠ w, X w = ∑ w : T, x w := by
    rw [finsum_eq_sum_of_support_subset X (s := T) fun w hw => by
      by_contra hT
      exact hw (hXZeroOff w (Finset.mem_coe.not.mp hT)), ← Finset.sum_coe_sort T X]
    exact Finset.sum_congr rfl fun w _ => by simp only [hX, w.2, ↓reduceDIte]
  have heq : adjustedPlaceDefect κ φ c T x R = fun w => placeJacobianDefect κ φ c T (fun _ => 1) R w + X w := by
    funext w
    simp only [adjustedPlaceDefect, hX]
  refine ⟨heq ▸ (hfin.union hDep).subset (Function.support_add _ _), ?_⟩
  rw [heq, finsum_add_distrib hfin hDep, hsum, hXs]
  simp only [norm_one4 hPL, Real.log_one, neg_zero, zero_sub, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib]
  ring

end Sum

private theorem adjust_local_bound_on_set {A C L L' J B B' c N : ℝ} (h : A - C * L + L' ≤ J + B) (hc : c ≤ N)
    (hB : 0 ≤ B') : A - N - B + (-C * L + L') ≤ J - c + B' := by
  linarith

private theorem adjust_local_bound_off_set {X J B B' c : ℝ} (h : X ≤ J - c + B) (hB : 0 ≤ B') :
    X - 0 - B + 0 ≤ J - c + B' := by
  linarith

private theorem absorb_atlas_sum_error {S A B C Y E₀ D degreeFactor2 : ℝ} (hS : S = A + B - C) (hExpansion2 : S ≤ Y + (E₀ + D))
    (hE : E₀ + (D + C) ≤ degreeFactor2) : A + B ≤ Y + degreeFactor2 := by
  linarith

theorem atlas_inequality_of_pair_local_sum (hPL : ProductFormulaProperties) (hHeightSum : DualBasisAndAlgebraicRelations) (hCastEq : KaehlerRankEqDim)
    (hFE : DetPairingExists) (hCF : AffineCanonicalFormIntegral) (hTrans : IdealLogJacobianValuationBound) {G : ℕ → ℕ} (hG : Good G)
    (hS : Size2.BoxEstimates G) (hG3 : CoordinateExistence G) (hBC : AtlasCoordinateBound G) (hA3 : BoundedPlaceJacobianWitness G)
    (hUAux4 : PlaceTruncatedLogJacobianBound G) (hEntropyB : ParameterHeightFromSections G) {e : ℕ → ℕ → ℕ} {err : ℕ → ℕ → ℝ → ℝ} (hFAux : PairLocalSumInequality e err)
    {E : ℕ → ℕ → ℕ} {heightThreshold4 : ℕ → ℕ → ℝ → ℝ} (hE : ∀ g d, G (combinedGrowth2 G e g d) ≤ E g d)
    (hErrBound : ∀ g d (L : ℝ), 0 ≤ L → err (scaledGrowth2 G g) d L +
      (d * G (thirdIterate G g) + 2 * d * Real.log (G (thirdIterate G g)).factorial) ≤ heightThreshold4 g d L) :
    AtlasHeightInequality E heightThreshold4 := by
  intro g k _ _ V q s 𝒜 K A φ κ a m σ h𝒜 hK hφ hκ hA hm hσ ha F _ _ _ P hP
  have hGood := succ_le_growth4 hG
  obtain ⟨h1, hGrowthAux11, hpos, hIterLe9, hab, hESq, hIterBound10⟩ := growth_aux_bounds hG e g (finrank ℚ F)
  have hzSpec3 := hGood (combinedGrowth2 G e g (finrank ℚ F))
  have hTowerLe := hE g (finrank ℚ F)
  have hGOne := hGood (thirdIterate G g)
  have hgg := hGood g
  have hGLeG1 : G g ≤ thirdIterate G g :=
    (hG.1 (Nat.le_of_succ_le hgg)).trans ((hG.1 (hG.1 (Nat.le_of_succ_le hgg))).trans hGrowthAux11)
  have hqs : q + s ≤ g := h𝒜.1
  have hU : ∀ i, ∃ x, x ∈ (𝒜.U i).1 := fun i => ⟨P.pt, hP i⟩
  obtain ⟨z, hEvalAux, hgen⟩ := hG3 k V q s 𝒜 F P (hP 0)
  rcases hgen (combinedGrowth2 G e g (finrank ℚ F)) (size_mono27 (by omega) h𝒜) with hx | hz
  · exact Or.inl (exceptional_mono hTowerLe hx)
  have hGoodAll : ∀ b ≤ combinedGrowth2 G e g (finrank ℚ F), ContainsAlgebraicElementsOfSize b 𝒜.τ z := fun b hb =>
    containsBoundedElements_anti hb hz
  rcases hBC g k V q s 𝒜 h𝒜 F P hP with hx | hCoprimeBound
  · exact Or.inl (exceptional_mono (by omega) hx)
  obtain ⟨shiftDerivation, hDerivative⟩ := (hHeightSum k V 𝒜.τ 𝒜.independent).2
  have hxc := atlas_pair_coords_eq_tau 𝒜 shiftDerivation
  have hxAux6 : ∀ b f, AlgOfSize2 b 𝒜.τ f → AlgOfSize2 b ((atlasPair 𝒜 shiftDerivation).x ∘ atlasCoordinateIndex 𝒜) f := by
    intro b f hf
    rw [hxc]
    exact hf
  have hxg : ∀ b, ContainsAlgebraicElementsOfSize b 𝒜.τ z → ContainsAlgebraicElementsOfSize b ((atlasPair 𝒜 shiftDerivation).x ∘ atlasCoordinateIndex 𝒜) z := by
    intro b hb
    rw [hxc]
    exact hb
  have hcomp : z.val ∘ (atlasPair 𝒜 shiftDerivation).x ∘ atlasCoordinateIndex 𝒜 = P.value2 ∘ 𝒜.τ := by
    funext i
    rw [← hEvalAux]
    exact congrArg z.val (congrFun hxc i)
  have hxe : ∀ b, Exceptional2 b (z.val ∘ (atlasPair 𝒜 shiftDerivation).x ∘ atlasCoordinateIndex 𝒜) →
      Exceptional2 b (P.value2 ∘ 𝒜.τ) := by
    intro b hb
    rw [hcomp] at hb
    exact hb
  rcases hEntropyB (thirdIterate G g) (atlasPair 𝒜 shiftDerivation) (atlasCoordinateIndex 𝒜) (q + 1) s m 𝒜.t a σ
      (atlas_pair_bounded h𝒜 h1 shiftDerivation) (by omega) hA.1 (by omega)
      (fun i j => hxAux6 _ _ <| alg_of_size_mono2 (by omega) (h𝒜.2 i j))
      (fun i => ⟨ne_zero_of_isEquationOn (hU i) (ha i).1,
        hxAux6 _ _ <| alg_of_size_mono2 (by omega) (ha i).2⟩)
      (fun l => hxAux6 _ _ <| alg_of_size_mono2 (by omega) (hσ l)) hA.2.1
      (section_ratios_independent hA)
      (fun i O hO l => section_mul_pow_mem_valuation hA 𝒜 (ha i).1 O hO l) F z
      (hxg _ (hGoodAll _ hIterBound10)) with hx | hHeightBound4
  · exact Or.inl (exceptional_mono (by omega) (hxe _ hx))
  rcases hFAux (scaledGrowth2 G g) (atlasPair 𝒜 shiftDerivation) (atlasCoordinateIndex 𝒜)
      (atlas_pair_bounded h𝒜 (by omega) shiftDerivation) (atlas_pair_admissible 𝒜 shiftDerivation hDerivative) F z
      (hxg _ (hGoodAll _ hESq))
      with hx | hsum
  · exact Or.inl (exceptional_mono (by omega) (hxe _ hx))
  right
  intro c T Y W hFixedCone h j hc hD
  rw [← hEvalAux]
  have hb : ∀ (w : IndexSet F) j, w.norm (z.val (𝒜.t (c w) j)) ≤
      w.bound (factorialPNat (thirdIterate G g)) := by
    intro w j
    rw [hEvalAux]
    exact (hCoprimeBound w (c w) (hc w) j).trans (factorial_bound_mono hPL w hGLeG1)
  have hContainsBounded2 : ContainsAlgebraicElementsOfSize (G g) 𝒜.τ z := hGoodAll _ (by omega)
  have hKappaPos : ∀ i, z.val (κ i) ≠ 0 := fun i =>
    (val_inv_of_alg_of_size_ne_zero hG hS 𝒜.independent hContainsBounded2 (hκ i).2 (ne_zero_of_isEquationOn (hU i) (hκ i).1)).2.2.2
  have hPhiNonneg : φ ≠ 0 := by
    rintro rfl
    exact hK.1 (zero_smul _ _)
  have hCompEq10 : z.val φ ≠ 0 := (val_inv_of_alg_of_size_ne_zero hG hS 𝒜.independent hContainsBounded2 hφ hPhiNonneg).2.2.2
  set x : T → ℝ := fun w => -(hFixedCone w : ℝ) * Real.log (⨆ i, w.1.norm (z.val (h w i))) +
    Real.log (⨆ i, w.1.norm (z.val (j w i))) with hxDef
  obtain ⟨hfin, hSumAux14⟩ := finite_support_and_atlas_finsum hPL (fun i => z.val (κ i)) hKappaPos (z.val φ) hCompEq10 c T x
    (factorialPNat (G (thirdIterate G g)))
  have hGrowthAux3 := hPL F
  have hLogNonneg : ∀ (w : IndexSet F) N, 0 ≤ Real.log (w.bound N) := fun w N =>
    Real.log_nonneg (hGrowthAux3.2.1 w N 1).1
  have hLocalTerm : ∀ (w : IndexSet F) {ι : Type} (u : ι → F), nonUnitLogNorm w u ≤ w.logNorm2 := by
    intro w ι u
    unfold nonUnitLogNorm
    split
    · exact le_rfl
    · exact (hGrowthAux3.2.1 w 1 1).2.2.1
  have key := hsum (adjustedPlaceDefect (fun i => z.val (κ i)) (z.val φ) c T x (factorialPNat (G (thirdIterate G g)))) hfin
    (fun w => by
      by_cases hw : w ∈ T
      · have hDiffAux := hD ⟨w, hw⟩
        obtain ⟨u, hu, hIndexJ, hle⟩ := local_atlas_jacobian_inequality hPL hTrans hG hS hA3 𝒜 h𝒜 shiftDerivation hDerivative hK hφ (hκ (c w))
          (hU (c w)) hDiffAux.1 hDiffAux.2.1 hDiffAux.2.2.1 hDiffAux.2.2.2.1 hDiffAux.2.2.2.2 z (hGoodAll _ hIterBound10) w (hb w)
        refine ⟨u, fun i => hxAux6 _ _ <| alg_of_size_mono2 (by omega) (hu i), hIndexJ, ?_⟩
        simp only [adjustedPlaceDefect, placeJacobianDefect, hw, ↓reduceDIte, ↓reduceIte, mul_one, hxDef]
        exact adjust_local_bound_on_set hle (hLocalTerm w _) (hLogNonneg w _)
      · obtain ⟨u, hu, hIndexJ, hle⟩ := atlas_truncated_log_jacobian_bound hCastEq hFE hCF hG hS hUAux4 𝒜 h𝒜 shiftDerivation hDerivative hK hφ
          (hκ (c w)) (hU (c w)) z (hGoodAll _ hIterBound10) w (hb w)
        refine ⟨u, fun i => hxAux6 _ _ <| alg_of_size_mono2 (by omega) (hu i), hIndexJ, ?_⟩
        simp only [adjustedPlaceDefect, placeJacobianDefect, hw, ↓reduceDIte, ↓reduceIte, mul_one]
        exact adjust_local_bound_off_set hle (hLogNonneg w _))
  have hHNonneg : 0 ≤ logHeight (z.val ∘ (atlasPair 𝒜 shiftDerivation).x) := by
    refine ArithmeticCore.Complete2.AtlasInequalityTransfer.log_height_nonneg_of_coord_one hPL _ 0 ?_
    change z.val ((atlasPair 𝒜 shiftDerivation).x 0) = 1
    rw [(atlasPair 𝒜 shiftDerivation).x_zero]
    simp only [ArithmeticCore.V.RationalPoint2.val]
    split
    · exact map_one z.φ
    · exact absurd (one_mem _) ‹_›
  have hErrorBound5 := averaged_height_bound_transfer hHNonneg hpos hab (hHeightBound4 c hb) key
  have hL : 0 ≤ Real.log |(discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have hTowerBound := hErrBound g (finrank ℚ F) _ hL
  have hR : (((factorialPNat (G (thirdIterate G g)) : ℕ+) : ℕ) : ℝ) = ((G (thirdIterate G g)).factorial : ℝ) :=
    rfl
  rw [hR] at hSumAux14
  exact absorb_atlas_sum_error hSumAux14 hErrorBound5 hTowerBound

end AtlasInequalityTransfer

theorem ideal_atlas_inequality_transfer : AtlasInequalityTransfer := by
  intro hPL hHeightSum hCastEq hFE hCF hTrans G G' hL hS hG3 hBC hA3 hUAux4 hEntropyB
  exact ⟨fun hFAux => AtlasInequalityTransfer.atlas_inequality_of_pair_local_sum hPL hHeightSum hCastEq hFE hCF hTrans hL.1 hS hG3 hBC hA3 hUAux4 hEntropyB
      hFAux (fun g d => (ArithmeticCore.Complete2.AtlasInequalityTransfer.lift_degreeAdjustedGrowth_bounds hL g d).1)
      (fun g d L hLBound => (ArithmeticCore.Complete2.AtlasInequalityTransfer.lift_degreeAdjustedGrowth_bounds hL g d).2 L hLBound),
    fun hFAux => AtlasInequalityTransfer.atlas_inequality_of_pair_local_sum hPL hHeightSum hCastEq hFE hCF hTrans hL.1 hS hG3 hBC hA3 hUAux4 hEntropyB
      hFAux (fun g d => (ArithmeticCore.Complete2.AtlasInequalityTransfer.growth_lift_bounds hL g d).1)
      (fun g d L hLBound => (ArithmeticCore.Complete2.AtlasInequalityTransfer.growth_lift_bounds hL g d).2 L hLBound)⟩

end ArithmeticCore.Complete2.IdealSheafHeightBounds
