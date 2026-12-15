/- Reading edition
Shows monotonicity of local log-Jacobian bounds in the function set and level. It defines
place weights with a finite-sum formula, proves a real inequality chain, and assembles the
valuation matrix estimate.
-/

import P.Arithmetic.P.ProjectiveLevelAndCardinalityEstimates
import P.Vojta.G.GermFromAtlasAndCutParametersPart2

noncomputable section
namespace ArithmeticCore.ExplicitTowerBounds
open NumberField Module Height MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.AtlasAssembly ArithmeticCore.Complete2 Variety2
open ArithmeticCore.UniformSelection.PolyNorms (Small2)
open ArithmeticCore.V.AtlasAssembly.AtlasFrameTransferAssembly (germOfAtlas)

namespace ValuationMatrixEstimate

private theorem bounded_of_small {σ : Type} {b : ℕ} {P : MvPolynomial σ ℤ} (h : Small2 2 b P) : Bounded2 b P :=
  ⟨h.1, h.2⟩

private theorem small_of_bounded {σ : Type} {g b : ℕ} {P : MvPolynomial σ ℤ} (hg : g ≤ b) (h : Bounded2 g P) :
    Small2 2 b P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private theorem exceptional_mono {e e' : ℕ} (h : e ≤ e') {σ F : Type} [CommRing F] {t : σ → F}
    (ht : Exceptional2 e t) : Exceptional2 e' t := by
  obtain ⟨H, hH, ⟨hd, hs⟩, hWitness⟩ := ht
  exact ⟨H, hH, ⟨hd.trans h, hs.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hWitness⟩

private theorem is_transcendence_basis_of_alg_of_size3 {K : Type} [Field K] [CharZero K] {n : ℕ} {τ : Fin n → K}
    (hτ : AlgebraicIndependent ℚ τ) (h : ∀ f, ∃ g, AlgOfSize2 g τ f) : IsTranscendenceBasis ℚ τ := by
  rw [hτ.isTranscendenceBasis_iff_isAlgebraic]
  refine ⟨fun f => ?_⟩
  by_contra hf
  obtain ⟨g, H, hH, -, hZeroTerm⟩ := h f
  have hind := (hτ.option_iff_transcendental f).2 hf
  apply hH
  have h1 : aeval (fun o : Option (Fin n) => o.elim f τ) (MvPolynomial.map (algebraMap ℤ ℚ) H) = 0 := by
    rw [MvPolynomial.aeval_map_algebraMap]
    exact hZeroTerm
  have h2 : MvPolynomial.map (algebraMap ℤ ℚ) H = 0 := by
    rw [algebraicIndependent_iff_injective_aeval] at hind
    exact hind (h1.trans (map_zero _).symm)
  exact MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (h2.trans (map_zero _).symm)

private theorem ne_zero_of_divisorCondition {k : Type} [Field k] {V : Variety2 k} {D : V.Divisor2}
    {U : V.X.affineOpens} {f : V.K} (hU : ∃ x, x ∈ U.1) (hf : D.IsEquationOn2 U f) : f ≠ 0 := by
  obtain ⟨x, hx⟩ := hU
  rintro rfl
  exact (hf x hx).1 (zero_div _)

private theorem localBound_mono_set {F : Type} [Field F] [NumberField F] {𝒢 : Germ F} {Φ Ψ : Set 𝒢.K} (h : Φ ⊆ Ψ)
    {N : ℕ+} {w : IndexSet F} {ℓ : ℝ} (hΦ : 𝒢.HasLocalLogJacobianWitness Φ N w ℓ) : 𝒢.HasLocalLogJacobianWitness Ψ N w ℓ := by
  obtain ⟨u, hu, hIndexJ, hle⟩ := hΦ
  exact ⟨u, fun i => h (hu i), hIndexJ, hle⟩

private theorem sum_weight_le_of_aux_bound {sumWeight Frame2 H Y S B E d lambdaNNReal C1 totalConst g : ℝ} (hsum : Frame2 = sumWeight) (hFrameLe2 : Frame2 ≤ 1 / B * H + E + 2 * d * lambdaNNReal)
    (hH : H ≤ S * (Y + d * C1)) (hHNonneg : 0 ≤ H) (hS : 0 < S) (hSB : (g + 1) * S ≤ B) (hg : 0 ≤ g) (hd : 0 ≤ d)
    (hC : 2 * lambdaNNReal + C1 ≤ totalConst) (hLogNonneg61 : 0 ≤ C1) : sumWeight ≤ 1 / (g + 1) * Y + (E + d * totalConst) := by
  have hB : 0 < B := lt_of_lt_of_le (by positivity) hSB
  have hNonneg10 : 0 ≤ Y + d * C1 := by
    by_contra hneg
    rw [not_le] at hneg
    nlinarith
  have h1 : 1 / B * H ≤ 1 / (g + 1) * (Y + d * C1) := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hB]
    calc H ≤ S * (Y + d * C1) := hH
      _ = 1 / (g + 1) * (Y + d * C1) * ((g + 1) * S) := by field_simp
      _ ≤ 1 / (g + 1) * (Y + d * C1) * B := by
        apply mul_le_mul_of_nonneg_left hSB
        positivity
  have h2 : 1 / (g + 1) * (d * C1) ≤ d * C1 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hd hLogNonneg61]
  have h3 : d * (2 * lambdaNNReal + C1) ≤ d * totalConst := mul_le_mul_of_nonneg_left hC hd
  rw [← hsum]
  nlinarith


variable {F : Type} [Field F] [NumberField F]

open Classical in
def placeWeight {ι : Type} (κ : ι → F) (φ : F) (b : IndexSet F → ι) (T : Finset (IndexSet F)) (x : T → ℝ) (w : IndexSet F) : ℝ :=
  -Real.log (w.norm (κ (b w) / φ)) + if hw : w ∈ T then x ⟨w, hw⟩ else 0

private theorem placeWeight_finsum (hPL : ProductFormulaProperties) {ι : Type} [Finite ι] (κ : ι → F) (hκ : ∀ i, κ i ≠ 0) (φ : F)
    (hφ : φ ≠ 0) (b : IndexSet F → ι) (T : Finset (IndexSet F)) (x : T → ℝ) :
    (placeWeight κ φ b T x).support.Finite ∧ ∑ᶠ w, placeWeight κ φ b T x w =
      (∑ᶠ w : IndexSet F, -Real.log (w.norm (κ (b w)))) + ∑ w : T, x w := by
  classical
  obtain ⟨hm, -, hp, -, -⟩ := hPL F
  have hpos : ∀ (w : IndexSet F) (y : F), y ≠ 0 → 0 < w.norm y := fun w y hy =>
    lt_of_le_of_ne (hm w y y).2.2.1 (Ne.symm fun h0 => hy ((hm w y y).2.2.2.1.mp h0))
  set A : IndexSet F → ℝ := fun w => -Real.log (w.norm (κ (b w))) with hA
  set B : IndexSet F → ℝ := fun w => Real.log (w.norm φ) with hB
  set X : IndexSet F → ℝ := fun w => if hw : w ∈ T then x ⟨w, hw⟩ else 0 with hX
  have hPoint4 : ∀ w, placeWeight κ φ b T x w = A w + B w + X w := by
    intro w
    have hk := hpos w _ (hκ (b w))
    have hf := hpos w _ hφ
    have hDivEq2 : w.norm (κ (b w) / φ) = w.norm (κ (b w)) * (w.norm φ)⁻¹ := by
      rw [div_eq_mul_inv, (hm w _ _).1, (hm w φ φ).2.1]
    have hl : -Real.log (w.norm (κ (b w) / φ)) = A w + B w := by
      rw [hDivEq2, Real.log_mul hk.ne' (inv_pos.mpr hf).ne', Real.log_inv]
      simp only [hA, hB]
      ring
    by_cases hw : w ∈ T
    · simp only [placeWeight, hl, hX, hw, ↓reduceDIte]
    · simp only [placeWeight, hl, hX, hw, ↓reduceDIte]
  have hXZeroOff : ∀ w, w ∉ T → X w = 0 := fun w hw => by simp only [hX, hw, ↓reduceDIte]
  have hAAux5 : A.support.Finite := by
    refine (Set.finite_iUnion fun i => (hp (κ i) (hκ i)).1).subset fun w hw => ?_
    refine Set.mem_iUnion.mpr ⟨b w, fun h1 => hw ?_⟩
    simp only [hA, h1, Real.log_one, neg_zero]
  have hBf : B.support.Finite :=
    (hp φ hφ).1.subset fun w hw h1 => hw (by simp only [hB, h1, Real.log_one])
  have hDep : X.support.Finite := T.finite_toSet.subset fun w hw => by
    by_contra hT
    exact hw (hXZeroOff w (Finset.mem_coe.not.mp hT))
  have hAB : (Function.support fun w => A w + B w).Finite :=
    (hAAux5.union hBf).subset (Function.support_add _ _)
  have heq : placeWeight κ φ b T x = fun w => A w + B w + X w := funext hPoint4
  refine ⟨heq ▸ (hAB.union hDep).subset (Function.support_add _ _), ?_⟩
  have hsB : ∑ᶠ w, B w = 0 := (hp φ hφ).2
  have hXs : ∑ᶠ w, X w = ∑ w : T, x w := by
    rw [finsum_eq_sum_of_support_subset X (s := T) fun w hw => by
      by_contra hT
      exact hw (hXZeroOff w (Finset.mem_coe.not.mp hT)), ← Finset.sum_coe_sort T X]
    exact Finset.sum_congr rfl fun w _ => by simp only [hX, w.2, ↓reduceDIte]
  rw [heq, finsum_add_distrib hAB hDep, finsum_add_distrib hAAux5 hBf, hsB, hXs, add_zero]

private theorem localBound_of_dvd (hPL : ProductFormulaProperties) {𝒢 : Germ F} {Φ : Set 𝒢.K} {N M : ℕ+} (hNM : N ∣ M)
    {w : IndexSet F} {ℓ : ℝ} (hΦ : 𝒢.HasLocalLogJacobianWitness Φ N w ℓ) : 𝒢.HasLocalLogJacobianWitness Φ M w ℓ := by
  obtain ⟨k, rfl⟩ := hNM
  obtain ⟨u, hu, hIndexJ, hle⟩ := hΦ
  refine ⟨u, hu, hIndexJ, hle.trans ?_⟩
  have h := (hPL F).2.1 w N k
  have hk := ((hPL F).2.1 w k 1).1
  rw [h.2.1, Real.log_mul (zero_lt_one.trans_le h.1).ne' (zero_lt_one.trans_le hk).ne']
  have := Real.log_nonneg hk
  linarith

end ValuationMatrixEstimate

open ValuationMatrixEstimate in
theorem valuation_matrix_bounds2 : ValuationMatrixEstimate := by
  intro hPL hHeightSum hSizeAux hLP hAV hSR hCe hBC hStageStep3 hEntropyB hCF hPG e err hGBound2
  intro g n k _ _ V q s 𝒜 K A φ κ a m σ h𝒜 hK hφ hκ hA hm hσ ha F _ _ _ P hP
  classical
  beta_reduce
  have hCF := hCF g
  obtain ⟨hSizeSpec7, hRLeK, hDimensionBound, hComp2⟩ := endpoint_weight_level_bounds g
  have hPowLeSize2 : ∀ m' ≤ g, (size (importedProjectiveLevelBound g) + 2) ^ (m' + 3) ≤ projectiveSizeBound g := fun m' hm' => size_pow_le2 hm'
  have hframe := two_pow_level_le_adjusted_level g n
  have hPowLeLambda3 := projective_size_le_adjusted_level g n
  have hCardRoots : ∀ s' x, s' ≤ g → x ≤ 2 ^ projectiveSizeBound g → s' + x ≤ exists_basis_rank_le_card_sq g := fun _ _ h1 h2 => add_le_family_bound h1 h2
  have hSumPowLe : ∀ s' m', s' ≤ g → m' ≤ g → s' + s' ^ m' ≤ exists_basis_rank_le_card_sq g := fun _ _ h1 h2 => add_pow_le_family_bound h1 h2
  have hFactor := succ_mul_size_le_pow g n
  have hFix := self_le_imported_level_size g
  have hN : transferCost 1 (size (g + 1 + endpointCutWeight (g + 1) 5)) = initialTransferCost g := rfl
  unfold combinedTransferCost
  generalize importedProjectiveLevelBound g = L₁ at hCF hRLeK hComp2 hPowLeSize2 hframe hFix
  generalize projectiveSizeBound g = β₁ at hPowLeSize2 hPowLeLambda3 hCardRoots
  generalize adjustedLevel g n = β₀ at hframe hPowLeLambda3 hFactor ⊢
  generalize exists_basis_rank_le_card_sq g = a₂ at hSizeSpec7 hRLeK hDimensionBound hCardRoots hSumPowLe ⊢
  generalize initialTransferCost g = N₁ at hN ⊢
  by_cases hx : Exceptional2 (e g β₀ (finrank ℚ F) + size (a₂ + endpointCutWeight a₂ 3)) (P.value2 ∘ 𝒜.τ)
  · exact Or.inl hx
  right
  intro b T Y W c h j hb hD
  have hqs : q + s ≤ g := h𝒜.1
  have hdim : V.dim ≤ s := by
    simpa using Fintype.card_le_of_injective _ 𝒜.independent.injective.of_comp
  have hCutMono : endpointCutWeight a₂ 0 ≤ endpointCutWeight a₂ 3 := endpointCutWeight_mono_right _ (by norm_num)
  have hSizeLe6 : g ≤ size (g + 1) := (Nat.le_succ g).trans (le_size _)
  obtain ⟨hDegTau, shiftDerivation, hDerivative⟩ := hHeightSum k V 𝒜.τ 𝒜.independent
  have hτ := is_transcendence_basis_of_alg_of_size3 𝒜.independent hDegTau
  obtain ⟨z, hValNe, hAnalyticAux, hAnalytic12, hPoint10⟩ := hLP k V F P
  have hTMem4 : ∀ i j, 𝒜.t i j ∈ z.A := fun i j =>
    (hAnalyticAux _).2 (((𝒜.embedCoordVars i) _).2 (Algebra.subset_adjoin ⟨j, rfl⟩) P.pt (hP i))
  let 𝒢 : Germ F := germOfAtlas 𝒜 shiftDerivation hDerivative hτ z hAnalytic12 hPoint10 fun i => hTMem4 0 (𝒜.base i)
  have hVal2 : z.val ∘ 𝒢.T = P.value2 ∘ 𝒜.τ := by
    rw [hValNe]
    rfl
  have hNotExceptional6 : ¬ Exceptional2 (size (a₂ + endpointCutWeight a₂ 3)) (z.val ∘ 𝒢.T) := fun h' =>
    hx (exceptional_mono (by omega) (hVal2 ▸ h'))
  have hNotSpecial : ¬ Exceptional2 (e g β₀ (finrank ℚ F)) (z.val ∘ 𝒢.T) := fun h' =>
    hx (exceptional_mono (by omega) (hVal2 ▸ h'))
  have hStageBound : ∀ a' L k', V.dim ≤ a' → a' ≤ L → L + endpointCutWeight a' k' ≤ a₂ + endpointCutWeight a₂ 3 →
      𝒢.Admissible4 a' 2 L k' := by
    intro a' L k' h1 h2 h3
    exact ⟨h1, h2, le_rfl, fun H hH hs h0 => hNotExceptional6 ⟨H, hH,
      ⟨(bounded_of_small hs).1.trans (size_mono10 h3), (bounded_of_small hs).2.trans
        (Nat.pow_le_pow_right two_pos (size_mono10 h3))⟩, h0⟩⟩
  have hRBound : ∀ k', k' ≤ 4 → 𝒢.Admissible4 (g + 1) 2 (g + 1) k' := fun k' hk' =>
    hStageBound _ _ _ (by omega) le_rfl (by have := endpointCutWeight_mono_right (g + 1) hk'; omega)
  have hRadius2 : 𝒢.Admissible4 (g + 1) 2 L₁ 3 := hStageBound _ _ _ (by omega) (by omega) (by omega)
  have hRealizable23 : 𝒢.Admissible4 a₂ 2 a₂ 3 := hStageBound _ _ _ (by omega) le_rfl le_rfl
  have hRealizable20 : 𝒢.Admissible4 a₂ 2 a₂ 0 := hStageBound _ _ _ (by omega) le_rfl (by omega)
  have hAtomCount2 : ∀ f, AlgOfSize2 g 𝒜.τ f → Sized2 2 (g + 1) 𝒢.T f := by
    rintro f ⟨H, hH, hb, h0⟩
    exact ⟨H, hH, small_of_bounded hSizeLe6 hb, h0⟩
  have hTWeighted : ∀ i j, 𝒢.weightedSimplex 2 (g + 1) (𝒜.t i j) := fun i j => ⟨hTMem4 i j, hAtomCount2 _ (h𝒜.2 i j)⟩
  have hreg : ∀ f, AlgOfSize2 g 𝒜.τ f → 𝒢.weightedSimplex 2 (g + 1) f := fun f hf =>
    hSR F (Fin s) 𝒢 (g + 1) 2 (g + 1) (𝒜.t 0) (hRBound 3 (by norm_num)) (hTWeighted 0) 𝒜.adjoinTop f (hAtomCount2 f hf)
  have hPolyBound4 := fun L => (hSizeAux F 𝒢 (g + 1) 2 L).2.2.2.1
  have hs1 : 𝒢.s ≤ g + 1 := show V.dim ≤ g + 1 by omega
  have hDivEq2 : ∀ x y : V.K, 𝒢.weightedSimplex 2 (g + 1) x → 𝒢.weightedSimplex 2 (g + 1) y → y ≠ 0 →
      𝒢.weightedSimplex 2 (g + 2 + endpointCutWeight (g + 1) 1) (x / y) ∧ z.val (x / y) = z.val x / z.val y ∧ z.val y ≠ 0 := by
    intro x y hx' hy hy0
    obtain ⟨hNonzero, hyi⟩ := (hSizeAux F 𝒢 (g + 1) 2 (g + 1)).2.2.2.2.1 y (hRBound 0 (by norm_num)) hy
    have hx2 : 𝒢.weightedSimplex 2 (g + 2) x := 𝒢.weightedSimplex_mono2 (by norm_num) le_rfl (by omega) hx'
    have hmul := weightedSimplex_mul 𝒢 (hPolyBound4 (g + 2)) (by omega) (by omega) (by omega) le_rfl hx2 hyi
    have e2 : (y * y⁻¹ : V.K) = 1 := mul_inv_cancel₀ hy0
    have hv1 : z.val y * z.val y⁻¹ = 1 :=
      calc z.val y * z.val y⁻¹ = z.val (y * y⁻¹) := (mem_and_val_mul z hy.1 hyi.1).symm
        _ = z.val 1 := by rw [e2]
        _ = 1 := val_one2 z
    refine ⟨by rw [div_eq_mul_inv]; exact hmul, ?_, hNonzero hy0⟩
    calc z.val (x / y) = z.val (x * y⁻¹) := by rw [div_eq_mul_inv]
      _ = z.val x * z.val y⁻¹ := mem_and_val_mul z hx2.1 hyi.1
      _ = z.val x / z.val y := by rw [div_eq_mul_inv, inv_eq_of_mul_eq_one_right hv1]
  have hBase4 : ∀ i j, 𝒢.weightedSimplex 2 (g + 1 + endpointCutWeight (g + 1) 1) (1 + 𝒜.t i j : V.K) := by
    intro i j
    have hS := ArithmeticCore.UniformSelection.PolyNorms.small_poly_closure2
    have h1 := (hPolyBound4 (g + 1)) (Fin 1) ![𝒜.t i j] (C 1 + X 0) hs1 (by omega) le_rfl
      (by rw [Fintype.card_fin]; exact Nat.one_le_two_pow) (fun l => by fin_cases l; exact hTWeighted i j)
      (small_size_of_small_two (by norm_num) _ ((hS (Fin 1) 2 1 1 _ _ le_rfl).2.2.1
        (small_C le_rfl 1 (by norm_num)) (small_X2 (by norm_num) 0)))
    simp only [map_add, map_one, aeval_X] at h1
    exact h1
  set Φ : Set V.K := {f | AlgOfSize2 (size L₁) 𝒜.τ f} with hΦ
  have hInvariant3 := hCe V.K (Fin V.dim) (size L₁) 𝒜.τ 𝒜.independent
  have hcard : Φ.ncard ≤ 2 ^ β₁ := hInvariant3.2.trans (Nat.pow_le_pow_right two_pos
    (by rw [Fintype.card_fin]; exact hPowLeSize2 V.dim (by omega)))
  have hMemPhi2 : ∀ f, AlgOfSize2 g 𝒜.τ f → f ∈ Φ := fun f hf => exceptional_mono hFix hf
  have hOneLeAbs : ∀ i j, 1 + 𝒜.t i j ∈ Φ := fun i j => by
    obtain ⟨-, H, hH, hs, h0⟩ := hBase4 i j
    exact exceptional_mono (size_mono10 hComp2) ⟨H, hH, bounded_of_small hs, h0⟩
  have hSimplex4 : ∀ u ∈ Φ, 𝒢.weightedSimplex 2 L₁ u := fun u hu => by
    have hu' : AlgOfSize2 (size L₁) 𝒜.τ u := hu
    obtain ⟨H, hH, hb, h0⟩ := hu'
    exact hSR F (Fin s) 𝒢 (g + 1) 2 L₁ (𝒜.t 0) hRadius2
      (fun l => 𝒢.weightedSimplex_mono2 (by norm_num) le_rfl (by omega) (hTWeighted 0 l)) 𝒜.adjoinTop u
      ⟨H, hH, small_of_bounded le_rfl hb, h0⟩
  rcases hGBound2 F 𝒢 g (g + 1) L₁ β₀ hInvariant3.1.toFinset (show V.dim ≤ g by omega) hRadius2 hframe
      ((Set.ncard_eq_toFinset_card Φ hInvariant3.1).symm.le.trans
        (hcard.trans (Nat.pow_le_pow_right two_pos hPowLeLambda3)))
      (fun u hu => hSimplex4 u (hInvariant3.1.mem_toFinset.1 hu)) with hex | hgf
  · exact absurd hex hNotSpecial
  have hDerivSpec := hAV k V q s 𝒜 shiftDerivation hDerivative
  have hbc := hBC F 𝒢 (g + 1) (g + 1) (q + 1) s 𝒜.t (hRBound 1 (by norm_num)) (by omega)
    (fun i j => ⟨𝒜.ne_zero i j, hTWeighted i j⟩) hDerivSpec.1
  rw [hN] at hbc
  have hb1 : ∀ (w : IndexSet F) (N : ℕ+), 1 ≤ w.bound N := fun w N => ((hPL F).2.1 w N 1).1
  have hLocal3 : ∀ (w : IndexSet F) j, w.norm (z.val (𝒜.t (b w) j)) ≤ w.bound N₁ := by
    intro w j
    obtain ⟨i, hi⟩ := hbc w
    have hi' : ∀ j, w.norm (P.value2 (𝒜.t i j)) ≤ w.bound N₁ := by
      intro j
      rw [← hValNe]
      exact hi j
    rw [hValNe]
    exact (hb w).2 i (hP i) _ (hb1 w _) hi' j
  have hAlgIndep3 : AlgebraicIndependent ℚ fun l : Fin V.dim => σ l.succ / σ 0 :=
    hA.2.2.2.restrictScalars (algebraMap ℚ k).injective
  have hBoundAux5 := hEntropyB F 𝒢 (g + 1) (g + 1) (q + 1) s m 𝒜.t a σ (hRBound 3 (by norm_num)) (by omega) hA.1 (by omega)
    (fun i j => hTWeighted i j) (fun i => ⟨ne_zero_of_divisorCondition ⟨P.pt, hP i⟩ (ha i).1, hreg _ (ha i).2⟩)
    (fun l => hreg _ (hσ l)) hA.2.1 hAlgIndep3
    (fun i O hO l => (hDerivSpec.2 i ⟨P.pt, hP i⟩).2 A m (a i) (σ l) (ha i).1 (hA.2.2.1 l) O hO) b N₁
    hLocal3
  rw [← hValNe]
  have hPhiNonneg : φ ≠ 0 := by
    rintro rfl
    exact hK.1 (zero_smul _ _)
  have hKappaPos : ∀ i, κ i ≠ 0 := fun i => ne_zero_of_divisorCondition ⟨P.pt, hP i⟩ (hκ i).1
  have hEvalNeZero3 : ∀ f : V.K, AlgOfSize2 g 𝒜.τ f → f ≠ 0 → z.val f ≠ 0 := fun f hf hfNeZero2 =>
    ((hSizeAux F 𝒢 (g + 1) 2 (g + 1)).2.2.2.2.1 f (hRBound 0 (by norm_num)) (hreg f hf)).1 hfNeZero2
  set x : T → ℝ := fun w => -(c w : ℝ) * Real.log (⨆ i, w.1.norm (z.val (h w i))) +
    Real.log (⨆ i, w.1.norm (z.val (j w i))) - w.1.logNorm2 with hxDef
  obtain ⟨hfin, hSumAux14⟩ := placeWeight_finsum hPL (fun i => z.val (κ i)) (fun i => hEvalNeZero3 _ (hκ i).2 (hKappaPos i))
    (z.val φ) (hEvalNeZero3 _ hφ hPhiNonneg) b T x
  have key := hgf (transferCost N₁ (size (a₂ + endpointCutWeight a₂ 4)) *
      (N₁ ^ (g + 1) * transferCost N₁ (size (a₂ + endpointCutWeight a₂ 5))))
    (placeWeight (fun i => z.val (κ i)) (z.val φ) b T x) hfin (fun w => by
      refine localBound_mono_set (Φ := Φ) (fun u hu => hInvariant3.1.mem_toFinset.2 hu) ?_
      obtain ⟨hq, hqv, -⟩ := hDivEq2 (κ (b w)) φ (hreg _ (hκ _).2) (hreg _ hφ) hPhiNonneg
      by_cases hw : w ∈ T
      · have hDiffAux := hD ⟨w, hw⟩
        have hpf := hCF k V q s 𝒜 shiftDerivation K φ (κ (b w)) (b w) (Y ⟨w, hw⟩) (W ⟨w, hw⟩) (c ⟨w, hw⟩) (h ⟨w, hw⟩)
          (j ⟨w, hw⟩) h𝒜 ⟨P.pt, hP _⟩ hDerivative hK hφ (hκ _) hDiffAux.1 hDiffAux.2.1 hDiffAux.2.2.1 hDiffAux.2.2.2.1 hDiffAux.2.2.2.2
        have hStage10 := hPG F 𝒢 a₂ a₂ s g Φ (𝒜.t (b w)) φ (κ (b w)) (c ⟨w, hw⟩) (h ⟨w, hw⟩)
          (j ⟨w, hw⟩) w N₁ hRealizable20 hInvariant3.1 (hCardRoots _ _ (show s ≤ g by omega) hcard)
          (fun u hu => 𝒢.weightedSimplex_mono2 (by norm_num) le_rfl (by omega) (hSimplex4 u hu))
          (fun i => hMemPhi2 _ (h𝒜.2 _ i)) (hMemPhi2 _ hφ) (hMemPhi2 _ (hκ _).2)
          (fun i => ⟨hMemPhi2 _ (hDiffAux.2.2.2.2 i).1, hMemPhi2 _ (hDiffAux.2.2.2.2 i).2⟩) hpf (hLocal3 w)
        have hValLe7 : placeWeight (fun i => z.val (κ i)) (z.val φ) b T x w =
            -Real.log (w.norm (z.val (κ (b w)) / z.val φ)) +
              (-(c ⟨w, hw⟩ : ℝ) * Real.log (⨆ i, w.norm (z.val (h ⟨w, hw⟩ i))) +
                Real.log (⨆ i, w.norm (z.val (j ⟨w, hw⟩ i))) - w.logNorm2) := by
          simp only [placeWeight, hw, ↓reduceDIte, hxDef]
        rw [hValLe7]
        exact localBound_of_dvd hPL (dvd_mul_right _ _) hStage10
      · have hStage10 := (hStageStep3 F 𝒢 a₂ a₂ s (𝒜.t (b w)) (κ (b w) / φ : V.K) w N₁ hRealizable23
          (fun j => 𝒢.weightedSimplex_mono2 (by norm_num) le_rfl (by omega) (hTWeighted _ j))
          (𝒢.weightedSimplex_mono2 (by norm_num) le_rfl (by omega) hq) (hLocal3 w)).2
          (hSumPowLe s 𝒢.s (show s ≤ g by omega) (show V.dim ≤ g by omega))
          ((hDerivSpec.2 (b w) ⟨P.pt, hP _⟩).1 K φ (κ (b w)) hK (hκ _).1).1
        have hValLe7 : placeWeight (fun i => z.val (κ i)) (z.val φ) b T x w =
            -Real.log (w.norm (z.val (κ (b w) / φ))) := by
          simp only [placeWeight, hw, ↓reduceDIte, hqv, add_zero]
        rw [hValLe7]
        refine localBound_of_dvd hPL ?_ (localBound_mono_set (fun u hu => ?_) hStage10)
        · exact Dvd.dvd.mul_left (mul_dvd_mul (pow_dvd_pow _ (show V.dim + 1 ≤ g + 1 by omega)) dvd_rfl) _
        · rcases hu with ⟨i, rfl⟩ | ⟨i, rfl⟩
          · exact hMemPhi2 _ (h𝒜.2 _ i)
          · exact hOneLeAbs _ i)
  have hHNonneg : 0 ≤ ∑ i, logHeight₁ (z.val (𝒢.T i)) := Finset.sum_nonneg fun i _ => zero_le_logHeight₁ _
  have hS := size_pos (g + 1 + endpointCutWeight (g + 1) 3)
  have hSB := hFactor
  generalize size (g + 1 + endpointCutWeight (g + 1) 3) = S at hBoundAux5 hS hSB
  generalize transferCost N₁ (size (g + 1 + endpointCutWeight (g + 1) 5)) = N₃ at hBoundAux5 ⊢
  generalize transferCost N₁ (size (a₂ + endpointCutWeight a₂ 4)) *
      (N₁ ^ (g + 1) * transferCost N₁ (size (a₂ + endpointCutWeight a₂ 5))) = N₂ at key ⊢
  have hLogNonneg61 : 0 ≤ 1 + 2 * Real.log ((N₃ : ℕ) : ℝ) :=
    add_nonneg zero_le_one (mul_nonneg zero_le_two (Real.log_natCast_nonneg _))
  have hC : 2 * Real.log ((N₂ : ℕ) : ℝ) + (1 + 2 * Real.log ((N₃ : ℕ) : ℝ)) ≤
      1 + 2 * Real.log (((N₂ * N₃ : ℕ+) : ℕ) : ℝ) := by
    rw [PNat.mul_coe, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 N₂.ne_zero) (Nat.cast_ne_zero.2 N₃.ne_zero)]
    exact le_of_eq (by ring)
  exact sum_weight_le_of_aux_bound hSumAux14 key hBoundAux5 hHNonneg (by exact_mod_cast hS) (by exact_mod_cast hSB) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) hC hLogNonneg61

end ArithmeticCore.ExplicitTowerBounds
