/- Reading edition
Builds a germ from an atlas with a dual derivation basis on a local point, and assembles
cut-parameter choices with many imported estimates into an explicit bound statement.
-/

import P.Vojta.A.AtlasValuationAndHeightTransfer
import P.Vojta.E.EndpointWeightAndGermBasicsPart2
import P.Vojta.P.ParameterizedAtlasPlaceBounds

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly.AtlasFrameTransferAssembly
open NumberField Module Height MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.Complete2 Variety2
open StatementData (expTower)
open ArithmeticCore.UniformSelection.PolyNorms (Small2)

private theorem bounded_of_small_two {σ : Type} {b : ℕ} {P : MvPolynomial σ ℤ} (h : Small2 2 b P) : Bounded2 b P :=
  ⟨h.1, h.2⟩

private theorem small_two_of_bounded2 {σ : Type} {g b : ℕ} {P : MvPolynomial σ ℤ} (hg : g ≤ b) (h : Bounded2 g P) :
    Small2 2 b P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private theorem exceptional_mono {e e' : ℕ} (h : e ≤ e') {σ F : Type} [CommRing F] {t : σ → F}
    (ht : Exceptional2 e t) : Exceptional2 e' t := by
  obtain ⟨H, hH, ⟨hd, hs⟩, hWitness⟩ := ht
  exact ⟨H, hH, ⟨hd.trans h, hs.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hWitness⟩

private theorem is_transcendence_basis_of_alg_of_size {K : Type} [Field K] [CharZero K] {n : ℕ} {τ : Fin n → K}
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

private theorem ne_zero_of_is_equation_on_nonempty {k : Type} [Field k] {V : Variety2 k} {D : V.Divisor2}
    {U : V.X.affineOpens} {f : V.K} (hU : ∃ x, x ∈ U.1) (hf : D.IsEquationOn2 U f) : f ≠ 0 := by
  obtain ⟨x, hx⟩ := hU
  rintro rfl
  exact (hf x hx).1 (zero_div _)

private theorem place_condition_mono_of_subset {F : Type} [Field F] [NumberField F] {𝒢 : Germ F} {Φ Ψ : Set 𝒢.K} (h : Φ ⊆ Ψ)
    {N : ℕ+} {w : IndexSet F} {ℓ : ℝ} (hΦ : 𝒢.HasLocalLogJacobianWitness Φ N w ℓ) : 𝒢.HasLocalLogJacobianWitness Ψ N w ℓ := by
  obtain ⟨u, hu, hIndexJ, hle⟩ := hΦ
  exact ⟨u, fun i => h (hu i), hIndexJ, hle⟩

def germOfAtlas {k : Type} [Field k] [NumberField k] {V : Variety2 k} {q s : ℕ} (𝒜 : V.Atlas2 q s)
    (shiftDerivation : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K))
    (hDual10 : ∀ a b, shiftDerivation b (𝒜.τ a) = if a = b then 1 else 0) (hτ : IsTranscendenceBasis ℚ 𝒜.τ)
    {F : Type} [Field F] (z : ArithmeticCore.V.RationalPoint2 V.K F) (hloc : ArithmeticCore.V.Main7.InvMemOfValNeZero z)
    (hClosureTop2 : Subfield.closure (z.A : Set V.K) = ⊤) (hmem : ∀ i, 𝒜.τ i ∈ z.A) : Germ F where
  K := V.K
  s := V.dim
  T := 𝒜.τ
  basis := hτ
  D := ⇑shiftDerivation
  dual i j := by
    rw [hDual10 j i]
    by_cases hij : i = j
    · simp [hij]
    · simp [hij, Ne.symm hij]
  z := z
  isLocal := hloc
  bound28 := hClosureTop2
  mem := hmem

variable {F : Type} [Field F] [NumberField F]

open Classical in
def placeJacobianDefect {ι : Type} (κ : ι → F) (φ : F) (c : IndexSet F → ι) (T : Finset (IndexSet F)) (h : T → F)
    (w : IndexSet F) : ℝ :=
  -Real.log (w.norm (κ (c w) / φ * if hw : w ∈ T then h ⟨w, hw⟩ else 1)) - if w ∈ T then w.logNorm2 else 0

private theorem place_jacobian_defect_support_and_finsum (hPL : ProductFormulaProperties) {ι : Type} [Finite ι] (κ : ι → F) (hκ : ∀ i, κ i ≠ 0) (φ : F)
    (hφ : φ ≠ 0) (c : IndexSet F → ι) (T : Finset (IndexSet F)) (h : T → F) (hh : ∀ w, h w ≠ 0) :
    (placeJacobianDefect κ φ c T h).support.Finite ∧ ∑ᶠ w, placeJacobianDefect κ φ c T h w =
      (∑ᶠ w : IndexSet F, -Real.log (w.norm (κ (c w)))) + ∑ w : T, (-Real.log (w.1.norm (h w)) - w.1.logNorm2) := by
  classical
  obtain ⟨hm, -, hp, -, -⟩ := hPL F
  have hpos : ∀ (w : IndexSet F) (x : F), x ≠ 0 → 0 < w.norm x := fun w x hx =>
    lt_of_le_of_ne (hm w x x).2.2.1 (Ne.symm fun h0 => hx ((hm w x x).2.2.2.1.mp h0))
  set A : IndexSet F → ℝ := fun w => Real.log (w.norm (κ (c w))) with hA
  set B : IndexSet F → ℝ := fun w => Real.log (w.norm φ) with hB
  set C : IndexSet F → ℝ :=
    fun w => if hw : w ∈ T then Real.log (w.norm (h ⟨w, hw⟩)) + w.logNorm2 else 0 with hC
  have hPoint4 : ∀ w, placeJacobianDefect κ φ c T h w = -A w + B w - C w := by
    intro w
    have hk := hpos w _ (hκ (c w))
    have hf := hpos w _ hφ
    have hmul : ∀ x y : F, w.norm (x * y) = w.norm x * w.norm y := fun x y => (hm w x y).1
    have hinv : ∀ x : F, w.norm x⁻¹ = (w.norm x)⁻¹ := fun x => (hm w x x).2.1
    by_cases hw : w ∈ T
    · have hx := hpos w _ (hh ⟨w, hw⟩)
      simp only [placeJacobianDefect, hA, hB, hC, hw, ↓reduceDIte, ↓reduceIte, hmul, div_eq_mul_inv, hinv]
      rw [Real.log_mul (by positivity) hx.ne', Real.log_mul hk.ne' (inv_pos.mpr hf).ne', Real.log_inv]
      ring
    · simp only [placeJacobianDefect, hA, hB, hC, hw, ↓reduceDIte, ↓reduceIte, hmul, div_eq_mul_inv, hinv]
      have h1 : w.norm 1 = 1 := by
        have h0 : w.norm 1 ≠ 0 := fun h0 => one_ne_zero ((hm w 1 1).2.2.2.1.mp h0)
        have h2 := (hm w 1 1).1
        rw [mul_one] at h2
        exact mul_left_cancel₀ h0 (h2.symm.trans (mul_one _).symm)
      rw [h1, mul_one, Real.log_mul hk.ne' (inv_pos.mpr hf).ne', Real.log_inv]
      ring
  have hCZero : ∀ w, w ∉ T → C w = 0 := fun w hw => by simp only [hC, hw, ↓reduceDIte]
  have hAAux5 : (Function.support A).Finite := by
    refine (Set.finite_iUnion fun i => (hp (κ i) (hκ i)).1).subset fun w hw => ?_
    refine Set.mem_iUnion.mpr ⟨c w, fun h1 => hw ?_⟩
    simp only [hA, h1, Real.log_one]
  have hBf : (Function.support B).Finite :=
    (hp φ hφ).1.subset fun w hw h1 => hw (by simp only [hB, h1, Real.log_one])
  have hCf : (Function.support C).Finite := T.finite_toSet.subset fun w hw => by
    by_contra hT
    exact hw (hCZero w (Finset.mem_coe.not.mp hT))
  have hNeg2 : (Function.support fun w => -A w).Finite :=
    hAAux5.subset fun w hw h0 => hw (show -A w = 0 by rw [h0, neg_zero])
  have hAB : (Function.support fun w => -A w + B w).Finite :=
    (hNeg2.union hBf).subset (Function.support_add _ _)
  have heq : placeJacobianDefect κ φ c T h = fun w => -A w + B w - C w := funext hPoint4
  refine ⟨heq ▸ (hAB.union hCf).subset (Function.support_sub _ _), ?_⟩
  rw [heq, finsum_sub_distrib hAB hCf, finsum_add_distrib hNeg2 hBf]
  have hsB : ∑ᶠ w, B w = 0 := (hp φ hφ).2
  have hsC : ∑ᶠ w, C w = ∑ w : T, (Real.log (w.1.norm (h w)) + w.1.logNorm2) := by
    rw [finsum_eq_sum_of_support_subset C (s := T) fun w hw => by
      by_contra hT
      exact hw (hCZero w (Finset.mem_coe.not.mp hT)), ← Finset.sum_coe_sort T C]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [hC, w.2, ↓reduceDIte]
  have hSqrtBound : ∑ w : T, (-Real.log (w.1.norm (h w)) - w.1.logNorm2) =
      -∑ w : T, (Real.log (w.1.norm (h w)) + w.1.logNorm2) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun w _ => by ring
  rw [hsB, hsC, hSqrtBound]
  ring

private theorem weighted_sum_le_of_height_bound {sumWeight Frame2 H Y S B E d lambdaNNReal C1 totalConst g : ℝ} (hsum : Frame2 = sumWeight) (hFrameLe2 : Frame2 ≤ 1 / B * H + E + 2 * d * lambdaNNReal)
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

structure ChartTransferBounds (g j β Z C a L : ℕ) (N : ℕ+) : Prop where
  chart2 : transferCost 1 (size (g + 1 + endpointCutWeight (g + 1) 5)) = N
  rank : g + 1 ≤ a
  level : L = a + (g + 1 + endpointCutWeight (g + 1) 4)
  size_le : size (L + endpointCutWeight a 3) ≤ Z
  count : ∀ q s, q + s ≤ g → (q + 1) * (s + s + size (endpointCutWeight g 2) * (g + 2) ^ (2 * g + 3)) ≤ 2 ^ β
  frame : 2 ^ (g + 1 + endpointCutWeight (g + 1) 4 + endpointCutWeight (g + 1) 2) ≤ β
  family : ∀ s n x, s ≤ g → n ≤ g → x ≤ (g + 2) ^ (2 * g + 3) → s + x ^ n ≤ a ∧ s + s ^ n ≤ a
  slope : (j + 1) * size (g + 1 + endpointCutWeight (g + 1) 3) ≤ 2 ^ β
  logBound10 : ∀ n ≤ g, 2 * Real.log ((N ^ (n + 1) * transferCost N (size (L + endpointCutWeight a 5)) : ℕ+) : ℕ) +
    (1 + 2 * Real.log (transferCost N (size (g + 1 + endpointCutWeight (g + 1) 5)) : ℕ)) ≤ C

theorem bound_of_cut_parameters (hPL : ProductFormulaProperties) (hTraceSelection2 : DualBasisAndAlgebraicRelations) (hGermBasic2 : GermBasicProperties) (hLP : VarietyPointLocalRealization) (hAtlasValuation : AtlasValuationProperties)
    (hSR : SizedMembershipOfGenerators) (hCe : BoundedAlgebraicElementCount) (hSpecH : CoordinateDerivativeSetBounds) (hBC : ValuationCoverPlaceTransfer) (hStageStep3 : LogJacobianWitnessTransfer)
    (hParamHeight : ParameterHeightFromSections) {e : ℕ → ℕ → ℕ → ℕ} {err : ℕ → ℕ → ℕ → ℝ → ℝ} (hLogJacobianBound : GermLogJacobianPlaceSumBound e err) (β : ℕ → ℕ → ℕ)
    (Z B : ℕ → ℕ) (hN : ∀ g j, ∃ a L N, ChartTransferBounds g j (β g j) (Z g) (B g) a L N) :
    ParameterizedAtlasPlaceBound (fun g j d => e g (β g j) d + Z g) fun g j d L => err g (β g j) d L + (d * B g : ℕ) := by
  intro g j₀ k _ _ V q s 𝒜 K A φ κ a m σ h𝒜 hK hφ hκ hA hm hσ ha F _ _ _ P hP
  classical
  beta_reduce
  obtain ⟨a₂, L₂, N₁, hn⟩ := hN g j₀
  generalize β g j₀ = β₀ at hn ⊢
  generalize Z g = Z₀ at hn ⊢
  generalize B g = B₀ at hn ⊢
  obtain ⟨L₁, hLBound2⟩ : ∃ L₁, L₁ = g + 1 + endpointCutWeight (g + 1) 4 := ⟨_, rfl⟩
  by_cases hx : Exceptional2 (e g β₀ (finrank ℚ F) + Z₀) (P.value2 ∘ 𝒜.τ)
  · exact Or.inl hx
  right
  intro c T D h hc hD
  have hqs : q + s ≤ g := h𝒜.1
  have hdim : V.dim ≤ s := by
    simpa using Fintype.card_le_of_injective _ 𝒜.independent.injective.of_comp
  have c1 := endpointCutWeight_pos (g + 1) 1
  have hWeightLe4 : 2 * endpointCutWeight (g + 1) 1 ≤ endpointCutWeight (g + 1) 2 := two_mul_endpointCutWeight_le_succ (g + 1) 1
  have hDiffThree : 2 * endpointCutWeight (g + 1) 2 ≤ endpointCutWeight (g + 1) 3 := two_mul_endpointCutWeight_le_succ (g + 1) 2
  have hThirtyFour : 2 * endpointCutWeight (g + 1) 3 ≤ endpointCutWeight (g + 1) 4 := two_mul_endpointCutWeight_le_succ (g + 1) 3
  have hrank := hn.rank
  have hRank5 := endpointCutWeight_mono_left 3 hrank
  have hL2 := hn.level
  have hSizeLe6 : g ≤ size (g + 1) := (Nat.le_succ g).trans (le_size _)
  obtain ⟨hDegTau, shiftDerivation, hDual10⟩ := hTraceSelection2 k V 𝒜.τ 𝒜.independent
  have hτ := is_transcendence_basis_of_alg_of_size 𝒜.independent hDegTau
  obtain ⟨z, hValNe, hAnalyticAux, hAnalytic12, hPoint10⟩ := hLP k V F P
  have hTMem4 : ∀ i j, 𝒜.t i j ∈ z.A := fun i j =>
    (hAnalyticAux _).2 (((𝒜.embedCoordVars i) _).2 (Algebra.subset_adjoin ⟨j, rfl⟩) P.pt (hP i))
  let 𝒢 : Germ F := germOfAtlas 𝒜 shiftDerivation hDual10 hτ z hAnalytic12 hPoint10 fun i => hTMem4 0 (𝒜.base i)
  have hVal2 : z.val ∘ 𝒢.T = P.value2 ∘ 𝒜.τ := by
    rw [hValNe]
    rfl
  have hNotExceptional6 : ¬ Exceptional2 Z₀ (z.val ∘ 𝒢.T) := fun h' =>
    hx (exceptional_mono (by omega) (hVal2 ▸ h'))
  have hNotSpecial : ¬ Exceptional2 (e g β₀ (finrank ℚ F)) (z.val ∘ 𝒢.T) := fun h' =>
    hx (exceptional_mono (by omega) (hVal2 ▸ h'))
  have hStageBound : ∀ a' L k', V.dim ≤ a' → a' ≤ L → L + endpointCutWeight a' k' ≤ L₂ + endpointCutWeight a₂ 3 → 𝒢.Admissible4 a' 2 L k' := by
    intro a' L k' h1 h2 h3
    exact ⟨h1, h2, le_rfl, fun H hH hs h0 => hNotExceptional6 ⟨H, hH,
      ⟨(bounded_of_small_two hs).1.trans ((size_mono10 h3).trans hn.size_le), (bounded_of_small_two hs).2.trans
        (Nat.pow_le_pow_right two_pos ((size_mono10 h3).trans hn.size_le))⟩, h0⟩⟩
  have hRBound : ∀ k', k' ≤ 4 → 𝒢.Admissible4 (g + 1) 2 (g + 1) k' := fun k' hk' =>
    hStageBound _ _ _ (by omega) le_rfl (by have := endpointCutWeight_mono_right (g + 1) hk'; omega)
  have hR1 : 𝒢.Admissible4 (g + 1) 2 L₁ 3 := hStageBound _ _ _ (by omega) (by omega) (by omega)
  have hSqBound : 𝒢.Admissible4 a₂ 2 L₂ 3 :=
    hStageBound _ _ _ (by omega) (by omega) (by omega)
  have hAtomCount2 : ∀ f, AlgOfSize2 g 𝒜.τ f → Sized2 2 (g + 1) 𝒢.T f := by
    rintro f ⟨H, hH, hb, h0⟩
    exact ⟨H, hH, small_two_of_bounded2 hSizeLe6 hb, h0⟩
  have hTWeighted : ∀ i j, 𝒢.weightedSimplex 2 (g + 1) (𝒜.t i j) := fun i j => ⟨hTMem4 i j, hAtomCount2 _ (h𝒜.2 i j)⟩
  have hreg : ∀ f, AlgOfSize2 g 𝒜.τ f → 𝒢.weightedSimplex 2 (g + 1) f := fun f hf =>
    hSR F (Fin s) 𝒢 (g + 1) 2 (g + 1) (𝒜.t 0) (hRBound 3 (by norm_num)) (hTWeighted 0) 𝒜.adjoinTop f (hAtomCount2 f hf)
  have hPolyBound4 := fun L => (hGermBasic2 F 𝒢 (g + 1) 2 L).2.2.2.1
  have hs1 : 𝒢.s ≤ g + 1 := show V.dim ≤ g + 1 by omega
  have hDivEq2 : ∀ x y : V.K, 𝒢.weightedSimplex 2 (g + 1) x → 𝒢.weightedSimplex 2 (g + 1) y → y ≠ 0 →
      𝒢.weightedSimplex 2 (g + 2 + endpointCutWeight (g + 1) 1) (x / y) ∧ z.val (x / y) = z.val x / z.val y ∧ z.val y ≠ 0 := by
    intro x y hx' hy hy0
    obtain ⟨hNonzero, hyi⟩ := (hGermBasic2 F 𝒢 (g + 1) 2 (g + 1)).2.2.2.2.1 y (hRBound 0 (by norm_num)) hy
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
  have hMulLe38 : ∀ x y : V.K, 𝒢.weightedSimplex 2 (g + 2 + endpointCutWeight (g + 1) 1) x → 𝒢.weightedSimplex 2 (g + 1) y →
      𝒢.weightedSimplex 2 (g + 2 + endpointCutWeight (g + 1) 1 + endpointCutWeight (g + 1) 1) (x * y) ∧ z.val (x * y) = z.val x * z.val y := by
    intro x y hx' hy
    have hy2 : 𝒢.weightedSimplex 2 (g + 2 + endpointCutWeight (g + 1) 1) y := 𝒢.weightedSimplex_mono2 (by norm_num) le_rfl (by omega) hy
    exact ⟨weightedSimplex_mul 𝒢 (hPolyBound4 _) (by omega) (by omega) (by omega) le_rfl hx' hy2, mem_and_val_mul z hx'.1 hy.1⟩
  have hBase4 : ∀ i j, 𝒢.weightedSimplex 2 L₁ (1 + 𝒜.t i j : V.K) := by
    intro i j
    have hS := ArithmeticCore.UniformSelection.PolyNorms.small_poly_closure2
    have h1 := (hPolyBound4 (g + 1)) (Fin 1) ![𝒜.t i j] (C 1 + X 0) hs1 (by omega) le_rfl
      (by rw [Fintype.card_fin]; exact Nat.one_le_two_pow) (fun l => by fin_cases l; exact hTWeighted i j)
      (small_size_of_small_two (by norm_num) _ ((hS (Fin 1) 2 1 1 _ _ le_rfl).2.2.1
        (small_C le_rfl 1 (by norm_num)) (small_X2 (by norm_num) 0)))
    simp only [map_add, map_one, aeval_X] at h1
    exact 𝒢.weightedSimplex_mono2 (by norm_num) le_rfl (by omega) h1
  have hDerivSpec := hAtlasValuation k V q s 𝒜 shiftDerivation hDual10
  have hbc := hBC F 𝒢 (g + 1) (g + 1) (q + 1) s 𝒜.t (hRBound 1 (by norm_num)) (by omega)
    (fun i j => ⟨𝒜.ne_zero i j, hTWeighted i j⟩) hDerivSpec.1
  rw [hn.chart2] at hbc
  have hb1 : ∀ (w : IndexSet F) (N : ℕ+), 1 ≤ w.bound N := fun w N => ((hPL F).2.1 w N 1).1
  have hLocal3 : ∀ (w : IndexSet F) j, w.norm (z.val (𝒜.t (c w) j)) ≤ w.bound N₁ := by
    intro w j
    obtain ⟨i, hi⟩ := hbc w
    have hi' : ∀ j, w.norm (P.value2 (𝒜.t i j)) ≤ w.bound N₁ := by
      intro j
      rw [← hValNe]
      exact hi j
    rw [hValNe]
    exact (hc w).2 i (hP i) _ (hb1 w _) hi' j
  have hAlgIndep3 : AlgebraicIndependent ℚ fun l : Fin V.dim => σ l.succ / σ 0 :=
    hA.2.2.2.restrictScalars (algebraMap ℚ k).injective
  have hBoundAux5 := hParamHeight F 𝒢 (g + 1) (g + 1) (q + 1) s m 𝒜.t a σ (hRBound 3 (by norm_num)) (by omega) hA.1 (by omega)
    (fun i j => hTWeighted i j) (fun i => ⟨ne_zero_of_is_equation_on_nonempty ⟨P.pt, hP i⟩ (ha i).1, hreg _ (ha i).2⟩)
    (fun l => hreg _ (hσ l)) hA.2.1 hAlgIndep3
    (fun i O hO l => (hDerivSpec.2 i ⟨P.pt, hP i⟩).2 A m (a i) (σ l) (ha i).1 (hA.2.2.1 l) O hO) c N₁ hLocal3
  have hInvariant3 := hCe V.K V.dim g 𝒜.τ (by omega) 𝒜.independent
  have hFrameEstimate : ∀ i f, AlgOfSize2 g 𝒜.τ f → (coordinateDerivativeSet (⇑shiftDerivation) (𝒜.t i) f).Finite ∧
      (coordinateDerivativeSet (⇑shiftDerivation) (𝒜.t i) f).ncard ≤ (g + 2) ^ (2 * g + 3) ∧
      ∀ u ∈ coordinateDerivativeSet (⇑shiftDerivation) (𝒜.t i) f, 𝒢.weightedSimplex 2 L₁ u := fun i f hf =>
    hLBound2 ▸ hSpecH F 𝒢 (g + 1) 2 (g + 1) s (𝒜.t i) f (hRBound 4 le_rfl) (by omega) (hTWeighted i) (hreg f hf)
  let fs : Fin (q + 1) → V.K → Finset V.K := fun i f =>
    if hf : (coordinateDerivativeSet (⇑shiftDerivation) (𝒜.t i) f).Finite then hf.toFinset else ∅
  let Φ : Finset V.K := Finset.univ.biUnion fun i =>
    (Finset.univ.image (𝒜.t i) ∪ Finset.univ.image fun j => 1 + 𝒜.t i j) ∪ hInvariant3.1.toFinset.biUnion (fs i)
  have hClosed14 : ∀ i f, AlgOfSize2 g 𝒜.τ f → ∀ u ∈ coordinateDerivativeSet (⇑shiftDerivation) (𝒜.t i) f, u ∈ Φ := by
    intro i f hf u hu
    refine Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨f, hInvariant3.1.mem_toFinset.2 hf, ?_⟩)⟩
    simp only [fs, (hFrameEstimate i f hf).1, ↓reduceDIte, Set.Finite.mem_toFinset]
    exact hu
  have hMemPhi : ∀ i j, 𝒜.t i j ∈ Φ := fun i j => Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))⟩
  have hMem17 : ∀ i j, 1 + 𝒜.t i j ∈ Φ := fun i j => Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
    Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem (fun j => 1 + 𝒜.t i j) (Finset.mem_univ j)))⟩
  have hSimplex4 : ∀ u ∈ Φ, 𝒢.weightedSimplex 2 L₁ u := by
    intro u hu
    obtain ⟨i, -, hu⟩ := Finset.mem_biUnion.1 hu
    rcases Finset.mem_union.1 hu with hu | hu
    · rcases Finset.mem_union.1 hu with hu | hu
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hu
        exact 𝒢.weightedSimplex_mono2 (by norm_num) le_rfl (by omega) (hTWeighted i j)
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hu
        exact hBase4 i j
    · obtain ⟨f, hf, hu⟩ := Finset.mem_biUnion.1 hu
      have hf' : AlgOfSize2 g 𝒜.τ f := hInvariant3.1.mem_toFinset.1 hf
      simp only [fs, (hFrameEstimate i f hf').1, ↓reduceDIte, Set.Finite.mem_toFinset] at hu
      exact (hFrameEstimate i f hf').2.2 u hu
  have hCardLe24 : Φ.card ≤ 2 ^ β₀ := by
    refine le_trans ?_ (hn.count q s hqs)
    refine Finset.card_biUnion_le.trans ?_
    have hSlice : ∀ i ∈ (Finset.univ : Finset (Fin (q + 1))),
        ((Finset.univ.image (𝒜.t i) ∪ Finset.univ.image fun j => 1 + 𝒜.t i j) ∪
          hInvariant3.1.toFinset.biUnion (fs i)).card ≤ s + s + size (endpointCutWeight g 2) * (g + 2) ^ (2 * g + 3) := by
      intro i _
      refine (Finset.card_union_le _ _).trans
        (add_le_add ((Finset.card_union_le _ _).trans (add_le_add ?_ ?_)) ?_)
      · exact Finset.card_image_le.trans (by simp)
      · exact Finset.card_image_le.trans (by simp)
      · refine Finset.card_biUnion_le.trans ?_
        refine (Finset.sum_le_card_nsmul _ _ ((g + 2) ^ (2 * g + 3)) fun f hf => ?_).trans ?_
        · have hf' : AlgOfSize2 g 𝒜.τ f := hInvariant3.1.mem_toFinset.1 hf
          simp only [fs, (hFrameEstimate i f hf').1, ↓reduceDIte]
          rw [← Set.ncard_eq_toFinset_card _ (hFrameEstimate i f hf').1]
          exact (hFrameEstimate i f hf').2.1
        · rw [smul_eq_mul, ← Set.ncard_eq_toFinset_card _ hInvariant3.1]
          exact Nat.mul_le_mul_right _ hInvariant3.2
    refine (Finset.sum_le_card_nsmul _ _ _ hSlice).trans ?_
    rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rcases hLogJacobianBound F 𝒢 g (g + 1) L₁ β₀ Φ (show V.dim ≤ g by omega) hR1
      (by rw [hLBound2]; exact hn.frame) hCardLe24 hSimplex4 with hex | hgf
  · exact absurd hex hNotSpecial
  rw [← hValNe]
  have hPhiNonneg : φ ≠ 0 := by
    rintro rfl
    exact hK.1 (zero_smul _ _)
  have hKappaPos : ∀ i, κ i ≠ 0 := fun i => ne_zero_of_is_equation_on_nonempty ⟨P.pt, hP i⟩ (hκ i).1
  have hhNonneg2 : ∀ w : T, h w ≠ 0 := fun w => ne_zero_of_is_equation_on_nonempty ⟨P.pt, hP _⟩ (hD w).2.1
  have hEvalNeZero3 : ∀ f : V.K, AlgOfSize2 g 𝒜.τ f → f ≠ 0 → z.val f ≠ 0 := fun f hf hfNeZero2 =>
    ((hGermBasic2 F 𝒢 (g + 1) 2 (g + 1)).2.2.2.2.1 f (hRBound 0 (by norm_num)) (hreg f hf)).1 hfNeZero2
  obtain ⟨hfin, hSumAux14⟩ := place_jacobian_defect_support_and_finsum hPL (fun i => z.val (κ i)) (fun i => hEvalNeZero3 _ (hκ i).2 (hKappaPos i))
    (z.val φ) (hEvalNeZero3 _ hφ hPhiNonneg) c T (fun w => z.val (h w)) (fun w => hEvalNeZero3 _ (hD w).2.2 (hhNonneg2 w))
  have hFrameCond := fun (n' : ℕ) (hn' : n' ≤ (g + 2) ^ (2 * g + 3)) =>
    hn.family s V.dim n' (show s ≤ g by omega) (show V.dim ≤ g by omega) hn'
  have key := hgf (N₁ ^ (𝒢.s + 1) * transferCost N₁ (size (L₂ + endpointCutWeight a₂ 5)))
    (placeJacobianDefect (fun i => z.val (κ i)) (z.val φ) c T fun w => z.val (h w))
    hfin (fun w => by
      obtain ⟨hq, hqv, -⟩ := hDivEq2 (κ (c w)) φ (hreg _ (hκ _).2) (hreg _ hφ) hPhiNonneg
      by_cases hw : w ∈ T
      · obtain ⟨hb, hbv⟩ := hMulLe38 _ (h ⟨w, hw⟩) hq (hreg _ (hD ⟨w, hw⟩).2.2)
        have hfr := ((hDerivSpec.2 (c w) ⟨P.pt, hP _⟩).1 K φ (κ (c w)) hK (hκ _).1).2 (D ⟨w, hw⟩) (h ⟨w, hw⟩)
          (hD ⟨w, hw⟩).1 (hD ⟨w, hw⟩).2.1
        have hF := hFrameEstimate (c w) (h ⟨w, hw⟩) (hD ⟨w, hw⟩).2.2
        have hStage10 := (hStageStep3 F 𝒢 a₂ L₂ s (𝒜.t (c w)) (κ (c w) / φ * h ⟨w, hw⟩ : V.K) w
          N₁ hSqBound (fun j => 𝒢.weightedSimplex_mono2 (by norm_num) le_rfl (by omega) (hTWeighted _ j))
          (𝒢.weightedSimplex_mono2 (by norm_num) le_rfl (by omega) hb) (hLocal3 w)).1 _ hF.1 (hFrameCond _ hF.2.1).1
          (fun u hu => 𝒢.weightedSimplex_mono2 (by norm_num) le_rfl (by omega) (hF.2.2 u hu)) hfr
        have hValLe7 : placeJacobianDefect (fun i => z.val (κ i)) (z.val φ) c T (fun w => z.val (h w)) w =
            -Real.log (w.norm (z.val (κ (c w) / φ * h ⟨w, hw⟩))) - w.logNorm2 := by
          simp only [placeJacobianDefect, hw, ↓reduceDIte, ↓reduceIte, hbv, hqv]
        rw [hValLe7]
        exact place_condition_mono_of_subset (fun u hu => hClosed14 _ _ (hD ⟨w, hw⟩).2.2 u hu) hStage10
      · have hStage10 := (hStageStep3 F 𝒢 a₂ L₂ s (𝒜.t (c w)) (κ (c w) / φ : V.K) w
          N₁ hSqBound (fun j => 𝒢.weightedSimplex_mono2 (by norm_num) le_rfl (by omega) (hTWeighted _ j))
          (𝒢.weightedSimplex_mono2 (by norm_num) le_rfl (by omega) hq) (hLocal3 w)).2 (hFrameCond 0 (Nat.zero_le _)).2
          ((hDerivSpec.2 (c w) ⟨P.pt, hP _⟩).1 K φ (κ (c w)) hK (hκ _).1).1
        have hValLe7 : placeJacobianDefect (fun i => z.val (κ i)) (z.val φ) c T (fun w => z.val (h w)) w =
            -Real.log (w.norm (z.val (κ (c w) / φ))) := by
          simp only [placeJacobianDefect, hw, ↓reduceDIte, ↓reduceIte, hqv, mul_one, sub_zero]
        rw [hValLe7]
        refine place_condition_mono_of_subset (fun u hu => ?_) hStage10
        rcases hu with ⟨j, rfl⟩ | ⟨j, rfl⟩
        · exact hMemPhi _ j
        · exact hMem17 _ j)
  have hHNonneg : 0 ≤ ∑ i, logHeight₁ (z.val (𝒢.T i)) := Finset.sum_nonneg fun i _ => zero_le_logHeight₁ _
  have hC := hn.logBound10 𝒢.s (show V.dim ≤ g by omega)
  have hS := size_pos (g + 1 + endpointCutWeight (g + 1) 3)
  have hSB := hn.slope
  generalize size (g + 1 + endpointCutWeight (g + 1) 3) = S at hBoundAux5 hS hSB
  generalize transferCost N₁ (size (g + 1 + endpointCutWeight (g + 1) 5)) = N₃ at hBoundAux5 hC
  generalize N₁ ^ (𝒢.s + 1) * transferCost N₁ (size (L₂ + endpointCutWeight a₂ 5)) = N₂ at key hC
  have hLogNonneg61 : 0 ≤ 1 + 2 * Real.log ((N₃ : ℕ) : ℝ) := by positivity
  rw [Nat.cast_mul]
  exact weighted_sum_le_of_height_bound hSumAux14 key hBoundAux5 hHNonneg (by exact_mod_cast hS) (by exact_mod_cast hSB) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    hC hLogNonneg61

end ArithmeticCore.V.AtlasAssembly.AtlasFrameTransferAssembly
