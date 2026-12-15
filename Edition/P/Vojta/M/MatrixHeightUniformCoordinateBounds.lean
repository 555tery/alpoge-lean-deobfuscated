/- Reading edition
Bounds the height of minor determinants of solution matrices by an ε multiple of block
heights plus a discriminant term, first bounding place log sums of Jacobian determinants
over a model, then deducing uniform coordinate bounds.
-/

module
public import P.Vojta.E.EulerIdentityForMissingBlocks
public import P.Vojta.M.ModelsFromMinimalPrimes
public import P.Vojta.S.SmallPolynomialsAndSpecializationCover
public import P.Vojta.G.GenericModelSpecializationByDenominators
public import P.Vojta.T.TupleHeightFromNormalizedBlocks
public import P.Vojta.P.PlaceSpecializationRelation
public import P.Vojta.N.NormalizedBoundsFromFrameEstimates
public import P.Vojta.B.BlockScalingAndNormalization
public import P.Vojta.L.LeadingSystemHeightEstimate

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.MatrixHeightBoundExists
open HeightFunctions StatementData NumberField Height MvPolynomial Module ArithmeticCore.V.CenteredGaussianCombinations

def rhs (S : System) {F : Type} [Field F] [NumberField F] (ε C : ℝ) (x : S.σ ⊕ S.ν → F) : ℝ :=
  ∑ s, blockLogHeight S.β x (S.β (.inl s)) + ε * ∑ b, blockLogHeight S.β x b + (Real.log |(discr F : ℝ)| + C)

def UniformCoordinateBounds (S : System) (d : ℕ) (ε : ℝ) (e : ℕ) (C : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F),
    S.satisfiesStageHypotheses x v → S.Exceptional2 e x ∨ logHeight (S.restrictedTuple v) ≤ rhs S ε C x

variable {d : ℕ} (hLogJac2 : LogJacobianHeightBound3 {d} fun C L => L + C)
include hLogJac2

open Frames2 in
theorem place_log_sum_le_eps_height (S : System) (lead : S.B → S.σ) (M : S.ImportedModel lead) {ε : ℝ} (hε : 0 < ε) :
    ∃ (G : Finset M.P.K) (C : ℝ), ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F) (z : RationalPoint2 M.P.K F), S.satisfiesStageHypotheses x v →
        (∀ g ∈ G, g ∈ z.A) → (∀ q : ℚ, (q : M.P.K) ∈ z.A) → (∀ l, ∃ h : M.X l ∈ z.A, z.φ ⟨_, h⟩ = x l) →
        ∀ (a : InfinitePlace F → S.Frame) (b : FinitePlace F → S.Frame),
          (∀ w, S.frameLogJacobian lead x v (a w) ≠ 0 ∧ ∀ t, S.frameRatio2 lead x (a w) t ≠ 0) →
          (∀ w, S.frameLogJacobian lead x v (b w) ≠ 0 ∧ ∀ t, S.frameRatio2 lead x (b w) t ≠ 0) →
          placeLogSum (S.frameLogJacobian lead x v) (S.frameRatio2 lead x) a b ≤
            ε * logHeight (fun i => z.val (M.P.x i)) + (Real.log |(discr F : ℝ)| + C) := by
  classical
  obtain ⟨G₀, hG₀⟩ := hLogJac2 M.P
    {k : S.Frame // (∀ i, coordinateTuple M k i ≠ 0) ∧ M.P.logJacobian2 (coordinateTuple M k) ≠ 0} (fun k => coordinateTuple M k.1)
    (fun k => k.2.1) (fun k => k.2.2) ε hε
  obtain ⟨C, hC⟩ := hG₀ d rfl
  refine ⟨G₀ ∪ Finset.univ.image (fun l => (M.X l)⁻¹) ∪
    Finset.univ.image (fun p : Fin M.P.n × (S.σ ⊕ S.ν) => M.P.shiftDerivation p.1 (M.X p.2)) ∪
    Finset.univ.image (fun p : S.Frame × Fin M.P.n => (coordinateTuple M p.1 p.2)⁻¹), C, ?_⟩
  intro F _ _ hd x v z hx hG hq hX a b ha hb
  have hXSpec : ∀ l, HasComplexValue z (M.X l) (x l) := hX
  have hinv : ∀ l, (M.X l)⁻¹ ∈ z.A := fun l => hG _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ l)))))
  have hPMem : ∀ j l, M.P.shiftDerivation j (M.X l) ∈ z.A := fun j l => hG _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem
      (fun p : Fin M.P.n × (S.σ ⊕ S.ν) => M.P.shiftDerivation p.1 (M.X p.2)) (Finset.mem_univ (j, l)))))
  have hUinv : ∀ k i, (coordinateTuple M k i)⁻¹ ∈ z.A := fun k i => hG _ (Finset.mem_union_right _
    (Finset.mem_image_of_mem (fun p : S.Frame × Fin M.P.n => (coordinateTuple M p.1 p.2)⁻¹) (Finset.mem_univ (k, i))))
  have hPartialEval : ∀ j l, HasComplexValue z (M.P.shiftDerivation j (M.X l)) (v (M.free j).1 l) := by
    intro j
    have hw : (fun l => z.φ ⟨_, hPMem j l⟩) = v (M.free j).1 := by
      refine tangent_vector_eq_of_pderiv_eq_zero S hx _ _ (fun t => ?_) (fun i => ?_)
      · have e := M.dual j t
        by_cases h : (M.free j).1 = t
        · rw [if_pos h] at e
          have e' : (⟨_, hPMem j (.inl t)⟩ : z.A) = 1 := Subtype.ext e
          simp only [e', map_one, if_pos h]
        · rw [if_neg h] at e
          have e' : (⟨_, hPMem j (.inl t)⟩ : z.A) = 0 := Subtype.ext e
          simp only [e', map_zero, if_neg h]
      · have hWitness := HasComplexValue.sum2 Finset.univ fun l =>
          (HasComplexValue.aeval hXSpec (pderiv l (S.ρ i))).mul (HasComplexValue.of_finite_step_set (z := z) ⟨_, hPMem j l⟩)
        rw [← derivation_aeval_eq_sum_pderiv6, M.zero i, map_zero] at hWitness
        rw [← hWitness.projector_eq_zero_of_radius_lt]
        exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    exact fun l => ⟨hPMem j l, congrFun hw l⟩
  have hU : ∀ k i, HasComplexValue z (coordinateTuple M k i) (S.frameRatio2 lead x k (M.free i)) := by
    intro k i
    simp only [coordinateTuple, System.frameRatio2, div_eq_mul_inv]
    exact ((hXSpec _).mul ((hXSpec _).inv2 (hinv _))).add (HasComplexValue.natCast _)
  have hLeadSpec : ∀ k, HasComplexValue z (M.P.logJacobian2 (coordinateTuple M k)) (S.frameLogJacobian lead x v k) := by
    intro k
    have h := HasComplexValue.det (z := z) (M := Matrix.of fun i j => M.P.shiftDerivation j (coordinateTuple M k i) / coordinateTuple M k i)
      fun i j => log_deriv_quotient_add_nat (M.P.shiftDerivation j) (k.2.2 (M.free i) : ℕ) (hXSpec _) (hXSpec _) (hinv _) (hPartialEval j _)
        (hPartialEval j _) (hUinv k i)
    refine h.congr_value ?_
    rw [System.frameLogJacobian, ← Matrix.det_submatrix_equiv_self M.free, ← Matrix.det_transpose]
    rfl
  have hNonzeroImp : ∀ k, (S.frameLogJacobian lead x v k ≠ 0 ∧ ∀ t, S.frameRatio2 lead x k t ≠ 0) →
      (∀ i, coordinateTuple M k i ≠ 0) ∧ M.P.logJacobian2 (coordinateTuple M k) ≠ 0 := by
    rintro k ⟨hj, hu⟩
    refine ⟨fun i h0 => hu (M.free i) ?_, fun h0 => hj ?_⟩
    · have h := hU k i
      rw [h0] at h
      exact h.projector_eq_zero_of_radius_lt
    · have h := hLeadSpec k
      rw [h0] at h
      exact h.projector_eq_zero_of_radius_lt
  have key := hC F hd z (fun g hg => hG g (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ hg)))) hq (fun w => ⟨a w, hNonzeroImp _ (ha w)⟩) (fun w => ⟨b w, hNonzeroImp _ (hb w)⟩)
  refine le_trans (le_of_eq ?_) key
  unfold placeLogSum
  refine congrArg₂ HAdd.hAdd ?_ ?_
  · exact Finset.sum_congr rfl fun w _ => by dsimp only; rw [(hLeadSpec (a w)).val_eq_measure]
  · refine finsum_congr fun w => ?_
    dsimp only
    have hiff : (∃ t, w (S.frameRatio2 lead x (b w) t) ≠ 1) ↔ ∃ i, w (z.val (coordinateTuple M (b w) i)) ≠ 1 := by
      have hWitness : ∀ i, z.val (coordinateTuple M (b w) i) = S.frameRatio2 lead x (b w) (M.free i) := fun i => (hU (b w) i).val_eq_measure
      simp only [hWitness]
      exact ⟨fun ⟨t, h⟩ => ⟨M.free.symm t, by simpa using h⟩, fun ⟨i, h⟩ => ⟨_, h⟩⟩
    rw [(hLeadSpec (b w)).val_eq_measure]
    by_cases h : ∃ t, w (S.frameRatio2 lead x (b w) t) ≠ 1
    · rw [if_pos h, if_pos (hiff.1 h)]
    · rw [if_neg h, if_neg (mt hiff.2 h)]

theorem uniform_bounds_of_compatible_lead (S : System) (lead : S.B → S.σ) (hl : S.IsCompatibleLead lead) {ε : ℝ} (hε : 0 < ε) :
    ∃ (e : ℕ) (C : ℝ), ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F), S.satisfiesStageHypotheses x v → S.isNormalized lead x →
        S.Exceptional2 e x ∨ logHeight (S.restrictedTuple v) ≤ rhs S ε C x := by
  obtain ⟨k, M, hcov⟩ := specialization_cover_from_models_holds finite_generic_realizations2 exit S lead hl
  choose G coeffs15 hCf using fun j => place_log_sum_le_eps_height hLogJac2 S lead (M j) hε
  obtain ⟨e, H, hH, hCover, hPoint⟩ := hcov G
  obtain ⟨c, hc⟩ := leading_system_bound_holds S lead hl
  refine ⟨e, ∑ j, |coeffs15 j| + c * d, ?_⟩
  intro F _ _ hd x v hyp hn
  by_cases hx : aeval (x ∘ Sum.inl) H = 0
  · exact Or.inl ⟨H, hH, hCover, hx⟩
  right
  obtain ⟨j, z, hzSpec, hzSecond, hzx⟩ := hPoint F x v hyp hn hx
  obtain ⟨a, b, ha, hb, hab⟩ := hc F x v hyp hn
  have hfr := hCf j F hd x v z hyp hzSpec hzSecond hzx a b ha hb
  have hValEq : ∀ (y : (M j).P.K) (h : y ∈ z.A), z.val y = z.φ ⟨y, h⟩ := fun y h => dif_pos h
  have hValOne : z.val 1 = 1 := by
    rw [hValEq 1 z.A.one_mem]
    exact map_one z.φ
  have hy : logHeight (fun i => z.val ((M j).P.x i)) ≤ ∑ b, blockLogHeight S.β x b := by
    refine tuple_height_le_sum_block_heights (S.σ ⊕ S.ν) S.B F S.β x (M j).P.M _ ?_ ?_ ?_
    · simp only [(M j).P.x_zero, hValOne]
    · intro i
      rcases (M j).hXOneOrVar i with h | ⟨l, h⟩
      · left
        simp only [h, hValOne]
      · right
        obtain ⟨hl', hφ⟩ := hzx l
        exact ⟨l, by simp only [h, hValEq _ hl', hφ]⟩
    · intro l hxl
      by_cases hs : ∃ s, S.β (.inl s) = S.β l
      · obtain ⟨s, hs⟩ := hs
        exact ⟨.inl (lead (S.β (.inl s))), (hl s).trans hs, hn.2 s⟩
      · push_neg at hs
        exact absurd (coordinate_zero_of_missing_block S F x v hyp l hs) hxl
  have h1 : coeffs15 j ≤ ∑ i, |coeffs15 i| :=
    (le_abs_self _).trans (Finset.single_le_sum (fun i _ => abs_nonneg (coeffs15 i)) (Finset.mem_univ j))
  have h2 := mul_le_mul_of_nonneg_left hy hε.le
  rw [hd] at hab
  simp only [rhs]
  linarith

open BlockScaling in
theorem finite_bddAbove (S : System) {ε : ℝ} (hε : 0 < ε) : ∃ (e : ℕ) (C : ℝ), UniformCoordinateBounds S d ε e C := by
  by_cases hσ : IsEmpty S.σ
  ·
    refine ⟨0, 0, fun F _ _ _ x v _ => Or.inr ?_⟩
    have : Subsingleton {I : S.σ → S.σ ⊕ S.ν // S.β ∘ I = S.β ∘ Sum.inl} :=
      ⟨fun a b => Subtype.ext (funext fun s => (hσ.false s).elim)⟩
    rw [logHeight_eq_zero_of_subsingleton]
    simp only [rhs, Finset.univ_eq_empty, Finset.sum_empty, zero_add, add_zero]
    exact add_nonneg (mul_nonneg hε.le (Finset.sum_nonneg fun b _ => logHeight_nonneg _)) (log_abs_discr_nonneg36 F)
  obtain ⟨s₀⟩ := not_isEmpty_iff.mp hσ
  have key : ∀ b, ∃ s, (∃ t, S.β (.inl t) = b) → S.β (.inl s) = b := fun b => by
    by_cases h : ∃ t, S.β (.inl t) = b
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨s₀, fun h' => absurd h' h⟩
  choose lead hlead using key
  have hL : S.IsCompatibleLead lead := fun s => hlead _ ⟨s, rfl⟩
  obtain ⟨e, C, hB⟩ := uniform_bounds_of_compatible_lead hLogJac2 S lead hL hε
  refine ⟨max e 1, C, fun F _ _ hd x v hx => ?_⟩
  by_cases hz : ∃ s, x (.inl s) = 0
  · obtain ⟨s, hs⟩ := hz
    exact Or.inl ⟨X s, X_ne_zero s, small_X3 _ (le_max_right e 1) s, by simp [hs]⟩
  push Not at hz
  set c : S.B → F := fun b => (x (.inl (lead b)))⁻¹ with hcEq8
  have hc : ∀ b, c b ≠ 0 := fun b => inv_ne_zero (hz _)
  choose k hk using S.homogeneous
  have hPartialEval : ∀ i l, aeval (fun l => c (S.β l) * x l) (pderiv l (S.ρ i)) =
      (c (S.β l))⁻¹ * (blockPowerProduct c (k i) * aeval x (pderiv l (S.ρ i))) := fun i l =>
    (eq_inv_mul_iff_mul_eq₀ (hc _)).mpr (aeval_pderiv_block_scale (hk i) c x l)
  obtain ⟨h1, h2, h3, h4⟩ := hx
  have hScaledSol : S.satisfiesStageHypotheses (fun l => c (S.β l) * x l) (fun s l => c (S.β l) / c (S.β (.inl s)) * v s l) := by
    refine ⟨fun i => ?_, ?_, fun s t => ?_, fun s i => ?_⟩
    · rw [aeval_block_smul_of_weighted_homogeneous (hk i), h1, mul_zero]
    · have hM : (Matrix.of fun i j => aeval (fun l => c (S.β l) * x l) (pderiv (.inr j) (S.ρ i))) =
          Matrix.diagonal (fun i => blockPowerProduct c (k i)) * (Matrix.of fun i j => aeval x (pderiv (.inr j) (S.ρ i))) *
            Matrix.diagonal (fun j => (c (S.β (.inr j)))⁻¹) := by
        ext i j
        simp only [Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, hPartialEval]
        ring
      rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
      exact mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => block_power_product_ne_zero hc _) h2)
        (Finset.prod_ne_zero_iff.mpr fun j _ => inv_ne_zero (hc _))
    · beta_reduce
      rw [h3]
      split_ifs with h
      · subst h
        simp [hc]
      · simp
    · beta_reduce
      have hTermScale : ∀ l, c (S.β l) / c (S.β (.inl s)) * v s l * aeval (fun l => c (S.β l) * x l) (pderiv l (S.ρ i)) =
          ((c (S.β (.inl s)))⁻¹ * blockPowerProduct c (k i)) * (v s l * aeval x (pderiv l (S.ρ i))) := fun l => by
        rw [hPartialEval]
        have := hc (S.β l)
        field_simp
      rw [Finset.sum_congr rfl fun l _ => hTermScale l, ← Finset.mul_sum, h4, mul_zero]
  have hLeadScaled : S.isNormalized lead (fun l => c (S.β l) * x l) := by
    refine ⟨fun s => mul_ne_zero (hc _) (hz s), fun s => ?_⟩
    simp only [hL s, hcEq8]
    exact inv_mul_cancel₀ (hz _)
  rcases hB F hd _ _ hScaledSol hLeadScaled with hE | hle
  ·
    obtain ⟨H, hHMem, hHs, hHRest⟩ := hE
    refine Or.inl ⟨H, hHMem, small_mono8 (le_max_left e 1) hHs, ?_⟩
    obtain ⟨hHsLeft, hHsRight⟩ := hHs.1
    have hs := aeval_block_smul_of_weighted_homogeneous (β := S.β ∘ Sum.inl) hHsRight c (x ∘ Sum.inl)
    have hs' : aeval ((fun l => c (S.β l) * x l) ∘ Sum.inl) H = blockPowerProduct c hHsLeft * aeval (x ∘ Sum.inl) H := hs
    rw [hHRest] at hs'
    exact (mul_eq_zero.mp hs'.symm).resolve_left (block_power_product_ne_zero hc _)
  · right
    have hP : S.restrictedTuple (fun s l => c (S.β l) / c (S.β (.inl s)) * v s l) = S.restrictedTuple v := by
      funext I
      have hM : (Matrix.of fun s t => c (S.β (I.1 t)) / c (S.β (.inl s)) * v s (I.1 t)) =
          Matrix.diagonal (fun s => (c (S.β (.inl s)))⁻¹) * (Matrix.of fun s t => v s (I.1 t)) *
            Matrix.diagonal (fun t => c (S.β (.inl t))) := by
        ext s t
        have hI : S.β (I.1 t) = S.β (.inl t) := congrFun I.2 t
        simp only [Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, hI]
        ring
      simp only [System.restrictedTuple]
      rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal, mul_comm,
        ← mul_assoc, ← Finset.prod_mul_distrib]
      simp [hc]
    have hH : ∀ b, blockLogHeight S.β (fun l => c (S.β l) * x l) b = blockLogHeight S.β x b := fun b => by
      simp only [blockLogHeight]
      rw [show (fun l : {l // S.β l = b} => c (S.β l.1) * x l.1) = c b • fun l : {l // S.β l = b} => x l.1 from
        funext fun l => by simp [l.2]]
      exact logHeight_smul_eq_logHeight _ (hc b)
    have hR : rhs S ε C (fun l => c (S.β l) * x l) = rhs S ε C x := by
      simp only [rhs, hH]
    rw [← hP, ← hR]
    exact hle

end ArithmeticCore.V.MatrixHeightBoundExists
