/- Reading edition
Combines weight bounds and auxiliary polynomial satisfaction results using nested stage
sets and inclusion of earlier stage submodules in later prefixes.
-/

import P.ExplicitBounds.D.DiscreteRuleProofObligations
import P.CoordinateModels.R.ReindexingAndWeightFiltrations
import P.ExplicitBounds.W.WeightedSubmodulePowersAndConstraints

open scoped NNReal BigOperators
noncomputable section
namespace ArithBounds.DiscreteRules
open ArithmeticCore
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
open AuxiliaryTheory.CoordinateModels (LatticeExpression dimensionGain)

variable [Size2]

section ModularReduction
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]

private theorem rename_mem_unit_weight_iff {Q : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ι => n} {x : ℝ} :
    PrimeDefectBounds.embedBase (κ := κ) (φ := φ) (s := s) p n Q ∈ weightAtMost p (PrimeDefectBounds.defectDepth ι κ φ n s)
        _ 1 x ↔ Q ∈ weightAtMost p _ _ 1 x := by
  classical
  have h : ∀ l : ι, (fun _ : ι => n) l = PrimeDefectBounds.defectDepth ι κ φ n s (Sum.inl l) := fun _ => rfl
  refine ⟨fun hQ => mem_weightAtMost_iff.2 fun a ha => ?_, fun hQ => SevenSlotEmbedding.rename_mem_weightedSubmodule h (ω := 1) hQ⟩
  have inj : Function.Injective (PrimeDefectBounds.baseCoord (ι := ι) (κ := κ) (φ := φ) (s := s) n) :=
      fun v w e => by
    have e' := congrArg Subtype.val e
    have e1 : (Sum.inl v.1.1 : PrimeDefectBounds.PrimeDefects ι κ φ s) = Sum.inl w.1.1 := congrArg Prod.fst e'
    have e2 : (PrimeDefectBounds.baseCoord (κ := κ) (φ := φ) (s := s) n v).1.2 = (PrimeDefectBounds.baseCoord (κ := κ)
        (φ := φ) (s :=
        s) n w).1.2 :=
      congrArg Prod.snd e'
    exact Subtype.ext (Prod.ext (Sum.inl.inj e1) e2)
  have := mem_weightAtMost_iff.1 hQ (Finsupp.mapDomain (PrimeDefectBounds.baseCoord n) a) (by
    rw [PrimeDefectBounds.embedBase, support_rename_of_injective inj]
    exact Finset.mem_image_of_mem _ ha)
  exact (SevenSlotEmbedding.indexWeight_mapDomain_reindex h 1 a).symm.trans_le this

private theorem stage_indicatorWeight_mono {i j : Fin s} (h : j ≤ i) (l : PrimeDefectBounds.PrimeDefects ι κ φ s) : indicatorWeight2
    (PrimeDefectBounds.stageSlots κ j) l ≤ indicatorWeight2
    (PrimeDefectBounds.stageSlots κ i) l := by
  have sub : l ∈ PrimeDefectBounds.stageSlots (ι := ι) (φ := φ) κ j → l ∈ PrimeDefectBounds.stageSlots (ι := ι)
      (φ := φ) κ i := by
    simp only [PrimeDefectBounds.stageSlots, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases l with l | l | l | ⟨a, l⟩ | l
    exacts [id, id, id, fun h' => h'.trans h, id]
  unfold indicatorWeight2
  split_ifs with h1 h2
  exacts [le_rfl, absurd (sub h1) h2, zero_le_one, le_rfl]

private theorem stage_submodule_le_later_prefix {N : ℝ} {y : PrimeDefectBounds.PointBounds2 ι s
    (PrimeDefectBounds.tupleGridBound ι n s k) →
    PrimeDefectBounds.PrimeDefects ι κ φ s → ℤ}
    (x : ParameterTuple ι φ s k) (j : Fin s) {i : ℕ}
    (h : (j : ℕ) < i) : PrimeDefectBounds.satisfyingPolynomials p (PrimeDefectBounds.defectDepth ι κ φ n s) N y (stageExpression κ n x j)
        ≤ PrimeDefectBounds.satisfyingPolynomials p (PrimeDefectBounds.defectDepth ι κ φ n s) N y
        (prefixExpression κ n x i) := by
  induction i, h using Nat.le_induction with
  | base =>
    rw [prefixExpression, dif_pos j.2, PrimeDefectBounds.satisfyingPolynomials_inf]
    exact le_sup_right
  | succ i _ ih =>
    rw [prefixExpression]
    split_ifs
    · rw [PrimeDefectBounds.satisfyingPolynomials_inf]
      exact le_sup_of_le_left ih
    · exact ih
end ModularReduction


theorem stage_product_satisfaction_reduction : stageProductSatisfactionReduction := by
  intro h1f hGeneralEstimate hRhoSpec hYEstimate hPiEstimate hCopyEstimate ι κ φ _ _ _ n s k c1 c2 hConstThree
      slotLabels widthFactor hLocalBound z ρ u g τ γ x p _ N y' hA hρ
      hu _ hN _ hy
  have hLocalLe := hLocalBound.le
  have hk : 1 ≤ k := by omega
  have hk' : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have hθ := PrimeDefectBounds.baseMargin_pos (s := s) hk
  have hThreeLe : 3 ≤ PrimeDefectBounds.baseMargin k s * N := hLocalBound.theta.trans (mul_le_mul_of_nonneg_left hN hθ.le)
  have hNPos : 0 < N := (mul_pos_iff_of_pos_left hθ).1 (by linarith)
  have hq : PrimeDefectBounds.degreeFactor k = k * k + k := by rw [PrimeDefectBounds.degreeFactor]; ring
  have hkLeSq : (k : ℝ) ≤ k * k := le_mul_of_one_le_left (by linarith) hk'
  obtain ⟨hRhoFirst, hRhoSecond⟩ := hRhoSpec ι κ φ n s k ρ u p slotLabels hρ hu
  obtain ⟨r, hr⟩ : ∃ r : CoordinateFamily p κ (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ι => n),
    r = fun c => aeval (wittVariables p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p)) (ρ c) := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : ℕ → φ → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ι => n,
    U = fun j f => wittFrobeniusSubstitution p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f := ⟨_, rfl⟩
  have hY := hYEstimate h1f ι κ φ n s k c1 c2 hConstThree slotLabels widthFactor hLocalLe z ρ u p N y' hρ hy
  have hπ := hPiEstimate h1f ι κ φ n s k c1 c2 hConstThree slotLabels widthFactor hLocalLe z ρ u p N y' hu hy
  have hcp := hCopyEstimate h1f ι κ φ n s k c1 c2 hConstThree slotLabels widthFactor hLocalLe z ρ u p N y' hy
  have hEstimate := hGeneralEstimate ι κ φ n s k c1 c2 hConstThree slotLabels widthFactor hLocalLe g τ γ x p N hA hN
  rw [← hr] at hRhoSecond hY ⊢
  rw [← hU]
  have hm : ∀ j, (PrimeDefectBounds.stageExponent2 k s (j + 1) N : ℝ) ≤ PrimeDefectBounds.stageScale k s (j + 1) * N :=
      fun j =>
    Nat.floor_le (mul_pos (PrimeDefectBounds.stageScale_succ_pos hk j) hNPos).le
  have hInduct : ∀ (j : ℕ) (P : Fin (PrimeDefectBounds.stageExponent2 k s (j + 1) N) →
      CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p)
      fun _ : ι => n),
      (∀ a, P a ∈ PrimeDefectBounds.nullStage p n k r τ γ U j) →
      ∏ a, PrimeDefectBounds.embedBase (κ := κ) (φ := φ) (s := s) p n (P a) ∈ weightAtMost p (PrimeDefectBounds.defectDepth
          ι κ φ n s) _ 1 (N / 4) :=
          fun j P hP => by
    rw [← map_prod, rename_mem_unit_weight_iff]
    refine PrimeDefectBounds.weightAtMost_mono3 ?_ (PrimeDefectBounds.pow_le_weightAtMost
        (PrimeDefectBounds.nullStage_le_weightAtMost j) _ (prod_mem_pow
        hP))
    have h1 := mul_le_mul_of_nonneg_right (PrimeDefectBounds.degreeFactor_mul_stageScale_le_quarter (s := s) hk (j + 1))
        hNPos.le
    have h2 := mul_le_mul (hm j) (show
        (k : ℝ) ≤ PrimeDefectBounds.degreeFactor k
            by linarith) (by linarith) (mul_pos (PrimeDefectBounds.stageScale_succ_pos hk j) hNPos).le
    linarith
  have hI : relationSpace p (PrimeCoordinates.PrimeFieldClosure p) n k r ≤ weightAtMost p _ _ 1 (k * k) := by
    rintro _ ⟨B, hB, rfl⟩
    refine alg_hom_mem_of_monomial_mem (ev (PrimeCoordinates.PrimeFieldClosure p)
        (fun _ : κ => n) r) fun a ha => PrimeDefectBounds.weightAtMost_mono3 ?_
        (rename_mem_unit_weight_iff.1 (hRhoSecond a))
    exact mul_le_mul_of_nonneg_left (mem_weightAtMost_iff.1 hB.2 a ha) (by linarith)
  suffices H : ∀ (j : ℕ) (i : Fin s), (i : ℕ) = j →
      ∀ P : Fin (PrimeDefectBounds.stageExponent2 k s (i + 1) N) →
          CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ι => n, (∀ a,
          P a ∈ PrimeDefectBounds.nullStage p n k r τ γ U i) →
      ∀ R : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (PrimeDefectBounds.defectDepth ι κ φ n s),
          R ∈ weightAtMost p _ _ (indicatorWeight2
          (PrimeDefectBounds.stageSlots κ i)) (PrimeDefectBounds.stageMargin k s
          (i + 1) * N) →
        R ∈ weightAtMost p _ _ 1 (PrimeDefectBounds.tailBudget k s (i + 1) * N) →
        (∏ a, PrimeDefectBounds.embedBase (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈ PrimeDefectBounds.satisfyingPolynomials
            p (PrimeDefectBounds.defectDepth ι κ φ n s) N y'
            (stageExpression κ n x i) from
    fun i P hP R h1 h2 => PrimeDefectBounds.mem_satisfyingPolynomials_iff.1 (H _ i rfl P hP R h1 h2)
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro i hij P hP R hR1 hR2
  subst hij
  have hs : 0 < s := i.pos
  have hMulBound := mul_le_mul_of_nonneg_right (PrimeDefectBounds.tailBudget_le_two_thirds hk hs (show (i : ℕ) + 1 ≤ s from i.2))
      hNPos.le
  have hMulBoundLe := mul_le_mul_of_nonneg_right (PrimeDefectBounds.tailBudget_le_two_thirds hk hs i.2.le) hNPos.le
  have hqm : PrimeDefectBounds.degreeFactor k * PrimeDefectBounds.stageExponent2 k s (i + 1) N + PrimeDefectBounds.tailBudget k s (i + 1)
      * N ≤ PrimeDefectBounds.tailBudget k s i * N := by
    have := mul_le_mul_of_nonneg_left (hm i) (PrimeDefectBounds.degreeFactor_pos hk).le
    rw [PrimeDefectBounds.tailBudget_eq_succ_add i.2]
    linarith
  have hProdMem : (∏ a, PrimeDefectBounds.embedBase (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈ truncatedSpace p
      (PrimeDefectBounds.defectDepth ι κ φ n s)
      (PrimeCoordinates.PrimeFieldClosure p) N :=
    SevenSlotEmbedding.mem_weightBelow_of_atMost (mul_mem_weightAtMost (hInduct i P hP) hR2) (by linarith)
  refine PrimeDefectBounds.mem_satisfyingPolynomials_join (PrimeDefectBounds.mem_satisfyingPolynomials_iff.2 ⟨hProdMem,
      hEstimate i _ P (hm i)
      (fun a => (hP a).1) R hR1⟩) fun w hw => ?_
  obtain ⟨pl, hPlMem, rfl⟩ := List.mem_map.1 hw
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hPlMem
  obtain ⟨hgEq, hgPos⟩ := hA.1 i f (List.mem_filter.1 hf).2
  have hgLeK2 : g i f ≤ k := hgEq ▸ Nat.lt_succ_iff.1 (x.2.2.1 i f).2
  have hgOne : (1 : ℝ) ≤ g i f := Nat.one_le_cast.2 hgPos
  have hgLeKReal : (g i f : ℝ) ≤ k := Nat.cast_le.2 hgLeK2
  show _ ∈ PrimeDefectBounds.satisfyingPolynomials p (PrimeDefectBounds.defectDepth ι κ φ n s) N y' (((prefixExpression κ n x i ⊓
      gridConstraint κ n i) ⊓ PrimeDefectBounds.relationConstraint κ n) ⊓
    .atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (PrimeDefectBounds.weightGain k s (i + 1) (x.2.2.1 i
        f) + PrimeDefectBounds.baseMargin k s)))
  rw [PrimeDefectBounds.satisfyingPolynomials_inf, PrimeDefectBounds.satisfyingPolynomials_inf,
      PrimeDefectBounds.satisfyingPolynomials_inf, hgEq]
  obtain ⟨Z₀, hZ0⟩ : ∃ Z₀, Z₀ = PrimeDefectBounds.satisfyingPolynomials p (PrimeDefectBounds.defectDepth ι κ φ n s) N y'
      (prefixExpression κ n x i) ⊔ PrimeDefectBounds.satisfyingPolynomials p
      (PrimeDefectBounds.defectDepth ι κ φ n s) N y' (gridConstraint κ n i) ⊔
    PrimeDefectBounds.satisfyingPolynomials p (PrimeDefectBounds.defectDepth ι κ φ n s) N y' (PrimeDefectBounds.relationConstraint κ n) ⊔
        PrimeDefectBounds.satisfyingPolynomials p (PrimeDefectBounds.defectDepth ι κ φ n s) N y'
      (.atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (PrimeDefectBounds.weightGain k s (i + 1) (g i f) +
          PrimeDefectBounds.baseMargin k s))) := ⟨_,
          rfl⟩
  have hLeZ0 : PrimeDefectBounds.satisfyingPolynomials p (PrimeDefectBounds.defectDepth ι κ φ n s) N y' (prefixExpression κ n x i) ≤ Z₀ :=
    hZ0 ▸ le_sup_of_le_left (le_sup_of_le_left le_sup_left)
  have hLeZ0Aux : PrimeDefectBounds.satisfyingPolynomials p (PrimeDefectBounds.defectDepth ι κ φ n s) N y'
      (gridConstraint κ n i) ≤ Z₀ := hZ0 ▸
      le_sup_of_le_left
      (le_sup_of_le_left le_sup_right)
  have hBaseLe : PrimeDefectBounds.satisfyingPolynomials p (PrimeDefectBounds.defectDepth ι κ φ n s) N y'
      (PrimeDefectBounds.relationConstraint κ n) ≤
      Z₀ := hZ0 ▸ le_sup_of_le_left le_sup_right
  have hLe : PrimeDefectBounds.satisfyingPolynomials p (PrimeDefectBounds.defectDepth ι κ φ n s) N y'
      (.atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (PrimeDefectBounds.weightGain k s (i + 1)
          (g i f) + PrimeDefectBounds.baseMargin k s))) ≤ Z₀ := hZ0 ▸ le_sup_right
  rw [← hZ0]
  obtain ⟨Z, hZSpec⟩ : ∃ Z : Submodule (PrimeCoordinates.PrimeFieldClosure p) (CoordPolynomial
      (PrimeCoordinates.PrimeFieldClosure p) fun _ : ι => n),
      ∀ X, X ∈ Z ↔ PrimeDefectBounds.embedBase (κ := κ) (φ := φ) (s := s) p n X * R ∈ Z₀ :=
    ⟨Z₀.comap (LinearMap.mulRight _ R ∘ₗ (PrimeDefectBounds.embedBase (κ := κ) (φ := φ) (s := s) p
        n).toLinearMap),
        fun _ => Iff.rfl⟩
  rw [← map_prod, ← hZSpec]
  obtain ⟨b, hb⟩ : ∃ b, b = ⌊3 * PrimeDefectBounds.baseMargin k s * N⌋₊ + 1 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = 1 + ∑ a ∈ Finset.range i, PrimeDefectBounds.stageExponent2 k s (a + 1) N := ⟨_, rfl⟩
  have hbGt : 3 * PrimeDefectBounds.baseMargin k s * N < b :=
      by rw [hb]; push_cast; exact Nat.lt_floor_add_one _
  have hbLe : (b : ℝ) ≤ 3 * PrimeDefectBounds.baseMargin k s * N + 1 := by
    rw [hb]; push_cast; linarith [Nat.floor_le (show 0 ≤ 3 * PrimeDefectBounds.baseMargin k s * N by positivity)]
  have hcLe : (c : ℝ) ≤ 1 + 2 * PrimeDefectBounds.stageScale k s i * N := by
    have h1 := mul_le_mul_of_nonneg_right (PrimeDefectBounds.sum_stageScale_le_twice hk i.2.le) hNPos.le
    have h2 := Finset.sum_le_sum fun a (_ : a ∈ Finset.range i) => hm a
    rw [Finset.sum_mul] at h1
    rw [hc]; push_cast; linarith
  have m1 : PrimeDefectBounds.stageScale k s (i + 1) * N < PrimeDefectBounds.stageExponent2 k s (i + 1) N + 1 :=
      Nat.lt_floor_add_one _
  have s1 := PrimeDefectBounds.twelve_mul_stageScale_le_succ hk i.2
  have s2 := PrimeDefectBounds.baseMargin_mul_240_le_stageScale hk i.2
  have hMulOne := mul_le_mul_of_nonneg_right s1 hNPos.le
  have hMulTwo := mul_le_mul_of_nonneg_right s2 hNPos.le
  obtain ⟨E, hE⟩ : ∃ E, PrimeDefectBounds.stageExponent2 k s (i + 1) N = E + b + c := by
    have : b + c ≤ PrimeDefectBounds.stageExponent2 k s (i + 1) N := by
      have : ((b + c : ℕ) : ℝ) ≤ PrimeDefectBounds.stageExponent2 k s (i + 1) N := by push_cast; linarith
      exact_mod_cast this
    exact ⟨PrimeDefectBounds.stageExponent2 k s (i + 1) N - (b + c), by omega⟩
  have hSplitEq : (PrimeDefectBounds.stageExponent2 k s (i + 1) N : ℝ) = E + b + c := by exact_mod_cast hE
  have hENonneg : (0 : ℝ) ≤ E := Nat.cast_nonneg _
  have hbNonneg : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have c0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  rw [hSplitEq, hq] at hqm
  have hle : ((Submodule.span _
      {U i f} ⊔ relationSpace p _ n k r ⊔ null p _ n k r τ γ U i) * weightAtMost p _ _ 1 k) ^
      PrimeDefectBounds.stageExponent2 k s (i + 1) N ≤ Z := by
    rw [hE]
    refine PrimeDefectBounds.sup_three_mul_pow_le (y := k * k) ?_ hI ((PrimeDefectBounds.null_le_weightAtMost i).trans
        (PrimeDefectBounds.weightAtMost_mono3 hkLeSq)) ?_ ?_ ?_
    · rw [Submodule.span_singleton_le_iff_mem, hU]
      exact PrimeDefectBounds.weightAtMost_mono3 (mul_le_mul_of_nonneg_right hgLeKReal
          (by linarith)) (pow_mem_weight_le (rename_mem_unit_weight_iff.1 (hRhoFirst i i.2 f)) _)
    · rw [Submodule.span_pow, Set.singleton_pow, Submodule.mul_le]
      intro a ha C hC
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 ha
      rw [smul_mul_assoc]
      refine Z.smul_mem t ((hZSpec _).2 ?_)
      have hg : PrimeDefectBounds.weightGain k s (i + 1) (g i f) = g i f * (PrimeDefectBounds.stageScale k s
          (i + 1) - 2 * PrimeDefectBounds.stageScale k s i - 4 * PrimeDefectBounds.baseMargin k s) - 4 *
              PrimeDefectBounds.baseMargin k s := by
        rw [PrimeDefectBounds.weightGain, PrimeDefectBounds.rawWeightGain, Nat.add_sub_cancel]
        refine max_eq_right ?_
        have := le_mul_of_one_le_left (show 0 ≤ PrimeDefectBounds.stageScale k s
            (i + 1) - 2 * PrimeDefectBounds.stageScale k s i - 4 * PrimeDefectBounds.baseMargin k s by linarith) hgOne
        linarith
      have := PrimeDefectBounds.mem_satisfyingPolynomials_iff.2 (hπ i f (PrimeDefectBounds.weightGain k s (i + 1) (g i f)) (g i f *
          E) _ _ (le_max_left _ _) (by
        have h1 : (PrimeDefectBounds.stageScale k s (i + 1) - 2 * PrimeDefectBounds.stageScale k s i - 4 *
            PrimeDefectBounds.baseMargin k s) * N ≤ E := by linarith
        have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ g i f)
        rw [hg]; push_cast; linarith) (mul_mem_weightAtMost (rename_mem_unit_weight_iff.2 hC) hR2) (by
        have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hgLeKReal hENonneg)
            (by linarith : (0 : ℝ) ≤ k)
        push_cast; linarith))
      rw [PrimeDefectBounds.satisfyingPolynomials_inf] at this
      rw [hU, map_mul, ← pow_mul, map_pow, mul_assoc]
      exact sup_le hLeZ0Aux hLe this
    · rw [relationSpace, ← Submodule.map_pow, Submodule.mul_le]
      rintro _ ⟨B, hB, rfl⟩ C hC
      refine alg_hom_mem_of_monomial_mem (ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : κ => n) r) (Z := Z.comap
          (LinearMap.mulRight _ C))
        fun a ha => (hZSpec _).2 ?_
      have h1 := mem_weightedDegGeOne.1 (PrimeDefectBounds.pow_le_weightAtLeast inf_le_left b hB) a ha
      have h2 := mul_le_mul_of_nonneg_left (mem_weightAtMost_iff.1 (PrimeDefectBounds.pow_le_weightAtMost inf_le_right b hB) a
          ha)
          (by linarith : (0 : ℝ) ≤ k)
      have := PrimeDefectBounds.mem_satisfyingPolynomials_iff.2 (hY i a _ _
          (by linarith) (mul_mem_weightAtMost (rename_mem_unit_weight_iff.2 hC) hR2) (by push_cast; linarith))
      rw [PrimeDefectBounds.satisfyingPolynomials_inf] at this
      rw [LinearMap.mulRight_apply, map_mul, mul_assoc]
      exact sup_le hLeZ0Aux hBaseLe this
    · rw [hc]
      refine PrimeDefectBounds.null_pow_mul_le_of_stage_bounds
          (fun a => PrimeDefectBounds.stageExponent2 k s (a + 1) N) i _ fun j hj => ?_
      rw [← hc, Submodule.mul_le]
      intro a ha C hC
      refine pow_le_of_prod_mem (Z := Z.comap (LinearMap.mulRight _ C))
          (fun P' hP' => (hZSpec _).2 ?_) ha
      have hC' : C ∈ weightAtMost p _ _ 1 ((k * k + k) * (E + b + c)) := by
        refine PrimeDefectBounds.weightAtMost_mono3 ?_ hC
        have := mul_le_mul_of_nonneg_left hkLeSq c0
        push_cast; linarith
      obtain ⟨S, hS, hΓ⟩ := hcp i C _ _ _
          (by omega) hC' (mul_mem_weightAtMost (hInduct j P' hP') hR2) (by linarith)
      rw [LinearMap.mulRight_apply, map_mul, map_prod, mul_comm _ (PrimeDefectBounds.embedBase p n C),
          mul_assoc]
      refine (Submodule.sub_mem_iff_left _ (Z₀.sum_mem
          fun J hJMem => ?_)).1 (hLeZ0Aux (PrimeDefectBounds.mem_satisfyingPolynomials_iff.2 hΓ))
      have hjs : j < s := hj.trans i.2
      rw [mul_left_comm]
      refine hLeZ0 (stage_submodule_le_later_prefix x ⟨j, hjs⟩ hj (ih j hj ⟨j, hjs⟩ rfl P' hP' _ ?_ ?_))
      · have h1 : R ∈ weightAtMost p _ _ (indicatorWeight2 (PrimeDefectBounds.stageSlots κ (⟨j,
          hjs⟩ : Fin s))) (PrimeDefectBounds.stageMargin
          k s (i + 1) * N) :=
          mem_weightAtMost_iff.2 fun a ha =>
          (indexWeight_mono (stage_indicatorWeight_mono (show (⟨j, hjs⟩ : Fin s) ≤ i from hj.le)) a).trans
              (mem_weightAtMost_iff.1 hR1 a ha)
        refine PrimeDefectBounds.weightAtMost_mono3 ?_ (mul_mem_weightAtMost ((hS J hJMem).2.2 ⟨j, hjs⟩ hj) h1)
        have := mul_le_mul_of_nonneg_right (PrimeDefectBounds.stageMargin_gap hk (show j + 1 < i + 1
            by omega) i.2) hNPos.le
        show _ ≤ PrimeDefectBounds.stageMargin k s (j + 1) * N
        linarith
      · refine PrimeDefectBounds.weightAtMost_mono3 ?_ (mul_mem_weightAtMost (hS J hJMem).2.1 hR2)
        have := mul_le_mul_of_nonneg_right (PrimeDefectBounds.tailBudget_antitone hk (show j + 1 ≤ i from hj)
            i.2.le) hNPos.le
        show _ ≤ PrimeDefectBounds.tailBudget k s (j + 1) * N
        linarith
  exact hle (prod_mem_pow fun a => (Submodule.mem_iInf _).1 (hP a).2 f)

end ArithBounds.DiscreteRules
