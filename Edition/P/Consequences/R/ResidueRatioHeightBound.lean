/- Reading edition
Defines an explicit constant 100(1+I·2ᴵ)(n+1) and combines local bounds to control heights
of specialized normalized evaluations and ratios of residue quantities by this constant
times error terms.
-/

module
public import P.Consequences.L.LocalRestrictionAndPointHeightInputs
public import P.Consequences.L.LocalBoundsForNormalizedRatios

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open NumberField Module Polynomial IntermediateField ArithmeticCore.V ArithmeticCore.V.Vojta StatementData
    ArithmeticResults.RelativeHeightBounds Finset
open ArithmeticResults.Curves2.NormalizedRatioEstimates

def heightConstant2 (towerBound4 I : ℕ) : ℝ := 100 * (1 + I * 2 ^ I) * (towerBound4 + 1)

set_option maxHeartbeats 4000000 in
open Classical ArithmeticCore.ReciprocalDifferenceHeights.Frame.Local2 ArithmeticCore.forAllCurveFunctionFields.heightsBoundedBy in
theorem residue_ratio_height_bound (hpf : LogProductFormula2) (hFactor2 : InverseNatFiniteLogSum) (hDivBound :
    WeightedMixedDifferenceBound)
    (hFactor : WeightedPositiveDifferenceBound) (weighted_log_bound : WeightedZeroSumLowerBound) (latticeUltralimit :
        NonarchimedeanDeterminantBound) (exists_tower_measure : LocalLogDerivativeBounds)
    {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {𝓑 : IntegralBasisData F K} {M : Type} [Fintype M]
    [DecidableEq M] (P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ M)) (j : 𝓑.Index2 ↪ M) (o : M) (a₀ a₁ : 𝓑.Index2) (k : ℕ)
    (ho : o ∉ Set.range j) (z : RationalPoint2 P.L F) (S Sc valSet : Finset F) (Ξ targetFiltration exceptionalSets : M →
        Finset P.L) (coverSet candidates : Finset K)
    (c : 𝓑.Index2 → F) (h : M → P.L) (m : 𝓑.Index2 → ℕ) (e : 𝓑.Index2 → 𝓑.Index2 → ℕ) (r N : ℕ) (E Hc : ℝ)
    (hconst : ∀ c : F, algebraMap F P.L c ∈ z.A ∧ z.val (algebraMap F P.L c) = c)
    (hc : ∀ i, ∀ u ∈ exceptionalSets i, u ∈ Ξ i ∧ u ∈ targetFiltration i)
    (hWitness : ∀ i, ∀ f ∈ coverSet, P.x (.inr i) f ∈ Ξ i ∧ P.x (.inr i) f ∈ targetFiltration i)
    (h0 : ∀ i, ∀ f ∈ candidates, P.x (.inr i) f ∈ Ξ i)
    (hdiff : ∀ i l, l ≠ i → P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t ∈ Ξ i ∪ targetFiltration i)
    (hwAux7 : ∀ i ∉ insert o (Set.range j), ratio_const_of_sq_eq P j o a₀ a₁ i ∈ Ξ i)
    (hFrameCond : ∀ i, ∀ u ∈ Ξ i ∪ targetFiltration i, z.val u ≠ 0 ∧ z.val (P.pd (.inr i) u) ≠ 0)
    (thetaLevel : ∀ i a, mul_vec_eq_of_cm_fixed_torsion P (.inr i) a ∈ z.A ∧ P.x (.inr i) (𝓑.D (𝓑.s a)) ∈ z.A)
    (hdc : ∀ a b, inverseEvaluationEntry P j a b ∈ z.A)
    (hWeightEq : ∀ a, ∀ i ∉ Set.range j, z.val (normalizedEvaluation P j a i) ≠ 0)
    (hh : ∀ i, z.val (h i) ≠ 0)
    (hsAux7 : ∀ i ∉ insert o (Set.range j), z.val (normalizedFactor2 P j o a₀ a₁ i) ≠ 0)
    (hCmLe : ∀ a, c a ≠ 0 ∧ 0 < m a ∧ ∀ b, e a b ≤ 2 ^ Fintype.card 𝓑.Index2 * m a) (hr : 0 < r) (hN : 0 < N)
    (hinv : ∀ a ∈ z.A, z.val a ≠ 0 → a⁻¹ ∈ z.A) (hNLe2 : (N : F) ∈ S)
    (hDerivCompat4 : coverSet.Nonempty) (hScSub : Sc ⊆ S) (hScSpec : ∀ s ∈ Sc ∪ valSet, ht s ≤ Hc) (hHEstimate : 0 ≤ Hc)
    (hcov : ∀ i (w : FinitePlace F), (∀ s ∈ S, w s = 1) → ∃ u ∈ coverSet, w (z.val (P.x (.inr i) u)) = 1 ∧
      ∀ a b, w (z.val (mul_vec_eq_of_cm_fixed_torsion P (.inr i) a)) ≤ w (z.val (P.x (.inr i) (𝓑.D u))) ∧
        w (z.val (mul_vec_eq_of_cm_fixed_torsion P (.inr i) a) * z.val (P.x (.inr i) (𝓑.D (𝓑.s b))) -
          z.val (P.x (.inr i) (𝓑.D (𝓑.s a))) * z.val (mul_vec_eq_of_cm_fixed_torsion P (.inr i) b)) ≤
            w (z.val (P.x (.inr i) (𝓑.D u))) ^ 3)
    (hSplit12 : ∀ (w : AbsoluteValue F ℝ) (μ : M → ℝ), (IsNonarchimedean w ∨ ∀ n : ℕ, (n : ℝ) ≤ w n) →
      (∀ i, 0 < μ i) →
      (∀ ν : ℝ, 1 ≤ ν → (∀ s ∈ Sc, w s ≤ ν) → (∀ s ∈ valSet, w s ≤ ν) → (∀ i, ∀ u ∈ exceptionalSets i,
          w (z.val (P.pd (.inr i) u / u)) ≤ μ i) →
        (∀ i, w (z.val (h i)) ≤
          max 1 (w (N : F)) * max 1 (w (N : F)⁻¹) * μ i ^ r * ν ^ ((r : ℝ) / (k + 1))) ∧
        ((∀ i l, l ≠ i → w (z.val (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t))⁻¹ ≤ μ i) → ∀ a i,
          w (c a * z.val (normalizedEvaluation P j a i) ^ m a) ≤ max 1 (w (N : F)) * max 1 (w (N : F)⁻¹) *
            ((∏ b, μ (j b) ^ e a b) * μ i ^ m a * ν ^ ((m a : ℝ) / (k + 1))))) ∧
      (IsNonarchimedean w → (∀ s ∈ Sc, w s ≤ 1) → w (N : F) = 1 →
        (∀ i a, w (z.val (mul_vec_eq_of_cm_fixed_torsion P (.inr i) a)) ≤ μ i) →
        (∀ i, w (z.val (h i)) ≤ μ i ^ r) ∧ ∀ a b, w (c a * z.val (inverseEvaluationEntry P j a b) ^ m a) ≤
          ∏ b', μ (j b') ^ e a b'))
    (hE : 0 ≤ E)
    (hsF : Small2 (P.pd ∘ Sum.inr) z (S.map ⟨algebraMap F P.L, (algebraMap F P.L).injective⟩) Ξ E)
    (hsB : Small2 (P.pd ∘ Sum.inr) z (S.map ⟨algebraMap F P.L, (algebraMap F P.L).injective⟩) targetFiltration E) :
    (∀ i, Small2 (fun _ : Unit => P.pd (.inr i)) z (S.map ⟨algebraMap F P.L, (algebraMap F P.L).injective⟩)
      (fun _ => candidates.map ⟨P.x (.inr i), (P.x (.inr i)).injective⟩)
        (E + Fintype.card M * ((Sc.card + valSet.card) * Hc / (k + 1) + 2 * Real.log N))) ∧
    ∀ i ∉ insert o (Set.range j), ∀ i' ∉ insert o (Set.range j),
      (∀ a, ht (z.val (ratio_const_of_sq_eq P j o a₀ a i)) ≤ heightConstant2 (Fintype.card M) (Fintype.card 𝓑.Index2) *
        (E + ((Sc.card + valSet.card) * Hc / (k + 1) + 2 * Real.log N))) ∧
      ht (z.val (normalizedFactor2 P j o a₀ a₁ i) / z.val (normalizedFactor2 P j o a₀ a₁ i')) ≤
        heightConstant2 (Fintype.card M) (Fintype.card 𝓑.Index2) * (E + ((Sc.card + valSet.card) * Hc / (k + 1) + 2 * Real.log N)) := by
  classical
  open ArithmeticCore.forAllCurveFunctionFields.heightsBoundedBy.NumberFieldPlaces ArithmeticCore.forAllCurveFunctionFields.heightsBoundedBy.WeightedHeightBounds2
    ArithmeticCore.forAllCurveFunctionFields.heightsBoundedBy.EvaluationDerivatives in
  set S' : Finset P.L := S.map ⟨algebraMap F P.L, (algebraMap F P.L).injective⟩ with hS'
  have hMemA5 : ∀ {u : P.L}, z.val u ≠ 0 → u ∈ z.A := fun {u} hu => by
    by_contra hA; exact hu (val_eq_zero_of_not_mem z hA)
  have hInvMemA5 : ∀ {u : P.L}, z.val u ≠ 0 → u⁻¹ ∈ z.A := fun {u} hu => hinv u (hMemA5 hu) hu
  have hnez : ∀ {u : P.L}, z.val u ≠ 0 → u ≠ 0 := fun {u} hu h0 => hu (by rw [h0, val_zero2])
  have hPlaceIff : ∀ w : FinitePlace F, (∀ c' ∈ S', w (z.val c') = 1) ↔ ∀ s ∈ S, w s = 1 := by
    intro w
    constructor
    · intro hw s hs
      have := hw _ (Finset.mem_map_of_mem _ hs)
      rwa [Function.Embedding.coeFn_mk, (hconst s).2] at this
    · intro hw c' hc'
      obtain ⟨s, hs, rfl⟩ := Finset.mem_map.1 hc'
      rw [Function.Embedding.coeFn_mk, (hconst s).2]
      exact hw s hs
  have hfA : ∀ i, ∀ u ∈ Ξ i ∪ targetFiltration i, (u ∈ z.A ∧ u⁻¹ ∈ z.A) ∧ (P.pd (.inr i) u ∈ z.A ∧ (P.pd (.inr i) u)⁻¹ ∈ z.A) :=
    fun i u hu => ⟨⟨hMemA5 (hFrameCond i u hu).1, hInvMemA5 (hFrameCond i u hu).1⟩,
      ⟨hMemA5 (hFrameCond i u hu).2, hInvMemA5 (hFrameCond i u hu).2⟩⟩
  have hValDiv3 : ∀ i, ∀ u ∈ Ξ i ∪ targetFiltration i,
      z.val (P.pd (.inr i) u / u) = z.val (P.pd (.inr i) u) / z.val u := fun i u hu =>
    val_div4 z (hfA i u hu).2.1 (hfA i u hu).1.1 (hfA i u hu).1.2
  have hZeroTerm : ∀ i, ∀ u ∈ Ξ i ∪ targetFiltration i, z.val (P.pd (.inr i) u / u) ≠ 0 := fun i u hu => by
    rw [hValDiv3 i u hu]; exact div_ne_zero (hFrameCond i u hu).2 (hFrameCond i u hu).1
  have hxv : ∀ i, ∀ u ∈ coverSet, P.x (.inr i) u ∈ Ξ i ∧ P.x (.inr i) u ∈ targetFiltration i := hWitness
  have hExistsUnit : ∀ i (w : FinitePlace F), (∀ c' ∈ S', w (z.val c') = 1) → ∃ u ∈ coverSet,
      w (z.val (P.x (.inr i) u)) = 1 ∧ (∀ a, w (z.val (mul_vec_eq_of_cm_fixed_torsion P (.inr i) a)) ≤ w (z.val (P.x (.inr i) (𝓑.D u)))) ∧
      ∀ a b, w (z.val (mul_vec_eq_of_cm_fixed_torsion P (.inr i) a) * z.val (P.x (.inr i) (𝓑.D (𝓑.s b))) -
        z.val (P.x (.inr i) (𝓑.D (𝓑.s a))) * z.val (mul_vec_eq_of_cm_fixed_torsion P (.inr i) b)) ≤
          w (z.val (P.x (.inr i) (𝓑.D u))) ^ 3 := fun i w hw => by
    obtain ⟨u, hu, h1, h2⟩ := hcov i w ((hPlaceIff w).1 hw)
    obtain ⟨a₂⟩ : Nonempty 𝓑.Index2 := ⟨a₀⟩
    exact ⟨u, hu, h1, fun a => (h2 a a₂).1, fun a b => (h2 a b).2⟩
  obtain ⟨u₀, hAux4⟩ := hDerivCompat4
  obtain ⟨muXi, hXiMeas, hMuCastNeZero, hValRestriction2, hXiMass, hXiBound3, hXiInt, -, hEF⟩ :=
      exists_tower_measure F P.L F M (P.pd ∘ Sum.inr) z S' Ξ E
    (fun i => ⟨_, (hxv i u₀ hAux4).1⟩) (fun i u hu => hZeroTerm i u (Finset.mem_union_left _ hu))
    (fun w i hw => by
      obtain ⟨u, hu, h1, -⟩ := hExistsUnit i w hw
      exact ⟨_, (hxv i u hu).1, h1⟩) hsF
  obtain ⟨μB, hStepMeas, hμB, hStepSupp, hStepMass, hStepBound17, hStepInt, -, hTowerMono⟩ :=
      exists_tower_measure F P.L F M (P.pd ∘ Sum.inr) z S' targetFiltration E
    (fun i => ⟨_, (hxv i u₀ hAux4).2⟩) (fun i u hu => hZeroTerm i u (Finset.mem_union_right _ hu))
    (fun w i hw => by
      obtain ⟨u, hu, h1, -⟩ := hExistsUnit i w hw
      exact ⟨_, (hxv i u hu).2, h1⟩) hsB
  set X : Finset F := (Finset.univ.biUnion fun i : M =>
      ((Ξ i ∪ targetFiltration i).image fun u => z.val (P.pd (.inr i) u / u)) ∪
      ({z.val (h i), z.val (normalizedFactor2 P j o a₀ a₁ i)} ∪
      ((Finset.univ.image fun a => z.val (normalizedEvaluation P j a i)) ∪
      (Finset.univ.image fun a => z.val (ratio_const_of_sq_eq P j o a₀ a i))))) ∪
      ((Sc ∪ valSet) ∪ insert (N : F) (Finset.univ.image c)) with hLiftEq
  have hXq : ∀ i, ∀ u ∈ Ξ i ∪ targetFiltration i, z.val (P.pd (.inr i) u / u) ∈ X := fun i u hu =>
    Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ hu)⟩)
  have hPowAux2 : ∀ i (y : F), (y = z.val (h i) ∨ y = z.val (normalizedFactor2 P j o a₀ a₁ i) ∨
      (∃ a, y = z.val (normalizedEvaluation P j a i)) ∨ ∃ a, y = z.val (ratio_const_of_sq_eq P j o a₀ a i)) → y ∈ X := by
    intro i y hy
    refine Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_union_right _ ?_⟩)
    rcases hy with rfl | rfl | ⟨a, rfl⟩ | ⟨a, rfl⟩
    · exact Finset.mem_union_left _ (by simp)
    · exact Finset.mem_union_left _ (by simp)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
  have hXs : ∀ s ∈ Sc ∪ valSet, s ∈ X := fun s hs => Finset.mem_union_right _ (Finset.mem_union_left _ hs)
  have hX3 : (N : F) ∈ X := Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
  have hCoordNondeg : ∀ a, c a ∈ X := fun a => Finset.mem_union_right _ (Finset.mem_union_right _
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ a))))
  obtain ⟨T, hTLeX, hTν⟩ := exists_common_finite_place_support hpf X (Sum.elim hXiMeas hStepMeas)
    (fun s => by cases s with | inl i => exact hXiMass i | inr i => exact hStepMass i)
  have hTAux2 : ∀ y ∈ X, ∀ w : FinitePlace F, Real.log (w y) ≠ 0 → w ∈ T := fun y hy w hw => by
    by_cases h0 : y = 0
    · rw [h0, map_zero, Real.log_zero] at hw; exact absurd rfl hw
    · exact hTLeX y hy h0 w hw
  have hProdFormula2 : ∀ y ∈ X, y ≠ 0 → ∑ p : IndexSet T, p.lossWeight * Real.log (p.absValue y) = 0 :=
    fun y hy h0 => weighted_sum_log_eq_zero hpf T h0 (hTAux2 y hy)
  set mF : M → IndexSet T → ℝ := fun i => Sum.elim (muXi i) (fun w => hXiMeas i w.1)
  set powerFourBound : M → IndexSet T → ℝ := fun i => Sum.elim (μB i) (fun w => hStepMeas i w.1)
  have hLeading2 : ∀ i p, 0 < mF i p := fun i p => by
    cases p with
    | inl v => exact hMuCastNeZero i v
    | inr w => exact hValRestriction2 i w.1
  have hBLe3 : ∀ i p, 0 < powerFourBound i p := fun i p => by
    cases p with
    | inl v => exact hμB i v
    | inr w => exact hStepSupp i w.1
  set lF : M → IndexSet T → ℝ := fun i p => Real.log (mF i p)
  set hBoundAux2 : M → IndexSet T → ℝ := fun i p => Real.log (powerFourBound i p)
  set lam : M → IndexSet T → ℝ := fun i p => max (lF i p) (hBoundAux2 i p)
  set instMin : M → IndexSet T → ℝ := fun i p => min (lF i p) (hBoundAux2 i p)
  set badHeight : IndexSet T → ℝ := fun p => ∑ s ∈ Sc ∪ valSet, max 0 (Real.log (p.absValue s)) with hNuLe8
  set exponentR : IndexSet T → ℝ := fun p => Real.log (max 1 (p.absValue (N : F)) * max 1 (p.absValue (N : F)⁻¹))
    with hrN
  have hBadHeightNonneg : ∀ p, 0 ≤ badHeight p := fun p => Finset.sum_nonneg fun g _ => le_max_left _ _
  have hExpRNonneg : ∀ p, 0 ≤ exponentR p := fun p =>
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
  have hNormLe8 : ∀ p : IndexSet T, ∀ s ∈ Sc ∪ valSet, p.absValue s ≤ Real.exp (badHeight p) := fun p s hs => by
    by_cases h0 : s = 0
    · rw [h0, map_zero]; exact (Real.exp_pos _).le
    · have hpos : 0 < p.absValue s := (AbsoluteValue.pos_iff p.absValue).2 h0
      calc p.absValue s = Real.exp (Real.log (p.absValue s)) := (Real.exp_log hpos).symm
        _ ≤ Real.exp (badHeight p) := Real.exp_le_exp.2 ((le_max_right 0 _).trans
            (Finset.single_le_sum (f := fun s => max 0 (Real.log (p.absValue s)))
              (fun s _ => le_max_left _ _) hs))
  have hLower3 : ∀ p, 1 ≤ Real.exp (badHeight p) := fun p => Real.one_le_exp (hBadHeightNonneg p)
  have hLogMin : ∀ i p, Real.log (min (mF i p) (powerFourBound i p)) = instMin i p := fun i p =>
    log_min_of_pos (hLeading2 i p) (hBLe3 i p)
  have hLogMax2 : ∀ i p, Real.log (max (mF i p) (powerFourBound i p)) = lam i p := fun i p =>
    log_max_of_pos (hLeading2 i p) (hBLe3 i p)
  have hXiLocal : ∀ p : IndexSet T, ∀ i, ∀ u ∈ Ξ i, (∀ w : T, p = .inr w → (∀ c' ∈ S', w.1 (z.val c') = 1) →
      w.1 (z.val u) = 1) → p.absValue (z.val (P.pd (.inr i) u / u)) ≤ mF i p := fun p i u hu hadm => by
    cases p with
    | inl v => exact hXiBound3 i v u hu
    | inr w => exact hXiInt i w.1 u hu (hadm w rfl)
  have hStepLocal : ∀ p : IndexSet T, ∀ i, ∀ u ∈ targetFiltration i, (∀ w : T, p = .inr w → (∀ c' ∈ S', w.1 (z.val c') = 1) →
      w.1 (z.val u) = 1) → p.absValue (z.val (P.pd (.inr i) u / u)) ≤ powerFourBound i p := fun p i u hu hadm => by
    cases p with
    | inl v => exact hStepBound17 i v u hu
    | inr w => exact hStepInt i w.1 u hu (hadm w rfl)
  set badLocus : IndexSet T → Prop := fun p => ∀ w : T, p = .inr w → ¬ ∀ c' ∈ S', w.1 (z.val c') = 1
  have hcases : ∀ p : IndexSet T, badLocus p ∨ ∃ w : T, p = .inr w ∧ ∀ c' ∈ S', w.1 (z.val c') = 1 := fun p => by
    cases p with
    | inl v => exact Or.inl fun w h => absurd h Sum.inl_ne_inr
    | inr w =>
      by_cases hw : ∀ c' ∈ S', w.1 (z.val c') = 1
      · exact Or.inr ⟨w, rfl, hw⟩
      · exact Or.inl fun w' h => by cases Sum.inr_injective h; exact hw
  have hBadXi : ∀ p, badLocus p → ∀ i, ∀ u ∈ Ξ i, p.absValue (z.val (P.pd (.inr i) u / u)) ≤ mF i p :=
    fun p hb i u hu => hXiLocal p i u hu fun w hp hg => absurd hg (hb w hp)
  have hBadStep : ∀ p, badLocus p → ∀ i, ∀ u ∈ targetFiltration i, p.absValue (z.val (P.pd (.inr i) u / u)) ≤ powerFourBound i p :=
    fun p hb i u hu => hStepLocal p i u hu fun w hp hg => absurd hg (hb w hp)
  have hGood : ∀ w : T, (∀ c' ∈ S', w.1 (z.val c') = 1) → ∀ i,
      (∀ a, w.1 (z.val (mul_vec_eq_of_cm_fixed_torsion P (.inr i) a)) ≤ min (mF i (.inr w)) (powerFourBound i (.inr w))) ∧
      ∀ a b, w.1 (z.val (mul_vec_eq_of_cm_fixed_torsion P (.inr i) a) * z.val (P.x (.inr i) (𝓑.D (𝓑.s b))) -
        z.val (P.x (.inr i) (𝓑.D (𝓑.s a))) * z.val (mul_vec_eq_of_cm_fixed_torsion P (.inr i) b)) ≤
          min (mF i (.inr w)) (powerFourBound i (.inr w)) ^ 3 := by
    intro w hw i
    obtain ⟨u, hu, h1, hs, hW⟩ := hExistsUnit i w.1 hw
    have hxu := hxv i u hu
    have heq : w.1 (z.val (P.pd (.inr i) (P.x (.inr i) u) / P.x (.inr i) u)) =
        w.1 (z.val (P.x (.inr i) (𝓑.D u))) := by
      rw [hValDiv3 i _ (Finset.mem_union_left _ hxu.1), pd_coordinate_self, map_div₀, h1, div_one]
    have hadm : ∀ w' : T, (Sum.inr w : IndexSet T) = .inr w' → (∀ c' ∈ S', w'.1 (z.val c') = 1) →
        w'.1 (z.val (P.x (.inr i) u)) = 1 := fun w' hw' _ => by
      cases Sum.inr_injective hw'; exact h1
    have hF : w.1 (z.val (P.pd (.inr i) (P.x (.inr i) u) / P.x (.inr i) u)) ≤ mF i (.inr w) :=
      hXiLocal (.inr w) i _ hxu.1 hadm
    have hB : w.1 (z.val (P.pd (.inr i) (P.x (.inr i) u) / P.x (.inr i) u)) ≤ powerFourBound i (.inr w) :=
      hStepLocal (.inr w) i _ hxu.2 hadm
    rw [heq] at hF hB
    have hm := le_min hF hB
    exact ⟨fun a => (hs a).trans hm, fun a b => (hW a b).trans (pow_le_pow_left₀ (by positivity) hm 3)⟩
  have hSBound7 : ∀ w : T, (∀ c' ∈ S', w.1 (z.val c') = 1) → ∀ s ∈ Sc, w.1 s ≤ 1 := fun w hw s hs =>
    ((hPlaceIff w.1).1 hw s (hScSub hs)).le
  have hN1 : ∀ w : T, (∀ c' ∈ S', w.1 (z.val c') = 1) → w.1 (N : F) = 1 := fun w hw =>
    (hPlaceIff w.1).1 hw _ hNLe2
  have hControl : ∀ w : T, IsNonarchimedean (IndexSet.absValue (Sum.inr w : IndexSet T)) := fun w x y =>
    FinitePlace.add_le w.1 x y
  have hKey2 : ∀ p : IndexSet T, IsNonarchimedean p.absValue ∨ ∀ n : ℕ, (n : ℝ) ≤ p.absValue n := fun p => by
    cases p with
    | inl v =>
      right
      intro n
      show (n : ℝ) ≤ v (n : F)
      rw [infinite_place_nat_cast4]
    | inr w => exact Or.inl (hControl w)
  set η : ℝ := 1 / (k + 1) with hη
  have hEta : 0 ≤ η := by positivity
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have BinaryField : ∀ i p, Real.log (p.absValue (z.val (h i))) ≤ r * instMin i p + η * r * badHeight p + exponentR p := by
    intro i p
    have hμ : ∀ i, 0 < min (mF i p) (powerFourBound i p) := fun i => lt_min (hLeading2 i p) (hBLe3 i p)
    have hpos : 0 < p.absValue (z.val (h i)) := (AbsoluteValue.pos_iff _).2 (hh i)
    rcases hcases p with hb | ⟨w, rfl, hw⟩
    · have hBounded3 := ((hSplit12 p.absValue _ (hKey2 p) hμ).1 (Real.exp (badHeight p)) (hLower3 p)
        (fun s hs => hNormLe8 p s (Finset.mem_union_left _ hs)) (fun s hs => hNormLe8 p s (Finset.mem_union_right _ hs))
        (fun i u hu => le_min (hBadXi p hb i u (hc i u hu).1) (hBadStep p hb i u (hc i u hu).2))).1 i
      beta_reduce at hBounded3
      have hLp : 0 < max 1 (p.absValue (N : F)) * max 1 (p.absValue (N : F)⁻¹) :=
        mul_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) (lt_of_lt_of_le one_pos (le_max_left _ _))
      have hl := Real.log_le_log hpos hBounded3
      rw [Real.log_mul (mul_pos hLp (pow_pos (hμ i) r)).ne' (Real.rpow_pos_of_pos (Real.exp_pos _) _).ne',
        Real.log_mul hLp.ne' (pow_pos (hμ i) r).ne', Real.log_pow, Real.log_rpow (Real.exp_pos _), Real.log_exp,
        hLogMin] at hl
      have hExpRDef : exponentR p = Real.log (max 1 (p.absValue (N : F)) * max 1 (p.absValue (N : F)⁻¹)) := rfl
      have : (r : ℝ) / (k + 1) * badHeight p = η * r * badHeight p := by rw [hη]; ring
      linarith
    · have hgd := ((hSplit12 _ _ (hKey2 _) hμ).2 (hControl w) (hSBound7 w hw) (hN1 w hw)
        (fun i a => (hGood w hw i).1 a)).1 i
      have hl := Real.log_le_log hpos hgd
      rw [Real.log_pow, hLogMin] at hl
      have h1 : 0 ≤ η * r * badHeight (.inr w) := by have := hBadHeightNonneg (.inr w); positivity
      have := hExpRNonneg (.inr w)
      linarith
  have hNPos : (0 : ℝ) < N := by exact_mod_cast hN
  have hOneLeN3 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hExpRInf : ∀ v : InfinitePlace F, exponentR (.inl v) = Real.log N := fun v => by
    show Real.log (max 1 (v (N : F)) * max 1 (v (N : F)⁻¹)) = _
    rw [map_inv₀, infinite_place_nat_cast4, max_eq_right hOneLeN3, max_eq_left (inv_le_one_of_one_le₀ hOneLeN3), mul_one]
  have hExpRFin : ∀ w : T, exponentR (.inr w) = Real.log (max 1 (w.1 (N : F)⁻¹)) := fun w => by
    show Real.log (max 1 (w.1 (N : F)) * max 1 (w.1 (N : F)⁻¹)) = _
    rw [max_eq_left (finite_place_nat_cast_le_one11 w.1 N), one_mul]
  have hsupp : ∀ w : FinitePlace F, Real.log (max 1 (w (N : F)⁻¹)) ≠ 0 → w ∈ T := fun w hw => by
    by_contra hTEstimate
    have h0 : Real.log (w (N : F)) = 0 := by
      by_contra h; exact hTEstimate (hTAux2 _ hX3 w h)
    have hNz : (N : F) ≠ 0 := by exact_mod_cast hN.ne'
    have h1 : w (N : F) = 1 := Real.eq_one_of_pos_of_log_eq_zero ((AbsoluteValue.pos_iff _).2 hNz) h0
    apply hw
    rw [map_inv₀, h1, inv_one, max_self, Real.log_one]
  have hWeightSum5 : ∑ p : IndexSet T, p.lossWeight * exponentR p = 2 * Real.log N := by
    have h1 : ∑ p : IndexSet T, p.lossWeight * exponentR p = ∑ p : IndexSet T, p.lossWeight *
        Sum.elim (fun _ => Real.log N) (fun w : T => Real.log (max 1 (w.1 (N : F)⁻¹))) p :=
      Finset.sum_congr rfl fun p _ => by
        cases p with
        | inl v => rw [hExpRInf v]; rfl
        | inr w => rw [hExpRFin w]; rfl
    have h2 := weighted_sum_places_eq T (fun _ => Real.log N) (fun w => Real.log (max 1 (w (N : F)⁻¹))) hsupp
    rw [h1]
    refine h2.trans ?_
    rw [(hFactor2 F N hN).2, ← Finset.sum_mul,
      show (∑ v : InfinitePlace F, (v.mult : ℝ)) = finrank ℚ F by exact_mod_cast InfinitePlace.sum_mult_eq]
    have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
    field_simp
    ring
  set V : ℝ := ∑ p : IndexSet T, p.lossWeight * badHeight p with hV
  set ρ : ℝ := 2 * Real.log N with hRhoDef
  have hRhoPos : 0 ≤ ρ := by have := Real.log_natCast_nonneg N; positivity
  have hwt : ∀ p : IndexSet T, 0 ≤ p.lossWeight := fun p => p.loss_weight_nonneg
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun p _ => mul_nonneg (hwt p) (hBadHeightNonneg p)
  have hVLeRange : V ≤ (Sc.card + valSet.card) * Hc := by
    have hPreimageEq : V = ∑ s ∈ Sc ∪ valSet, ht s := by
      rw [hV]
      simp only [hNuLe8, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [height_eq_weighted_sum_log_pos T s (hTAux2 s (hXs s hs))]
    rw [hPreimageEq]
    calc ∑ s ∈ Sc ∪ valSet, ht s ≤ ∑ _s ∈ Sc ∪ valSet, Hc := Finset.sum_le_sum fun s hs => hScSpec s hs
      _ = (Sc ∪ valSet).card * Hc := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Sc.card + valSet.card) * Hc := by
        gcongr
        exact_mod_cast Finset.card_union_le Sc valSet
  set lo : ℝ := η * V + ρ / r with hlo
  have hLoNonneg : 0 ≤ lo := by positivity
  have hMin2 : ∀ i, -lo ≤ ∑ p : IndexSet T, p.lossWeight * min (lF i p) (hBoundAux2 i p) := fun i => by
    have hhNonneg2 : z.val (h i) ∈ X := hPowAux2 i _ (Or.inl rfl)
    have := weighted_log_bound (IndexSet T) IndexSet.lossWeight (fun p => Real.log (p.absValue (z.val (h i))))
        (instMin i) badHeight exponentR r η hr'
      hwt (hProdFormula2 _ hhNonneg2 (hh i)) (BinaryField i)
    rw [hWeightSum5] at this
    rw [hlo]
    linarith
  have hWeightedSumLF : ∀ i, ∑ p : IndexSet T, p.lossWeight * lF i p =
      (∑ v, v.mult * Real.log (muXi i v) + ∑ᶠ w, Real.log (hXiMeas i w)) / finrank ℚ F := fun i => by
    rw [← weighted_sum_places_eq T (fun v => Real.log (muXi i v)) (fun w => Real.log (hXiMeas i w))
      (fun w hw => hTν (.inl i) w (fun h1 : hXiMeas i w = 1 => hw (by rw [h1, Real.log_one])))]
    refine Finset.sum_congr rfl fun p _ => ?_
    cases p <;> rfl
  have hWeightedSumAux : ∀ i, ∑ p : IndexSet T, p.lossWeight * hBoundAux2 i p =
      (∑ v, v.mult * Real.log (μB i v) + ∑ᶠ w, Real.log (hStepMeas i w)) / finrank ℚ F := fun i => by
    rw [← weighted_sum_places_eq T (fun v => Real.log (μB i v)) (fun w => Real.log (hStepMeas i w))
      (fun w hw => hTν (.inr i) w (fun h1 : hStepMeas i w = 1 => hw (by rw [h1, Real.log_one])))]
    refine Finset.sum_congr rfl fun p _ => ?_
    cases p <;> rfl
  have hFE : ∑ i, ∑ p : IndexSet T, p.lossWeight * lF i p ≤ E := by simp only [hWeightedSumLF]; exact hEF
  have hBE : ∑ i, ∑ p : IndexSet T, p.lossWeight * hBoundAux2 i p ≤ E := by simp only [hWeightedSumAux]; exact hTowerMono
  have hAvgBound := fun i => weighted_sum_and_max_le IndexSet.lossWeight hwt lF hBoundAux2 hLoNonneg hFE hBE hMin2 i
  set U : ℝ := 2 * E + (2 * Fintype.card M + 1) * lo with hU
  have hU3 : 0 ≤ U := by positivity
  have hLamSumLe : ∀ i, ∑ p : IndexSet T, p.lossWeight * lam i p ≤ U := fun i => (hAvgBound i).2
  have : Nonempty 𝓑.Index2 := ⟨a₀⟩
  have hc0 : ∀ a, c a ≠ 0 := fun a => (hCmLe a).1
  have hUnitEval3 : ∀ a, ∀ i ∉ Set.range j, normalizedEvaluation P j a i ∈ z.A ∧ (normalizedEvaluation P j a i)⁻¹ ∈ z.A :=
    fun a i hi => ⟨hMemA5 (hWeightEq a i hi), hInvMemA5 (hWeightEq a i hi)⟩
  have hProduct : ∀ i, ∀ u ∈ Ξ i ∪ targetFiltration i, P.pd (.inr i) u / u ∈ z.A := fun i u hu => by
    rw [div_eq_mul_inv]; exact z.A.mul_mem (hfA i u hu).2.1 (hfA i u hu).1.2
  have hExpLam : ∀ i p, Real.exp (lam i p) = max (mF i p) (powerFourBound i p) := fun i p => by
    rw [← hLogMax2, Real.exp_log (lt_max_of_lt_left (hLeading2 i p))]
  have hValNormalizedEval : ∀ a i, z.val (normalizedEvaluation P j a i) =
      ∑ b, z.val (inverseEvaluationEntry P j a b) * z.val (mul_vec_eq_of_cm_fixed_torsion P (.inr i) b) := fun a i => by
    unfold normalizedEvaluation
    rw [val_sum9 z _ _ (fun b _ => z.A.mul_mem (hdc a b) (thetaLevel i b).1)]
    exact Finset.sum_congr rfl fun b _ => mem_and_val_mul z (hdc a b) (thetaLevel i b).1
  have hDiffInvLe : ∀ p, badLocus p → ∀ i l, l ≠ i →
      p.absValue (z.val (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t))⁻¹ ≤ max (mF i p) (powerFourBound i p) := by
    intro p hb i l hl
    have hm := hdiff i l hl
    have heq : (z.val (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t))⁻¹ =
        z.val (P.pd (.inr i) (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t) / (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t)) := by
      rw [hValDiv3 i _ hm, pd_parameter_difference P hl, val_one2, one_div]
    rw [heq]
    rcases Finset.mem_union.1 hm with hm' | hm'
    · exact (hBadXi p hb i _ hm').trans (le_max_left _ _)
    · exact (hBadStep p hb i _ hm').trans (le_max_right _ _)
  have hLogP : ∀ a (p : IndexSet T), Real.log (∏ b, max (mF (j b) p) (powerFourBound (j b) p) ^ e a b) =
      ∑ b, (e a b : ℝ) * lam (j b) p := fun a p => by
    rw [Real.log_prod (fun b _ => pow_ne_zero _ (lt_max_of_lt_left (hLeading2 (j b) p)).ne')]
    exact Finset.sum_congr rfl fun b _ => by rw [Real.log_pow, hLogMax2]
  have hParts2 : ∀ a (p : IndexSet T), ∑ b, (e a b : ℝ) * lam (j b) p ≤
      exponentR p + ∑ b, (e a b : ℝ) * lam (j b) p + η * m a * badHeight p := fun a p => by
    have := hExpRNonneg p
    have : 0 ≤ η * m a * badHeight p := by have := hBadHeightNonneg p; positivity
    linarith
  have IntegralScalingHeightBound : ∀ a (i : {i : M // i ∉ Set.range j}) (p : IndexSet T),
      Real.log (p.absValue (c a)) +
          m a * (Real.log (p.absValue (z.val (normalizedEvaluation P j a i.1))) - lam i.1 p) ≤
        exponentR p + ∑ b, (e a b : ℝ) * lam (j b) p + η * m a * badHeight p := by
    intro a i p
    have hμ : ∀ i, 0 < max (mF i p) (powerFourBound i p) := fun i => lt_max_of_lt_left (hLeading2 i p)
    have hNz2 : c a * z.val (normalizedEvaluation P j a i.1) ^ m a ≠ 0 :=
      mul_ne_zero (hc0 a) (pow_ne_zero _ (hWeightEq a i.1 i.2))
    have hlog : Real.log (p.absValue (c a * z.val (normalizedEvaluation P j a i.1) ^ m a)) =
        Real.log (p.absValue (c a)) + m a * Real.log (p.absValue (z.val (normalizedEvaluation P j a i.1))) := by
      rw [log_abs_mul _ (hc0 a) (pow_ne_zero _ (hWeightEq a i.1 i.2)), log_abs_pow]
    rcases hcases p with hb | ⟨w, rfl, hw⟩
    · have hBounded3 := ((hSplit12 p.absValue _ (hKey2 p) hμ).1 (Real.exp (badHeight p)) (hLower3 p)
        (fun s hs => hNormLe8 p s (Finset.mem_union_left _ hs)) (fun s hs => hNormLe8 p s (Finset.mem_union_right _ hs))
        (fun i u hu => (hBadXi p hb i u (hc i u hu).1).trans (le_max_left _ _))).2 (hDiffInvLe p hb) a i.1
      beta_reduce at hBounded3
      have hLp : 0 < max 1 (p.absValue (N : F)) * max 1 (p.absValue (N : F)⁻¹) :=
        mul_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) (lt_of_lt_of_le one_pos (le_max_left _ _))
      have hB : 0 < (∏ b, max (mF (j b) p) (powerFourBound (j b) p) ^ e a b) * max (mF i.1 p) (powerFourBound i.1 p) ^ m a *
          Real.exp (badHeight p) ^ ((m a : ℝ) / (k + 1)) :=
        mul_pos (mul_pos (Finset.prod_pos fun b _ => pow_pos (hμ (j b)) _) (pow_pos (hμ i.1) _))
          (Real.rpow_pos_of_pos (Real.exp_pos _) _)
      have hl := Real.log_le_log ((AbsoluteValue.pos_iff _).2 hNz2) hBounded3
      rw [Real.log_mul hLp.ne' hB.ne', log_prod_pow_mul_pow_mul_rpow (fun b =>
          max (mF (j b) p) (powerFourBound (j b) p)) (e a) _ _ _ (m a)
        (fun b => hμ (j b)) (hμ i.1) (Real.exp_pos _), Real.log_exp, hlog, hLogMax2] at hl
      simp only [hLogMax2] at hl
      have hExpRDef : exponentR p = Real.log (max 1 (p.absValue (N : F)) * max 1 (p.absValue (N : F)⁻¹)) := rfl
      have : (m a : ℝ) / (k + 1) * badHeight p = η * m a * badHeight p := by rw [hη]; ring
      linarith
    · have hgd := ((hSplit12 _ _ (hKey2 _) hμ).2 (hControl w) (hSBound7 w hw) (hN1 w hw)
        (fun i a => ((hGood w hw i).1 a).trans min_le_max)).2 a
      have hdl := nonarch_scaled_dot_pow_le (IndexSet.absValue (Sum.inr w : IndexSet T)) (hControl w) (c a)
        (fun b => z.val (inverseEvaluationEntry P j a b)) (fun b => z.val (mul_vec_eq_of_cm_fixed_torsion P (.inr i.1) b)) (m a) _
        (max (mF i.1 (.inr w)) (powerFourBound i.1 (.inr w))) (hμ i.1).le hgd
        (fun b => ((hGood w hw i.1).1 b).trans min_le_max)
      rw [← hValNormalizedEval] at hdl
      have hl := Real.log_le_log ((AbsoluteValue.pos_iff _).2 hNz2) hdl
      rw [hlog, Real.log_mul (Finset.prod_ne_zero_iff.2 fun b _ => pow_ne_zero _ (hμ (j b)).ne')
        (pow_ne_zero _ (hμ i.1).ne'), hLogP, Real.log_pow, hLogMax2] at hl
      have := hParts2 a (.inr w)
      linarith
  set o' : {i : M // i ∉ Set.range j} := ⟨o, ho⟩
  set L : 𝓑.Index2 → {i : M // i ∉ Set.range j} → IndexSet T → ℝ :=
    fun a i p => Real.log (p.absValue (z.val (normalizedEvaluation P j a i.1)))
  set c1_2 : 𝓑.Index2 → IndexSet T → ℝ := fun a p => Real.log (p.absValue (c a))
  set lamRest : {i : M // i ∉ Set.range j} → IndexSet T → ℝ := fun i => lam i.1
  set R : 𝓑.Index2 → IndexSet T → ℝ := fun a p => exponentR p + ∑ b, (e a b : ℝ) * lam (j b) p + η * m a * badHeight p
  set rightMulAction2 : 𝓑.Index2 → ℝ := fun a => (m a : ℝ) with hMBound2
  have hRatioFormula : ∀ a i, ratio_const_of_sq_eq P j o a₀ a i = normalizedEvaluation P j a i * (normalizedEvaluation P j a o)⁻¹ *
      (normalizedEvaluation P j a₀ i)⁻¹ * normalizedEvaluation P j a₀ o := fun a i => by
    simp only [ratio_const_of_sq_eq, div_eq_mul_inv, mul_inv, inv_inv]
    ring
  have hFourth2 : ∀ a, ∀ i ∉ Set.range j,
      z.val (normalizedEvaluation P j a i * (normalizedEvaluation P j a o)⁻¹ * (normalizedEvaluation P j a₀ i)⁻¹ *
          normalizedEvaluation P j a₀ o) =
      z.val (normalizedEvaluation P j a i) * (z.val (normalizedEvaluation P j a o))⁻¹ * (z.val (normalizedEvaluation P j a₀ i))⁻¹ *
        z.val (normalizedEvaluation P j a₀ o) := fun a i hi => by
    have h1 := (hUnitEval3 a i hi).1
    have h2 := (hUnitEval3 a o ho).1
    have h2' := (hUnitEval3 a o ho).2
    have h3 := (hUnitEval3 a₀ i hi).1
    have hTLe := (hUnitEval3 a₀ i hi).2
    have h4 := (hUnitEval3 a₀ o ho).1
    rw [mem_and_val_mul z (z.A.mul_mem (z.A.mul_mem h1 h2') hTLe) h4, mem_and_val_mul z (z.A.mul_mem h1 h2') hTLe,
      mem_and_val_mul z h1 h2', val_inv21 z h2 h2', val_inv21 z h3 hTLe]
  have hLogAux3 : ∀ a (i : {i : M // i ∉ Set.range j}) (p : IndexSet T),
      Real.log (p.absValue (z.val (ratio_const_of_sq_eq P j o a₀ a i.1))) = L a i p - L a o' p - L a₀ i p + L a₀ o' p :=
    fun a i p => by
      rw [hRatioFormula, hFourth2 a i.1 i.2, map_mul, map_mul, map_mul, map_inv₀, map_inv₀]
      exact log_mul_inv_inv_mul ((AbsoluteValue.pos_iff _).2 (hWeightEq a i.1 i.2))
        ((AbsoluteValue.pos_iff _).2 (hWeightEq a o ho)) ((AbsoluteValue.pos_iff _).2 (hWeightEq a₀ i.1 i.2))
        ((AbsoluteValue.pos_iff _).2 (hWeightEq a₀ o ho))
  have hFour4 : ∀ i : {i : M // i ∉ Set.range j}, i.1 ≠ o → ∀ p : IndexSet T,
      Real.log (p.absValue (z.val (normalizedFactor2 P j o a₀ a₁ i.1))) ≤
          lamRest i p + L a₁ i p - L a₁ o' p - 2 * L a₀ i p + L a₀ o' p ∨
        Real.log (p.absValue (z.val (normalizedFactor2 P j o a₀ a₁ i.1))) ≤ L a₀ o' p - L a₁ o' p +
          (R a₀ p - c1_2 a₀ p) / rightMulAction2 a₀ + (R a₁ p - c1_2 a₁ p) / rightMulAction2 a₁ + 3 * lamRest i p - 3 * L a₀ i p := by
    intro i hSup2 p
    have hi' : i.1 ∉ insert o (Set.range j) := fun h => (Set.mem_insert_iff.1 h).elim hSup2 i.2
    have hs0 : z.val (normalizedFactor2 P j o a₀ a₁ i.1) ≠ 0 := hsAux7 i.1 hi'
    have hWeightI := hWeightEq a₁ i.1 i.2
    have hOrder9 := hWeightEq a₁ o ho
    have hZeroBound2 := hWeightEq a₀ i.1 i.2
    have hWeightA0 := hWeightEq a₀ o ho
    rcases hcases p with hb | ⟨w, rfl, hw⟩
    · left
      have hRatioMem7 : ratio_const_of_sq_eq P j o a₀ a₁ i.1 ∈ Ξ i.1 := hwAux7 i.1 hi'
      have hrm : ratio_const_of_sq_eq P j o a₀ a₁ i.1 ∈ Ξ i.1 ∪ targetFiltration i.1 := Finset.mem_union_left _ hRatioMem7
      have hr0 : ratio_const_of_sq_eq P j o a₀ a₁ i.1 ≠ 0 := hnez (hFrameCond i.1 _ hrm).1
      have hValEq14 := ratio_derivative_via_log_derivative P j o a₀ a₁ i.1 z hr0 (hProduct i.1 _ hrm) (hfA i.1 _ hrm).1.1
        (hUnitEval3 a₀ i.1 i.2).1 (hUnitEval3 a₀ i.1 i.2).2 (by rw [hRatioFormula, hFourth2 a₁ i.1 i.2])
      have hq : p.absValue (z.val (P.pd (.inr i.1) (ratio_const_of_sq_eq P j o a₀ a₁ i.1) / ratio_const_of_sq_eq P j o a₀ a₁ i.1)) ≤
          Real.exp (lam i.1 p) := by
        rw [hExpLam]
        exact (hBadXi p hb i.1 _ hRatioMem7).trans (le_max_left _ _)
      exact log_abs_scaled_ratio_le p.absValue hValEq14 hs0 hWeightI hOrder9 hZeroBound2 hWeightA0 hq
    · right
      have hμ : ∀ i, 0 < max (mF i (.inr w)) (powerFourBound i (.inr w)) := fun i => lt_max_of_lt_left (hLeading2 i _)
      have hgd := ((hSplit12 _ _ (hKey2 _) hμ).2 (hControl w) (hSBound7 w hw) (hN1 w hw)
        (fun i a => ((hGood w hw i).1 a).trans min_le_max)).2
      have hValEq14 := ratio_derivative_determinant_formula P j a₀ a₁ z i.2 (Ne.symm hSup2) (hUnitEval3 a₀ i.1 i.2).1
        (hUnitEval3 a₀ i.1 i.2).2 (hUnitEval3 a₁ i.1 i.2).1 (hUnitEval3 a₀ o ho).1 (hUnitEval3 a₁ o ho).1 (hUnitEval3 a₁ o ho).2 hdc
        (thetaLevel i.1) (hnez hZeroBound2) (hnez hWeightA0) (hnez hOrder9)
      have hα : ∀ a', ∀ b, IndexSet.absValue (Sum.inr w : IndexSet T) (z.val (inverseEvaluationEntry P j a' b)) ≤
          Real.exp ((R a' (.inr w) - c1_2 a' (.inr w)) / rightMulAction2 a') := fun a' b =>
        abs_le_exp_of_scaled_pow_bound _ (hCmLe a').1 (hCmLe a').2.1 (hgd a' b) (by rw [hLogP]; exact hParts2 a' (.inr w))
      exact log_abs_scaled_determinant_le (IndexSet.absValue (Sum.inr w : IndexSet T)) latticeUltralimit (hControl w)
        (fun b => z.val (mul_vec_eq_of_cm_fixed_torsion P (.inr i.1) b))
        (fun b => z.val (P.x (.inr i.1) (𝓑.D (𝓑.s b)))) (fun b => z.val (inverseEvaluationEntry P j a₀ b))
        (fun b => z.val (inverseEvaluationEntry P j a₁ b)) (lam := lam i.1 (.inr w)) hValEq14 hs0 hWeightA0 hOrder9 hZeroBound2
        (fun a b => ((hGood w hw i.1).2 a b).trans (by
          rw [hExpLam]; exact pow_le_pow_left₀ (lt_min (hLeading2 _ _) (hBLe3 _ _)).le min_le_max 3)) (hα a₀) (hα a₁)
  have hSumNonneg24 : ∀ a, ∑ p : IndexSet T, p.lossWeight * c1_2 a p = 0 := fun a => hProdFormula2 _ (hCoordNondeg a) (hCmLe a).1
  have hSumIdentity2 : ∀ a (i : {i : M // i ∉ Set.range j}), ∑ p : IndexSet T, p.lossWeight * L a i p = 0 := fun a i =>
    hProdFormula2 _ (hPowAux2 i.1 _ (Or.inr (Or.inr (Or.inl ⟨a, rfl⟩)))) (hWeightEq a i.1 i.2)
  have hmPos : ∀ a, 0 < rightMulAction2 a := fun a => by simp only [hMBound2]; exact_mod_cast (hCmLe a).2.1
  set g₂ : ℝ := Fintype.card 𝓑.Index2 * 2 ^ Fintype.card 𝓑.Index2 with hg₂
  set Q : ℝ := ρ + g₂ * U + η * V with hQDef
  have hQ : ∀ a, (∑ p : IndexSet T, p.lossWeight * R a p) / rightMulAction2 a ≤ Q := fun a => by
    have := weighted_error_div_le IndexSet.lossWeight exponentR badHeight (fun b => lam (j b)) (fun b => (e a b : ℝ)) (m a) η ρ U V
      hWeightSum5 hRhoPos (by exact_mod_cast (hCmLe a).2.1) hEta (fun b => ⟨by positivity, by exact_mod_cast (hCmLe a).2.2 b⟩)
      hU3 (fun b => hLamSumLe (j b)) le_rfl
    calc _ ≤ _ := this
      _ = Q := by rw [hQDef, hg₂]
  have hUI : ∀ i : {i : M // i ∉ Set.range j}, ∑ p : IndexSet T, p.lossWeight * lamRest i p ≤ U := fun i => hLamSumLe i.1
  set hNonneg2 : ℝ := (Sc.card + valSet.card) * Hc / (k + 1) + 2 * Real.log N with hLBound
  have hEtaVBound : η * V ≤ (Sc.card + valSet.card) * Hc / (k + 1) := by
    rw [hη, one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right hVLeRange (by positivity)
  have hLevelParam : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have hρr : ρ / r ≤ ρ := div_le_self hRhoPos (by exact_mod_cast hr)
  have hLoLe6 : lo ≤ hNonneg2 := by rw [hlo, hLBound]; linarith
  have hRhoLe8 : ρ ≤ hNonneg2 := by
    rw [hLBound]; have : 0 ≤ (Sc.card + valSet.card) * Hc / (k + 1) := by positivity
    linarith
  have hEtaVLe : η * V ≤ hNonneg2 := by rw [hLBound]; linarith
  have hEtaVNonneg : 0 ≤ η * V := mul_nonneg hEta hV0
  have hDegree := combined_error_bounds (towerBound4 := Fintype.card M) (g₂ := g₂) (E := E) (hNonneg2 := hNonneg2) (lo := lo) (ρ := ρ)
    (etaV := η * V) (U := U) (Q := Q) (Nat.cast_nonneg _) (by positivity) hE hLoNonneg hLoLe6 hRhoPos hRhoLe8 hEtaVNonneg hEtaVLe rfl rfl
  have hκ : 100 * (1 + g₂) * (Fintype.card M + 1) = heightConstant2 (Fintype.card M) (Fintype.card 𝓑.Index2) := by
    rw [hg₂, heightConstant2]
  rw [hκ] at hDegree
  refine ⟨fun i => ?_, fun i hi i' hi' => ⟨fun a => ?_, ?_⟩⟩
  ·
    intro a b ha' hb' hadm
    have hBMemXi : ∀ w, b () w ∈ Ξ i := fun w => by
      obtain ⟨u, hu, hIsAlg⟩ := Finset.mem_map.1 (hb' () w)
      rw [← hIsAlg]
      exact h0 i u hu
    have hAMemXi : ∀ v, a () v ∈ Ξ i := fun v => by
      obtain ⟨u, hu, hIsAlg⟩ := Finset.mem_map.1 (ha' () v)
      rw [← hIsAlg]
      exact h0 i u hu
    have key : normalizedPlaceLogSum (fun v => z.val (P.pd (.inr i) (a () v) / a () v))
        (fun w => z.val (P.pd (.inr i) (b () w) / b () w)) ≤ ∑ p : IndexSet T, p.lossWeight * lF i p := by
      unfold normalizedPlaceLogSum
      rw [← weighted_sum_places_eq T (fun v => Real.log (v (z.val (P.pd (.inr i) (a () v) / a () v))))
        (fun w => Real.log (w (z.val (P.pd (.inr i) (b () w) / b () w))))
        (fun w hw => hTAux2 _ (hXq i _ (Finset.mem_union_left _ (hBMemXi w))) w hw)]
      refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (hwt p)
      cases p with
      | inl v =>
        exact Real.log_le_log ((AbsoluteValue.pos_iff _).2 (hZeroTerm i _ (Finset.mem_union_left _ (hAMemXi v))))
          (hXiBound3 i v _ (hAMemXi v))
      | inr w =>
        exact Real.log_le_log ((AbsoluteValue.pos_iff _).2 (hZeroTerm i _ (Finset.mem_union_left _ (hBMemXi w.1))))
          (hXiInt i w.1 _ (hBMemXi w.1) (fun hg => hadm w.1 hg ()))
    have h1 := (hAvgBound i).1
    refine (le_of_eq (Fintype.sum_unique _)).trans (key.trans ?_)
    have := mul_le_mul_of_nonneg_left hLoLe6 (Nat.cast_nonneg (Fintype.card M) : (0 : ℝ) ≤ Fintype.card M)
    linarith
  ·
    have hiNotRange : i ∉ Set.range j := fun h => hi (Set.mem_insert_of_mem _ h)
    rw [height_eq_weighted_sum_log_pos T _ (hTAux2 _ (hPowAux2 i _ (Or.inr (Or.inr (Or.inr ⟨a, rfl⟩)))))]
    have hr := weighted_positive_mixed_difference_le IndexSet.lossWeight hDivBound hwt L lamRest c1_2 R
        rightMulAction2 Q U hmPos hSumNonneg24 hSumIdentity2 IntegralScalingHeightBound hQ hUI a a₀ ⟨i, hiNotRange⟩ o'
    have heq : ∑ p : IndexSet T, p.lossWeight * max 0 (Real.log (p.absValue (z.val (ratio_const_of_sq_eq P j o a₀ a i)))) =
        ∑ p : IndexSet T, p.lossWeight * max 0 (L a ⟨i, hiNotRange⟩ p - L a o' p - L a₀ ⟨i, hiNotRange⟩ p + L a₀ o' p) :=
      Finset.sum_congr rfl fun p _ => by rw [hLogAux3 a ⟨i, hiNotRange⟩ p]
    linarith [hDegree.1]
  ·
    have hiNotRange : i ∉ Set.range j := fun h => hi (Set.mem_insert_of_mem _ h)
    have hiPrimeNotRange : i' ∉ Set.range j := fun h => hi' (Set.mem_insert_of_mem _ h)
    have hSup2 : i ≠ o := fun h => hi (h ▸ Set.mem_insert _ _)
    have hiPrimeNe : i' ≠ o := fun h => hi' (h ▸ Set.mem_insert _ _)
    have hs0 := hsAux7 i hi
    have hsPos := hsAux7 i' hi'
    have hRatioMemX : z.val (normalizedFactor2 P j o a₀ a₁ i) ∈ X := hPowAux2 i _ (Or.inr (Or.inl rfl))
    have hRatioPrimeMemX : z.val (normalizedFactor2 P j o a₀ a₁ i') ∈ X := hPowAux2 i' _ (Or.inr (Or.inl rfl))
    rw [height_eq_weighted_sum_log_pos T _ (fun w hw => ?_)]
    · have hKeyEst := weighted_positive_omega_difference_le IndexSet.lossWeight hFactor hwt L lamRest c1_2 R
        rightMulAction2 Q U a₀ a₁ o' ⟨i, hiNotRange⟩ ⟨i', hiPrimeNotRange⟩
        (fun p => Real.log (p.absValue (z.val (normalizedFactor2 P j o a₀ a₁ i))))
        (fun p => Real.log (p.absValue (z.val (normalizedFactor2 P j o a₀ a₁ i')))) hmPos hSumNonneg24
            hSumIdentity2 IntegralScalingHeightBound hQ hUI
        (hProdFormula2 _ hRatioMemX hs0) (hProdFormula2 _ hRatioPrimeMemX hsPos) (hFour4 ⟨i, hiNotRange⟩ hSup2)
            (hFour4 ⟨i', hiPrimeNotRange⟩ hiPrimeNe)
      have heq : ∑ p : IndexSet T, p.lossWeight * max 0 (Real.log (p.absValue
            (z.val (normalizedFactor2 P j o a₀ a₁ i) / z.val (normalizedFactor2 P j o a₀ a₁ i')))) =
          ∑ p : IndexSet T, p.lossWeight * max 0 (Real.log (p.absValue (z.val (normalizedFactor2 P j o a₀ a₁ i))) -
            Real.log (p.absValue (z.val (normalizedFactor2 P j o a₀ a₁ i')))) :=
        Finset.sum_congr rfl fun p _ => by
          rw [map_div₀, Real.log_div ((AbsoluteValue.pos_iff _).2 hs0).ne' ((AbsoluteValue.pos_iff _).2 hsPos).ne']
      linarith [hDegree.2]
    · have hw1 : w (z.val (normalizedFactor2 P j o a₀ a₁ i)) ≠ 0 := ((AbsoluteValue.pos_iff w.1).2 hs0).ne'
      have hWeightAux4 : w (z.val (normalizedFactor2 P j o a₀ a₁ i')) ≠ 0 := ((AbsoluteValue.pos_iff w.1).2 hsPos).ne'
      rw [map_div₀, Real.log_div hw1 hWeightAux4] at hw
      by_cases h1 : Real.log (w (z.val (normalizedFactor2 P j o a₀ a₁ i))) = 0
      · exact hTAux2 _ hRatioPrimeMemX w fun h2 => hw (by rw [h1, h2, sub_zero])
      · exact hTAux2 _ hRatioMemX w h1

end ArithmeticResults.Curves2
