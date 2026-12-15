/- Reading edition
Defines decreasing stage weights and proves weighted sum, recurrence, congruent evaluation
and length certificate estimates used in the polynomial grid argument.
-/

import P.ExplicitBounds.S.StagePolynomialEvaluationAndCongruence
import P.ExplicitBounds.D.DiscreteRuleSystemValidity
import P.PrimeSelection.L.LiftBoundReductionStatements
import P.ExplicitBounds.S.StageScaleGrowthAndMarginBounds
import P.ExplicitBounds.T.TranslatedWeightGridExtension

open scoped NNReal BigOperators
noncomputable section
namespace ArithBounds.DiscreteRules
open ArithmeticCore ArithmeticCore.ConstantTuple2 PrimeDefectBounds
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial PrimeBounds
open AuxiliaryTheory.CoordinateModels (LatticeExpression)
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

theorem weighted_list_sum_le {α : Type} (L : List α) (w c : α → ℝ) (D : ℝ)
    (h : ∀ f ∈ L, 0 ≤ w f ∧ c f ≤ D) :
    (L.map fun f => w f * c f).sum ≤ (L.map w).sum * D := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (h a (by simp)).2 (h a (by simp)).1)
      (ih fun f hf => h f (List.mem_cons_of_mem a hf))

theorem partial_sum_recurrence_bound {r : ℕ → ℝ} {A B : ℝ} {s : ℕ} (hr : ∀ j, 0 ≤ r j) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (step : ∀ i < s, r i ≤ A * ∑ j ∈ Finset.range i, r j + B) :
    ∀ j ≤ s, ∑ j' ∈ Finset.range j, r j' + B ≤ (A + 2) ^ j * B := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have h' := step j (by omega)
    have hS0 : 0 ≤ ∑ j' ∈ Finset.range j, r j' := Finset.sum_nonneg fun j _ => hr j
    have h4 := mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith : (0 : ℝ) ≤ A + 2)
    rw [Finset.sum_range_succ, pow_succ]
    nlinarith [mul_nonneg hA hB]

section ImportedGeneralCase
variable {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ}

theorem eval_eq_zero_of_translated_modEq {y y' : ι → ℤ} {T : Finset ι} {x : ℝ} {F : CoordPolynomial
    (PrimeFieldClosure p) dep} (hx : 0 ≤ x)
    (hCongr4 : ∀ l ∈ T, y l ≡ y' l [ZMOD (p : ℤ) ^ dep l])
    (hF : F ∈ translatedWeightAbove dep (PrimeFieldClosure p) (integerWittPoint p (PrimeFieldClosure p) y) (indicatorWeight2 T) x) :
    ev (PrimeFieldClosure p) dep (integerWittPoint p (PrimeFieldClosure p) y') F = 0 := by
  have h := mem_vanishing_iff_ev_diff_eq_zero.1 (translated_weight_congruence p dep y y' T T x hCongr4 subset_rfl hF) 0
      (by simpa [indexWeight] using hx)
  rwa [D_zero, Module.End.one_apply] at h

theorem length_t_atoms_le_of_modEq {N e : ℝ} {k : ℕ} {y : V → ι → ℤ} {len : LatticeExpression (Constraint ι V) →
    LatticeExpression (Constraint ι V) → ℝ}
    (additionLawsExistIff : AdmissibleLength p dep N e k y len) (hN : 0 ≤ N) {z w : V} {T T' : Finset ι} {a c : ℝ}
    (hT : T.Nonempty)
    (sub : T ⊆ T') (hc : a + 2 * e ≤ c) (hCongr4 : ∀ l ∈ T, y w l ≡ y z l [ZMOD (p : ℤ) ^ dep l]) :
    len (.atom (.t z T' a)) (.atom (.t w T c)) ≤ 1 / k :=
  additionLawsExistIff.upper z w [] T T' a c hT sub fun _ _ h =>
    eval_eq_zero_of_translated_modEq (mul_nonneg (by linarith) hN) hCongr4 (h w List.mem_cons_self)
end ImportedGeneralCase

def vertexWeight {ι : Type} {s B : ℕ} (e : ℝ) : PointBounds2 ι s B → ℝ
  | .inr (.inl i) => (3 + 2 * ((s : ℝ) - (i : ℕ))) * e
  | _ => 0

theorem vertexWeight_stage_bounds {ι : Type} {s B : ℕ} {e : ℝ} (he : 0 ≤ e) (i : Fin s) :
    3 * e ≤ vertexWeight e (.inr (.inl i) : PointBounds2 ι s B) ∧
        vertexWeight e (.inr (.inl i) : PointBounds2 ι s B) ≤
        (3 + 2 * s) * e := by
  have h₁ : ((i : ℕ) : ℝ) ≤ s := Nat.cast_le.2 i.2.le
  have h₂ : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  exact ⟨mul_le_mul_of_nonneg_right (by linarith) he, mul_le_mul_of_nonneg_right (by linarith) he⟩

variable [Size2] {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {p : ℕ}
  [Fact p.Prime]
  {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ} {u : ℕ → φ → MvPolynomial ι ℤ} {N e : ℝ}
  {y' : PointBounds2 ι s (PrimeDefectBounds.tupleGridBound ι n s k) → PrimeDefects ι κ φ s → ℤ}
  {len : LatticeExpression (Constraint (PrimeDefects ι κ φ s) (PointBounds2 ι s (PrimeDefectBounds.tupleGridBound ι n s k))) →
      LatticeExpression (Constraint (PrimeDefects ι κ φ s) (PointBounds2 ι s (PrimeDefectBounds.tupleGridBound ι n s k))) → ℝ}

theorem grid_extension_stage_estimate (span : FiltrationTransfer) (hL : SizeConditions ι κ φ n s k) (hk : 1 ≤ k) (hn : 0 < n)
    (hρ : ∀ c, (ρ c).totalDegree ≤ k ∧ (p : ℤ) ^ n ∣ eval z (ρ c))
    (hu : ∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k)
    (hp : Size2.sz k < p) (hN : 0 < N) (hy : TupleCongruent p n y'
        (evaluationTuple (s := s) (k := k) n z ρ u)) (he : 0 ≤ e)
    (additionLawsExistIff : AdmissibleLength p (defectDepth ι κ φ n s) N e (Size2.sz k) y' len) (i : Fin s) {a : ℝ}
    (ha : a + 5 * e ≤ baseMargin k s) :
    len (.atom (.t (.inr (.inl i)) (stageSlots κ i) a)) (gridConstraint κ n i) ≤
        1 / (Size2.sz k : ℕ) := by
  have hθ := hL.pos
  have hSizeBound := Validity.theta_le_one (s := s) hk
  have dep : ∀ l, defectDepth ι κ φ n s l ≤ n := fun l => by unfold defectDepth; split <;> omega
  obtain ⟨ws, hws, mem⟩ : ∃ ws, (gridConstraint κ n i :
      LatticeExpression (Constraint (PrimeDefects ι κ φ s) (PointBounds2 ι s (PrimeDefectBounds.tupleGridBound ι n s k)))) =
      joinedThresholdExpr (.inr (.inr (i, fun _ => 0))) ws (stageSlots κ i) (2 * baseMargin k s) ∧ ∀ g,
          .inr (.inr (i, extendGridIndex g)) ∈ ws := by
    classical
    refine ⟨(Finset.univ : Finset (ι → Fin (tupleGridBound ι n s k + 1))).toList.map fun g =>
        .inr (.inr (i, extendGridIndex g)), ?_,
      fun g => List.mem_map.2 ⟨g, by simp, rfl⟩⟩
    unfold gridConstraint joinedThresholdExpr
    rw [List.map_map]
    rfl
  rw [hws]
  refine additionLawsExistIff.upper _ _ ws _ _ a _ ⟨_, Validity.unit_mem_stageSet i⟩ subset_rfl fun q hq hind => ?_
  have hx : (1 + 3 * e) * baseMargin k s ≤ 2 * baseMargin k s - a - 2 * e := by nlinarith
  generalize 2 * baseMargin k s - a - 2 * e = x at hx hind
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hM : ((k : ℕ) : ℝ) * ((1 + 3 * e) * N) ≤ ((gridMultiplier k s : ℕ) : ℝ) * (x * N) := by
    have h0 : (k : ℝ) / baseMargin k s ≤ gridMultiplier k s := Nat.le_ceil _
    rw [div_le_iff₀ hθ] at h0
    calc (k : ℝ) * ((1 + 3 * e) * N) ≤ gridMultiplier k s * baseMargin k s * ((1 + 3 * e) * N) :=
          mul_le_mul_of_nonneg_right h0 (by positivity)
      _ = gridMultiplier k s * ((1 + 3 * e) * baseMargin k s * N) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx hN.le) (Nat.cast_nonneg _)
  have hTotalDegLe : ∀ l, (stagePolynomial (Fintype.equivFin ι) ρ u i l).totalDegree ≤ k := by
    intro l
    rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u'
    · simp only [stagePolynomial, totalDegree_X]; exact hk
    · exact (totalDegree_rename_le _ _).trans (hρ c).1
    · exact (totalDegree_rename_le _ _).trans (hu j j.2 f)
    · simp only [stagePolynomial]
      split_ifs
      · rw [totalDegree_X]; exact hk
      · simp
    · simp [stagePolynomial]
  have hgr : ∀ ω : Fin (Fintype.card ι) → ℤ, (∀ a, 0 ≤ ω a ∧ ω a ≤
      Size2.exists_bounded_coeffs_det_ne_zero (Fintype.card ι) n (gridMultiplier k s)) →
      q ∈ translatedWeightAbove (defectDepth ι κ φ n s) (PrimeFieldClosure p) (integerWittPoint p (PrimeFieldClosure p) fun l =>
          eval ω (stagePolynomial (Fintype.equivFin ι) ρ u i l))
        (indicatorWeight2 (stageSlots κ i)) (0 + x * N) := by
    intro ω hω
    let g₀ : ι → Fin (tupleGridBound ι n s k + 1) := fun m =>
      ⟨(ω (Fintype.equivFin ι m)).toNat, Nat.lt_succ_of_le (Int.toNat_le.2 (hω _).2)⟩
    let g : ι → Fin (PrimeDefectBounds.tupleGridBound ι n s k + 1) := extendGridIndex g₀
    have hg : ∀ m, (g m : ℤ) = ω (Fintype.equivFin ι m) := fun m => Int.toNat_of_nonneg (hω _).1
    have hOmegaEq : ω = fun a => (g ((Fintype.equivFin ι).symm a) : ℤ) := by
      funext a
      rw [hg, Equiv.apply_symm_apply]
    have hEvalEq : ∀ l, eval ω (stagePolynomial (Fintype.equivFin ι) ρ u i l) =
        evaluationTuple (s := s) (k := k) n z ρ u (.inr (.inr (i, g))) l := by
      intro l
      rw [gridPoint_coordinate_eq, hOmegaEq]
      exact eval_stagePolynomial (Fintype.equivFin ι) ρ u i (fun m => (g m : ℤ)) l
    rw [zero_add]
    refine translated_weight_congruence p (defectDepth ι κ φ n s) (y' (.inr (.inr (i, g)))) _ (stageSlots κ i)
        (stageSlots κ i) (x * N)
        (fun l _ => ?_) subset_rfl
      (hind _ (List.mem_cons_of_mem _ (mem g₀)))
    show y' (.inr (.inr (i, g))) l ≡ eval ω (stagePolynomial (Fintype.equivFin ι) ρ u i l)
        [ZMOD (p : ℤ) ^ defectDepth ι κ φ n s l]
    rw [hEvalEq]
    exact (hy _ l).of_dvd (pow_dvd_pow _ (dep l))
  have key := span (Fintype.card ι) n (gridMultiplier k s) p (lt_trans hL.exists_bounded_coeffs_det_ne_zero hp) (PrimeFieldClosure p)
      (PrimeDefects ι κ φ s)
      (defectDepth ι κ φ n s)
    (stagePolynomial (Fintype.equivFin ι) ρ u i) k (stageSlots κ i) ((1 + 3 * e) * N) (x * N) 0 q dep hTotalDegLe
        (mul_pos hx0 hN) hM
    (mem_weightAtMost_iff.2 fun a ha => (mem_weight_lt_iff.1 hq a ha).le) hgr (fun a => z ((Fintype.equivFin ι).symm a))
  refine eval_eq_zero_of_translated_modEq le_rfl (fun l _ => ?_) key
  show eval (fun a => z ((Fintype.equivFin ι).symm a)) (stagePolynomial (Fintype.equivFin ι) ρ u i l) ≡
    y' (.inr (.inl i)) l [ZMOD (p : ℤ) ^ defectDepth ι κ φ n s l]
  rw [eval_stagePolynomial]
  exact ((stageEval_modEq_pointData (k := k) z ρ u i (fun c => (hρ c).2) l).trans (hy _ l).symm).of_dvd
      (pow_dvd_pow _ (dep l))

theorem grid_extension_length_estimate (span : FiltrationTransfer) (hL : SizeConditions ι κ φ n s k) (hk : 1 ≤ k) (hn : 0 < n)
    (hρ : ∀ c, (ρ c).totalDegree ≤ k ∧ (p : ℤ) ^ n ∣ eval z (ρ c))
    (hu : ∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k)
    (hp : Size2.sz k < p) (hN : 0 < N) (hy : TupleCongruent p n y'
        (evaluationTuple (s := s) (k := k) n z ρ u)) (he : 0 ≤ e)
    (importedHeightGapProof : (2 * s + 8) * e ≤ baseMargin k s) (attachUnit :
        (8 * (k : ℝ) ^ 4 + 2) ^ s * (32 * k ^ 4 + 1 + 1 / baseMargin k s) ≤ Size2.sz k)
    (additionLawsExistIff : AdmissibleLength p (defectDepth ι κ φ n s) N e (Size2.sz k) y' len) {x : ParameterTuple ι φ s k}
    {dp : PointBounds2 ι s (PrimeDefectBounds.tupleGridBound ι n s k) → PrimeDefects ι κ φ s → ℝ} {dq : Fin s → φ → ℝ}
    (hDp : ∀ (i : Fin s) (f : φ), dp (.inr (.inl i)) (.inr (.inr (.inl (i, f)))) = dq i f)
    (hGap2 : tupleSumBounds x dq)
    (hR : satisfiesRuleBounds (tupleRuleSystem ι κ φ n s k x) (vertexWeight e) len dp (2 * e) (1 / (Size2.sz k : ℕ)))
    (i : Fin s) :
    len (.atom (.t (.inr (.inl i)) (stageSlots κ i)
        (vertexWeight e (.inr (.inl i) : PointBounds2 ι s (PrimeDefectBounds.tupleGridBound ι n s k)))))
        (stageExpression κ n x i) < 1 := by
  have hθ := hL.pos
  have hkOne : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hSzPos : (0 : ℝ) < Size2.sz k := by
    exact_mod_cast (show 0 < Size2.sz k by have := Size2.hundred_le_lam k; omega)
  have s0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = 1 / (Size2.sz k : ℕ) := ⟨_, rfl⟩
  have hEtaPos : 0 < η := hη ▸ one_div_pos.2 hSzPos
  let S : Fin s → LatticeExpression (Constraint (PrimeDefects ι κ φ s) (PointBounds2 ι s
      (PrimeDefectBounds.tupleGridBound ι n s k))) := fun i =>
    .atom (.t (.inr (.inl i)) (stageSlots κ i)
        (vertexWeight e (.inr (.inl i) : PointBounds2 ι s (PrimeDefectBounds.tupleGridBound ι n s k))))
  have top : ∀ i : Fin s, vertexWeight e (.inr (.inl i) :
      PointBounds2 ι s (PrimeDefectBounds.tupleGridBound ι n s k)) + 5 * e ≤
      baseMargin k s :=
      fun i => by
    linarith [(vertexWeight_stage_bounds (ι := ι) (B := PrimeDefectBounds.tupleGridBound ι n s k) he i).2]
  let r : ℕ → ℝ := fun j => if h : j < s then len (S ⟨j, h⟩) (stageExpression κ n x ⟨j, h⟩) + η else 0
  have hrj : ∀ i : Fin s, r i = len (S i) (stageExpression κ n x i) + η := fun i => dif_pos i.2
  have hr0 : ∀ j, 0 ≤ r j := by
    intro j
    simp only [r]
    split_ifs
    · exact add_nonneg (additionLawsExistIff.nonneg _ _) hEtaPos.le
    · exact le_rfl
  have hLenBaseLe : ∀ i : Fin s, len (S i) (relationConstraint κ n) ≤ η := fun i => hη ▸
    length_t_atoms_le_of_modEq additionLawsExistIff hN.le ⟨_, Validity.unit_mem_baseSet⟩ (baseSet_subset_stageSet i) (by linarith [top i])
      fun l hl => pointData_congruence_of_modEq hn hy (pointData_eq_on_baseSet z ρ u i l hl)
  have hLenPairLe : ∀ i j : Fin s, j < i → len (S i) (S j) ≤ η := fun i j h => by
    rw [hη]
    refine length_t_atoms_le_of_modEq additionLawsExistIff hN.le ⟨_, Validity.unit_mem_stageSet j⟩ (stageSet_mono h.le) ?_
      fun l hl => pointData_congruence_of_modEq hn hy (pointData_eq_on_earlier_stage z ρ u h.le l hl)
    have : ((j : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast (show (j : ℕ) + 1 ≤ i from h)
    show (3 + 2 * ((s : ℝ) - (i : ℕ))) * e + 2 * e ≤ (3 + 2 * ((s : ℝ) - (j : ℕ))) * e
    nlinarith
  have hLenIndexLe : ∀ i : Fin s, len (S i) (gridConstraint κ n i) ≤ η := fun i => hη ▸
    grid_extension_stage_estimate span hL hk hn hρ hu hp hN hy he additionLawsExistIff i (top i)
  have hpre : ∀ (i : Fin s) (j : ℕ), j ≤ i → len (S i) (prefixExpression κ n x j) ≤ ∑ j' ∈ Finset.range j,
      r j' + η := by
    intro i j
    induction j with
    | zero =>
      intro _
      rw [Finset.sum_range_zero, zero_add]
      exact hLenBaseLe i
    | succ j ih =>
      intro hj
      have hjs : j < s := lt_of_le_of_lt (Nat.le_of_succ_le hj) i.2
      rw [prefixExpression, dif_pos hjs, Finset.sum_range_succ]
      refine (additionLawsExistIff.inf_le _ _ _).trans ?_
      have h₁ := additionLawsExistIff.triangle (S i) (S ⟨j, hjs⟩) (stageExpression κ n x ⟨j, hjs⟩)
      have h₂ := hLenPairLe i ⟨j, hjs⟩ hj
      have h₃ : r j = _ := hrj ⟨j, hjs⟩
      have h₄ := ih (by omega)
      change _ + len (S i) (stageExpression κ n x ⟨j, hjs⟩) ≤ _
      linarith
  have hrRecBound : ∀ i : Fin s, r i ≤ 8 * (k : ℝ) ^ 4 * ∑ j ∈ Finset.range i,
      r j + (32 * k ^ 4 + 1 + 1 / baseMargin k s) * η := by
    intro i
    rw [hrj i]
    have hSumNonneg : 0 ≤ ∑ j ∈ Finset.range i, r j := Finset.sum_nonneg fun j _ => hr0 j
    have hD : len (S i) (prefixExpression κ n x i ⊓ gridConstraint κ n i ⊓ relationConstraint κ n) ≤
        ∑ j ∈ Finset.range i,
        r j + 3 * η := by
      linarith [additionLawsExistIff.inf_le (S i) (prefixExpression κ n x i ⊓ gridConstraint κ n i) (relationConstraint κ n),
          additionLawsExistIff.inf_le (S i) (prefixExpression κ n x i) (gridConstraint κ n i),
        hLenBaseLe i, hLenIndexLe i, hpre i i le_rfl]
    have hNonneg := additionLawsExistIff.nonneg (S i) (stageExpression κ n x i)
    have hsum : ((stageRule κ n x i (prefixExpression κ n x i)).pl.map fun f =>
        dp (stageRule κ n x i (prefixExpression κ n x i)).z f.ϖ * f.g).sum =
        ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
            dq i f * weightGain k s (i + 1) (x.2.2.1 i f) := by
      simp only [stageRule, List.map_map, Function.comp_def, hDp]
      exact sum_filter_univ_list_eq_finset _ _
    have hListBound := (hR _ (List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩)).trans (add_le_add
      (weighted_list_sum_le _ _ _ (∑ j ∈ Finset.range i, r j + 3 * η + η) fun f hf => by
        obtain ⟨f₀, hf₀, rfl⟩ := List.mem_map.1 hf
        refine ⟨mul_nonneg ((hGap2.1 i f₀ (List.mem_filter.1 hf₀).2).trans_eq (hDp i f₀).symm)
            (le_max_left _ _),
          add_le_add hD ?_⟩
        rw [hη]
        exact length_t_atoms_le_of_modEq additionLawsExistIff hN.le (Finset.singleton_nonempty _)
          (Finset.singleton_subset_iff.2 (pieceIndex_mem_stageSet i i f₀))
          ((add_le_add le_rfl (by linarith : 2 * e ≤ 5 * e)).trans (top i))
          fun l _ => Int.ModEq.refl _) hη.ge)
    erw [hsum] at hListBound
    change (_ - stageWeightThreshold k s (i + 1) (tupleGamma x i) - 2 * e) * len (S i)
        (stageExpression κ n x i) ≤ _ at hListBound
    have hGapFirst := hGap2.2.1 i
    have hGapSecond := hGap2.2.2 i
    have hc1 : stageScale k s 1 * errorScale k = 20 * (k : ℝ) ^ 2 * baseMargin k s := by
      unfold baseMargin; field_simp
    have hc : 20 * baseMargin k s ≤ stageScale k s (i + 1) * errorScale k :=
      calc 20 * baseMargin k s ≤ 20 * (k : ℝ) ^ 2 * baseMargin k s :=
            mul_le_mul_of_nonneg_right (by nlinarith) hθ.le
        _ ≤ _ := hc1 ▸ mul_le_mul_of_nonneg_right (first_stageCoefficient_le hk (by omega)) (errorScale_nonneg k)
    have hScaleEq : stageScale k s (i + 1) * (k : ℝ) ^ 2 / 3 =
        stageScale k s (i + 1) * errorScale k / 2 * (8 * k ^ 4) := by
      unfold errorScale; field_simp; ring
    rw [hScaleEq] at hGapSecond
    generalize ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
        dq i f * weightGain k s (i + 1) (x.2.2.1 i f) = S₀
      at hListBound hGapFirst hGapSecond
    generalize len (S i) (stageExpression κ n x i) = X at hListBound hNonneg
    generalize ∑ j ∈ Finset.range i, r j = Condition at hListBound hSumNonneg
    generalize stageScale k s (i + 1) * errorScale k = c at hc hGapFirst hGapSecond
    have h₁ : c / 2 * X ≤ (S₀ - stageWeightThreshold k s (i + 1) (tupleGamma x i) - 2 * e) * X :=
      mul_le_mul_of_nonneg_right (by nlinarith) hNonneg
    have h₂ : S₀ * (Condition + 3 * η + η) ≤ c / 2 * (8 * k ^ 4) * (Condition + 3 * η + η) :=
      mul_le_mul_of_nonneg_right hGapSecond (by linarith)
    have h₃ : η ≤ c / 2 * (1 / baseMargin k s * η) := by
      rw [← mul_assoc, mul_one_div]
      exact le_mul_of_one_le_left hEtaPos.le ((one_le_div hθ).2 (by linarith))
    have h₄ : X ≤ 8 * k ^ 4 * (Condition + 3 * η + η) + 1 / baseMargin k s * η :=
      le_of_mul_le_mul_left (a := c / 2) (by rw [mul_add, ← mul_assoc]; linarith) (by linarith)
    linarith
  have hB : 0 < (32 * (k : ℝ) ^ 4 + 1 + 1 / baseMargin k s) * η := by positivity
  have hrSumBound := partial_sum_recurrence_bound hr0 (by positivity) hB.le (fun j hj => hrRecBound ⟨j, hj⟩) s le_rfl
  have one := Finset.single_le_sum (fun j _ => hr0 j) (Finset.mem_range.2 i.2)
  have last : (8 * (k : ℝ) ^ 4 + 2) ^ s * ((32 * k ^ 4 + 1 + 1 / baseMargin k s) * η) ≤ 1 := by
    rw [← mul_assoc, hη, mul_one_div, div_le_one hSzPos]
    exact attachUnit
  have := hrj i
  change len (S i) (stageExpression κ n x i) < 1
  linarith

end ArithBounds.DiscreteRules
