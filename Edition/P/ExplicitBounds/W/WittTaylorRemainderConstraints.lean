/- Reading edition
Combines degree estimates for stage variables and their differences with translated
monomial bounds to establish the constraint on a truncated Witt Taylor remainder.
-/

import P.ExplicitBounds.P.PrimeDefectBoundStatements
import P.CoordinateModels.W.WittTaylorOperatorsAndTranslation
import P.CoordinateModels.W.WittWeightFiltrationsAndAnnihilators
import P.CoordinateModels.W.WeightSubmoduleMonotonicity
import P.ExplicitBounds.S.StageScaleGrowthAndMarginBounds

section

noncomputable section
namespace ArithBounds.PrimeDefectBounds
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
open AuxiliaryTheory.CoordinateModels (LatticeExpression)
open AuxiliaryTheory.CoordinateModels.WittPolynomials.WeightBounds (relax_weight_bound mem_weightAtMost_of_filtration
    translate_mem_weightAtLeast_of_filtration mem_weightAbove_of_atLeast
  indicatorWeight_univ indicatorWeight_nonneg)

section PrimeParameters
variable {p : ℕ} [Fact p.Prime] {σ : Type} {m : ℕ}
  {L : Type} [DecidableEq L] {dep : L → ℕ} {K : Type} [CommRing K] {γ : ℝ}

private theorem witt_degree_bound_sub {S : Type} [CommRing S] {Φ : WittAuxiliary.Filtration2 S} {g : ℤ} {a b : WittVector p S}
    (ha : WittAuxiliary.HasWittDegreeBound Φ g m a) (hb : WittAuxiliary.HasWittDegreeBound Φ g m b) :
        WittAuxiliary.HasWittDegreeBound Φ g m (a - b) :=
  sub_eq_add_neg a b ▸ ha.add hb.neg2

private theorem eval_monomial_mem_slot_filtration [Fintype σ] [DecidableEq σ] {S : Type} [CommRing S]
    [Algebra K S] {Φ : WittAuxiliary.Filtration2 S} (hm : Monotone Φ.F) (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0)
    {z : CoordinateFamily p σ S} {g : ℤ} (hz : ∀ l, WittAuxiliary.HasWittDegreeBound Φ g m (z l)) (I :
        WittMultiIndex (fun _ : σ => m + 1)) (c : K) :
    ev K _ z (monomial I c) ∈ Φ.F (g * ∑ l, (slotDegree p I l : ℤ)) :=
  ev_mem_filtration_of_slot_bound Φ hm hK (g := fun _ => g) (fun l j hj => hz l j (Nat.lt_succ_iff.1 hj)) fun a ha => by
    rw [Finset.mem_singleton.1 (support_monomial_subset ha), Finset.mul_sum]

private theorem scaled_slot_sum_eq_indexWeight [Fintype σ] [DecidableEq σ] (g : ℤ)
    (I : WittMultiIndex (fun _ : σ => m + 1)) :
    ((g * ∑ l, (slotDegree p I l : ℤ) : ℤ) : ℝ) * p / (p : ℝ) ^ (m + 1) = g * indexWeight p 1 I := by
  rw [indexWeight_eq_sum]
  push_cast
  simp only [Pi.one_apply, one_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem eval_monomial_mem [Finite σ] (hn : ∀ l, dep l ≤ m + 1) {T : Finset L}
    {z : CoordinateFamily p σ (CoordPolynomial K dep)} {g : ℤ} (hz : ∀ l, WittAuxiliary.HasWittDegreeBound
        (weightFiltration p dep K (m + 1) T) g m (z l))
    (I : WittMultiIndex (fun _ : σ => m + 1)) (c : K) :
    ev K _ z (monomial I c) ∈ weightAtMost p dep K (indicatorWeight2 T) (g * indexWeight p 1 I) := by
  classical
  have := Fintype.ofFinite σ
  rw [← scaled_slot_sum_eq_indexWeight]
  exact mem_weightAtMost_of_filtration hn (eval_monomial_mem_slot_filtration (Φ := weightFiltration p dep K (m + 1) T)
    (WittAuxiliary.weightFiltration_monotone _) (fun c => WittAuxiliary.C_mem_weightFiltration _ c) hz I c)

theorem eval_mem_weightAtMost [Finite σ] (hn : ∀ l, dep l ≤ m + 1) {T : Finset L}
    {z : CoordinateFamily p σ (CoordPolynomial K dep)} {g : ℤ} (hg : 0 ≤ g)
    (hz : ∀ l, WittAuxiliary.HasWittDegreeBound (weightFiltration p dep K (m + 1) T) g m (z l)) {A :
        CoordPolynomial K (fun _ : σ => m + 1)}
    (hA : A ∈ weightAtMost p _ K 1 γ) :
    ev K _ z A ∈ weightAtMost p dep K (indicatorWeight2 T) (g * γ) := by
  rw [A.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => relax_weight_bound (fun _ => le_rfl) ?_
    (eval_monomial_mem hn hz a _)
  exact mul_le_mul_of_nonneg_left (mem_weightAtMost_iff.1 hA a ha) (by exact_mod_cast hg)

theorem eval_monomial_translated_weight_gt [Finite σ] (hn : ∀ l, dep l ≤ m + 1) {T : Finset L}
    {y : CoordinateFamily p L K} {z : CoordinateFamily p σ (CoordPolynomial K dep)}
    (hz : ∀ l, WittAuxiliary.HasWittDegreeBound (vanishingFiltration dep K (m + 1) T y) (-1) m (z l)) {I :
        WittMultiIndex (fun _ : σ => m + 1)}
    (hI : γ < indexWeight p 1 I) :
    ev K _ z (monomial I 1) ∈ translatedWeightAbove dep K y (indicatorWeight2 T) γ := by
  classical
  have := Fintype.ofFinite σ
  have h := eval_monomial_mem_slot_filtration (K := K) (Φ := vanishingFiltration dep K (m + 1) T y)
    (fun _ _ hxy _ hP => WittAuxiliary.weightFiltration_monotone _ hxy hP)
    (fun c => by
      change translateWitt dep K y (algebraMap K _ c) ∈ (WittAuxiliary.weightFiltration2 K _).F 0
      rw [AlgHom.commutes]
      exact WittAuxiliary.C_mem_weightFiltration _ c) hz I 1
  rw [neg_mul] at h
  have h' := translate_mem_weightAtLeast_of_filtration hn h
  rw [scaled_slot_sum_eq_indexWeight, Int.cast_one, one_mul] at h'
  exact mem_weightAbove_of_atLeast hI h'

end PrimeParameters

private theorem mem_expressionSubmodule_fold {L V : Type} [DecidableEq L] {p : ℕ}
    [Fact p.Prime] {dep : L → ℕ} {N : ℝ} {y : V → L → ℤ} {q : truncatedSpace p dep (PrimeCoordinates.PrimeFieldClosure p) N}
    (x₀ : LatticeExpression (ArithmeticCore.Constraint L V)) (l : List (LatticeExpression (ArithmeticCore.Constraint L V)))
    (h0 : q ∈ ArithmeticCore.ConstantTuple2.expressionSubmodule p dep N y x₀) (hl : ∀ w ∈ l,
        q ∈ ArithmeticCore.ConstantTuple2.expressionSubmodule p dep N y w) :
    q ∈ ArithmeticCore.ConstantTuple2.expressionSubmodule p dep N y (LatticeExpression.joinExpressions x₀ l) := by
  induction l with
  | nil => exact h0
  | cons a l ih =>
    exact Submodule.mem_inf.2 ⟨hl a (List.mem_cons_self ..),
      ih fun w hw => hl w (List.mem_cons_of_mem _ hw)⟩

section points
variable {ι κ φ : Type} {m s : ℕ} {p : ℕ} [Fact p.Prime]

variable (p) in
def stageVariables (i : Fin s) : CoordinateFamily p ι (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p)
    (defectDepth ι κ φ (m + 1) s)) :=
  fun l => defectVariables (κ := κ) (φ := φ) (n := m + 1) p (.inr (.inr (.inr (.inl (i, l)))))

variable (p) in
def baseVariables : CoordinateFamily p ι (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (defectDepth ι κ φ (m + 1) s)) :=
  fun l => defectVariables (κ := κ) (φ := φ) (n := m + 1) p (.inl l)

theorem stage_add_difference_eq_base (i : Fin s) :
    stageVariables (κ := κ) (φ := φ) (m := m) p i + stageDifference (κ := κ) (φ := φ) (n := m + 1) p i =
      baseVariables (ι := ι) (κ := κ) (φ := φ) (m := m) (s := s) p := by
  funext l
  simp only [Pi.add_apply, stageVariables, baseVariables, stageDifference]
  abel

theorem eval_baseVariables_eq_embedBase :
    ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => m + 1) (baseVariables (κ := κ) (φ := φ) (m := m) (s := s) p) =
      embedBase (κ := κ) (φ := φ) (s := s) p (m + 1) := by
  refine algHom_ext fun v => ?_
  rw [ev_X, embedBase, rename_X]
  change (wittVariables p (defectDepth ι κ φ (m + 1) s) (PrimeCoordinates.PrimeFieldClosure p) (.inl v.1.1)).coeff v.1.2 = _
  simp only [wittVariables, WittVector.coeff_mk,
    show v.1.2 < defectDepth ι κ φ (m + 1) s (.inl v.1.1) from v.2, ↓reduceDIte]
  rfl

theorem eval_stageVariables_eq_embedStage (i : Fin s) :
    ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => m + 1) (stageVariables (κ := κ) (φ := φ) (m := m) p i) =
      embedStage (κ := κ) (φ := φ) p i := by
  refine algHom_ext fun v => ?_
  rw [ev_X, embedStage, rename_X]
  change (wittVariables p (defectDepth ι κ φ (m + 1) s) (PrimeCoordinates.PrimeFieldClosure p)
    (.inr (.inr (.inr (.inl (i, v.1.1)))))).coeff v.1.2 = _
  simp only [wittVariables, WittVector.coeff_mk,
    show v.1.2 < defectDepth ι κ φ (m + 1) s (.inr (.inr (.inr (.inl (i, v.1.1))))) from v.2,
    ↓reduceDIte]
  rfl

private theorem defectVariable_degree_bound [Finite (PrimeDefects ι κ φ s)] (T : Finset (PrimeDefects ι κ φ s))
    (t : PrimeDefects ι κ φ s) (ht : defectDepth ι κ φ (m + 1) s t = m + 1) :
    WittAuxiliary.HasWittDegreeBound (weightFiltration p (defectDepth ι κ φ (m + 1) s) (PrimeCoordinates.PrimeFieldClosure p) (m + 1) T)
      (if t ∈ T then 1 else 0) m (defectVariables (κ := κ) (φ := φ) (n := m + 1) p t) :=
  have := Fintype.ofFinite (PrimeDefects ι κ φ s)
  (genericWitt_degreeBound T t m).of_eq2 (by rw [ht, Nat.sub_self, pow_zero])

theorem stageDifference_degree_bound [Finite (PrimeDefects ι κ φ s)] (T : Finset (PrimeDefects ι κ φ s))
    (i : Fin s) (l : ι) :
    WittAuxiliary.HasWittDegreeBound (weightFiltration p (defectDepth ι κ φ (m + 1) s)
        (PrimeCoordinates.PrimeFieldClosure p) (m + 1) T) 1 m
      (stageDifference (κ := κ) (φ := φ) (n := m + 1) p i l) :=
  have h t (ht : defectDepth ι κ φ (m + 1) s t = m + 1) :=
    (defectVariable_degree_bound (p := p) T t ht).mono (WittAuxiliary.weightFiltration_monotone _) (by split_ifs <;> norm_num)
  witt_degree_bound_sub (h _ rfl) (h _ rfl)

variable [Fintype ι] [Fintype κ] [Fintype φ]

theorem stageVariables_degree_bound (i : Fin s) (l : ι) :
    WittAuxiliary.HasWittDegreeBound (weightFiltration p (defectDepth ι κ φ (m + 1) s)
        (PrimeCoordinates.PrimeFieldClosure p) (m + 1) Finset.univ) 1 m
      (stageVariables (κ := κ) (φ := φ) (m := m) p i l) :=
  (defectVariable_degree_bound Finset.univ _ rfl).of_eq2 (by simp)

theorem later_stage_degree_bound_zero {i i' : Fin s} (hi : i' < i) (l : ι) :
    WittAuxiliary.HasWittDegreeBound (weightFiltration p (defectDepth ι κ φ (m + 1) s)
        (PrimeCoordinates.PrimeFieldClosure p) (m + 1) (stageSlots κ i'))
      0 m (stageVariables (κ := κ) (φ := φ) (m := m) p i l) := by
  have h : (.inr (.inr (.inr (.inl (i, l)))) : PrimeDefects ι κ φ s) ∉ stageSlots κ i' := by
    simp [stageSlots, not_le.2 hi]
  exact (defectVariable_degree_bound (stageSlots κ i') _ rfl).of_eq2 (by simp [h])

theorem stageDifference_translated_bound (i : Fin s) (y : PrimeDefects ι κ φ s → ℤ)
    (hy : ∀ l, y (.inr (.inr (.inr (.inl (i, l))))) ≡ y (.inl l) [ZMOD (p : ℤ) ^ (m + 1)])
    (l : ι) :
    WittAuxiliary.HasWittDegreeBound (vanishingFiltration (defectDepth ι κ φ (m + 1) s)
        (PrimeCoordinates.PrimeFieldClosure p) (m + 1) (stageSlots κ i)
      (integerWittPoint p _ y)) (-1) m (stageDifference (κ := κ) (φ := φ) (n := m + 1) p i l) := by
  set R := CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (defectDepth ι κ φ (m + 1) s)
  set Φ := vanishingFiltration (defectDepth ι κ φ (m + 1) s) (PrimeCoordinates.PrimeFieldClosure p) (m + 1) (stageSlots κ i)
    (integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p) y)
  have hmem (t : PrimeDefects ι κ φ s) (ht : t ∈ stageSlots κ i)
      (hd : defectDepth ι κ φ (m + 1) s t = m + 1) :
      WittAuxiliary.HasWittDegreeBound Φ (-1) m (wittVariables p (defectDepth ι κ φ (m + 1) s)
          (PrimeCoordinates.PrimeFieldClosure p) t - integerWittPoint p R y t) := by
    have h := sub_const_vanishing_degree_bound (dep := defectDepth ι κ φ (m + 1) s) (K := PrimeCoordinates.PrimeFieldClosure p)
      (n := m + 1) (stageSlots κ i) (integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p) y) t (m := m) (by omega)
    rw [ite_eq_left ht, hd, Nat.sub_self, pow_zero, CoordinateFamily.map_integer_family] at h
    exact h
  have hE :
      WittAuxiliary.HasWittDegreeBound Φ (-1) m (integerWittPoint p R y (.inl l) - integerWittPoint p R y (.inr
          (.inr (.inr (.inl (i, l)))))) := by
    intro j hj
    have ht : WittVector.truncate (m + 1)
        (integerWittPoint p R y (.inl l) - integerWittPoint p R y (.inr (.inr (.inr (.inl (i, l)))))) = 0 := by
      rw [map_sub, truncate_integer_family_of_mod_eq (z' := fun _ => y (.inl l)) (hy l), sub_eq_zero]
      rfl
    have h2 := congrArg (TruncatedWittVector.coeff ⟨j, Nat.lt_succ_of_le hj⟩) ht
    rw [WittVector.coeff_truncate] at h2
    rw [h2]
    simp
  have hLeftMem := hmem (.inl l) (by simp [stageSlots]) rfl
  have hPairMem := hmem (.inr (.inr (.inr (.inl (i, l))))) (by simp [stageSlots]) rfl
  have key : stageDifference (κ := κ) (φ := φ) (n := m + 1) p i l =
      (wittVariables p _ (PrimeCoordinates.PrimeFieldClosure p) (.inl l) - integerWittPoint p R y (.inl l) -
        (wittVariables p _ (PrimeCoordinates.PrimeFieldClosure p) (.inr (.inr (.inr (.inl (i, l))))) -
          integerWittPoint p R y (.inr (.inr (.inr (.inl (i, l))))))) +
      (integerWittPoint p R y (.inl l) - integerWittPoint p R y (.inr (.inr (.inr (.inl (i, l)))))) := by
    unfold stageDifference defectVariables
    abel
  rw [key]
  exact (witt_degree_bound_sub hLeftMem hPairMem).add hE

end points

theorem taylor_remainder_constraint : TaylorRemainderConstraint := by
  intro _ ι κ φ _ _ _ n s k _ _ _ hn _ _ z ρ u p _ N y' hcong i C A indexBound auxParam _ hC hA hN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  classical
  have hIndexAux := defectDepth_le (ι := ι) (κ := κ) (φ := φ) (s := s) hn
  set hTheta3 := 2 * baseMargin k s * N
  set term : WittMultiIndex (fun _ : ι => m + 1) → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p)
      (defectDepth ι κ φ (m + 1) s) := fun J =>
    embedStage (κ := κ) (φ := φ) p i (D p (PrimeCoordinates.PrimeFieldClosure p) J C) *
      ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => m + 1) (stageDifference (κ := κ) (φ := φ) (n := m + 1) p i)
        (monomial J 1) with hValLe7
  set S := (wittAdditionPullback p (fun _ : ι => m + 1) (PrimeCoordinates.PrimeFieldClosure p) C).support
  have hEqSumTerms : embedBase (κ := κ) (φ := φ) (s := s) p (m + 1) C = ∑ J ∈ S, term J := by
    rw [← eval_baseVariables_eq_embedBase (κ := κ) (φ := φ) (m := m) (s := s) (p := p),
      ← stage_add_difference_eq_base (ι := ι) (κ := κ) (φ := φ) (m := m) (p := p) i,
      ev_add_taylor _ _ _ (Finset.Subset.refl _)]
    exact Finset.sum_congr rfl fun J _ => by rw [eval_stageVariables_eq_embedStage]
  have hTermMem (J : WittMultiIndex (fun _ : ι => m + 1)) : term J ∈ weightAtMost p _ _ 1 indexBound := by
    have hB := eval_mem_weightAtMost hIndexAux zero_le_one (stageVariables_degree_bound (p := p) i) (deriv_mem_weightedDegLe J hC)
    have hH := eval_monomial_mem hIndexAux (stageDifference_degree_bound (p := p) Finset.univ i) J 1
    rw [eval_stageVariables_eq_embedStage, indicatorWeight_univ] at hB
    rw [indicatorWeight_univ] at hH
    exact relax_weight_bound (fun _ => le_rfl) (by simp) (mul_mem_weightAtMost hB hH)
  have hoff (J : WittMultiIndex (fun _ : ι => m + 1)) (hIndexJ : indexWeight p 1 J ≤ hTheta3) (i' : Fin s) (hi' : i' < i) :
      term J ∈ weightAtMost p _ _ (indicatorWeight2 (stageSlots κ i')) hTheta3 := by
    have hB := eval_mem_weightAtMost hIndexAux le_rfl (later_stage_degree_bound_zero (p := p) hi') (deriv_mem_weightedDegLe J hC)
    have hH := eval_monomial_mem hIndexAux (stageDifference_degree_bound (p := p) (stageSlots κ i') i) J 1
    rw [eval_stageVariables_eq_embedStage] at hB
    exact relax_weight_bound (fun _ => le_rfl) (by simpa using hIndexJ) (mul_mem_weightAtMost hB hH)
  refine ⟨S.filter (fun J => indexWeight p 1 J ≤ hTheta3), fun J hIndexJ => ?_, ?_⟩
  · have hJ' := (Finset.mem_filter.1 hIndexJ).2
    exact ⟨hJ', hTermMem J, hoff J hJ'⟩
  have hsplit : embedBase (κ := κ) (φ := φ) (s := s) p (m + 1) C * A -
      ∑ J ∈ S.filter (fun J => indexWeight p 1 J ≤ hTheta3), term J * A =
        ∑ J ∈ S.filter (fun J => ¬ indexWeight p 1 J ≤ hTheta3), term J * A := by
    rw [hEqSumTerms, Finset.sum_mul, ← Finset.sum_filter_add_sum_filter_not S (fun J => indexWeight p 1 J ≤ hTheta3)]
    exact add_sub_cancel_left _ _
  rw [hsplit]
  have hFilteredSumMulMem (g : ι → Fin (tupleGridBound ι (m + 1) s k + 1)) :
      ∑ J ∈ S.filter (fun J => ¬ indexWeight p 1 J ≤ hTheta3), term J * A ∈
        translatedWeightAbove (defectDepth ι κ φ (m + 1) s) (PrimeCoordinates.PrimeFieldClosure p)
            (integerWittPoint p _ (y' (.inr (.inr (i, g)))))
          (indicatorWeight2 (stageSlots κ i)) hTheta3 := by
    have hy (l : ι) : y' (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l))))) ≡
        y' (.inr (.inr (i, g))) (.inl l) [ZMOD (p : ℤ) ^ (m + 1)] := by
      have h2 := hcong (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l)))))
      simp only [evaluationTuple, le_refl, ↓reduceIte] at h2
      exact h2.trans (hcong (.inr (.inr (i, g))) (.inl l)).symm
    refine Submodule.sum_mem _ fun J hIndexJ => ?_
    have hI := eval_monomial_translated_weight_gt hIndexAux (stageDifference_translated_bound (p := p) i _ hy)
      (not_le.1 (Finset.mem_filter.1 hIndexJ).2)
    have e : term J * A = ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => m + 1)
        (stageDifference (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) *
          (embedStage (κ := κ) (φ := φ) p i (D p (PrimeCoordinates.PrimeFieldClosure p) J C) * A) := by
      simp only [hValLe7]
      ring
    rw [e]
    exact mul_mem_vanishing_space (indicatorWeight_nonneg _) hI _
  refine ⟨Submodule.sum_mem _ fun J _ => mem_weight_lt_iff.2 fun a ha =>
    (mem_weightAtMost_iff.1 (mul_mem_weightAtMost (hTermMem J) hA) a ha).trans_lt hN, ?_⟩
  exact mem_expressionSubmodule_fold _ _ (hFilteredSumMulMem _) fun w hw => by
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact hFilteredSumMulMem g

end ArithBounds.PrimeDefectBounds
