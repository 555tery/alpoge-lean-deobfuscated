/- Reading edition
Combines integer log-height rewrites, list-sum conversions, error-margin bounds, and
normalized inequality rearrangement to build a core hypothesis matching evaluated
stage-datum lattice valuations.
-/

import P.ExplicitBounds.R.RuleSystemPrimeShiftBounds
import P.ExplicitBounds.S.ShiftedDefectBounds
import P.ExplicitBounds.D.DepthOneShiftCancellation
import P.ExplicitBounds.P.PairDefectAndFinitePrimeApproximation

open scoped NNReal BigOperators
noncomputable section
namespace ArithBounds.InfiniteDepthScaling
open AuxiliaryTheory ArithmeticCore ArithmeticCore.E
open AuxiliaryTheory.CoordinateModels (LatticeExpression)
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate (atomCount)

private theorem integerLogHeight_eq_log_natAbs (x : ℤ) : ArithmeticCore.integerLogHeight x = Real.log (x.natAbs : ℝ) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [ArithmeticCore.integerLogHeight]
  · have h1 : (1 : ℝ) ≤ |(x : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hx
    rw [ArithmeticCore.integerLogHeight, max_eq_right h1, Nat.cast_natAbs, Int.cast_abs]

private theorem sum_fin_getElem_eq_list_map_sum {α : Type} (F : α → ℝ) :
    ∀ l : List α, ∑ i : Fin l.length, F l[i] = (l.map F).sum
  | [] => by simp
  | a :: l => by
    change ∑ i : Fin (l.length + 1), F (a :: l)[(i : ℕ)] = _
    rw [Fin.sum_univ_succ, List.map_cons, List.sum_cons, ← sum_fin_getElem_eq_list_map_sum F l]
    simp

private theorem error_terms_le_inv_pow_six_scale {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {K : ScaleParameters d n} {m : ℕ}
    (h : K.NumericalBounds3) (hQ : K.Q = 100 * m ^ 3) :
    3 * (K.levelLambdaDivPow 2 * K.J) ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.levelScale * K.J) ∧
      4 ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.levelScale * K.J) := by
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · have := h.Q_lower_bound
      simp [hQ, h0] at this
    · exact h0
  have hσ := h.level_scale_bounds.1
  have hQAux2 := h.one_le_lambda
  have hIndexJ : 100 * (K.Q : ℝ) ^ 2 ≤ K.J :=
    (h.hundred_mul_q_pow_le_real (by norm_num : 2 < 60)).trans h.powerBound3
  have hQSqEq : (K.Q : ℝ) ^ 2 = 10000 * (m : ℝ) ^ 6 := by
    rw [show (K.Q : ℝ) = 100 * (m : ℝ) ^ 3 by exact_mod_cast hQ]
    ring
  have hJPos := h.j_pos
  have hLevelScaleLower : 57 / 100 * (K.lambdaScale * K.J) ≤ K.levelScale * K.J := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hσ hJPos.le
  rw [hQSqEq] at hIndexJ
  rw [ScaleParameters.scaled_lambda_eq_div_pow, hQSqEq, one_div_mul_eq_div, le_div_iff₀ (by positivity),
    le_div_iff₀ (by positivity)]
  refine ⟨?_, by nlinarith⟩
  calc 3 * (K.lambdaScale / (10000 * (m : ℝ) ^ 6) * K.J) * (1200 * (m : ℝ) ^ 6)
      = 9 / 25 * (K.lambdaScale * K.J) := by field_simp; ring
    _ ≤ _ := by nlinarith

private theorem normalized_rule_sum_le {κ : Type} [Fintype κ] (lm ln g : κ → ℝ) {σ J γ R I Ψ₁ psiSecond E ε : ℝ}
    (hσ : 0 < σ) (hIndexJ : 0 < J) (h6 : ∑ i, (lm i * (g i * σ) * R - ln i) ≤ I)
    (hL : I ≤ γ * σ * J * R - Ψ₁ - psiSecond + E) (hE : E ≤ ε * (σ * J)) :
    ((∑ i, lm i / J * g i) - γ) * R ≤
      ∑ i, ln i / (σ * J) - Ψ₁ / (σ * J) - psiSecond / (σ * J) + ε := by
  have hc : 0 < σ * J := mul_pos hσ hIndexJ
  have eA : ∑ i, lm i * (g i * σ) * R = σ * J * ((∑ i, lm i / J * g i) * R) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  rw [Finset.sum_sub_distrib, eA] at h6
  rw [← Finset.sum_div, ← sub_div, ← sub_div, ← sub_le_iff_le_add, le_div_iff₀ hc]
  linarith

theorem PrimeFrame.StageRepresentatives.exists_coreHypothesis_matching_eval {A : ArithmeticModel} {d :
    DegreeTheory A} (T : ArithmeticCore.RuleSystem)
    {K : ScaleParameters d T.n} {a : PrimeFrame K T.dep T.τ} (V : a.StageRepresentatives) (s :
        CoordinateModels.InfiniteDepthScaling)
    (m Q' : ℕ) (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ) (h : K.ScaleHypotheses2)
    (hyp : LatticeRealization.StandingAssumptions T s m) (hQ : K.Q = 100 * m ^ 3) (hQ' : K.Q ^ 12 ≤ Q')
    (hWitness : AdmissibleCoordinates T Q' K.J a.q y e) (hStableSupportingPoint : ∀ r ∈ T.rules, a.hasStableSupportingPoint r.ω) :
    ∃ L : LatticeRealization.AlmostSuperadditive T s m (fun v l => ArithmeticCore.integerLogHeight (y v l) / K.J) (35 * m ^ 3)
        (1 / (1200 * (m : ℝ) ^ 6)),
      ∀ x : LatticeExpression (LatticeRealization.StageAtom T), ValuedLattice.val (x.eval L.value) =
        ValuedLattice.val ((x.map (G.StageDatum.map fun v : LatticeRealization.TaggedVertex T =>
          scaleCoordinates a.q a.exponent2 y e v.1)).eval V.stageSubobject) := by
  have hU := h.numerical_bounds
  obtain ⟨hs, -, hQAux⟩ := rule_system_scale_bounds (K := K) hyp hQ
  obtain ⟨-, hadm, hz, hZAux⟩ := rescaled_shift_bounds T a Q' y e hU hQ' hWitness
  obtain ⟨hQLowerAux, hQUpperAux⟩ := error_terms_le_inv_pow_six_scale hU hQ
  have hc : 0 < K.levelScale * K.J := mul_pos hU.level_scale_pos hU.j_pos
  have hε : 0 ≤ K.levelLambdaDivPow 2 * K.J := mul_nonneg (hU.scaled_lambda_pos 2).le hU.j_pos.le
  set atomMap : LatticeRealization.StageAtom T → G.StageDatum T.dep (T.ι → ℤ) :=
    G.StageDatum.map fun v : LatticeRealization.TaggedVertex T => scaleCoordinates a.q a.exponent2 y e v.1 with hat
  let pt : Option T.V → T.ι → ℤ := fun o => o.elim 0 (scaleCoordinates a.q a.exponent2 y e)
  have hPointProperty : ∀ o, a.IsBounded2 (pt o)
    | none => fun l => by
      simp only [pt, Option.elim, Pi.zero_apply, Int.cast_zero, abs_zero]
      positivity
    | some v => hadm v
  have hEvalProperty : ∀ x : LatticeExpression (LatticeRealization.StageAtom T), A.Generated (x.eval
      fun b => V.stageSubobject (atomMap b)) := by
    intro x
    induction x with
    | atom b => exact ArithmeticModel.generated_action _ ((V.isFinite _ _).2 _)
    | sup x x' ih ih' => exact ArithmeticModel.generated_sup ih ih'
    | inf x x' ih ih' => exact ArithmeticModel.generated_inf ih ih'
  have hLabeledProperty : ∀ {b}, LatticeRealization.StageAtom.IsBounded2 T m b → a.admissibleStage (atomMap b) :=
      fun hb => ⟨hadm _, hb.1, hb.2.1⟩
  have hEvery : ∀ {x : LatticeExpression (LatticeRealization.StageAtom T)}, x.everyAtom (LatticeRealization.StageAtom.IsBounded2 T m)
      → (x.map atomMap).everyAtom a.admissibleStage :=
    fun hx => LatticeExpression.everyAtom.compose_sum (q' := a.admissibleStage) (g := fun b =>
        LatticeExpression.atom (atomMap b)) (fun _ hb => hLabeledProperty hb) hx
  have hMkLabeledZero : ∀ s t β, atomMap ⟨0, s, t, β⟩ = ⟨0, s, t, β⟩ := fun s t β => by
    simp only [hat, G.StageDatum.map]
    exact congrArg (fun z => (⟨z, s, t, β⟩ : G.StageDatum T.dep (T.ι → ℤ))) hz
  have hScaledGNonneg : ∀ r ∈ T.rules, ∀ f ∈ r.pl, 0 ≤ f.g * s.N * K.levelScale := fun r hr f hf =>
    mul_nonneg ((hQAux r hr).2 f hf).2.1 hU.level_scale_pos.le
  have hQNotDvd : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ¬ (a.q : ℕ) ∣ (y r.z f.ϖ).natAbs :=
      fun r hr f hf hd =>
    ((hWitness.sum_product_of_injective_placement r hr).1 f hf).2.1 (Int.natCast_dvd.2 hd)
  refine ⟨{
    carrier := A.M.Sub Unit
    value := fun b => V.stageSubobject (atomMap b)
    slope := fun o S => a.adjustedDegree3 (pt o) S / (K.levelScale * K.J)
    io2 := fun S S' => LocalDegreeBounds.joinDefectAway A a.q S S' / (K.levelScale * K.J)
    localDist := fun r f S S' =>
      LatticeReductionBounds.shiftedRelation A (y r.z f.ϖ).natAbs (f.g * s.N * K.levelScale) S S' /
          (K.levelScale * K.J)
    nonneg4 :=
        fun x x' => div_nonneg (LocalDegreeBounds.local_degree_estimates.hNumeratorNonneg A d a.q a.Λ _ _ (hEvalProperty x)
          (hEvalProperty x')).1 hc.le
    symm2 := fun r hr f hf S S' => by
      have h1 := (LatticeReductionBounds.lattice_reduction_estimates.1 A (y r.z f.ϖ).natAbs _ S S' (hScaledGNonneg r hr f hf)).2
      rw [div_le_iff₀ hc, integerLogHeight_eq_log_natAbs]
      calc _ ≤ _ := h1
        _ = _ := by field_simp [hU.j_pos.ne']
    triangle2 := fun r hr f hf S S' S'' => by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (LatticeReductionBounds.lattice_reduction_estimates.2.1 A _ _ S S' S'' (hScaledGNonneg r hr f hf))
          hc.le
    shiftLeft := fun r hr f hf x x' S => by
      rw [← add_div, ← add_div]
      exact div_le_div_of_nonneg_right ((LocalDegreeBounds.local_degree_estimates.shiftedRelation A d a.q _ _ (hEvalProperty x)
          (hEvalProperty x')).2.1 _ _ S
        (hScaledGNonneg r hr f hf) (hQNotDvd r hr f hf)).1 hc.le
    shiftRight := fun r hr f hf x x' S => by
      rw [← add_div, ← add_div]
      exact div_le_div_of_nonneg_right ((LocalDegreeBounds.local_degree_estimates.shiftedRelation A d a.q _ _ (hEvalProperty x)
          (hEvalProperty x')).2.1 _ _ S
        (hScaledGNonneg r hr f hf) (hQNotDvd r hr f hf)).2 hc.le
    topCondition := fun o x hx hw => by
      have h1 := V.shifted_defect_eval_le hU hs (pt o) (x.map atomMap) (hPointProperty o) (hEvery hx)
        (by rw [CoordinateModels.AuxiliaryEstimate.atomCount_map, hQ]; omega)
      rw [LatticeExpression.eval_map2] at h1
      exact (div_le_iff₀ hc).2 (h1.trans (by linarith))
    monotone2 := fun o x x' => by
      have h1 := div_le_div_of_nonneg_right
        (LocalDegreeBounds.local_degree_estimates.hNumeratorNonneg A d a.q (a.move (pt o) • a.Λ) _ _ (hEvalProperty x) (hEvalProperty
            x')).2 hc.le
      have h4 : 4 / (K.levelScale * K.J) ≤ 1 / (1200 * (m : ℝ) ^ 6) := (div_le_iff₀ hc).2 hQUpperAux
      simp only [add_div] at h1
      simp only [PrimeFrame.adjustedDegree3]
      linarith
    boundary3 := fun o b hb hf => by
      have hLabeledCases : (atomMap b).y = pt o ∨ ((atomMap b).y = 0 ∧ (atomMap b).s ≤ (atomMap b).t) ∨
          (pt o = 0 ∧ isSmallPrimeMultiple K a.q a.exponent2 (atomMap b).y) := by
        rcases o with _ | v
        · exact Or.inr (Or.inr ⟨rfl, hZAux _ (hb.2.2.2 hf)⟩)
        · rcases (hf : b.y = (v, true) ∨ LatticeRealization.StageAtom.GenericFiberDistBound T b) with h1 | ⟨h0, hst⟩
          · left
            change scaleCoordinates a.q a.exponent2 y e b.y.1 = _
            rw [h1]
            rfl
          · refine Or.inr (Or.inl ⟨?_, hst⟩)
            change scaleCoordinates a.q a.exponent2 y e b.y.1 = 0
            rw [h0]
            exact hz
      have h1 := V.neg_err_le_shifted_defect_atom hU hs (pt o) (atomMap b) (hPointProperty o) (hLabeledProperty hb) hLabeledCases
      rw [le_div_iff₀ hc]
      linarith
    compat5 := fun r hr f hf => by
      obtain ⟨hPlacementAux, hg0, hGAux⟩ := (hQAux r hr).2 f hf
      have hpos := ((hWitness.sum_product_of_injective_placement r hr).1 f hf).1
      have h1 := V.localRelSum_le_log_mul_rel h hs (scaleCoordinates a.q a.exponent2 y e r.z) f.ϖ (y r.z
          f.ϖ).natAbs
        (f.g * s.N) (G.o097893 T.dep {f.ϖ} * s.A - r.θ * s.N)
        (fun β => if G.SignedDigitExpansion.slot β ∈ ({f.ϖ} : Finset T.ι) then 1 else 0) (hadm r.z) hPlacementAux
        (mul_pos hpos (pow_pos (by exact_mod_cast a.q.2.pos) _))
        (dvd_mul_of_dvd_left (Int.natAbs_dvd.2 dvd_rfl) _) hg0 hGAux
        (fun β => by simp only [Finset.mem_singleton])
      have e1 : atomMap (G.InfiniteDepthScaling.controlled_approx_of_same_point T.dep s (0 :
          LatticeRealization.TaggedVertex T) {f.ϖ} (f.g +
          r.θ)) =
          ⟨0, fun β => if G.SignedDigitExpansion.slot β ∈ ({f.ϖ} : Finset T.ι) then 1 else 0, 0,
            G.o097893 T.dep {f.ϖ} * s.A - r.θ * s.N - f.g * s.N⟩ := by
        change (⟨scaleCoordinates a.q a.exponent2 y e T.o,
          fun β => if G.SignedDigitExpansion.slot β ∈ ({f.ϖ} : Finset T.ι) then 1 else 0, 0,
          G.o097893 T.dep {f.ϖ} * s.A - (f.g + r.θ) * s.N⟩ : G.StageDatum T.dep (T.ι →
              ℤ)) = _
        rw [hz]
        congr 1
        ring
      rw [e1, div_le_iff₀ hc]
      exact h1.trans (by linarith)
    liouville := fun r hr x x' hx hx' _ _ hw hβ hLiouvilleAux => by
      obtain ⟨hω, -⟩ := hQAux r hr
      have hw' : atomCount (x.map atomMap) + atomCount (x'.map atomMap) ≤ K.Q := by
        rw [CoordinateModels.AuxiliaryEstimate.atomCount_map, CoordinateModels.AuxiliaryEstimate.atomCount_map, hQ]
        omega
      have hMismatchZero : ∀ l, r.ω l ≠ T.τ l → scaleCoordinates a.q a.exponent2 y e r.z l = 0 :=
          fun l hl => by
        rcases hWitness.wt r hr l with h1 | ⟨-, h0⟩
        · exact absurd h1 hl
        · simp only [scaleCoordinates, h0, zero_mul]
      have hL := V.pair_bound_of_filtration_step hU hs (scaleCoordinates a.q a.exponent2 y e r.z) r.ω (r.γ * s.N)
          (x.map atomMap)
        (x'.map atomMap) (hadm r.z) (hStableSupportingPoint r hr) hω hMismatchZero (hEvery hx) (hEvery hx') hw'
        (fun β => by rw [LatticeExpression.eval_map2, ← hMkLabeledZero]; exact hβ β)
        (by rw [LatticeExpression.eval_map2, LatticeExpression.eval_map2, ← hMkLabeledZero]; exact hLiouvilleAux)
      rw [LatticeExpression.eval_map2, LatticeExpression.eval_map2] at hL
      have hcop : Pairwise fun i j : Fin r.pl.length =>
          Nat.Coprime (y r.z r.pl[i].ϖ).natAbs (y r.z r.pl[j].ϖ).natAbs :=
              by
        intro i j hij
        have hRuleAux := (hWitness.sum_product_of_injective_placement r hr).2
        rcases lt_or_gt_of_ne hij with h1 | h1
        · exact Int.isCoprime_iff_gcd_eq_one.1 (List.pairwise_iff_getElem.1 hRuleAux i j i.2 j.2 h1)
        · exact Nat.Coprime.symm
            (Int.isCoprime_iff_gcd_eq_one.1 (List.pairwise_iff_getElem.1 hRuleAux j i j.2 i.2 h1))
      have h6 := (LocalDegreeBounds.local_degree_estimates.shiftedRelation A d a.q _ _ (hEvalProperty x) (hEvalProperty x')).2.2 (Fin
          r.pl.length)
        (fun i => (y r.z r.pl[i].ϖ).natAbs) (fun i => r.pl[i].g * s.N * K.levelScale)
        (fun i => hScaledGNonneg r hr _ (List.getElem_mem i.2)) (fun i => hQNotDvd r hr _ (List.getElem_mem i.2))
        hcop
      simp only [← integerLogHeight_eq_log_natAbs] at h6
      have key := normalized_rule_sum_le (κ := Fin r.pl.length)
          (fun i => ArithmeticCore.integerLogHeight (y r.z r.pl[i].ϖ))
        (fun i => LatticeReductionBounds.shiftedRelation A (y r.z r.pl[i].ϖ).natAbs (r.pl[i].g * s.N * K.levelScale)
          (x.eval fun b => V.stageSubobject (atomMap b)) (x'.eval fun b => V.stageSubobject (atomMap b)))
        (fun i => r.pl[i].g * s.N) hU.level_scale_pos hU.j_pos
        (R := ValuedLattice.rel (x.eval fun b => V.stageSubobject (atomMap b))
          (x'.eval fun b => V.stageSubobject (atomMap b)))
        h6 hL (ε := 1 / (1200 * (m : ℝ) ^ 6)) (by linarith only [hQLowerAux, hε])
      rw [← sum_fin_getElem_eq_list_map_sum, ← sum_fin_getElem_eq_list_map_sum]
      exact key }, fun x => congrArg ValuedLattice.val (LatticeExpression.eval_map2 V.stageSubobject atomMap x).symm⟩

end ArithBounds.InfiniteDepthScaling
