/- Reading edition
Bounds the total atom count of lifted rule expressions and combines weighted lattice
inequalities with approximation estimates to obtain good prime lifts.
-/

import P.PrimeSelection.U.UniformPrimeSelectionReductions
import P.PrimeSelection.P.PrimeLatticeApproximationFromScale
import P.Arithmetic.L.LiftedRuleCriterionAssembly

noncomputable section
namespace ArithmeticCore.PrimeBounds
open AuxiliaryTheory E E.LiftedConstraints E.LiftedConstraints.isWindowWeight
open AuxiliaryTheory.CoordinateModels (LatticeExpression InfiniteDepthScaling)
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate (atomCount)

private theorem sum_map_le_add_length_mul {α : Type} (l : List α) (X Y : α → ℝ) (c : ℝ)
    (h : ∀ f ∈ l, X f ≤ Y f + c) : (l.map X).sum ≤ (l.map Y).sum + l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
    have h1 := h a (by simp)
    have h2 := ih fun f hf => h f (by simp [hf])
    linarith

private theorem sum_map_mul_right2 {α : Type} (l : List α) (u : α → ℝ) (N : ℝ) :
    (l.map fun f => u f * N).sum = (l.map u).sum * N := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, add_mul]

def ruleLatticeList (T : RuleSystem) (grading_rep : T.V → ℝ) (s : InfiniteDepthScaling) : List (LatticeExpression (FieldInequalityAt T)) := T.rules.flatMap fun r =>
  up T s true (ruleThresholdAtom grading_rep r) :: (up T s true (ruleThresholdAtom grading_rep r) ⊓ up T s false (r.K T.o)) :: r.pl.flatMap fun f =>
    [up T s true (ruleThresholdAtom grading_rep r) ⊓ up T s false f.P, up T s true (ruleThresholdAtom grading_rep r) ⊓ up T s true (.atom (.t r.z {f.ϖ} r.θ))]

variable {T : RuleSystem} {grading_rep : T.V → ℝ} {s : InfiniteDepthScaling} {m : ℕ}

theorem rule_constraint_withinBounds (h : satisfiesStageHypotheses T s m) (hl : ∀ r ∈ T.rules, 0 ≤ grading_rep r.z ∧ grading_rep r.z ≤ T.k) {r : Rule2 T.ι T.V}
    (hr : r ∈ T.rules) : (Constraint.t r.z r.T (grading_rep r.z) : Constraint T.ι T.V).withinBounds T.k :=
  ⟨(show (Constraint.t r.z r.T r.θ : Constraint T.ι T.V).withinBounds T.k from (h.wf.rule r hr).1).1, hl r hr⟩

theorem ruleLatticeList_properties (h : satisfiesStageHypotheses T s m) (hl : ∀ r ∈ T.rules, 0 ≤ grading_rep r.z ∧ grading_rep r.z ≤ T.k) :
    (∀ x ∈ ruleLatticeList T grading_rep s, x.everyAtom (FieldInequalityAt.withinBounds T m) ∧ atomCount x ≤ 35 * m ^ 3) ∧
    ((ruleLatticeList T grading_rep s).map atomCount).sum ≤ 35 * m ^ 3 ∧ ∀ r ∈ T.rules, up T s true (ruleThresholdAtom grading_rep r) ∈ ruleLatticeList T grading_rep s ∧
      (up T s true (ruleThresholdAtom grading_rep r) ⊓ up T s false (r.K T.o)) ∈ ruleLatticeList T grading_rep s ∧
      ∀ f ∈ r.pl, (up T s true (ruleThresholdAtom grading_rep r) ⊓ up T s false f.P) ∈ ruleLatticeList T grading_rep s ∧
        (up T s true (ruleThresholdAtom grading_rep r) ⊓ up T s true (.atom (.t r.z {f.ϖ} r.θ))) ∈ ruleLatticeList T grading_rep s := by
  have hk : T.k ≤ m := h.k
  have hRulesWithin : ∀ r ∈ T.rules, (up T s true (ruleThresholdAtom grading_rep r)).everyAtom (FieldInequalityAt.withinBounds T m) := fun r hr =>
    (up_true_t_atom_bounds_and_support T s m h r.z r.T _ (rule_constraint_withinBounds h hl hr)).mono fun _ ha => ha.1
  have hRuleKAtoms : ∀ r ∈ T.rules, (up T s false (r.K T.o)).everyAtom (FieldInequalityAt.withinBounds T m) := fun r hr =>
    (up_false_atom_bounds_and_support T s m h _ (h.wf.rule r hr).2.1).mono fun _ ha => ha.1
  have hPremiseAtoms : ∀ r ∈ T.rules, ∀ f ∈ r.pl, (up T s false f.P).everyAtom (FieldInequalityAt.withinBounds T m) := fun r hr f hf =>
    (up_false_atom_bounds_and_support T s m h _ ((rule_K_atomCount_and_piece_bounds2 T h.wf r hr).2 f hf).1).mono fun _ ha => ha.1
  have hTagAtoms : ∀ r ∈ T.rules, ∀ f ∈ r.pl,
      (up T s true (.atom (.t r.z {f.ϖ} r.θ))).everyAtom (FieldInequalityAt.withinBounds T m) := fun r hr f hf =>
    (up_true_t_atom_bounds_and_support T s m h r.z {f.ϖ} r.θ ((rule_component_bounds_of_wellFormed T h.wf T.k le_rfl r hr).2.2.2.2.2.2 f hf).2.2.2.2).mono fun _ ha => ha.1
  have imported_bound_spec : ∀ x ∈ ruleLatticeList T grading_rep s, x.everyAtom (FieldInequalityAt.withinBounds T m) := by
    intro x hx
    obtain ⟨r, hr, hx⟩ := List.mem_flatMap.1 hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hRulesWithin r hr
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨hRulesWithin r hr, hRuleKAtoms r hr⟩
    obtain ⟨f, hf, hx⟩ := List.mem_flatMap.1 hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨hRulesWithin r hr, hPremiseAtoms r hr f hf⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨hRulesWithin r hr, hTagAtoms r hr f hf⟩
    · simp at hx
  set c := 7 * m ^ 2
  have hInd2 : ∀ (b : Bool) x, atomCount (up T s b x) ≤ c * atomCount x := fun b x => atomCount_up_le T s m h b x
  have hRuleBound : ∀ r ∈ T.rules,
      ((up T s true (ruleThresholdAtom grading_rep r) :: (up T s true (ruleThresholdAtom grading_rep r) ⊓ up T s false (r.K T.o)) :: r.pl.flatMap fun f =>
        [up T s true (ruleThresholdAtom grading_rep r) ⊓ up T s false f.P, up T s true (ruleThresholdAtom grading_rep r) ⊓ up T s true (.atom (.t r.z {f.ϖ} r.θ))]).map
          atomCount).sum ≤ c * (3 * atomCount (r.K T.o)) := by
    intro r hr
    have hS1 : atomCount (up T s true (ruleThresholdAtom grading_rep r)) ≤ c := by simpa [ruleThresholdAtom, atomCount] using hInd2 true (ruleThresholdAtom grading_rep r)
    have hK := hInd2 false (r.K T.o)
    have hLiftedConstraints : ((r.pl.flatMap fun f =>
        [up T s true (ruleThresholdAtom grading_rep r) ⊓ up T s false f.P, up T s true (ruleThresholdAtom grading_rep r) ⊓ up T s true (.atom (.t r.z {f.ϖ} r.θ))]).map
          atomCount).sum ≤ (r.pl.map fun f => c * (atomCount f.P + 1 + 1 + 1)).sum := by
      refine sum_map_flat_map_le_sum_map _ _ _ r.pl fun f _ => ?_
      have h1 := hInd2 false f.P
      have h2 : atomCount (up T s true (.atom (.t r.z {f.ϖ} r.θ))) ≤ c := by simpa [atomCount] using hInd2 true (.atom (.t r.z {f.ϖ} r.θ))
      show atomCount (up T s true (ruleThresholdAtom grading_rep r)) + atomCount (up T s false f.P) +
        (atomCount (up T s true (ruleThresholdAtom grading_rep r)) + atomCount (up T s true (.atom (.t r.z {f.ϖ} r.θ))) + 0) ≤ _
      nlinarith
    have hAtomCount2 := (rule_K_atomCount_and_piece_bounds2 T h.wf r hr).1
    have htwo : (r.pl.map fun f => atomCount f.P + 1 + 1 + 1).sum ≤ (r.pl.map fun f => 2 * (atomCount f.P + 1)).sum :=
      sum_map_le_sum_map_of_mem _ _ r.pl fun f _ => by
        have := AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate.one_le_atomCount f.P
        omega
    rw [List.sum_map_mul_left] at hLiftedConstraints htwo
    have e1 := Nat.mul_le_mul_left c htwo
    have e2 : c * atomCount (r.K T.o) = c + c * (r.pl.map fun f => atomCount f.P + 1).sum := by rw [hAtomCount2]; ring
    have e0 : atomCount (up T s true (ruleThresholdAtom grading_rep r) ⊓ up T s false (r.K T.o)) =
        atomCount (up T s true (ruleThresholdAtom grading_rep r)) + atomCount (up T s false (r.K T.o)) := rfl
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, e0]
    linarith
  have hSumAtomCountLe : ((ruleLatticeList T grading_rep s).map atomCount).sum ≤ 35 * m ^ 3 := by
    have h1 := sum_map_flat_map_le_sum_map _ atomCount (fun r => c * (3 * atomCount (r.K T.o))) T.rules hRuleBound
    have h2 : (T.rules.map fun r => c * (3 * atomCount (r.K T.o))).sum = c * 3 * (T.rules.map fun r => atomCount (r.K T.o)).sum := by
      rw [← List.sum_map_mul_left]; simp [Nat.mul_assoc]
    have h3 := h.wf.size
    calc ((ruleLatticeList T grading_rep s).map atomCount).sum ≤ c * 3 * (T.rules.map fun r => atomCount (r.K T.o)).sum := h2 ▸ h1
      _ ≤ 7 * m ^ 2 * 3 * m := Nat.mul_le_mul_left _ (h3.trans hk)
      _ ≤ 35 * m ^ 3 := by ring_nf; omega
  refine ⟨fun x hx => ⟨imported_bound_spec x hx, (le_list_sum_of_mem2 _ _ (List.mem_map_of_mem hx)).trans hSumAtomCountLe⟩, hSumAtomCountLe, ?_⟩
  intro r hr
  have mem : ∀ x, x ∈ (up T s true (ruleThresholdAtom grading_rep r) :: (up T s true (ruleThresholdAtom grading_rep r) ⊓ up T s false (r.K T.o)) :: r.pl.flatMap fun f =>
      [up T s true (ruleThresholdAtom grading_rep r) ⊓ up T s false f.P, up T s true (ruleThresholdAtom grading_rep r) ⊓ up T s true (.atom (.t r.z {f.ϖ} r.θ))]) →
      x ∈ ruleLatticeList T grading_rep s := fun x hx => List.mem_flatMap.2 ⟨r, hr, hx⟩
  refine ⟨mem _ (List.mem_cons_self ..), mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), fun f hf => ⟨?_, ?_⟩⟩
  · exact mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨f, hf, by simp⟩)))
  · exact mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨f, hf, by simp⟩)))

section
variable {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ} (L : LatticeModel2 T s m dp w ε)

theorem rule_error_le (hH : satisfiesStageHypotheses T s m) (hε : 0 ≤ ε) (hw : 14 * m ^ 3 ≤ w) {r : Rule2 T.ι T.V} (hr : r ∈ T.rules)
    {f : RulePiece T.ι T.V} (hf : f ∈ r.pl) (S : L.𝔏) :
    L.finiteIndex r f S (L.ev T false (r.K T.o)) ≤ dp r.z f.ϖ * (f.g * s.N) * (ValuedLattice.rel S (L.ev T false f.P) +
      ValuedLattice.rel S (L.ev T true (.atom (.t r.z {f.ϖ} r.θ)))) + 10 * w * ε := by
  set K := L.ev T false (r.K T.o)
  set P := L.ev T false f.P
  set O := L.ev T false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))
  set thetaEval := L.ev T true (.atom (.t r.z {f.ϖ} r.θ))
  set c := dp r.z f.ϖ * (f.g * s.N)
  obtain ⟨-, hFactors2⟩ := rule_K_atomCount_and_piece_bounds2 T hH.wf r hr
  obtain ⟨hWithinBounds, hAtomBound⟩ := hFactors2 f hf
  have hAtomCountLe : atomCount f.P ≤ T.k := ((rule_component_bounds_of_wellFormed T hH.wf T.k le_rfl r hr).2.2.2.2.2.2 f hf).2.2.2.1
  have hPWithin := up_false_atom_bounds_and_support T s m hH f.P hWithinBounds
  have hAtomWithin := up_false_atom_bounds_and_support T s m hH (.atom (.t T.o {f.ϖ} (f.g + r.θ))) ⟨hAtomBound, hH.wf.zero⟩
  have hm : 1 ≤ m := le_trans hH.wf.card.2.2 hH.k
  have hAtomCount2 : atomCount (up T s false f.P) + atomCount (up T s false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))) ≤ w := by
    have h1 := atomCount_up_le T s m hH false f.P
    have h2 := atomCount_up_le T s m hH false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))
    have h3 : atomCount (LatticeExpression.atom (ArithmeticCore.Constraint.t T.o {f.ϖ} (f.g + r.θ)) : LatticeExpression (ArithmeticCore.Constraint T.ι T.V)) = 1 := rfl
    have h4 : 7 * m ^ 2 * atomCount f.P ≤ 7 * m ^ 2 * m := Nat.mul_le_mul_left _ (hAtomCountLe.trans hH.k)
    have h5 : 7 * m ^ 2 * 1 ≤ 7 * m ^ 2 * m := Nat.mul_le_mul_left _ hm
    rw [h3] at h2
    calc _ ≤ 7 * m ^ 2 * atomCount f.P + 7 * m ^ 2 * 1 := Nat.add_le_add h1 h2
      _ ≤ 7 * m ^ 2 * m + 7 * m ^ 2 * m := Nat.add_le_add h4 h5
      _ = 14 * m ^ 3 := by ring
      _ ≤ w := hw
  have e1 := L.finiteIndex_triangle r hr f hf S (P ⊓ O) K
  have e2 := L.rel_bound r hr f hf (P ⊓ O) K
  have hInfLeK : P ⊓ O ≤ K := (rule_atoms_le_conclusion T s L.val r).2 f hf
  rw [show ValuedLattice.rel (P ⊓ O) K = 0 by simp [ValuedLattice.rel, inf_eq_left.mpr hInfLeK], mul_zero] at e2
  have hLStep := L.inf_bound r hr f hf (up T s false f.P) (up T s false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))) S
  have hAuxOEstimate := L.finiteIndex_triangle r hr f hf S thetaEval O
  have hPEstimate := L.rel_bound r hr f hf S P
  have hSix2 := L.rel_bound r hr f hf S thetaEval
  have hSeven := derive_threshold_finite_index_bound (psi_bound_of_lower_bound psi_lower_bound_of_size) fixed_scale_atom_bounds up_true_t_atom_bounds_and_support up_false_atom_bounds_and_support atomCount_up_le rule_K_atomCount_and_piece_bounds2 rule_component_bounds_of_wellFormed T s m dp w ε L hH hε hw r hr f hf
  have hProduct4 := psi_bound_of_lower_bound psi_lower_bound_of_size T s m dp w ε L hε none _ _ hPWithin hAtomWithin hAtomCount2
  change L.finiteIndex r f S (P ⊓ O) ≤ L.finiteIndex r f S P + L.finiteIndex r f S O + L.io P O at hLStep
  change L.io P O ≤ 3 * w * ε at hProduct4
  change L.finiteIndex r f S K ≤ c * (ValuedLattice.rel S P + ValuedLattice.rel S thetaEval) + 10 * w * ε
  rw [mul_add]
  linarith

theorem weighted_rule_gain_le (hH : satisfiesStageHypotheses T s m) (hl : ∀ r ∈ T.rules, 0 ≤ grading_rep r.z ∧ grading_rep r.z ≤ T.k) (hε : 0 ≤ ε) (hw : 14 * m ^ 3 ≤ w)
    {r : Rule2 T.ι T.V} (hr : r ∈ T.rules) :
    ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * ValuedLattice.rel (L.ev T true (ruleThresholdAtom grading_rep r)) (L.ev T false (r.K T.o)) ≤
      (r.pl.map fun f => dp r.z f.ϖ * f.g * (ValuedLattice.rel (L.ev T true (ruleThresholdAtom grading_rep r)) (L.ev T false f.P) +
        ValuedLattice.rel (L.ev T true (ruleThresholdAtom grading_rep r)) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))).sum +
        14 * (m : ℝ) * (w : ℝ) * ε / s.N := by
  obtain ⟨-, -, hKLarge, -, -, hlen, -⟩ := rule_component_bounds_of_wellFormed T hH.wf T.k le_rfl r hr
  have hN := s.N_pos
  have hm1 : (1 : ℝ) ≤ m := by
    have h1 := hH.hOneLeMulN2
    have h2 := hH.N
    have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    nlinarith [mul_nonneg h0 (sub_nonneg.2 h2)]
  have hOneLeM : 1 ≤ m := by exact_mod_cast hm1
  have hkm2 := hH.k
  have hEveryAtom2 : (up T s true (ruleThresholdAtom grading_rep r)).everyAtom (fun a => FieldInequalityAt.withinBounds T m a ∧ FieldInequalityAt.supportedAtVertex T (some r.z) a) :=
    up_true_t_atom_bounds_and_support T s m hH r.z r.T _ (rule_constraint_withinBounds hH hl hr)
  have hKAtoms : (up T s false (r.K T.o)).everyAtom (fun a => FieldInequalityAt.withinBounds T m a ∧ FieldInequalityAt.supportedAtVertex T none a) :=
    up_false_atom_bounds_and_support T s m hH (r.K T.o) (hH.wf.rule r hr).2.1
  have hAtomOne : atomCount (up T s true (ruleThresholdAtom grading_rep r)) ≤ 7 * m ^ 2 := by
    simpa [ruleThresholdAtom, atomCount] using atomCount_up_le T s m hH true (ruleThresholdAtom grading_rep r)
  have hKAtomCountLe : atomCount (up T s false (r.K T.o)) ≤ 7 * m ^ 3 := by
    have h1 := atomCount_up_le T s m hH false (r.K T.o)
    have h2 : atomCount (r.K T.o) ≤ m := hKLarge.trans hkm2
    calc atomCount (up T s false (r.K T.o)) ≤ 7 * m ^ 2 * atomCount (r.K T.o) := h1
      _ ≤ 7 * m ^ 2 * m := Nat.mul_le_mul_left _ h2
      _ = 7 * m ^ 3 := by ring
  have hSqLeCube : m ^ 2 ≤ m ^ 3 := Nat.pow_le_pow_right hOneLeM (by norm_num)
  have hAtomCount2 : atomCount (up T s true (ruleThresholdAtom grading_rep r)) + atomCount (up T s false (r.K T.o)) ≤ w := by omega
  have hEstimate : ((up T s true (ruleThresholdAtom grading_rep r)).eval L.val ⊔ (up T s false (r.K T.o)).eval L.val) ⊓
      L.val (G.InfiniteDepthScaling.cut2 T.dep s r.ω r.γ) ≤ (up T s false (r.K T.o)).eval L.val := by
    have hc : ((G.InfiniteDepthScaling.M T.dep s : LatticeExpression (FieldInequalityAt T)).eval L.val ⊓ L.val (G.InfiniteDepthScaling.cut2 T.dep s r.ω r.γ)) ⊔
        (G.InfiniteDepthScaling.CoordPolynomial T.dep s : LatticeExpression (FieldInequalityAt T)).eval L.val ≤ (up T s false (r.K T.o)).eval L.val :=
      (rule_atoms_le_conclusion T s L.val r).1
    exact (inf_le_inf_right _ (sup_le (up_eval_le_max T s L.val true (ruleThresholdAtom grading_rep r)) (up_eval_le_max T s L.val false (r.K T.o)))).trans
      (le_sup_left.trans hc)
  have hWeightedSumDiff : ((r.pl.map fun f => dp r.z f.ϖ * (f.g * s.N)).sum - r.γ * s.N) *
      ValuedLattice.rel (L.ev T true (ruleThresholdAtom grading_rep r)) (L.ev T false (r.K T.o)) ≤
      (r.pl.map fun f => L.finiteIndex r f (L.ev T true (ruleThresholdAtom grading_rep r)) (L.ev T false (r.K T.o))).sum -
        L.Ψ (some r.z) (L.ev T true (ruleThresholdAtom grading_rep r)) - L.Ψ none (L.ev T false (r.K T.o)) + ε :=
    L.hRuleConsistent r hr _ _ (hEveryAtom2.mono fun _ h => h.1) (hKAtoms.mono fun _ h => h.1) (hEveryAtom2.mono fun _ h => h.2)
      (hKAtoms.mono fun _ h => h.2) hAtomCount2
      (fun β => (up_eval_le_max T s L.val true (ruleThresholdAtom grading_rep r)).trans (max_eval_le_digit_val T s L.val β)) hEstimate
  have hTS : -((3 * (atomCount (up T s true (ruleThresholdAtom grading_rep r)) : ℝ) - 2) * ε) ≤ L.Ψ (some r.z) (L.ev T true (ruleThresholdAtom grading_rep r)) :=
    psi_lower_bound_of_size T s m dp w ε L (some r.z) _ hEveryAtom2 (by omega)
  have hTK : -((3 * (atomCount (up T s false (r.K T.o)) : ℝ) - 2) * ε) ≤ L.Ψ none (L.ev T false (r.K T.o)) :=
    psi_lower_bound_of_size T s m dp w ε L none _ hKAtoms (by omega)
  have hAtomSumLe : (atomCount (up T s true (ruleThresholdAtom grading_rep r)) : ℝ) + atomCount (up T s false (r.K T.o)) ≤ w := by exact_mod_cast hAtomCount2
  have hNegPsiSumLe : -L.Ψ (some r.z) (L.ev T true (ruleThresholdAtom grading_rep r)) - L.Ψ none (L.ev T false (r.K T.o)) + ε ≤ 3 * w * ε := by
    have := mul_le_mul_of_nonneg_right hAtomSumLe hε
    nlinarith
  have hSumFiniteIndexLe : (r.pl.map fun f => L.finiteIndex r f (L.ev T true (ruleThresholdAtom grading_rep r)) (L.ev T false (r.K T.o))).sum ≤
      (r.pl.map fun f => dp r.z f.ϖ * f.g * (ValuedLattice.rel (L.ev T true (ruleThresholdAtom grading_rep r)) (L.ev T false f.P) +
        ValuedLattice.rel (L.ev T true (ruleThresholdAtom grading_rep r)) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))).sum * s.N +
      r.pl.length * (10 * w * ε) := by
    have h := sum_map_le_add_length_mul r.pl (fun f => L.finiteIndex r f (L.ev T true (ruleThresholdAtom grading_rep r)) (L.ev T false (r.K T.o)))
      (fun f => dp r.z f.ϖ * f.g * (ValuedLattice.rel (L.ev T true (ruleThresholdAtom grading_rep r)) (L.ev T false f.P) +
        ValuedLattice.rel (L.ev T true (ruleThresholdAtom grading_rep r)) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ)))) * s.N) (10 * w * ε) fun f hf => by
        have := rule_error_le L hH hε hw hr hf (L.ev T true (ruleThresholdAtom grading_rep r))
        linarith
    rwa [sum_map_mul_right2] at h
  have hC : (r.pl.map fun f => dp r.z f.ϖ * (f.g * s.N)).sum = (r.pl.map fun f => dp r.z f.ϖ * f.g).sum * s.N := by
    simp only [← mul_assoc]
    exact sum_map_mul_right2 _ _ _
  rw [hC] at hWeightedSumDiff
  have hCastLengthLeM : (r.pl.length : ℝ) ≤ m := by exact_mod_cast hlen.trans hkm2
  have hwe : 0 ≤ (w : ℝ) * ε := mul_nonneg (Nat.cast_nonneg _) hε
  have hLengthMulErrorLe : (r.pl.length : ℝ) * (10 * w * ε) ≤ 10 * m * w * ε := by
    have := mul_le_mul_of_nonneg_right hCastLengthLeM hwe
    nlinarith
  have h3 : 3 * (w : ℝ) * ε ≤ 4 * m * w * ε := by nlinarith [mul_le_mul_of_nonneg_right hm1 hwe]
  have hCancelN : s.N * (14 * (m : ℝ) * (w : ℝ) * ε / s.N) = 14 * (m : ℝ) * (w : ℝ) * ε := by
    field_simp
  refine le_of_mul_le_mul_left ?_ hN
  rw [mul_add, hCancelN]
  have hrw : s.N * (((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) *
      ValuedLattice.rel (L.ev T true (ruleThresholdAtom grading_rep r)) (L.ev T false (r.K T.o))) =
      ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum * s.N - r.γ * s.N) *
      ValuedLattice.rel (L.ev T true (ruleThresholdAtom grading_rep r)) (L.ev T false (r.K T.o)) := by ring
  rw [hrw]
  linarith

theorem abs_rel_sub_rel_le {𝒲 : List (LatticeExpression (FieldInequalityAt T))} (hε : 0 ≤ ε) (hw : ∀ x ∈ 𝒲, atomCount x ≤ w) {p : ℕ} [Fact p.Prime]
    [NeZero p] {W : PrimeCoordinates.ResidueClosureModel p} (ζ : EffectiveMixedShimuraModelForm.PrimePowerCombination W T.n) (σ : ℝ)
    (E : G.IsPlaneNorm T.dep → PrimeCoordinates.SampleDomain → ZMod (p ^ T.n)) (y' : T.V → T.ι → ℤ)
    (hy : ∀ l, ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = 0)
    (hDecomp31 : L.approximatesStageValues T 𝒲 ζ σ E (fun v l => ((y' v l : ℤ) : ZMod (p ^ T.n))))
    (b b' : Bool) (u u' : LatticeExpression (Constraint T.ι T.V)) (h₁ : up T s b u ∈ 𝒲) (h₂ : (up T s b u ⊓ up T s b' u') ∈ 𝒲) :
    |ValuedLattice.rel (L.ev T b u) (L.ev T b' u') - ValuedLattice.rel (G.evalConstraintExpr s ζ E σ y' u) (G.evalConstraintExpr s ζ E σ y' u')| ≤
      2 * (w * ε) := by
  have hAtomCount2 : ∀ x ∈ 𝒲, (atomCount x : ℝ) * ε ≤ w * ε := fun x hx =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast hw x hx) hε
  have e₁ := le_trans (hDecomp31 _ h₁) (hAtomCount2 _ h₁)
  have e₂ := le_trans (hDecomp31 _ h₂) (hAtomCount2 _ h₂)
  rw [eval_constraint_eq_mapped_lift T s p W ζ σ E y' hy b u, eval_constraint_eq_mapped_lift T s p W ζ σ E y' hy b' u']
  exact le_of_le_of_eq (rel_diff_le_of_val_bounds (L.ev T b u) (L.ev T b' u') _ _ (w * ε) (w * ε) e₁ e₂) (two_mul _).symm
end

theorem goodPrimeLift_of_primeFilter {Q : ℕ} {J : ℝ} (hH : satisfiesStageHypotheses T s m) (hl : ∀ r ∈ T.rules, 0 ≤ grading_rep r.z ∧ grading_rep r.z ≤ T.k)
    (hJNonneg : 0 ≤ J) (hF : GoodPrimeFilter T s m Q J (ruleLatticeList T grading_rep s)) : goodPrimeLift T grading_rep s m Q J := by
  have hT := hH.wf
  intro M hM hLeJ
  obtain ⟨q, hq, hMBound, hQBound, hEvalY⟩ := hF M hM hLeJ
  have hJPos : 0 < J := scale_pos_of_prime_le q J hq hJNonneg hQBound
  refine ⟨q, hq, hMBound, hQBound, fun y e hV => ?_⟩
  obtain ⟨L, hL⟩ := hEvalY y e hV
  obtain ⟨p, hp, hp0, W, ζ, σ, E, hNotDvdProduct, hExistsE, hU, hProdNonneg, hSigmaMem, hReductionBound⟩ := hL
  refine ⟨p, hp, hp0, W, ζ, σ, E, hNotDvdProduct, hExistsE, hU, hProdNonneg, hSigmaMem, fun y' hy' => ?_⟩
  have h0 := lifted_constraint_estimate_of_zero T _ J q y e p y' hT hV hy'
  obtain ⟨imported_bound_spec, -, hmem⟩ := ruleLatticeList_properties hH hl
  have key := abs_rel_sub_rel_le L (by positivity) (fun x hx => (imported_bound_spec x hx).2) ζ σ E y' h0 (hReductionBound y' hy')
  have hDeg5 := rule_piece_height_ratio_bounds T _ J q y e hT hJPos hV
  have hk : 1 ≤ T.k := hT.card.2.2
  intro r hr
  have hRuleBound := weighted_rule_gain_le L hH hl (by positivity) (by omega) hr
  obtain ⟨-, -, -, hGamma, hGammaBound, hlen, hLiftedConstraints⟩ := rule_component_bounds_of_wellFormed T hT T.k le_rfl r hr
  have hc : ∀ f ∈ r.pl, 0 ≤ ArithmeticCore.integerLogHeight (y r.z f.ϖ) / J * f.g ∧ ArithmeticCore.integerLogHeight (y r.z f.ϖ) / J * f.g ≤ T.k := by
    intro f hf
    have hFactorEstimate := hDeg5 r hr f hf
    have h2' := hLiftedConstraints f hf
    refine ⟨mul_nonneg hFactorEstimate.1 h2'.1, ?_⟩
    have := mul_le_mul hFactorEstimate.2 h2'.2.1 h2'.1 (by norm_num)
    linarith
  obtain ⟨hCNonneg, hC⟩ := list_sum_bounds_of_length_le r.pl (fun f => ArithmeticCore.integerLogHeight (y r.z f.ϖ) / J * f.g) T.k T.k hlen (Nat.cast_nonneg _) hc
  obtain ⟨m₁, m₂, m₃⟩ := hmem r hr
  have ht := rule_inequality_perturbation r.pl (fun f => ArithmeticCore.integerLogHeight (y r.z f.ϖ) / J * f.g)
    (fun f => ValuedLattice.rel (L.ev T true (ruleThresholdAtom grading_rep r)) (L.ev T false f.P))
    (fun f => ValuedLattice.rel (L.ev T true (ruleThresholdAtom grading_rep r)) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => ValuedLattice.rel (G.evalConstraintExpr s ζ E σ y' (ruleThresholdAtom grading_rep r)) (G.evalConstraintExpr s ζ E σ y' f.P))
    (fun f => ValuedLattice.rel (G.evalConstraintExpr s ζ E σ y' (ruleThresholdAtom grading_rep r)) (G.evalConstraintExpr s ζ E σ y' (.atom (.t r.z {f.ϖ} r.θ))))
    r.γ (ValuedLattice.rel (L.ev T true (ruleThresholdAtom grading_rep r)) (L.ev T false (r.K T.o)))
    (ValuedLattice.rel (G.evalConstraintExpr s ζ E σ y' (ruleThresholdAtom grading_rep r)) (G.evalConstraintExpr s ζ E σ y' (r.K T.o)))
    (14 * (m : ℝ) * ((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)) / s.N)
    (2 * (((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)))) (by positivity) (fun f hf => (hc f hf).1)
    (key _ _ _ _ m₁ m₂) (fun f hf => ⟨key _ _ _ _ m₁ (m₃ f hf).1, key _ _ _ _ m₁ (m₃ f hf).2⟩) hRuleBound
  have he := combined_rule_error_le_inv_m T.k m _ r.γ s.N hk hH.k hH.hOneLeMulN2 hCNonneg hC hGamma hGammaBound
  rw [sub_zero]
  exact ht.trans (add_le_add le_rfl he)

theorem goodPrimeLift_of_frameReduction {A : ArithmeticModel} {d : DegreeTheory A} {S : FrobeniusData d T.n} {b C Q : ℕ} {J t : ℝ}
    (pre : InfiniteDepthScaling.FrameReduction S b C J t (100 * m ^ 3)) (hH : satisfiesStageHypotheses T s m) (hl : ∀ r ∈ T.rules, 0 ≤ grading_rep r.z ∧ grading_rep r.z ≤ T.k)
    (hJNonneg : 0 ≤ J) (tol : (100 * m ^ 3) ^ 12 ≤ Q) : goodPrimeLift T grading_rep s m Q J :=
  have ok := ruleLatticeList_properties hH hl
  goodPrimeLift_of_primeFilter hH hl hJNonneg (primeFilter_of_frameReduction pre hH tol (fun x hx => (ok.1 x hx).1) ok.2.1)

end ArithmeticCore.PrimeBounds
