/- Reading edition
Derives lattice expression degree bounds by induction and uses logarithmically weighted
prime sums to bound the number of primes with excessive evaluation defect.
-/

module

public import P.Arithmetic.F.FiltrationStepAndDistanceEstimates

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticCore.E.Preliminaries
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm AuxiliaryTheory.CoordinateModels MetricCone ValuedLattice

theorem degree_and_join_defect_bounds : degreeAndJoinDefectBounds := by
  intro A d U U' hU hU'
  have sup := d.sup_left hU hU'
  rw [Fintype.card_unit, Nat.cast_one] at sup
  have h0 : 0 ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * A.localJoinDefect ℓ U U' :=
    tsum_nonneg fun _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have hs := d.nonpos _ (ArithmeticModel.generated_sup hU hU')
  have hi := d.nonpos _ (ArithmeticModel.generated_inf hU hU')
  unfold globalJoinDefect
  exact ⟨h0, by linarith, by linarith, by linarith⟩

theorem eval_degree_bound_of_pair_bounds : evalDegreeFromPairBounds := by
  intro hI A d α f D x hx
  induction x with
  | atom a =>
    obtain ⟨hMem26, ha⟩ := hx
    refine ⟨hMem26, ?_⟩
    change -d.deg (f a) + 4 ≤ ((1 : ℕ) : ℝ) * (D + 4)
    rw [Nat.cast_one, one_mul]
    linarith
  | sup y z ih ih' =>
    obtain ⟨copyTailWeight, hDegY4⟩ := ih hx.1
    obtain ⟨wz, hDist7⟩ := ih' hx.2
    obtain ⟨-, -, h, -⟩ := hI A d _ _ copyTailWeight wz
    refine ⟨ArithmeticModel.generated_sup copyTailWeight wz, ?_⟩
    change -d.deg (y.eval f ⊔ z.eval f) + 4 ≤ ((atomCount3 y + atomCount3 z : ℕ) : ℝ) * (D + 4)
    push_cast
    linarith
  | inf y z ih ih' =>
    obtain ⟨copyTailWeight, hDegY4⟩ := ih hx.1
    obtain ⟨wz, hDist7⟩ := ih' hx.2
    obtain ⟨-, -, -, h⟩ := hI A d _ _ copyTailWeight wz
    refine ⟨ArithmeticModel.generated_inf copyTailWeight wz, ?_⟩
    change -d.deg (y.eval f ⊓ z.eval f) + 4 ≤ ((atomCount3 y + atomCount3 z : ℕ) : ℝ) * (D + 4)
    push_cast
    linarith

private theorem log_two_le_log_prime (P : Nat.Primes) : Real.log 2 ≤ Real.log (P : ℕ) :=
  Real.log_le_log two_pos (by exact_mod_cast P.2.two_le)

private theorem mul_log_two_le_log_prime_mul {f : Nat.Primes → ℝ} {η : ℝ} (hη : 0 < η) (P : Nat.Primes) (h : η < f P) :
    η * Real.log 2 ≤ Real.log (P : ℕ) * f P := by
  rw [mul_comm η]
  exact mul_le_mul (log_two_le_log_prime P) h.le hη.le ((Real.log_pos one_lt_two).le.trans (log_two_le_log_prime P))

theorem exists_exceptional_primes_of_tsum : extendLie := by
  intro f X η hf hs hX hη
  have hc : 0 < η * Real.log 2 := mul_pos hη (Real.log_pos one_lt_two)
  have ev := hs.tendsto_cofinite_zero.eventually (gt_mem_nhds hc)
  have hfin : {P : Nat.Primes | η < f P}.Finite :=
    (Filter.eventually_cofinite.1 ev).subset fun P hP => not_lt.2 (mul_log_two_le_log_prime_mul hη P hP)
  refine ⟨hfin.toFinset, ?_, fun P hP => ?_⟩
  · rw [le_div_iff₀ hc]
    calc (hfin.toFinset.card : ℝ) * (η * Real.log 2) = ∑ P ∈ hfin.toFinset, η * Real.log 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ P ∈ hfin.toFinset, Real.log (P : ℕ) * f P :=
          Finset.sum_le_sum fun P hP => mul_log_two_le_log_prime_mul hη P (hfin.mem_toFinset.1 hP)
      _ ≤ ∑' P : Nat.Primes, Real.log (P : ℕ) * f P :=
          hs.sum_le_tsum _ fun P _ => mul_nonneg ((Real.log_pos one_lt_two).le.trans (log_two_le_log_prime P)) (hf P)
      _ ≤ X := hX
  · by_contra h
    exact hP (hfin.mem_toFinset.2 (not_le.1 h))

theorem exists_exceptional_primes_of_sum : PrimeSubsetSelection := by
  classical
  intro s f X η hf hX hη
  have hc : 0 < η * Real.log 2 := mul_pos hη (Real.log_pos one_lt_two)
  refine ⟨s.filter fun P => η < f P, Finset.filter_subset _ _, ?_, fun P hPs hP => ?_⟩
  · rw [le_div_iff₀ hc]
    calc ((s.filter fun P => η < f P).card : ℝ) * (η * Real.log 2)
          = ∑ P ∈ s.filter fun P => η < f P, η * Real.log 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ P ∈ s.filter fun P => η < f P, Real.log (P : ℕ) * f P :=
          Finset.sum_le_sum fun P hP => mul_log_two_le_log_prime_mul hη P (Finset.mem_filter.1 hP).2
      _ ≤ ∑ P ∈ s, Real.log (P : ℕ) * f P :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun P hP _ =>
            mul_nonneg ((Real.log_pos one_lt_two).le.trans (log_two_le_log_prime P)) (hf P hP)
      _ ≤ X := hX
  · by_contra h
    exact hP (Finset.mem_filter.2 ⟨hPs, not_le.1 h⟩)

private theorem exists_of_every_atom2 {α : Type} {q : α → Prop} : ∀ {x : LatticeExpression α}, x.everyAtom q → ∃ a, q a
  | .atom a, h => ⟨a, h⟩
  | .sup x _, h => exists_of_every_atom2 (x := x) h.1
  | .inf x _, h => exists_of_every_atom2 (x := x) h.1

private theorem eval_defect_bound_with_atom_limit (hExceptional5 : extendLie) (hI : degreeAndJoinDefectBounds) (hW : hWLe3) (A : ArithmeticModel) (d : DegreeTheory A) {α : Type}
    (f : α → A.M.Sub Unit) (D η N : ℝ) (hη : 0 < η) (hD : 0 ≤ D + 4) (x : LatticeExpression α)
    (hx : x.everyAtom (fun a => A.Generated (f a) ∧ -D ≤ d.deg (f a))) (hN : (atomCount3 x : ℝ) ≤ N) :
    ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤ ((atomCount3 x : ℝ) - 1) * ((4 + N * (D + 4)) / (η * Real.log 2)) ∧
      ∀ P, P ∉ B → evalDefect A P f x ≤ ((atomCount3 x : ℝ) - 1) * η := by
  classical
  induction x with
  | atom a =>
    refine ⟨∅, ?_, fun P _ => ?_⟩
    · change ((∅ : Finset Nat.Primes).card : ℝ) ≤ (((1 : ℕ) : ℝ) - 1) * _
      simp
    · change (0 : ℝ) ≤ (((1 : ℕ) : ℝ) - 1) * η
      simp
  | sup y z ih ih' =>
    have en : ((atomCount3 (LatticeExpression.sup y z) : ℕ) : ℝ) = atomCount3 y + atomCount3 z := by
      change ((atomCount3 y + atomCount3 z : ℕ) : ℝ) = _
      push_cast; rfl
    have hN' : (atomCount3 y : ℝ) + atomCount3 z ≤ N := en ▸ hN
    have hAtomNonneg : (0 : ℝ) ≤ atomCount3 y := Nat.cast_nonneg _
    have hNonneg35 : (0 : ℝ) ≤ atomCount3 z := Nat.cast_nonneg _
    obtain ⟨badHead, hHeadCard, hy⟩ := ih hx.1 (by linarith)
    obtain ⟨TowerBounded, hAuxBase2, hz⟩ := ih' hx.2 (by linarith)
    obtain ⟨copyTailWeight, hDegY4⟩ := hW A d α f D y hx.1
    obtain ⟨wz, hDist7⟩ := hW A d α f D z hx.2
    obtain ⟨-, hi, -, -⟩ := hI A d _ _ copyTailWeight wz
    unfold globalJoinDefect at hi
    have hSumMulLe : ((atomCount3 y : ℝ) + atomCount3 z) * (D + 4) ≤ N * (D + 4) := mul_le_mul_of_nonneg_right hN' hD
    obtain ⟨extraBad, hCardBound20, ho⟩ := hExceptional5 (fun P => A.localJoinDefect P (y.eval f) (z.eval f)) (4 + N * (D + 4)) η
      (fun P => ENNReal.toReal_nonneg) (LocalRelations.summable_log_mul_join_defect d copyTailWeight wz) (by
        show ∑' P : Nat.Primes, Real.log (P : ℕ) * A.localJoinDefect P (y.eval f) (z.eval f) ≤ _
        linarith) hη
    refine ⟨badHead ∪ TowerBounded ∪ extraBad, ?_, fun P hP => ?_⟩
    · have c1 := Finset.card_union_le (badHead ∪ TowerBounded) extraBad
      have c2 := Finset.card_union_le badHead TowerBounded
      have hc : ((badHead ∪ TowerBounded ∪ extraBad).card : ℝ) ≤ badHead.card + TowerBounded.card + extraBad.card := by
        exact_mod_cast c1.trans (Nat.add_le_add_right c2 _)
      rw [en]
      linarith
    · simp only [Finset.mem_union, not_or] at hP
      have e1 := hy P hP.1.1
      have e2 := hz P hP.1.2
      have hExpEqPow2 : A.localJoinDefect P (y.eval f) (z.eval f) ≤ η := ho P hP.2
      change evalDefect A P f y + evalDefect A P f z + A.localJoinDefect P (y.eval f) (z.eval f) ≤ _
      rw [en]
      linarith
  | inf y z ih ih' =>
    have en : ((atomCount3 (LatticeExpression.inf y z) : ℕ) : ℝ) = atomCount3 y + atomCount3 z := by
      change ((atomCount3 y + atomCount3 z : ℕ) : ℝ) = _
      push_cast; rfl
    have hN' : (atomCount3 y : ℝ) + atomCount3 z ≤ N := en ▸ hN
    have hAtomNonneg : (0 : ℝ) ≤ atomCount3 y := Nat.cast_nonneg _
    have hNonneg35 : (0 : ℝ) ≤ atomCount3 z := Nat.cast_nonneg _
    obtain ⟨badHead, hHeadCard, hy⟩ := ih hx.1 (by linarith)
    obtain ⟨TowerBounded, hAuxBase2, hz⟩ := ih' hx.2 (by linarith)
    obtain ⟨copyTailWeight, hDegY4⟩ := hW A d α f D y hx.1
    obtain ⟨wz, hDist7⟩ := hW A d α f D z hx.2
    obtain ⟨-, hi, -, -⟩ := hI A d _ _ copyTailWeight wz
    unfold globalJoinDefect at hi
    have hSumMulLe : ((atomCount3 y : ℝ) + atomCount3 z) * (D + 4) ≤ N * (D + 4) := mul_le_mul_of_nonneg_right hN' hD
    obtain ⟨extraBad, hCardBound20, ho⟩ := hExceptional5 (fun P => A.localJoinDefect P (y.eval f) (z.eval f)) (4 + N * (D + 4)) η
      (fun P => ENNReal.toReal_nonneg) (LocalRelations.summable_log_mul_join_defect d copyTailWeight wz) (by
        show ∑' P : Nat.Primes, Real.log (P : ℕ) * A.localJoinDefect P (y.eval f) (z.eval f) ≤ _
        linarith) hη
    refine ⟨badHead ∪ TowerBounded ∪ extraBad, ?_, fun P hP => ?_⟩
    · have c1 := Finset.card_union_le (badHead ∪ TowerBounded) extraBad
      have c2 := Finset.card_union_le badHead TowerBounded
      have hc : ((badHead ∪ TowerBounded ∪ extraBad).card : ℝ) ≤ badHead.card + TowerBounded.card + extraBad.card := by
        exact_mod_cast c1.trans (Nat.add_le_add_right c2 _)
      rw [en]
      linarith
    · simp only [Finset.mem_union, not_or] at hP
      have e1 := hy P hP.1.1
      have e2 := hz P hP.1.2
      have hExpEqPow2 : A.localJoinDefect P (y.eval f) (z.eval f) ≤ η := ho P hP.2
      change evalDefect A P f y + evalDefect A P f z + A.localJoinDefect P (y.eval f) (z.eval f) ≤ _
      rw [en]
      linarith

theorem eval_defect_exceptional_primes : conjugationReduction := by
  intro hExceptional5 hI hW A d α f D η x hx hη
  obtain ⟨a, hMem26, ha⟩ := exists_of_every_atom2 hx
  have hD : 0 ≤ D := by linarith [d.nonpos _ hMem26]
  obtain ⟨B, hB, hP⟩ := eval_defect_bound_with_atom_limit hExceptional5 hI hW A d f D η (atomCount3 x) hη (by linarith) x hx le_rfl
  have hn : (0 : ℝ) ≤ atomCount3 x := Nat.cast_nonneg _
  have hK : 0 ≤ (4 + (atomCount3 x : ℝ) * (D + 4)) / (η * Real.log 2) :=
    div_nonneg (add_nonneg (by norm_num) (mul_nonneg hn (by linarith)))
      (mul_pos hη (Real.log_pos one_lt_two)).le
  refine ⟨B, ?_, fun P h => (hP P h).trans (by linarith)⟩
  rw [mul_div_assoc]
  linarith

end ArithmeticCore.E.Preliminaries
