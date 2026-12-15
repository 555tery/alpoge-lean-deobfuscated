/- Reading edition
Uses monotonicity of constraint bounds and atom counts for list joins to derive size and
parameter bounds for components of well-formed rules.
-/

import P.Arithmetic.R.RuleHeightAndComputabilityConditions

namespace ArithmeticCore.E.LiftedConstraints.isWindowWeight
open AuxiliaryTheory
open AuxiliaryTheory.CoordinateModels (LatticeExpression)
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate (atomCount)

theorem withinBounds_mono2 {ι V : Type} {k k' : ℕ} (h : k ≤ k') : ∀ (a : ArithmeticCore.Constraint ι V), a.withinBounds k → a.withinBounds k'
  | .t _ T θ, ha => by
    have hk : (k : ℝ) ≤ k' := by exact_mod_cast h
    have ha' : T.Nonempty ∧ 0 ≤ θ ∧ θ ≤ (k : ℝ) := ha
    exact (⟨ha'.1, ha'.2.1, ha'.2.2.trans hk⟩ : T.Nonempty ∧ 0 ≤ θ ∧ θ ≤ (k' : ℝ))
  | .c ω γ, ha => by
    have hk : (k : ℝ) ≤ k' := by exact_mod_cast h
    have ha' : (∀ l, ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ ω l) ∧ 0 ≤ γ ∧ γ ≤ (k : ℝ) := ha
    exact (⟨ha'.1, ha'.2.1, ha'.2.2.1, ha'.2.2.2.trans hk⟩ :
      (∀ l, ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ ω l) ∧ 0 ≤ γ ∧ γ ≤ (k' : ℝ))

theorem le_list_sum_of_mem : ∀ (l : List ℕ), ∀ x ∈ l, x ≤ l.sum
  | [], x, hx => by simp at hx
  | y :: l, x, hx => by
    rw [List.sum_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Nat.le_add_right _ _
    · exact (le_list_sum_of_mem l x hx).trans (Nat.le_add_left _ _)

theorem one_le_atomCount2 {α : Type} : ∀ (x : LatticeExpression α), 1 ≤ atomCount x
  | .atom _ => le_rfl
  | .sup x y => by
    show 1 ≤ atomCount x + atomCount y
    have := one_le_atomCount2 x
    omega
  | .inf x y => by
    show 1 ≤ atomCount x + atomCount y
    have := one_le_atomCount2 x
    omega

theorem atomCount_le_joinExpressions_of_mem {α : Type} (x₀ : LatticeExpression α) : ∀ (l : List (LatticeExpression α)), ∀ x ∈ l, atomCount x ≤ atomCount (LatticeExpression.joinExpressions x₀ l)
  | [], x, hx => by simp at hx
  | y :: l, x, hx => by
    show atomCount x ≤ atomCount y + atomCount (LatticeExpression.joinExpressions x₀ l)
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Nat.le_add_right _ _
    · exact (atomCount_le_joinExpressions_of_mem x₀ l x hx).trans (Nat.le_add_left _ _)

theorem length_le_atomCount_joinExpressions {α : Type} (x₀ : LatticeExpression α) : ∀ (l : List (LatticeExpression α)), l.length ≤ atomCount (LatticeExpression.joinExpressions x₀ l)
  | [] => Nat.zero_le _
  | y :: l => by
    show l.length + 1 ≤ atomCount y + atomCount (LatticeExpression.joinExpressions x₀ l)
    have h1 := length_le_atomCount_joinExpressions x₀ l
    have h2 := one_le_atomCount2 y
    omega

theorem rule_component_bounds_of_wellFormed : wellFormedRuleBounds := by
  intro T hT k' hk r hr
  have hKCastLe : (T.k : ℝ) ≤ k' := by exact_mod_cast hk
  obtain ⟨hS, hK, hg⟩ := hT.rule r hr
  have hProp : (r.K T.o).everyAtom (ArithmeticCore.Constraint.withinBounds T.k) := LatticeExpression.everyAtom.mono (fun a ha => ha.1) hK
  have hθ : r.T.Nonempty ∧ 0 ≤ r.θ ∧ r.θ ≤ (T.k : ℝ) := hS
  have hAtomEval : (LatticeExpression.joinExpressions (LatticeExpression.atom (ArithmeticCore.Constraint.c r.ω r.γ))
      (r.pl.map fun f => f.P ⊓ LatticeExpression.atom (ArithmeticCore.Constraint.t T.o {f.ϖ} (f.g + r.θ)))).everyAtom (ArithmeticCore.Constraint.withinBounds T.k) := hProp
  have hKs := (LatticeExpression.everyAtom_supList _ _ _).1 hAtomEval
  have hγ : (∀ l, r.ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ r.ω l) ∧ 0 ≤ r.γ ∧ r.γ ≤ (T.k : ℝ) := hKs.1
  have hSize : atomCount (r.K T.o) ≤ T.k :=
    (le_list_sum_of_mem _ _ (List.mem_map.2 ⟨r, hr, rfl⟩)).trans hT.size
  have hsz' : atomCount (LatticeExpression.joinExpressions (LatticeExpression.atom (ArithmeticCore.Constraint.c r.ω r.γ))
      (r.pl.map fun f => f.P ⊓ LatticeExpression.atom (ArithmeticCore.Constraint.t T.o {f.ϖ} (f.g + r.θ)))) ≤ T.k := hSize
  refine ⟨LatticeExpression.everyAtom.mono (withinBounds_mono2 hk) hS, LatticeExpression.everyAtom.mono (withinBounds_mono2 hk) hProp, hSize, hγ.2.2.1, hγ.2.2.2, ?_, ?_⟩
  · have h := length_le_atomCount_joinExpressions (LatticeExpression.atom (ArithmeticCore.Constraint.c r.ω r.γ))
      (r.pl.map fun f => f.P ⊓ LatticeExpression.atom (ArithmeticCore.Constraint.t T.o {f.ϖ} (f.g + r.θ)))
    rw [List.length_map] at h
    exact h.trans hsz'
  · intro f hf
    have hmem : (f.P ⊓ LatticeExpression.atom (ArithmeticCore.Constraint.t T.o {f.ϖ} (f.g + r.θ))) ∈
        r.pl.map (fun f => f.P ⊓ LatticeExpression.atom (ArithmeticCore.Constraint.t T.o {f.ϖ} (f.g + r.θ))) :=
      List.mem_map.2 ⟨f, hf, rfl⟩
    have hw := hKs.2 _ hmem
    have hw' : f.P.everyAtom (ArithmeticCore.Constraint.withinBounds T.k) ∧
        (LatticeExpression.atom (ArithmeticCore.Constraint.t T.o {f.ϖ} (f.g + r.θ)) : LatticeExpression (ArithmeticCore.Constraint T.ι T.V)).everyAtom (ArithmeticCore.Constraint.withinBounds T.k) := hw
    have ht : ({f.ϖ} : Finset T.ι).Nonempty ∧ 0 ≤ f.g + r.θ ∧ f.g + r.θ ≤ (T.k : ℝ) := hw'.2
    have hg0 : 0 ≤ f.g := (hg f hf).2
    refine ⟨hg0, by linarith [ht.2.2, hθ.2.1], LatticeExpression.everyAtom.mono (withinBounds_mono2 hk) hw'.1, ?_, ?_⟩
    · have h1 := atomCount_le_joinExpressions_of_mem (LatticeExpression.atom (ArithmeticCore.Constraint.c r.ω r.γ)) _ _ hmem
      have h2 : atomCount f.P ≤ atomCount (f.P ⊓ LatticeExpression.atom (ArithmeticCore.Constraint.t T.o {f.ϖ} (f.g + r.θ))) :=
        Nat.le_add_right (atomCount f.P) (atomCount (LatticeExpression.atom (ArithmeticCore.Constraint.t T.o {f.ϖ} (f.g + r.θ))))
      exact h2.trans (h1.trans hsz')
    · exact (⟨Finset.singleton_nonempty _, hθ.2.1, hθ.2.2.trans hKCastLe⟩ :
        ({f.ϖ} : Finset T.ι).Nonempty ∧ 0 ≤ r.θ ∧ r.θ ≤ (k' : ℝ))

end ArithmeticCore.E.LiftedConstraints.isWindowWeight
