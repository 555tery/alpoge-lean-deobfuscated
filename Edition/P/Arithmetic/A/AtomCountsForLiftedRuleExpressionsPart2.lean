/- Reading edition
Bounds the atom count of a lifted expression by 7m² times its original count and computes
the contribution of each piece to a rule’s join.
-/

import P.Arithmetic.L.LiftedRuleEstimateSpecifications

noncomputable section
namespace ArithmeticCore.E.LiftedConstraints
open AuxiliaryTheory
open AuxiliaryTheory.CoordinateModels (LatticeExpression InfiniteDepthScaling)
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate (atomCount)

theorem every_atom_inf_iff2 {α : Type} (q : α → Prop) (a b : LatticeExpression α) : (a ⊓ b).everyAtom q ↔ a.everyAtom q ∧ b.everyAtom q := Iff.rfl

theorem atom_count_compose_le_mul {α β : Type} (g : α → LatticeExpression β) (c : ℕ) (hg : ∀ a, atomCount (g a) ≤ c) (x : LatticeExpression α) :
    atomCount (x.compose_sum g) ≤ c * atomCount x := by
  induction x with
  | atom a => simpa [LatticeExpression.compose_sum, atomCount] using hg a
  | sup x y ih ih' =>
    simp only [LatticeExpression.compose_sum, atomCount]
    rw [Nat.mul_add]
    exact Nat.add_le_add ih ih'
  | inf x y ih ih' =>
    simp only [LatticeExpression.compose_sum, atomCount]
    rw [Nat.mul_add]
    exact Nat.add_le_add ih ih'

theorem atom_count_join_expressions3 {α : Type} (x₀ : LatticeExpression α) : ∀ l : List (LatticeExpression α), atomCount (LatticeExpression.joinExpressions x₀ l) = atomCount x₀ + (l.map atomCount).sum
  | [] => by simp [LatticeExpression.joinExpressions]
  | a :: l => by
    have ih := atom_count_join_expressions3 x₀ l
    simp only [LatticeExpression.joinExpressions] at ih ⊢
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, atomCount, ih]
    omega

theorem atom_count_inf_list {α : Type} (x₀ : LatticeExpression α) : ∀ l : List (LatticeExpression α), atomCount (LatticeExpression.infList x₀ l) = atomCount x₀ + (l.map atomCount).sum
  | [] => by simp [LatticeExpression.infList]
  | a :: l => by
    have ih := atom_count_inf_list x₀ l
    simp only [LatticeExpression.infList] at ih ⊢
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, atomCount, ih]
    omega

theorem sum_atom_count_map_atom_eq_length {α β : Type} (f : β → α) :
    ∀ l : List β, ((l.map fun b => LatticeExpression.atom (f b)).map atomCount).sum = l.length
  | [] => rfl
  | a :: l => by
    simp only [List.map_cons, List.sum_cons, List.length_cons, sum_atom_count_map_atom_eq_length f l, atomCount]
    omega

section InfiniteDepthScaling
variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (s : InfiniteDepthScaling) {V : Type} [Zero V]

theorem atom_count_M_le : atomCount (G.InfiniteDepthScaling.M dep s : LatticeExpression (G.StageDatum dep V)) ≤ 2 * max (Fintype.card (G.SignedDigitExpansion dep)) 1 := by
  have hlen := Finset.length_toList (Finset.univ : Finset (G.SignedDigitExpansion dep))
  rw [Finset.card_univ] at hlen
  unfold G.InfiniteDepthScaling.M
  split
  · simp only [atomCount]
    omega
  · next β l h =>
    rw [h, List.length_cons] at hlen
    rw [atom_count_inf_list, List.map_map]
    have hCompConstTwo : (atomCount ∘ G.InfiniteDepthScaling.slotCell dep s (V := V) : G.SignedDigitExpansion dep → ℕ) = fun _ => 2 := funext fun _ => rfl
    rw [hCompConstTwo, List.map_const', List.sum_replicate, smul_eq_mul, ← hlen]
    have h2 : atomCount (G.InfiniteDepthScaling.slotCell dep s β : LatticeExpression (G.StageDatum dep V)) = 2 := rfl
    rw [h2]
    omega

theorem atom_count_witt_coordinate_polynomial : atomCount (G.InfiniteDepthScaling.CoordPolynomial dep s : LatticeExpression (G.StageDatum dep V)) =
    atomCount (G.InfiniteDepthScaling.M dep s : LatticeExpression (G.StageDatum dep V)) + 1 + Fintype.card (G.SignedDigitExpansion dep) := by
  have h := atom_count_join_expressions3 (LatticeExpression.atom (G.InfiniteDepthScaling.cut2 dep s 1 1 : G.StageDatum dep V))
    ((Finset.univ : Finset (G.SignedDigitExpansion dep)).toList.map fun β => LatticeExpression.atom (G.InfiniteDepthScaling.volume3 dep β (s.A + s.ε * s.N)))
  rw [sum_atom_count_map_atom_eq_length, Finset.length_toList, Finset.card_univ] at h
  show atomCount (G.InfiniteDepthScaling.M dep s : LatticeExpression (G.StageDatum dep V)) + atomCount (LatticeExpression.joinExpressions _ _) = _
  rw [h]
  simp only [atomCount]
  omega

theorem atom_count_S (a : ArithmeticCore.Constraint ι V) : atomCount (G.InfiniteDepthScaling.S dep s a) =
    atomCount (G.InfiniteDepthScaling.M dep s : LatticeExpression (G.StageDatum dep V)) + 1 + atomCount (G.InfiniteDepthScaling.CoordPolynomial dep s : LatticeExpression (G.StageDatum dep V)) := by
  cases a <;> rfl

theorem atom_count_S_le (a : ArithmeticCore.Constraint ι V) :
    atomCount (G.InfiniteDepthScaling.S dep s a) ≤ 5 * max (Fintype.card (G.SignedDigitExpansion dep)) 1 + 2 := by
  rw [atom_count_S, atom_count_witt_coordinate_polynomial]
  have h1 := atom_count_M_le dep s (V := V)
  have h2 : Fintype.card (G.SignedDigitExpansion dep) ≤ max (Fintype.card (G.SignedDigitExpansion dep)) 1 := le_max_left _ _
  omega

theorem card_signed_digit_expansion_le (n : ℕ) (h : ∀ l, dep l ≤ n) : Fintype.card (G.SignedDigitExpansion dep) ≤ Fintype.card ι * n := by
  have hc : Fintype.card (G.SignedDigitExpansion dep) ≤ Fintype.card (ι × Fin n) :=
    Fintype.card_le_of_injective (fun v : G.SignedDigitExpansion dep => (v.1.1, (⟨v.1.2, lt_of_lt_of_le v.2 (h _)⟩ : Fin n)))
      (by
        intro v w hvw
        simp only [Prod.mk.injEq, Fin.mk.injEq] at hvw
        exact Subtype.ext (Prod.ext hvw.1 hvw.2))
  simpa [Fintype.card_prod, Fintype.card_fin] using hc

end InfiniteDepthScaling

theorem atomCount_up_le : liftedAtomCountBound := by
  intro T s m h b x
  have hk := h.wf.card
  have hDepCardLeSq : Fintype.card (G.SignedDigitExpansion T.dep) ≤ m ^ 2 := by
    have h1 := card_signed_digit_expansion_le T.dep T.n fun l => (h.wf.dep l).2
    have h2 : Fintype.card T.ι * T.n ≤ m * m := Nat.mul_le_mul (hk.1.trans h.k) (hk.2.1.trans h.k)
    rw [sq]
    exact h1.trans h2
  have hm : 0 < m := lt_of_lt_of_le hk.2.2 h.k
  have hOneLeMSq : 1 ≤ m ^ 2 := Nat.one_le_pow _ _ hm
  have hS : ∀ a : ArithmeticCore.Constraint T.ι T.V,
      atomCount (G.InfiniteDepthScaling.S (V := CoordinateFamily T) T.dep s (G.mapConstraint (fun v => ((v, b) : CoordinateFamily T)) a)) ≤ 7 * m ^ 2 := by
    intro a
    have h3 := atom_count_S_le (V := CoordinateFamily T) T.dep s (G.mapConstraint (fun v => ((v, b) : CoordinateFamily T)) a)
    have h4 : max (Fintype.card (G.SignedDigitExpansion T.dep)) 1 ≤ m ^ 2 := max_le hDepCardLeSq hOneLeMSq
    generalize m ^ 2 = M at *
    omega
  exact atom_count_compose_le_mul _ _ hS x

theorem rule_K_atomCount_and_piece_bounds2 : ruleJoinCountAndPieceBounds := by
  intro T hT r hr
  have hK := (hT.rule r hr).2.1
  unfold ArithmeticCore.Rule2.K at hK
  rw [LatticeExpression.everyAtom_supList] at hK
  refine ⟨?_, fun f hf => ?_⟩
  · unfold ArithmeticCore.Rule2.K
    rw [atom_count_join_expressions3, List.map_map]
    rfl
  · have hf' := (every_atom_inf_iff2 _ _ _).1 (hK.2 _ (List.mem_map.2 ⟨f, hf, rfl⟩))
    exact ⟨hf'.1, ((LatticeExpression.everyAtom_atom _ _).1 hf'.2).1⟩

end ArithmeticCore.E.LiftedConstraints
