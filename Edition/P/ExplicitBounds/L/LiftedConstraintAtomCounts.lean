/- Reading edition
Counts atoms in scale expressions, bounds the growth under constraint substitution by 7m²,
and extracts the size and validity conditions for rule pieces.
-/

import P.ExplicitBounds.L.LatticeRealizationCertificates

noncomputable section

namespace ArithBounds.LatticeRealization
open AuxiliaryTheory ArithmeticCore
open AuxiliaryTheory.CoordinateModels (LatticeExpression InfiniteDepthScaling)
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate (atomCount)

private theorem everyAtom_inf {α : Type} (q : α → Prop) (a b : LatticeExpression α) :
    (a ⊓ b).everyAtom q ↔ a.everyAtom q ∧ b.everyAtom q :=
  Iff.rfl

private theorem atomCount_compose_le {α β : Type} (g : α → LatticeExpression β) (c : ℕ) (hg : ∀ a, atomCount (g a) ≤ c)
    (x : LatticeExpression α) : atomCount (x.compose_sum g) ≤ c * atomCount x := by
  induction x with
  | atom a => simpa [LatticeExpression.compose_sum, atomCount] using hg a
  | sup x y ih ih' =>
    simp only [LatticeExpression.compose_sum, atomCount, Nat.mul_add]
    exact Nat.add_le_add ih ih'
  | inf x y ih ih' =>
    simp only [LatticeExpression.compose_sum, atomCount, Nat.mul_add]
    exact Nat.add_le_add ih ih'

private theorem atom_count_join_expressions {α : Type} (x₀ : LatticeExpression α) (l : List (LatticeExpression α)) :
    atomCount (LatticeExpression.joinExpressions x₀ l) = atomCount x₀ + (l.map atomCount).sum := by
  induction l with
  | nil => simp [LatticeExpression.joinExpressions]
  | cons a l ih =>
    simp only [LatticeExpression.joinExpressions] at ih ⊢
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, atomCount, ih]
    omega

private theorem atomCount_infList {α : Type} (x₀ : LatticeExpression α) (l : List (LatticeExpression α)) :
    atomCount (LatticeExpression.infList x₀ l) = atomCount x₀ + (l.map atomCount).sum := by
  induction l with
  | nil => simp [LatticeExpression.infList]
  | cons a l ih =>
    simp only [LatticeExpression.infList] at ih ⊢
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, atomCount, ih]
    omega

private theorem sum_atomCount_map_atom {α β : Type} (f : β → α) (l : List β) :
    ((l.map fun b => LatticeExpression.atom (f b)).map atomCount).sum = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih, atomCount]
    omega

section InfiniteDepthScaling
variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (s : InfiniteDepthScaling) {V : Type} [Zero V]

private theorem atomCount_M_le :
    atomCount (G.InfiniteDepthScaling.M dep s : LatticeExpression (G.StageDatum dep V)) ≤ 2 * max (Fintype.card
        (G.SignedDigitExpansion dep)) 1 := by
  have hlen := Finset.length_toList (Finset.univ : Finset (G.SignedDigitExpansion dep))
  rw [Finset.card_univ] at hlen
  unfold G.InfiniteDepthScaling.M
  split
  · simp only [atomCount]
    omega
  · next β l h =>
    rw [h, List.length_cons] at hlen
    rw [atomCount_infList, List.map_map]
    have hCompEqConstTwo : (atomCount ∘ G.InfiniteDepthScaling.slotCell dep s (V := V) : G.SignedDigitExpansion dep → ℕ) = fun _ => 2 :=
      funext fun _ => rfl
    rw [hCompEqConstTwo, List.map_const', List.sum_replicate, smul_eq_mul, ← hlen]
    have h2 : atomCount (G.InfiniteDepthScaling.slotCell dep s β : LatticeExpression (G.StageDatum dep V)) = 2 := rfl
    omega

private theorem atomCount_wittCoordinatePolynomial : atomCount (G.InfiniteDepthScaling.CoordPolynomial dep s :
    LatticeExpression (G.StageDatum dep V)) =
    atomCount (G.InfiniteDepthScaling.M dep s : LatticeExpression (G.StageDatum dep V)) + 1 + Fintype.card
        (G.SignedDigitExpansion dep) := by
  have h := atom_count_join_expressions (LatticeExpression.atom (G.InfiniteDepthScaling.cut2 dep s 1 1 : G.StageDatum dep V))
    ((Finset.univ : Finset (G.SignedDigitExpansion dep)).toList.map
      fun β => LatticeExpression.atom (G.InfiniteDepthScaling.volume3 dep β (s.A + s.ε * s.N)))
  rw [sum_atomCount_map_atom, Finset.length_toList, Finset.card_univ] at h
  change atomCount (G.InfiniteDepthScaling.M dep s : LatticeExpression (G.StageDatum dep V)) + atomCount
      (LatticeExpression.joinExpressions _ _) = _
  rw [h]
  simp only [atomCount]
  omega

private theorem atomCount_S_eq (a : ArithmeticCore.Constraint ι V) : atomCount (G.InfiniteDepthScaling.S dep s a) =
    atomCount (G.InfiniteDepthScaling.M dep s : LatticeExpression (G.StageDatum dep V)) + 1 + atomCount
        (G.InfiniteDepthScaling.CoordPolynomial dep s : LatticeExpression (G.StageDatum dep V)) := by
  cases a <;> rfl

private theorem atomCount_S_le (a : ArithmeticCore.Constraint ι V) :
    atomCount (G.InfiniteDepthScaling.S dep s a) ≤ 5 * max (Fintype.card (G.SignedDigitExpansion dep)) 1 + 2 := by
  have := atomCount_M_le dep s (V := V)
  have := le_max_left (Fintype.card (G.SignedDigitExpansion dep)) 1
  rw [atomCount_S_eq, atomCount_wittCoordinatePolynomial]
  omega

end InfiniteDepthScaling

theorem card_signedDigitExpansion_le {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n : ℕ)
    (h : ∀ l, dep l ≤ n) : Fintype.card (G.SignedDigitExpansion dep) ≤ Fintype.card ι * n := by
  have hc : Fintype.card (G.SignedDigitExpansion dep) ≤ Fintype.card (ι × Fin n) :=
    Fintype.card_le_of_injective (fun v => (v.1.1, ⟨v.1.2, v.2.trans_le (h _)⟩)) fun v w hvw => by
      simp only [Prod.mk.injEq, Fin.mk.injEq] at hvw
      exact Subtype.ext (Prod.ext hvw.1 hvw.2)
  simpa using hc

theorem atomCount_lifted_expression_le : scaledAtomCountBound := by
  intro T s m h b x
  have hk := h.valid2.card
  have hm : 1 ≤ m ^ 2 := Nat.one_le_pow _ _ (hk.2.2.trans_le h.k_le_m)
  have hExpansionCardLeSq : Fintype.card (G.SignedDigitExpansion T.dep) ≤ m ^ 2 :=
    (card_signedDigitExpansion_le T.dep T.n fun l => (h.valid2.dep l).2).trans <| sq m ▸
      Nat.mul_le_mul (hk.1.trans h.k_le_m) (hk.2.1.trans h.k_le_m)
  refine atomCount_compose_le _ _ (fun a => ?_) x
  have := atomCount_S_le (V := TaggedVertex T) T.dep s (G.mapConstraint (fun v => ((v, b) : TaggedVertex T)) a)
  have := max_le hExpansionCardLeSq hm
  omega

theorem rule_K_atomCount_and_piece_bounds : ruleShapeStatement := by
  intro T hT r hr
  have hK := (hT.rule r hr).2.1
  unfold ArithmeticCore.Rule2.K at hK ⊢
  rw [LatticeExpression.everyAtom_supList] at hK
  refine ⟨by rw [atom_count_join_expressions, List.map_map]; rfl, fun f hf => ?_⟩
  have hf' := (everyAtom_inf _ _ _).1 (hK.2 _ (List.mem_map.2 ⟨f, hf, rfl⟩))
  exact ⟨hf'.1, ((LatticeExpression.everyAtom_atom _ _).1 hf'.2).1⟩

end ArithBounds.LatticeRealization
