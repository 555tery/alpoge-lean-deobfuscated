/- Reading edition
Counts atom occurrences in lattice expressions and propagates approximation errors through
joins and meets to bound changes in relative valuation.
-/

module

public import P.AdditionalResults.L.LibraryRootAggregator
public import P.CoordinateModels.L.LatticeExpressionsAndStageData

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate
open FiniteRankModel SubmoduleModel

def atomCount {α : Type} : LatticeExpression α → ℕ
  | .atom _ => 1
  | .sup x y => atomCount x + atomCount y
  | .inf x y => atomCount x + atomCount y
theorem atomCount_map {α β : Type} (f : α → β) (x : LatticeExpression α) : atomCount (x.map f) = atomCount x := by
  induction x with
  | atom a => rfl
  | sup x y ih ih' => exact congrArg₂ (· + ·) ih ih'
  | inf x y ih ih' => exact congrArg₂ (· + ·) ih ih'

variable {L L' : Type} [CompleteValuedLattice L] [CompleteValuedLattice L'] {O M : L} {f : L →
    L'} {c e : ℝ} {α : Type} {s : α → L} {b : α → L'}

theorem one_le_atomCount (x : LatticeExpression α) : 1 ≤ atomCount x := by
  induction x with
  | atom a => exact le_rfl
  | sup x y ih _ => exact ih.trans (Nat.le_add_right ..)
  | inf x y ih _ => exact ih.trans (Nat.le_add_right ..)

private theorem exists_of_everyAtom {q : α → Prop} {x : LatticeExpression α} (hx : x.everyAtom q) : ∃ a, q a := by
  induction x with
  | atom a => exact ⟨a, hx⟩
  | sup x y ih _ => exact ih hx.1
  | inf x y ih _ => exact ih hx.1

private theorem dist_sup_le_add2 (a a' b b' : L) : ValuedLattice.dist2 (a ⊔ b) (a' ⊔ b') ≤ ValuedLattice.dist2 a a' +
    ValuedLattice.dist2 b b' := by
  have h := ValuedLattice.valDist_sup_le b b' a'
  rw [sup_comm b, sup_comm b'] at h
  linarith [ValuedLattice.valDist_triangle (a ⊔ b) (a' ⊔ b) (a' ⊔ b'), ValuedLattice.valDist_sup_le a a' b]

private theorem dist_inf_le_add2 (a a' b b' : L) : ValuedLattice.dist2 (a ⊓ b) (a' ⊓ b') ≤ ValuedLattice.dist2 a a' +
    ValuedLattice.dist2 b b' := by
  have h := ValuedLattice.valDist_inf_le b b' a'
  rw [inf_comm b, inf_comm b'] at h
  linarith [ValuedLattice.valDist_triangle (a ⊓ b) (a' ⊓ b) (a' ⊓ b'), ValuedLattice.valDist_inf_le a a' b]

private theorem abs_rel_sub_rel_le_dist_add (a a' b b' : L) :
    |ValuedLattice.rel a b - ValuedLattice.rel a' b'| ≤ ValuedLattice.dist2 a a' + ValuedLattice.dist2 b b' := by
  rw [ValuedLattice.valDist_eq_rel_add_rel, ValuedLattice.valDist_eq_rel_add_rel, abs_le]
  constructor <;> linarith [ValuedLattice.rel_triangle a a' b, ValuedLattice.rel_triangle a' b' b, ValuedLattice.rel_triangle a' a b',
    ValuedLattice.rel_triangle a b b', ValuedLattice.rel_nonneg a a', ValuedLattice.rel_nonneg a' a, ValuedLattice.rel_nonneg b b',
    ValuedLattice.rel_nonneg b' b]

private theorem dist_map_sup_le_four_mul (inf : ∀ S S', O ≤ S' → f (S ⊓ S') = f S ⊓ f S')
    (len : ∀ S, O ≤ S → S ≤ M → |val (f S) - (val S - c)| ≤ e) {S S' : L} (h : O ≤ S ∧ S ≤ M)
    (h' : O ≤ S' ∧ S' ≤ M) : ValuedLattice.dist2 (f (S ⊔ S')) (f S ⊔ f S') ≤ 4 * e := by
  have hO : O ≤ S ⊔ S' := h.1.trans le_sup_left
  have mono : ∀ T, T ≤ S ⊔ S' → f T ≤ f (S ⊔ S') := fun T hT => by
    rw [← inf_eq_left, ← inf T _ hO, inf_eq_left.2 hT]
  have e₁ := abs_le.1 (len _ hO (sup_le h.2 h'.2))
  have e₂ := abs_le.1 (len _ (le_inf h.1 h'.1) (inf_le_left.trans h.2))
  have e₃ := abs_le.1 (len _ h.1 h.2)
  have e₄ := abs_le.1 (len _ h'.1 h'.2)
  rw [inf S S' h'.1] at e₂
  rw [ValuedLattice.valDist_comm, ValuedLattice.valDist_of_le (sup_le (mono S le_sup_left) (mono S' le_sup_right))]
  linarith [ValuedLattice.val_sup_add_val_inf2 S S', ValuedLattice.val_sup_add_val_inf2 (f S) (f S')]

theorem eval_bounds_and_dist_le (inf : ∀ S S', O ≤ S' → f (S ⊓ S') = f S ⊓ f S')
    (len : ∀ S, O ≤ S → S ≤ M → |val (f S) - (val S - c)| ≤ e) {x : LatticeExpression α}
    (hx : x.everyAtom fun a => (O ≤ s a ∧ s a ≤ M) ∧ ValuedLattice.dist2 (f (s a)) (b a) ≤ e) :
    (O ≤ x.eval s ∧ x.eval s ≤ M) ∧ ValuedLattice.dist2 (f (x.eval s)) (x.eval b) ≤ (5 * atomCount x - 4) * e := by
  have he : 0 ≤ e := by
    obtain ⟨a, -, ha⟩ := exists_of_everyAtom hx
    exact (ValuedLattice.valDist_nonneg ..).trans ha
  induction x with
  | atom a => exact ⟨hx.1, hx.2.trans_eq (by simp only [atomCount]; push_cast; ring)⟩
  | sup x y ih ih' =>
    obtain ⟨hMax2, hDegX3⟩ := ih hx.1
    obtain ⟨my, hDegY4⟩ := ih' hx.2
    refine ⟨⟨hMax2.1.trans le_sup_left, sup_le hMax2.2 my.2⟩, ?_⟩
    have h₁ := dist_map_sup_le_four_mul inf len hMax2 my
    have h₂ := dist_sup_le_add2 (f (x.eval s)) (x.eval b) (f (y.eval s)) (y.eval b)
    have h₃ := ValuedLattice.valDist_triangle (f (x.eval s ⊔ y.eval s)) (f (x.eval s) ⊔ f (y.eval s)) (x.eval b ⊔ y.eval b)
    simp only [LatticeExpression.eval, atomCount]
    push_cast
    linarith
  | inf x y ih ih' =>
    obtain ⟨hMax2, hDegX3⟩ := ih hx.1
    obtain ⟨my, hDegY4⟩ := ih' hx.2
    refine ⟨⟨le_inf hMax2.1 my.1, inf_le_left.trans hMax2.2⟩, ?_⟩
    have h₂ := dist_inf_le_add2 (f (x.eval s)) (x.eval b) (f (y.eval s)) (y.eval b)
    simp only [LatticeExpression.eval, atomCount, inf _ _ my.1]
    push_cast
    linarith

theorem abs_rel_eval_sub_le (inf : ∀ S S', O ≤ S' → f (S ⊓ S') = f S ⊓ f S')
    (len : ∀ S, O ≤ S → S ≤ M → |val (f S) - (val S - c)| ≤ e) {x y : LatticeExpression α}
    (hx : x.everyAtom fun a => (O ≤ s a ∧ s a ≤ M) ∧ ValuedLattice.dist2 (f (s a)) (b a) ≤ e)
    (hy : y.everyAtom fun a => (O ≤ s a ∧ s a ≤ M) ∧ ValuedLattice.dist2 (f (s a)) (b a) ≤ e) :
    |ValuedLattice.rel (x.eval s) (y.eval s) - ValuedLattice.rel (x.eval b) (y.eval b)| ≤ 5 * (atomCount x + atomCount y) * e := by
  have he : 0 ≤ e := by
    obtain ⟨a, -, ha⟩ := exists_of_everyAtom hx
    exact (ValuedLattice.valDist_nonneg ..).trans ha
  obtain ⟨hMax2, hDegX3⟩ := eval_bounds_and_dist_le inf len hx
  obtain ⟨my, hDegY4⟩ := eval_bounds_and_dist_le inf len hy
  have e₁ := abs_le.1 (len _ hMax2.1 hMax2.2)
  have e₂ := abs_le.1 (len _ (le_inf hMax2.1 my.1) (inf_le_left.trans hMax2.2))
  have e₃ := abs_le.1 (abs_rel_sub_rel_le_dist_add (f (x.eval s)) (x.eval b) (f (y.eval s)) (y.eval b))
  rw [inf _ _ my.1] at e₂
  simp only [ValuedLattice.rel] at e₃ ⊢
  rw [abs_le]
  constructor <;> linarith

end AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate
