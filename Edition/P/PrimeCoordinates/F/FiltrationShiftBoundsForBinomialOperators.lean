/- Reading edition
Defines filtration shift bounds for endomorphisms and uses closure properties and binomial
recurrences to transfer these bounds between three families of graded operators.
-/

module

public import P.PrimeCoordinates.S.SL2ActionOnGradedFiltrations
public import P.Auxiliary.E.EndomorphismStabilityAndCellSplitting

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.BinomialFiltrationBounds
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

def HasShiftBound (P : ℤ → M.Sub Unit) (n : ℕ) (f : M.toSubmoduleModel.endomorphismAlgebra) : Prop := ∀ j, (P j).mapEnd f ≤ P (j - n)

namespace HasShiftBound
variable {P : ℤ → M.Sub Unit} {m n : ℕ} {f g : M.toSubmoduleModel.endomorphismAlgebra}

theorem mono (anti : Antitone P) (h : HasShiftBound P m f) (hmn : m ≤ n) : HasShiftBound P n f :=
  fun j => (h j).trans (anti (by omega))

theorem one2 : HasShiftBound P 0 1 := by
  rintro j _ ⟨x, hx, rfl⟩
  rw [Nat.cast_zero, sub_zero]
  exact hx

theorem topPath : HasShiftBound P n 0 := by
  rintro j _ ⟨x, -, rfl⟩
  exact (P _).1.zero_mem

theorem add (hf : HasShiftBound P n f) (hg : HasShiftBound P n g) : HasShiftBound P n (f + g) := by
  rintro j _ ⟨x, hx, rfl⟩
  exact (P _).1.add_mem (hf j ⟨x, hx, rfl⟩) (hg j ⟨x, hx, rfl⟩)

theorem smul (c : K) (hf : HasShiftBound P n f) : HasShiftBound P n (c • f) := by
  rintro j _ ⟨x, hx, rfl⟩
  exact (P _).1.smul_mem c (hf j ⟨x, hx, rfl⟩)

theorem mul (hf : HasShiftBound P m f) (hg : HasShiftBound P n g) : HasShiftBound P (m + n) (f * g) := by
  rintro j _ ⟨x, hx, rfl⟩
  have := hf (j - n) ⟨_, hg j ⟨x, hx, rfl⟩, rfl⟩
  rwa [show j - n - m = j - (m + n : ℕ) by push_cast; ring] at this
end HasShiftBound

variable (G : IntegerGrading M) {P : ℤ → M.Sub Unit}

theorem graded_sum {n : ℕ} {J : Type} (s : Finset J) {f : J → ℤ → K} (h : ∀ a ∈ s, HasShiftBound P n (G.subst_computed_inputs (f a))) :
    HasShiftBound P n (G.subst_computed_inputs (∑ a ∈ s, f a)) := by
  refine Finset.sum_induction f (fun g => HasShiftBound P n (G.subst_computed_inputs g)) (fun g g' hg hg' => ?_) ?_ h
  · rw [G.diagonal_add2]; exact hg.add hg'
  · rw [← zero_smul K (0 : ℤ → K), G.diagonal_smul2, zero_smul]; exact HasShiftBound.topPath

theorem affine_choose_zero (a b : ℤ) : binomialSequence K a b 0 = 1 := by
  funext i; simp [binomialSequence]

theorem neg_choose_succ_eq_add (n : ℕ) : binomialSequence K (-1) 0 (n + 1) = binomialSequence K (-1) (-1) n +
    binomialSequence K (-1) (-1) (n + 1) := by
  funext i
  simp only [binomialSequence, Pi.add_apply]
  rw [← Int.cast_add, ← Ring.choose_succ_succ]
  congr 2
  ring

theorem pos_shift_choose_succ_eq_neg_sum (n : ℕ) : binomialSequence K 1 1 (n + 1) =
    (-1 : K) • ∑ a ∈ Finset.range (n + 1), binomialSequence K 1 1 a * binomialSequence K (-1) (-1) (n + 1 - a) := by
  funext i
  have h := Ring.add_choose_eq (r := 1 * i + 1) (s := -1 * i + -1) (n + 1) (Commute.all _ _)
  rw [show 1 * i + 1 + (-1 * i + -1) = 0 by ring, Ring.choose_zero_succ,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, Nat.sub_self, Ring.choose_zero_right,
    mul_one] at h
  simp only [binomialSequence, Pi.smul_apply, Finset.sum_apply, Pi.mul_apply, neg_one_smul]
  rw [eq_neg_of_add_eq_zero_right h.symm]
  push_cast
  rfl

theorem neg_choose_shift_bound (anti : Antitone P) (h : ∀ n, HasShiftBound P n (G.subst_computed_inputs
    (binomialSequence K (-1) (-1) n))) (n : ℕ) :
    HasShiftBound P n (G.subst_computed_inputs (binomialSequence K (-1) 0 n)) := by
  cases n with
  | zero => rw [affine_choose_zero, G.diagonal_one2]; exact HasShiftBound.one2
  | succ n => rw [neg_choose_succ_eq_add, G.diagonal_add2]; exact ((h n).mono anti n.le_succ).add (h (n + 1))

theorem pos_shift_choose_shift_bound (h : ∀ n, HasShiftBound P n (G.subst_computed_inputs (binomialSequence K (-1) (-1) n))) (n : ℕ) :
    HasShiftBound P n (G.subst_computed_inputs (binomialSequence K 1 1 n)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => rw [affine_choose_zero, G.diagonal_one2]; exact HasShiftBound.one2
    | succ n =>
      rw [pos_shift_choose_succ_eq_neg_sum, G.diagonal_smul2]
      refine (graded_sum G _ fun a ha => ?_).smul _
      have ha := Finset.mem_range.1 ha
      have := (ih a ha).mul (h (n + 1 - a))
      rwa [Nat.add_sub_cancel' ha.le, ← G.diagonal_mul2] at this

end AuxiliaryTheory.PrimeCoordinates.BinomialFiltrationBounds
