/- Reading edition
Evaluates a functional on tensors pushed along their labels and proves the bounds and
multiplicative identities needed to construct a logarithmic tensor valuation.
-/

module

public import P.Auxiliary.D.DiagonalTensorRestrictionExpansions
public import Q.AdditionalResults.E.EqualityTensorDistances

@[expose] public section

open Finset

namespace AuxiliaryTheory.RationalPoint2

set_option linter.unusedSectionVars false

variable {P V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [Fintype P] [DecidableEq P] [Inhabited P] {φ : TensorRestrictions.FiniteTensor ℚ P → ℝ}

def labeledHeight (φ : TensorRestrictions.FiniteTensor ℚ P → ℝ) (y : V → P) (T : (∀ v, X v) → ℚ) : ℝ :=
    φ (TensorRestrictions.ofFunction (push y T))

variable (h : TensorRestrictions.SubFamily φ) (y : V → P)
include h

theorem labeledHeight_nonneg (T : (∀ v, X v) → ℚ) : 0 ≤ labeledHeight φ y T := h.nonneg2 _

theorem labeledHeight_zero : labeledHeight φ y (0 : (∀ v, X v) → ℚ) = 0 := h.zero _

theorem one_le_labeledHeight {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) : 1 ≤ labeledHeight φ y T := by
  obtain ⟨t, ht⟩ := Function.ne_iff.1 hT
  exact h.one_le_height _ (fun _ => t) ht

theorem labeledHeight_mono {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (H : RatRestricts S T) : labeledHeight φ y S ≤ labeledHeight φ y T :=
  h.upper_companion (H.push y)

theorem labeledHeight_tensor (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) :
    labeledHeight φ y (tensor2 S T) = labeledHeight φ y S * labeledHeight φ y T := by
  refine Eq.trans (le_antisymm ?_ ?_) (h.mul' (push y S) (push y T))
  · exact h.sub2 (fun _ x => (fun v => (x v).1, fun v => (x v).2)) fun _ => rfl
  · exact h.sub2 (fun _ x v => (x.1 v, x.2 v)) fun _ => rfl

theorem labeledHeight_tensorPow (T : (∀ v, X v) → ℚ) (n : ℕ) : labeledHeight φ y (scale2 n T) = labeledHeight φ y T ^ n := by
  refine Eq.trans (le_antisymm ?_ ?_) (h.pow (push y T) n)
  · exact h.sub2 (fun _ x i v => x v i) fun _ => rfl
  · exact h.sub2 (fun _ x v i => x i v) fun _ => rfl

theorem labeledHeight_sum_le {ι : Type} (s : Finset ι) (W : ι → (∀ v, X v) → ℚ) :
    labeledHeight φ y (∑ i ∈ s, W i) ≤ ∑ i ∈ s, labeledHeight φ y (W i) := by
  have : push y (∑ i ∈ s, W i) = ∑ i ∈ s, push y (W i) := funext fun z => by simp [push]
  rw [labeledHeight, this]
  exact h.sum2 s _

omit y in
theorem labeledHeight_push {V' : Type} [Fintype V'] [DecidableEq V'] (f : V → V') (T : (∀ v, X v) → ℚ) (y : V' → P) :
    labeledHeight φ y (push f T) = labeledHeight φ (y ∘ f) T :=
  le_antisymm (h.sub2 (fun _ x v => x (f v) v) fun _ => rfl) (h.sub2 (fun _ x _ => x) fun _ => rfl)

theorem labeledHeight_le_one_of_constant (T : (∀ v, X v) → ℚ) (hy : ∀ u v, y u = y v) : labeledHeight φ y T ≤ 1 := by
  obtain ⟨p, hp⟩ : ∃ p, ∀ v, y v = p := by
    rcases isEmpty_or_nonempty V with hV | ⟨⟨v₀⟩⟩
    · exact ⟨default, fun v => hV.elim v⟩
    · exact ⟨y v₀, fun v => hy v v₀⟩
  have : push y T = fun z => T (z p) := funext fun z => by simp only [push, hp]
  rw [labeledHeight, this]
  exact h.single_coordinate_le_one p T

theorem labeledHeight_add_le_max_mul [Nonempty V] {S T : (∀ v, X v) → ℚ} (hS : S ≠ 0) :
    labeledHeight φ y (S + T) ≤
      max (labeledHeight φ y S) (labeledHeight φ y T) * labeledHeight φ y (diagonalIndicator (A := Bool) (univ : Finset V)) := by
  set u := labeledHeight φ y (diagonalIndicator (A := Bool) (univ : Finset V)) with hu
  set m := max (labeledHeight φ y S) (labeledHeight φ y T) with hm
  have hu1 : 1 ≤ u := one_le_labeledHeight h y (diagonal_ne_zero _)
  have hm1 : 1 ≤ m := (one_le_labeledHeight h y hS).trans (le_max_left ..)
  refine TensorRestrictions.le_of_pow_le_poly_mul_pow (C := 1) 1 (by positivity) fun n => ?_
  obtain ⟨W, hW, hres⟩ := exists_tensorPow_add_expansion S T n
  rw [← labeledHeight_tensorPow h, hW]
  refine (labeledHeight_sum_le h y _ _).trans ((sum_le_card_nsmul _ _ ((m * u) ^ n) fun k hk => ?_).trans (by simp))
  have hk' : k + (n - k) = n := by have := mem_range.1 hk; omega
  have hunit : labeledHeight φ y (diagonalIndicator (A := powersetCard k (univ : Finset (Fin n))) univ) ≤ u ^ n := by
    rw [hu, ← labeledHeight_tensorPow h]
    refine labeledHeight_mono h y ((diagonal_le_of_card_le (B := Fin n → Bool) _ ?_).trans (tensorPow_diagonal _ n).2).upper_companion
    simpa using Nat.choose_le_two_pow n k
  refine (labeledHeight_mono h y (hres k)).trans ?_
  rw [labeledHeight_tensor h, labeledHeight_tensor h, labeledHeight_tensorPow h, labeledHeight_tensorPow h, mul_pow, mul_comm (m ^ n)]
  have hS0 := labeledHeight_nonneg h y S
  have hPowBound := labeledHeight_nonneg h y T
  calc _ ≤ u ^ n * (m ^ k * m ^ (n - k)) := by gcongr; exacts [le_max_left .., le_max_right ..]
    _ = u ^ n * m ^ n := by rw [← pow_add, hk']

theorem log_labeledHeight_eq_zero_of_constant (T : (∀ v, X v) → ℚ) (hy : ∀ u v, y u = y v) : Real.log (labeledHeight φ y T) = 0 := by
  by_cases hT : T = 0
  · rw [hT, labeledHeight_zero h, Real.log_zero]
  · rw [le_antisymm (labeledHeight_le_one_of_constant h y T hy) (one_le_labeledHeight h y hT), Real.log_one]

omit y in
noncomputable def logTensorValuation : TensorValuation P where
  val x := Real.log (labeledHeight φ x.y x.T)
  zero y := by rw [labeledHeight_zero h, Real.log_zero]
  mono S T y H hS := Real.log_le_log (one_pos.trans_le (one_le_labeledHeight h y hS)) (labeledHeight_mono h y H)
  mul S T y hS hT := by
    rw [labeledHeight_tensor h, Real.log_mul (one_pos.trans_le (one_le_labeledHeight h y hS)).ne'
      (one_pos.trans_le (one_le_labeledHeight h y hT)).ne']
  push f T y _ := by rw [labeledHeight_push h]
  add := fun {V X} _ _ _ S T y hS hT hST => by
    rcases isEmpty_or_nonempty V with hV | hV
    · simp only [log_labeledHeight_eq_zero_of_constant h y _ fun u => hV.elim u, max_self, add_zero, le_refl]
    have h1 := one_pos.trans_le (one_le_labeledHeight h y hS)
    have h2 := one_pos.trans_le (one_le_labeledHeight h y hT)
    have h3 := one_pos.trans_le (one_le_labeledHeight h y (diagonal_ne_zero (A := Bool) (univ : Finset V)))
    refine (Real.log_le_log (one_pos.trans_le (one_le_labeledHeight h y hST)) (labeledHeight_add_le_max_mul h y hS)).trans ?_
    rw [Real.log_mul (lt_max_of_lt_left h1).ne' h3.ne']
    gcongr
    rcases max_choice (labeledHeight φ y S) (labeledHeight φ y T) with H | H <;> rw [H]
    exacts [le_max_left .., le_max_right ..]
  preservesRelation2 T y hy := log_labeledHeight_eq_zero_of_constant h y T hy

end AuxiliaryTheory.RationalPoint2
