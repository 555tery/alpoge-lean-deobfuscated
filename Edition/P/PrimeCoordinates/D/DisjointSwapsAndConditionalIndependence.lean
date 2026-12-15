/- Reading edition
Constructs infinitely many swaps with pairwise disjoint target supports and proves
conditional independence and independence from finite collections of other outputs.
-/

module

public import P.PrimeCoordinates.R.RenamingSupportsAndConjugation

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.RenamingInvariance

variable {Γ Δ Θ : Type}

theorem exists_pairwise_disjoint_swaps (I₁ A : Finset CoordSlot) : ∃ (σ : ℕ → RenamingGroup) (J : ℕ → Finset CoordSlot),
    (∀ i, isInvolutiveSwap (σ i) I₁ (J i)) ∧ (∀ i, Disjoint (J i) (I₁ ∪ A)) ∧
      Pairwise fun i i' => Disjoint (J i) (J i') := by
  choose σ J remove_basic_tensor swapSupport using exists_involutive_swap_disjoint I₁
  let used : ℕ → Finset CoordSlot := fun n => Nat.rec A (fun _ B => B ∪ J B) n
  have step : ∀ n, used (n + 1) = used n ∪ J (used n) := fun _ => rfl
  have mono : Monotone used := monotone_nat_of_le_succ fun n => step n ▸ Finset.subset_union_left
  have lt : ∀ i i', i < i' → Disjoint (J (used i)) (J (used i')) := fun i i' h =>
    ((remove_basic_tensor (used i')).mono_right (le_trans (le_trans Finset.subset_union_right (mono h))
      Finset.subset_union_right)).symm
  refine ⟨fun i => σ (used i), fun i => J (used i), fun i => swapSupport _, fun i => ?_, fun i i' h => ?_⟩
  · exact (remove_basic_tensor (used i)).mono_right (Finset.union_subset_union le_rfl (mono i.zero_le))
  · exact (lt_or_gt_of_ne h).elim (lt i i') fun h' => (lt i' i h').symm

private theorem prob_congr {A B : SampleDomain → Prop} (h : ∀ ω, A ω ↔ B ω) : prob A = prob B :=
  congrArg prob (funext fun ω => propext (h ω))

private theorem prob_eq_zero_of_forall_not {A : SampleDomain → Prop} (h : ∀ ω, ¬A ω) : prob A = 0 := by
  rw [prob_congr (B := fun _ => False) fun ω => iff_false_intro (h ω)]
  simp [prob]

theorem condIndep_pair_of_indep_determinedBy {V : SampleDomain → Θ} {Z : SampleDomain → Γ} {W : SampleDomain →
    Δ} (h : Indep W V) (hDataZ : determinedBy Z V) :
    condIndep V (pair2 Z W) Z := by
  have hLocZ2 : Loc Z := h.2.1.of_determined hDataZ
  refine ⟨h.2.1, hLocZ2.pair2 h.1, hLocZ2, fun c ⟨z, w⟩ e => ?_⟩
  by_cases hz : z = e
  · subst hz
    have h₁ := (h.mono (Y := W) (Y' := pair2 V Z) (fun _ _ e => e) fun _ _ e => Prod.ext e (hDataZ _ _ e)).2.2 w (c, z)
    have h₂ := (h.mono (Y := W) (fun _ _ e => e) hDataZ).2.2 w z
    simp only [Prod.mk.injEq] at h₁ ⊢
    rw [prob_congr (A := fun ω => V ω = c ∧ (Z ω = z ∧ W ω = w) ∧ Z ω = z) (B := fun ω => W ω = w ∧ V ω = c ∧ Z ω = z)
        fun ω => by tauto, h₁,
      prob_congr (A := fun ω => (Z ω = z ∧ W ω = w) ∧ Z ω = z) (B := fun ω => W ω = w ∧ Z ω = z) fun ω => by tauto, h₂]
    ring
  · have none : ∀ ω, ¬(pair2 Z W ω = (z, w) ∧ Z ω = e) := fun ω h => hz ((congrArg Prod.fst h.1).symm.trans h.2)
    rw [prob_eq_zero_of_forall_not none, prob_eq_zero_of_forall_not fun ω h => none ω h.2, zero_mul, mul_zero]

theorem condIndep_unit_of_indep {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (h : Indep Z Z') : condIndep Z Z' fun _ => () :=
  ⟨h.1, h.2.1, ⟨∅, fun _ _ _ => rfl⟩, fun c z _ => by simpa [prob] using h.2.2 c z⟩

def outsideOutputs (Z : SampleDomain → Γ) (W : ℕ → SampleDomain → Δ) (i N : ℕ) : SampleDomain → Γ × ({l // l < N ∧ l ≠ i} → Δ) :=
  pair2 Z fun ω l => W l ω

theorem pair_determinedBy_outsideOutputs {Z : SampleDomain → Γ} {W : ℕ → SampleDomain → Δ} {i N j : ℕ} (hj : j < N) (hi : j ≠ i) :
    determinedBy (pair2 Z (W j)) (outsideOutputs Z W i N) :=
  fun _ _ e => Prod.ext (congrArg Prod.fst e :) (congrFun (congrArg Prod.snd e) ⟨j, hj, hi⟩)

theorem indep_outsideOutputs {Z : SampleDomain → Γ} {W : ℕ → SampleDomain → Δ} (h : ∀ i, Indep (W i) (pair2 Z fun ω (l : Fin i) => W l ω))
    (i N : ℕ) : Indep (W i) (outsideOutputs Z W i N) := by
  induction N with
  | zero => exact (h i).mono (fun _ _ e => e) fun _ _ e => Prod.ext (congrArg Prod.fst e :) (funext fun l => by omega)
  | succ N ih =>
    by_cases hN : N ≤ i
    · exact (h i).mono (fun _ _ e => e) fun _ _ e => Prod.ext (congrArg Prod.fst e :)
        (funext fun l => congrFun (congrArg Prod.snd e) ⟨l, by omega⟩)
    · have new : Indep (W N) (pair2 (W i) (outsideOutputs Z W i N)) := (h N).mono (fun _ _ e => e) fun _ _ e =>
        Prod.ext (congrFun (congrArg Prod.snd e) ⟨i, by omega⟩) (Prod.ext (congrArg Prod.fst e :)
          (funext fun l => congrFun (congrArg Prod.snd e) ⟨l, l.2.1⟩))
      refine (new.box_assoc2 ih).2.mono (fun _ _ e => e) fun ω ω' e => Prod.ext (congrArg (·.2.1) e) (funext fun l => ?_)
      by_cases hl : l.1 = N
      · have last : W N ω = W N ω' := congrArg Prod.fst e
        exact show W l ω = W l ω' by rw [hl, last]
      · exact congrFun (congrArg (·.2.2) e) ⟨l, by omega, l.2.2⟩

end AuxiliaryTheory.PrimeCoordinates.RenamingInvariance
