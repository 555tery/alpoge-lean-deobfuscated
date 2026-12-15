/- Reading edition
Introduces ordered level sequences for finitely valued filtrations, expresses steps of
their sum as finite suprema of pairwise meets, shows sublattice closure, and proves
commutativity of the sum.
-/

module

public import P.Auxiliary.F.FiltrationConstructionsAndMaps

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.Filtration2.Pairing2
variable {L : Type*} [CompleteValuedLattice L]

theorem iInf_sup_le_of_antitone {ι : Type*} [LinearOrder ι] [Nonempty ι] {u v : ι → L}
    (hu : Antitone u) (hWitness : Antitone v) : ⨅ c, u c ⊔ v c ≤ (⨅ c, u c) ⊔ ⨅ c, v c := by
  have h1 : ⨅ c, u c ⊔ v c ≤ ⨅ c, ⨅ d, u c ⊔ v d :=
    le_iInf₂ fun c d => (iInf_le _ (max c d)).trans
      (sup_le_sup (hu (le_max_left c d)) (hWitness (le_max_right c d)))
  refine h1.trans (le_of_eq ?_)
  simp_rw [← CompleteValuedLattice.sup_iInf_directed hWitness.directed_ge, sup_comm _ (⨅ d, v d)]
  exact (CompleteValuedLattice.sup_iInf_directed hu.directed_ge _).symm

theorem iInf_finset_sup_le_of_antitone {ι κ : Type*} [LinearOrder ι] [Nonempty ι] {u : κ → ι → L}
    (hu : ∀ k, Antitone (u k)) (s : Finset κ) :
    ⨅ c, s.sup (u · c) ≤ s.sup fun k => ⨅ c, u k c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    simp only [Finset.sup_insert]
    have hs : Antitone fun c => s.sup (u · c) := fun a b h =>
      Finset.sup_mono_fun fun j _ => hu j h
    exact (iInf_sup_le_of_antitone (hu k) hs).trans (sup_le_sup_left ih _)

structure OrderedLevels (x : Filtration2 L) {n : ℕ} (β : Fin (n + 1) → ℝ) : Prop where
  strict : StrictMono β
  top : x.step (β 0) = ⊤
  next : ∀ a, x.step a = ⊥ ∨ ∃ i, a ≤ β i ∧ x.step a = x.step (β i)
  high : ∀ a, β (Fin.last n) < a → x.step a = ⊥

theorem exists_lp_isometry_of_opposite_pairs {x : Filtration2 L} (hx : (range x.step).Finite) :
    ∃ (n : ℕ) (β : Fin (n + 1) → ℝ), OrderedLevels x β := by
  classical
  obtain ⟨n, β, hβ, h0, hx⟩ := exists_finite_step_representation hx
  refine ⟨n, β, hβ, h0, fun a => ?_, fun a ha => ?_⟩
  · by_cases h : ∃ i, a ≤ β i
    · right
      set t := Finset.univ.filter fun i => a ≤ β i
      have ht : t.Nonempty := let ⟨i, hi⟩ := h; ⟨i, by simp [t, hi]⟩
      have hm := (Finset.mem_filter.1 (t.min'_mem ht)).2
      refine ⟨t.min' ht, hm, le_antisymm ?_ (x.anti hm)⟩
      rw [hx a]
      refine iSup₂_le fun j hj => x.anti (hβ.monotone (t.min'_le j ?_))
      simp [t, hj]
    · left
      push Not at h
      rw [hx a]
      exact le_bot_iff.1 (iSup₂_le fun j hj => absurd hj (not_le.2 (h j)))
  · rw [hx a]
    refine le_bot_iff.1 (iSup₂_le fun j hj => absurd hj (not_le.2 ?_))
    exact lt_of_le_of_lt (hβ.monotone (Fin.le_last j)) ha

theorem OrderedLevels.map_const_bot {x : Filtration2 L} {n : ℕ} {β : Fin (n + 1) → ℝ} (h : OrderedLevels x β) :
    ∃ a, x.step a = ⊥ :=
  ⟨β (Fin.last n) + 1, h.high _ (lt_add_one _)⟩

theorem OrderedLevels.iSup_inf_step_eq_finset_sup {x : Filtration2 L} {n : ℕ} {β : Fin (n + 1) → ℝ} (h : OrderedLevels x β) (y : Filtration2 L)
    (c : ℝ) : ⨆ a, x.step a ⊓ y.step (c - a) =
      Finset.univ.sup fun i => x.step (β i) ⊓ y.step (c - β i) := by
  refine le_antisymm (iSup_le fun a => ?_)
    (Finset.sup_le fun i _ => le_iSup (fun a => x.step a ⊓ y.step (c - a)) (β i))
  rcases h.next a with h0 | ⟨i, hi, he⟩
  · simp [h0]
  · rw [he]
    refine le_trans (inf_le_inf_left _ (y.anti ?_))
      (Finset.le_sup (f := fun i => x.step (β i) ⊓ y.step (c - β i)) (Finset.mem_univ i))
    linarith

theorem iInf_step_sub_le (y : Filtration2 L) (c b : ℝ) : ⨅ c' : Iio c, y.step (c' - b) ≤ y.step (c - b) := by
  rw [y.left (c - b)]
  refine le_iInf₂ fun d hd => (iInf_le _ ⟨d + b, ?_⟩).trans (by simp)
  simp only [mem_Iio] at hd ⊢
  linarith

theorem sum_step_of_finite_range {x : Filtration2 L} (hx : (range x.step).Finite) (y : Filtration2 L) (c : ℝ) :
    (sum2 x y).step c = ⨆ a, x.step a ⊓ y.step (c - a) := by
  obtain ⟨n, β, h⟩ := exists_lp_isometry_of_opposite_pairs hx
  rw [step_sum]
  refine le_antisymm ?_ (le_iInf₂ fun c' hc' => iSup_mono fun a =>
    inf_le_inf_left _ (y.anti (by simp only [mem_Iio] at hc'; linarith)))
  rw [h.iSup_inf_step_eq_finset_sup, iInf_subtype']
  simp_rw [h.iSup_inf_step_eq_finset_sup]
  have : Nonempty (Iio c) := ⟨⟨c - 1, by simp⟩⟩
  refine (iInf_finset_sup_le_of_antitone (u := fun i (c' : Iio c) => x.step (β i) ⊓ y.step (c' - β i))
    (fun i a b hab => inf_le_inf_left _ (y.anti (by
      have : (a : ℝ) ≤ b := hab
      linarith))) _).trans (Finset.sup_mono_fun fun i _ => ?_)
  exact le_inf (iInf_le_of_le ⟨c - 1, by simp⟩ inf_le_left)
    ((iInf_mono fun _ => inf_le_right).trans (iInf_step_sub_le y c (β i)))

theorem sum_step_mem_sublattice {S : Sublattice L} {x y : Filtration2 L} (hx : (range x.step).Finite)
    (hxS : ∀ a, x.step a ∈ S) (hyS : ∀ a, y.step a ∈ S) (c : ℝ) : (sum2 x y).step c ∈ S := by
  obtain ⟨n, β, h⟩ := exists_lp_isometry_of_opposite_pairs hx
  rw [sum_step_of_finite_range hx, h.iSup_inf_step_eq_finset_sup]
  exact S.supClosed.finsetSup_mem Finset.univ_nonempty fun i _ => S.infClosed (hxS _) (hyS _)

private theorem iSup_step_inf_le_swapped (x y : Filtration2 L) (c : ℝ) :
    ⨆ a, x.step a ⊓ y.step (c - a) ≤ ⨆ a, y.step a ⊓ x.step (c - a) :=
  iSup_le fun a => le_iSup_of_le (c - a) (by rw [sub_sub_cancel, inf_comm])

theorem sum_comm2 (x y : Filtration2 L) : sum2 x y = sum2 y x := by
  ext c
  simp only [step_sum]
  exact le_antisymm (iInf₂_mono fun c' _ => iSup_step_inf_le_swapped x y c')
    (iInf₂_mono fun c' _ => iSup_step_inf_le_swapped y x c')

end AuxiliaryTheory.Filtration2.Pairing2
