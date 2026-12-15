/- Reading edition
Uses double counting and induction to hit fewer than 2ᴺ subsets of a finite nonempty set
with at most N elements when each subset contains at least half the set.
-/

module
public import P.Vojta.H.HasseResultantsAndApproximationCriteria

@[expose] public section

namespace ArithmeticCore.V.AtlasAssembly
open Fintype (card)

private theorem sum_card_eq_sum_filter_card {α δ : Type} [Fintype α] [DecidableEq α]
    (S : Finset δ) (good : δ → Finset α) :
    ∑ d ∈ S, (good d).card = ∑ a : α, (S.filter fun d => a ∈ good d).card := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

private theorem exists_element_hitting_half {α δ : Type} [Fintype α] [Nonempty α]
    [DecidableEq α] (S : Finset δ) (good : δ → Finset α)
    (hGoodLarge : ∀ d ∈ S, card α ≤ 2 * (good d).card) :
    ∃ a : α, S.card ≤ 2 * (S.filter fun d => a ∈ good d).card := by
  by_contra! h
  have hLow4 : S.card * card α ≤ 2 * ∑ d ∈ S, (good d).card := by
    rw [Finset.mul_sum]
    simpa using Finset.card_nsmul_le_sum S (fun d => 2 * (good d).card) (card α) hGoodLarge
  have hHigh : 2 * ∑ a : α, (S.filter fun d => a ∈ good d).card < card α * S.card := by
    rw [Finset.mul_sum]
    calc ∑ a : α, 2 * (S.filter fun d => a ∈ good d).card < ∑ _a : α, S.card :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun a _ => h a
      _ = card α * S.card := by simp [Finset.card_univ]
  rw [sum_card_eq_sum_filter_card] at hLow4
  rw [Nat.mul_comm] at hLow4
  exact absurd hHigh (not_lt.mpr hLow4)

theorem exists_small_hitting_set : HalfDensityHittingSet := by
  intro α δ _ _ N
  induction N with
  | zero =>
    intro S good hS _
    refine ⟨∅, by simp, fun d hd => ?_⟩
    have : S = ∅ := Finset.card_eq_zero.mp (by simpa using hS)
    simp [this] at hd
  | succ N ih =>
    intro S good hS hGoodLarge
    classical
    obtain ⟨a, ha⟩ := exists_element_hitting_half S good hGoodLarge
    have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun d => a ∈ good d)
    have hFilterCard : (S.filter fun d => a ∉ good d).card < 2 ^ N := by
      rw [pow_succ] at hS
      omega
    obtain ⟨𝓕, hFamilyAux19, h𝓕⟩ := ih _ good hFilterCard
      fun d hd => hGoodLarge d (Finset.filter_subset _ _ hd)
    refine ⟨insert a 𝓕, (Finset.card_insert_le a 𝓕).trans (by omega), fun d hd => ?_⟩
    by_cases hGood23 : a ∈ good d
    · exact ⟨a, Finset.mem_insert_self a 𝓕, hGood23⟩
    · obtain ⟨b, hb, hBounded3⟩ := h𝓕 d (Finset.mem_filter.mpr ⟨hd, hGood23⟩)
      exact ⟨b, Finset.mem_insert_of_mem hb, hBounded3⟩

end ArithmeticCore.V.AtlasAssembly
