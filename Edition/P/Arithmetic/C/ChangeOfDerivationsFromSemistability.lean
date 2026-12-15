/- Reading edition
Proves the change-of-derivations property from the semistable bundle, starting from a
place whose genus contribution is large enough.
-/

import P.Arithmetic.C.ComponentRemovalConstructions

namespace ArithmeticCore.Pipeline
open coordinateData.V IsLocalRing ComponentRemoval

theorem change_of_derivations_of_semistable (h : HypSemistable) : UnstableReductionContraction := by
  classical
  intro K L _ _ _ _ _ _ W hW f m Q ν hundred_le_lam exists_bezout_on_zero_locus
  obtain ⟨V₀, h₀, wt⟩ : ∃ V₀ ∈ residualTranscendenceLocus W f, 2 * V₀.g - 2 + ν.formally_smooth_special_fiber V₀ ≤ 0 := by
    by_contra! c
    exact exists_bezout_on_zero_locus c
  have two := (h.exact K L W hW f m Q ν).2.1
  have fin := (h.closure K L W hW f ν.tr).1
  have left_independent_input_proof := ν.count
  set A := ν.N.filter fun b => b.1 = V₀ with hA
  set M := Finset.univ.filter fun j => (ν.points9 j).1 = V₀ with hM
  have iter_le_of_le_nine : ∀ b, b ∈ A ↔ b ∈ ν.N ∧ b.1 = V₀ := fun b => Finset.mem_filter
  have mM : ∀ j, j ∈ M ↔ (ν.points9 j).1 = V₀ := fun j => by simp [hM]
  replace wt : 2 * V₀.g - 2 + (A.card + M.card) ≤ 0 := by convert wt; simp [MarkedReductionData.formally_smooth_special_fiber, MarkedReductionData.componentBranchCount, hA, hM]
  obtain ⟨b, b', hb, mb', l, nonzero2⟩ : ∃ b b' : GoodReductionData L W, b.1 = V₀ ∧ b'.1 ∈ residualTranscendenceLocus W f ∧ b.compare_of_coordinate_dependence f = b'.compare_of_coordinate_dependence f ∧
      b'.1 ≠ V₀ := by
    by_contra! c
    have e := h.connected K L W hW f ν.tr {V₀} (by simpa using h₀) ⟨_, rfl⟩ c
    have eA : A = ν.N := Finset.filter_true_of_mem fun b a => e.ge (ν.on b a)
    have hMEq14 : M = Finset.univ := Finset.filter_true_of_mem fun j _ => e.ge (ν.memCover j)
    rw [← e, finsum_mem_singleton] at left_independent_input_proof
    rw [eA, hMEq14, Finset.card_univ, Fintype.card_fin] at wt
    omega
  have ne : b ≠ b' := fun e => nonzero2 (e ▸ hb)
  obtain ⟨bN, only⟩ := two b b' (hb ▸ h₀) mb' l ne
  have bN' := (two b' b mb' (hb ▸ h₀) l.symm ne.symm).1
  have lower_bound_ack_iterate := (iter_le_of_le_nine b).2 ⟨bN, hb⟩
  have pos := Finset.card_pos.2 ⟨b, lower_bound_ack_iterate⟩
  have g₀ : V₀.g = 0 := by
    have : 0 ≤ V₀.g := Int.natCast_nonneg _
    omega
  have self : ∀ c ∈ ν.N, ∀ c' ∈ ν.N, c.1 = V₀ → c'.1 = V₀ → c.compare_of_coordinate_dependence f = c'.compare_of_coordinate_dependence f → c = c' := fun c a c' a' p p' q => by
    by_contra n
    have key : ∀ d ∈ ν.N, d.1 = V₀ → b.compare_of_coordinate_dependence f = d.compare_of_coordinate_dependence f → d = b := fun d x y z =>
      (only d (ν.on d x) z).resolve_right fun e => nonzero2 (e ▸ y)
    have : 2 < A.card := Finset.two_lt_card.2 ⟨b, lower_bound_ack_iterate, c, (iter_le_of_le_nine _).2 ⟨a, p⟩, c', (iter_le_of_le_nine _).2 ⟨a', p'⟩,
      fun e => n (e.symm.trans (key c' a' p' (by rw [e]; exact q)).symm),
      fun e => n ((key c a p (by rw [e]; exact q.symm)).trans e), n⟩
    omega
  obtain ⟨x, tr, hcLe2, keep, lieCenter, one⟩ := exists_transcendental_removing_component h hW ν h₀ mb' nonzero2 g₀ self
  have hMax2 : ∀ V, V ∈ residualTranscendenceLocus W x ↔ V ∈ residualTranscendenceLocus W f ∧ V ≠ V₀ := fun V => by rw [hcLe2]; rfl
  have sum : ∑ᶠ V ∈ residualTranscendenceLocus W f, (2 * V.g - 2) = -2 + ∑ᶠ V ∈ residualTranscendenceLocus W x, (2 * V.g - 2) := by
    rw [hcLe2]
    conv_lhs => rw [← Set.insert_eq_of_mem h₀, ← Set.insert_sdiff_singleton]
    rw [finsum_mem_insert _ (by simp) (fin.subset Set.sdiff_subset), g₀]; rfl
  refine ⟨x, ?_, hcLe2 ▸ Set.ncard_sdiff_singleton_lt_of_mem h₀ fin⟩
  by_cases one' : A.card ≤ 1
  · have hFixed8 : ∀ c ∈ ν.N, c.1 = V₀ → c = b := fun c a p => Finset.card_le_one.1 one' _ ((iter_le_of_le_nine _).2 ⟨a, p⟩) _ lower_bound_ack_iterate
    have hProdNonneg3 := Finset.card_le_one.1 (show M.card ≤ 1 by omega)
    have hMemDiff2 : ∀ c, c ∈ ν.N \ {b, b'} ↔ c ∈ ν.N ∧ ¬ (c = b ∨ c = b') := fun c => by simp
    refine ⟨⟨ν.N \ {b, b'}, fun j => if (ν.points9 j).1 = V₀ then b' else ν.points9 j, tr, fun c a => ?_, fun j => ?_,
      fun c a => ?_, fun j a => ?_, fun i j e => ?_, fun j => ?_, ?_⟩⟩
    · obtain ⟨a, a'⟩ := (hMemDiff2 c).1 a
      exact (hMax2 _).2 ⟨ν.on c a, fun p => a' (.inl (hFixed8 c a p))⟩
    · split_ifs with p
      · exact (hMax2 _).2 ⟨mb', nonzero2⟩
      · exact (hMax2 _).2 ⟨ν.memCover j, p⟩
    · obtain ⟨a, a'⟩ := (hMemDiff2 c).1 a
      obtain ⟨c', p, q, r⟩ := ν.pair c a
      refine ⟨c', (hMemDiff2 _).2 ⟨p, fun o => a' (only c (ν.on c a) ?_)⟩, q, keep _ _ r⟩
      rcases o with rfl | rfl
      exacts [r, l.trans r]
    · obtain ⟨a, a'⟩ := (hMemDiff2 _).1 a
      split_ifs at a a' with p
      exacts [a' (.inr rfl), ν.off j a]
    · dsimp only at e
      split_ifs at e with p q q
      exacts [hProdNonneg3 _ ((mM _).2 p) _ ((mM _).2 q), (ν.off j (e ▸ bN')).elim, (ν.off i (e ▸ bN')).elim, ν.inj e]
    · split_ifs with p
      exacts [(keep _ _ l.symm).trans ((one _ _ hb p).trans (lieCenter j)), lieCenter j]
    · have := Finset.le_card_sdiff {b, b'} ν.N
      have := Finset.card_pair ne
      omega
  · have hMemDiff2 : ∀ c, c ∈ ν.N \ A ↔ c ∈ ν.N ∧ c.1 ≠ V₀ := fun c => by simp +contextual [iter_le_of_le_nine]
    have hMEq14 : M = ∅ := Finset.card_eq_zero.1 (by omega)
    refine ⟨⟨ν.N \ A, ν.points9, tr, fun c a => (hMax2 _).2 ⟨ν.on c ((hMemDiff2 c).1 a).1, ((hMemDiff2 c).1 a).2⟩,
      fun j => (hMax2 _).2 ⟨ν.memCover j, fun p => by simpa [hMEq14] using (mM j).2 p⟩, fun c a => ?_,
      fun j a => ν.off j ((hMemDiff2 _).1 a).1, ν.inj, lieCenter, ?_⟩⟩
    · obtain ⟨c', p, q, r⟩ := ν.pair c ((hMemDiff2 c).1 a).1
      by_cases o : c'.1 = V₀
      · obtain ⟨d, dA, nd⟩ := Finset.exists_mem_ne (not_le.1 one') c'
        obtain ⟨diagScale, d₀⟩ := (iter_le_of_le_nine d).1 dA
        obtain ⟨d', p', q', r'⟩ := ν.pair d diagScale
        exact ⟨d', (hMemDiff2 _).2 ⟨p', fun s => q' (self _ p' _ diagScale s d₀ r')⟩,
          fun e => nd (self _ diagScale _ p d₀ o (r'.symm.trans (e ▸ r.symm))),
          (keep _ _ r').trans ((one _ _ d₀ o).trans (keep _ _ r))⟩
      · exact ⟨c', (hMemDiff2 _).2 ⟨p, o⟩, q, keep _ _ r⟩
    · have := Finset.le_card_sdiff A ν.N
      omega

end ArithmeticCore.Pipeline
