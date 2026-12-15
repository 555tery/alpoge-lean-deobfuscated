/- Reading edition
Proves that twisting coordinates by constants and permutations rescales pairwise
combinations and preserves maximum valuations, handles eighth roots of −1, and derives the
exponential decay statement.
-/

import P.Arithmetic.W.WronskPairAndDeterminantSymmetries

noncomputable section
namespace ArithmeticCore.GaussNorm
open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth

theorem eq_of_pow_eq_pow {x y : Γ} {n : ℕ} (hn : n ≠ 0) (h : x ^ n = y ^ n) : x = y := by
  rcases lt_trichotomy x y with hl | he | hg
  · exact absurd h (ne_of_lt (pow_lt_pow_left₀ hl zero_le' hn))
  · exact he
  · exact absurd h (ne_of_gt (pow_lt_pow_left₀ hg zero_le' hn))

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem wronskPair_twisted_perm (a u : Fin 4 → F) (σ : Fin 4 → Fin 4) (hu : ∀ i, D (u i) = 0) (i j : Fin 4) :
    derivativeBracket D (fun k => u k * a (σ k)) i j = u i * u j * derivativeBracket D a (σ i) (σ j) := by
  simp only [derivativeBracket, Derivation.leibniz, hu, smul_eq_mul]; ring

theorem maxVal_and_ratio_twist_invariant (w : Valuation F Γ) (a u : Fin 4 → F) (σ τ : Fin 4 → Fin 4) (hστ : ∀ i, σ (τ i) = i)
    (hu : ∀ i, D (u i) = 0) (hw : ∀ i, w (u i) = 1) :
    n746359 w (fun k => u k * a (σ k)) = n746359 w a ∧ f670928 D w (fun k => u k * a (σ k)) = f670928 D w a := by
  have hWitness : ∀ k, w (u k * a (σ k)) = w (a (σ k)) := fun k => by rw [map_mul, hw, one_mul]
  have hn : n746359 w (fun k => u k * a (σ k)) = n746359 w a := by
    apply le_antisymm
    · show (Finset.univ.sup fun i => w (u i * a (σ i))) ≤ _
      apply Finset.sup_le; intro i _; simp only [hWitness]; exact coord_valuation_le_max w a _
    · show (Finset.univ.sup fun i => w (a i)) ≤ _
      apply Finset.sup_le; intro i _
      have := coord_valuation_le_max w (fun k => u k * a (σ k)) (τ i)
      simp only [hWitness] at this
      rw [hστ] at this
      exact this
  refine ⟨hn, ?_⟩
  unfold f670928; rw [hn]; congr 1
  have hp : ∀ i j, w (derivativeBracket D (fun k => u k * a (σ k)) i j) = w (derivativeBracket D a (σ i) (σ j)) := fun i j => by
    rw [wronskPair_twisted_perm a u σ hu, map_mul, map_mul, hw, hw, one_mul, one_mul]
  apply le_antisymm
  · apply Finset.sup_le; intro q _; simp only [hp]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D a q.1 q.2)) (Finset.mem_univ (σ q.1, σ q.2))
  · apply Finset.sup_le; intro q _
    show w (derivativeBracket D a q.1 q.2) ≤ _
    calc w (derivativeBracket D a q.1 q.2) = w (derivativeBracket D (fun k => u k * a (σ k)) (τ q.1) (τ q.2)) := by rw [hp, hστ, hστ]
      _ ≤ _ := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D (fun k => u k * a (σ    k)) q.1 q.2))
        (Finset.mem_univ (τ q.1, τ q.2))

theorem matched_swapHalves {a : Fin 4 → F} (s : ExistsOcticWithUniqueSingularRoot.NondegenerateSolution D a) :
    ExistsOcticWithUniqueSingularRoot.NondegenerateSolution D (swapPairs3 a) := by
  obtain ⟨e, n, ⟨one_le_I_one, three_le_two_pow_I_one, one_le_Co⟩, m⟩ := s
  refine ⟨?_, fun k => ?_, ⟨?_, ?_, ?_⟩, fun k l hCeil => ?_⟩
  · show a 2 ^ 8 + a 1 ^ 8 = a 3 ^ 8 + a 0 ^ 8
    linear_combination -e
  · fin_cases k <;> simp [swapPairs3, n]
  · show a 2 ^ 8 ≠ a 3 ^ 8
    intro h; exact one_le_I_one (by linear_combination e + h)
  · show a 2 ^ 8 ≠ a 0 ^ 8
    exact fun h => three_le_two_pow_I_one h.symm
  · show a 2 ^ 8 + a 1 ^ 8 ≠ 0
    intro h; exact one_le_Co (by linear_combination e + h)
  · have : derivativeBracket D (swapPairs3 a) k l = derivativeBracket D a (![2, 3, 0, 1] k) (![2, 3, 0, 1] l) := by
      fin_cases k <;> fin_cases l <;> first | rfl | simp [pl, swapPairs3]
    rw [this]; apply m
    fin_cases k <;> fin_cases l <;> simp_all

theorem derivation_eighth_root_neg_one2 [CharZero F] {ζ : F} (hz : ζ ^ 8 = -1) : D ζ = 0 := by
  have h := congrArg D hz
  rw [derivation_pow_eight2 D, map_neg, Derivation.map_one_eq_zero, neg_zero] at h
  have hZero : ζ ≠ 0 := by rintro rfl; norm_num at hz
  have hAuxBound : (8 : F) * ζ ^ 7 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 7 hZero)
  exact (mul_eq_zero.1 h).resolve_left hAuxBound

theorem val_eighth_root_neg_one (w : Valuation F Γ) {ζ : F} (hz : ζ ^ 8 = -1) : w ζ = 1 := by
  have h : w ζ ^ 8 = 1 ^ 8 := by rw [← map_pow, hz, Valuation.map_neg, map_one, one_pow]
  exact eq_of_pow_eq_pow (by norm_num) h

theorem exists_twist_perm_of_select (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool) : ∃ (u : Fin 4 → F) (σ τ : Fin 4 → Fin 4),
    (∀ i, σ (τ i) = i) ∧ (∀ i, u i = 1 ∨ u i = ζ) ∧ ExistsOcticWithUniqueSingularRoot.selectedColumn a ζ q = fun k => u k * a (σ k) := by
  rcases q with ⟨i, s⟩
  fin_cases i <;> cases s
  · exact ⟨![1, 1, 1, 1], ![0, 1, 2, 3], ![0, 1, 2, 3], by decide, fun i => by fin_cases i <;> simp,
      by funext k; fin_cases k <;> simp [ExistsOcticWithUniqueSingularRoot.selectedColumn,
          ExistsOcticWithUniqueSingularRoot.homogeneous_vanish_of_generic,
          ExistsOcticWithUniqueSingularRoot.reorderCoordinates, swapPairs3]⟩
  · exact ⟨![1, 1, 1, 1], ![2, 3, 0, 1], ![2, 3, 0, 1], by decide, fun i => by fin_cases i <;> simp,
      by funext k; fin_cases k <;> simp [ExistsOcticWithUniqueSingularRoot.selectedColumn,
          ExistsOcticWithUniqueSingularRoot.homogeneous_vanish_of_generic,
          ExistsOcticWithUniqueSingularRoot.reorderCoordinates, swapPairs3]⟩
  · exact ⟨![1, 1, 1, 1], ![0, 2, 1, 3], ![0, 2, 1, 3], by decide, fun i => by fin_cases i <;> simp,
      by funext k; fin_cases k <;> simp [ExistsOcticWithUniqueSingularRoot.selectedColumn,
          ExistsOcticWithUniqueSingularRoot.homogeneous_vanish_of_generic,
          ExistsOcticWithUniqueSingularRoot.reorderCoordinates, swapPairs3]⟩
  · exact ⟨![1, 1, 1, 1], ![1, 3, 0, 2], ![2, 0, 3, 1], by decide, fun i => by fin_cases i <;> simp,
      by funext k; fin_cases k <;> simp [ExistsOcticWithUniqueSingularRoot.selectedColumn,
          ExistsOcticWithUniqueSingularRoot.homogeneous_vanish_of_generic,
          ExistsOcticWithUniqueSingularRoot.reorderCoordinates, swapPairs3]⟩
  · exact ⟨![1, ζ, 1, ζ], ![0, 3, 2, 1], ![0, 3, 2, 1], by decide, fun i => by fin_cases i <;> simp,
      by funext k; fin_cases k <;> simp [ExistsOcticWithUniqueSingularRoot.selectedColumn,
          ExistsOcticWithUniqueSingularRoot.homogeneous_vanish_of_generic,
          ExistsOcticWithUniqueSingularRoot.reorderCoordinates, swapPairs3]⟩
  · exact ⟨![1, ζ, 1, ζ], ![2, 1, 0, 3], ![2, 1, 0, 3], by decide, fun i => by fin_cases i <;> simp,
      by funext k; fin_cases k <;> simp [ExistsOcticWithUniqueSingularRoot.selectedColumn,
          ExistsOcticWithUniqueSingularRoot.homogeneous_vanish_of_generic,
          ExistsOcticWithUniqueSingularRoot.reorderCoordinates, swapPairs3]⟩

theorem maxValuation_ne_zero (w : Valuation F Γ) {c : Fin 4 → F} (hc : ∀ i, c i ≠ 0) : n746359 w c ≠ 0 :=
  ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (hc 0))) (coord_valuation_le_max w c 0))

theorem ratio_ne_zero (w : Valuation F Γ) {c : Fin 4 → F} (s : ExistsOcticWithUniqueSingularRoot.NondegenerateSolution D c) :
    f670928 D w c ≠ 0 := by
  unfold f670928
  refine div_ne_zero (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2
      (s.exists_nondegenerate_index 0 1 (by decide))))
    (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D c q.1 q.2)) (Finset.mem_univ (0, 1))))) ?_
  exact pow_ne_zero 2 (maxValuation_ne_zero w s.ne)

theorem dominance_ne_zero (w : Valuation F Γ) {c : Fin 4 →
    F} (s : ExistsOcticWithUniqueSingularRoot.NondegenerateSolution D c) :
    ExistsOcticWithUniqueSingularRoot.normalizedFirstMinor D w c ≠ 0 :=
  div_ne_zero ((Valuation.ne_zero_iff w).2 (s.exists_nondegenerate_index 0 1 (by decide))) (pow_ne_zero 2 (maxValuation_ne_zero w s.ne))

theorem exponential_decay_bound [CharZero F] (w : Valuation F Γ) (δ : F → F) {a : Fin 4 → F} {ζ : F} {X : Γ}
    (h2 : w 2 < 1) (hz : ζ ^ 8 = -1) (s : ExistsOcticWithUniqueSingularRoot.NondegenerateSolution D a) (hO :
        ExistsOcticWithUniqueSingularRoot.IsSelectionBound D w δ a ζ X) :
    (∀ q, ¬ ExistsOcticWithUniqueSingularRoot.e721402 w (ExistsOcticWithUniqueSingularRoot.selectedColumn a ζ q) < 1) ∧
        f670928 D w a ^ 2 ≤ X := by
  have hDz : D ζ = 0 := derivation_eighth_root_neg_one2 hz
  have hwz := val_eighth_root_neg_one w hz
  have hSolution : ∀ q, ExistsOcticWithUniqueSingularRoot.NondegenerateSolution D
      (ExistsOcticWithUniqueSingularRoot.selectedColumn a ζ q) := fun q => by
    rcases q with ⟨i, s'⟩
    cases s'
    · exact matched_weightedColumnBlocks hz hDz s i
    · exact matched_swapHalves (matched_weightedColumnBlocks hz hDz s i)
  have hep : ∀ q, f670928 D w (ExistsOcticWithUniqueSingularRoot.selectedColumn a ζ q) = f670928 D w a := fun q => by
    obtain ⟨u, σ, τ, hστ, hu, e⟩ := exists_twist_perm_of_select a ζ q
    rw [e]
    refine (maxVal_and_ratio_twist_invariant w a u σ τ hστ (fun i => ?_) (fun i => ?_)).2
    · rcases hu i with h | h <;> rw [h]
      exacts [Derivation.map_one_eq_zero D, hDz]
    · rcases hu i with h | h <;> rw [h]
      exacts [map_one w, hwz]
  obtain ⟨hnR, hxi, hElim2⟩ := hO
  have hNonvanishing : ¬ ∃ q, ExistsOcticWithUniqueSingularRoot.e721402 w
      (ExistsOcticWithUniqueSingularRoot.selectedColumn a ζ q) < 1 := by
    intro hq
    unfold ExistsOcticWithUniqueSingularRoot.selectedPrimaryBoundSquared at hxi
    rw [dif_neg hnR, dif_pos hq] at hxi
    unfold ExistsOcticWithUniqueSingularRoot.selectedSecondaryBound at hElim2
    rw [dif_neg hnR, dif_pos hq] at hElim2
    have hem : ExistsOcticWithUniqueSingularRoot.e721402 w (ExistsOcticWithUniqueSingularRoot.selectedColumn
        a ζ hq.choose) < 1 := hq.choose_spec
    have hsb := hSolution hq.choose
    have hMaxAux3 := hep hq.choose
    have hmax := eq_of_pow_eq_pow two_ne_zero hxi
    have hX : X ≠ 0 := by
      intro h0
      rw [h0] at hmax
      exact (mul_ne_zero (dominance_ne_zero w hsb) (ratio_ne_zero w s)) (le_antisymm (hmax ▸ le_max_left _ _) zero_le')
    have hR : ¬ ExistsOcticWithUniqueSingularRoot.IsAdmissibleBlock D w δ
        (ExistsOcticWithUniqueSingularRoot.selectedColumn a ζ hq.choose) := fun h => hnR ⟨hq.choose, h⟩
    unfold ExistsOcticWithUniqueSingularRoot.IsAdmissibleBlock at hR
    rw [if_pos hem, hMaxAux3] at hR
    have hsq : (ExistsOcticWithUniqueSingularRoot.e721402 w (ExistsOcticWithUniqueSingularRoot.selectedColumn
        a ζ hq.choose) * f670928 D w a) ^ 2 ≤ X := by
      by_cases hp : ExistsOcticWithUniqueSingularRoot.normalizedFirstMinor D w
          (ExistsOcticWithUniqueSingularRoot.selectedColumn a ζ hq.choose) < ExistsOcticWithUniqueSingularRoot.e721402 w
          (ExistsOcticWithUniqueSingularRoot.selectedColumn a ζ hq.choose) * f670928 D w a
      · have hm := not_lt.1 (fun h => hR ⟨hp, h⟩)
        exact (pow_le_pow_left₀ zero_le' hm 2).trans (hmax ▸ le_max_right _ _)
      · have hp' := not_lt.1 hp
        rw [pow_two]
        exact (mul_le_mul' hp' (mul_le_of_le_one_left' hem.le)).trans (hmax ▸ le_max_left _ _)
    have h3 : ExistsOcticWithUniqueSingularRoot.chartBoundSup D w δ (ExistsOcticWithUniqueSingularRoot.selectedColumn
        a ζ hq.choose) < X :=
      lt_of_le_of_lt hElim2 (by simpa using mul_lt_mul_right_of_ne_zero2 h2 hX)
    obtain ⟨r1, r2⟩ := combined_generator_bound w δ hsb hem (by rw [hMaxAux3]; exact hsq)
      (by rw [hMaxAux3]; exact hmax ▸ le_max_left _ _) h3
    rw [hMaxAux3] at r2
    exact absurd hmax (ne_of_lt (max_lt r2 r1))
  refine ⟨fun q h => hNonvanishing ⟨q, h⟩, ?_⟩
  unfold ExistsOcticWithUniqueSingularRoot.selectedPrimaryBoundSquared at hxi
  rw [dif_neg hnR, dif_neg hNonvanishing] at hxi
  have h4 : (max (f670928 D w a) (ExistsOcticWithUniqueSingularRoot.normalizedCubicMinorSup D w δ a) ^ 2) ^ 2 =
      X ^ 2 := by rw [← pow_mul]; exact hxi
  have h5 := eq_of_pow_eq_pow two_ne_zero h4
  rw [← h5]
  exact pow_le_pow_left₀ zero_le' (le_max_left _ _) 2

theorem exponentialDecay_holds : Statement2.NoSmallSelectedBlock := by
  intro K F _ _ _ _ D w δ a ζ X h2 hz s hO
  exact exponential_decay_bound w δ h2 hz s hO

end
end ArithmeticCore.GaussNorm
