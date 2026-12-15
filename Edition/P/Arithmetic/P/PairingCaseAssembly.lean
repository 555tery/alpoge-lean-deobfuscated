/- Reading edition
Assembles permutation invariance of finite suprema with smallness of two to prove the
reduction from pairing cases, combining earlier case statements into the final subtraction
step.
-/

import P.Arithmetic.F.FourPolynomialDegreeAndPlaceReductions

noncomputable section

namespace ArithmeticCore.DiophantineExamples

open ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth Polynomial Equiv
open Classical

namespace sub_from_pairing_cases_holds

theorem eq_of_dim_eq_of_valuation_order_eq5 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h1 : size2 a = size2 b) (h2 :
    secondaryOrder a = secondaryOrder b) :
    a = b := by
  simp only [size2, secondaryOrder, ha, hb, ↓reduceDIte, neg_inj] at h1 h2
  rw [← WithZero.coe_unzero ha, ← WithZero.coe_unzero hb]
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext h1 h2

theorem finset_sup_comp_equiv {α β : Type*} [Fintype α] [SemilatticeSup β] [OrderBot β] (e : α ≃ α)
    (f : α → β) : Finset.univ.sup (f ∘ e) = Finset.univ.sup f := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := f) (Finset.mem_univ (e i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := f ∘ e) (Finset.mem_univ (e.symm i))
    simpa using this

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem coord_max_comp_perm2 (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    n746359 w (u ∘ σ) = n746359 w u := by
  unfold n746359
  exact finset_sup_comp_equiv σ (fun i => w (u i))

theorem pair_max_comp_perm2 (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    f670928 D w (u ∘ σ) = f670928 D w u := by
  unfold f670928
  have h : ∀ c : Fin 4 × Fin 4, pp D w (u ∘ σ) c.1 c.2 =
      ((fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) ∘ (σ.prodCongr σ)) c := by
    intro c
    simp only [pp, coord_max_comp_perm2]
    rfl
  rw [show (fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2) =
    ((fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) ∘ (σ.prodCongr σ)) from funext h]
  exact finset_sup_comp_equiv _ _

theorem matched_basic_comp_perm3 {D : Derivation K F F} {u : Fin 4 → F} (h : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u)
    (σ : Perm (Fin 4)) : ArithmeticCore.DiophantineExamples.NondegenerateSolution D (u ∘ σ) where
  eq := by simpa [Function.comp] using (Equiv.sum_comp σ u).trans h.eq
  ne i := h.ne (σ i)
  off i j hij := h.off (σ i) (σ j) (σ.injective.ne hij)
  exists_nondegenerate_index := by
    obtain ⟨i, j, hij⟩ := h.exists_nondegenerate_index
    exact ⟨σ.symm i, σ.symm j, by simpa using hij⟩

theorem direction_two_lt_one3 [CharZero K] {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) :
    S.w d 2 < 1 := by
  have hNonzero : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (_root_.map_ne_zero _).2 two_ne_zero
  have hc := S.const d 2
  rw [map_ofNat] at hc
  have e : S.w d 2 = S.projectedUnitValuation 2 := by
    refine eq_of_dim_eq_of_valuation_order_eq5 ((Valuation.ne_zero_iff _).2 hNonzero) ((Valuation.ne_zero_iff _).2 hNonzero)
      (S.size d 2) ?_
    rw [hc, S.real2]
  rw [e]
  simpa only [Nat.cast_ofNat] using S.small

end sub_from_pairing_cases_holds

theorem sub_from_pairing_cases_holds : SubFromPairingCases := by
  intro hLocal4 hNSpec2 heightConst hO hReduction32 K F _ _ _ _ _ D u hSolution S q0 q hb hfNeZero2 hf
  have h0 : S.projectedUnitValuation 2 < 1 := by simpa only [Nat.cast_ofNat] using S.small
  by_cases hLow4 : ActiveKeysBounded D S.projectedUnitValuation S.δ0 q0 u
  · by_cases hz : HasSubmaximalPairing D S.projectedUnitValuation u
    · obtain ⟨i, hi⟩ := hz
      set σ : Perm (Fin 4) := swap 1 i.succ with hσ
      have killing_self_eq_zero := (hLocal4 K F D u hSolution S.projectedUnitValuation S.δ0 q0 h0
          S.alpha_grade_zero_projection hfNeZero2).2.1
      have hMatched3 := sub_from_pairing_cases_holds.matched_basic_comp_perm3 hSolution σ
      have hLow : ActiveKeysBounded D S.projectedUnitValuation S.δ0 q0 (u ∘ σ) := by
        intro τ E hE
        rw [killing_self_eq_zero σ]
        exact hLow4 (σ * τ) E hE
      have hnn : o153732 D S.projectedUnitValuation (u ∘ σ) < f670928 D S.projectedUnitValuation (u ∘ σ) := by
        rw [sub_from_pairing_cases_holds.pair_max_comp_perm2]
        exact hi
      obtain ⟨f, hf1, hf2, hDerivEq9⟩ := (hReduction32 K F D (u ∘ σ) hMatched3 S q0 q hb hfNeZero2 hf hLow hnn).1
      refine ⟨f, hf1, fun d => ?_, hDerivEq9⟩
      have e := (hLocal4 K F D u hSolution (S.w d) (S.δ d) (q d) (sub_from_pairing_cases_holds.direction_two_lt_one3 S d) (S.ap d)
        (hf d)).2.1 σ
      have h := hf2 d
      unfold directionalRadiusOrder at h ⊢
      rwa [e] at h
    · by_cases ho : AllPairSumsBelowMax S.projectedUnitValuation u
      · exact (hO K F D u hSolution S q0 q hb hfNeZero2 hf hLow4 hz ho).1
      · exact (heightConst K F D u hSolution S q0 q hb hfNeZero2 hf hLow4 hz ho).1
  · exact hNSpec2 K F D u hSolution S q0 q hb hfNeZero2 hf hLow4

end ArithmeticCore.DiophantineExamples
