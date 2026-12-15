/- Reading edition
Shows that the admissibility condition for growth parameters is recursively enumerable for
computable code lists and that, under compactness and cover hypotheses, admissible
parameters always exist.
-/

import P.Vojta.R.RootWitnessDiophantineAssembly

noncomputable section

namespace ArithmeticCore.Vojta.NegationClosureReduction

open V.SchemeSetting2 SearchHeights2 Encodable

variable {α : Type} [Primcodable α]

@[reducible] def Good (E : α → List SearchProcedure2) (a : α) (c : AtlasCode) : Prop :=
  (∀ p ∈ c.1, ∀ z, ¬IsChartCounterexample E (a, p) z) ∧ (∀ o ∈ c.2, ∀ x, ¬(SatisfiesLocallyClosedCode o x ∧ HasAuxiliarySolution (E a) x)) ∧
    ∀ x, ¬((∀ p ∈ c.1, ¬SatisfiesLocallyClosedCode (p.1, p.2.2.2.1) x) ∧ ∀ o ∈ c.2, ¬SatisfiesLocallyClosedCode o x)

@[reducible] def baseCondition5 : FiberChartCode ⊕ LocallyClosedCode → LocallyClosedCode := Sum.elim (fun p => (p.1, p.2.2.2.1)) id

@[reducible] def HasNoCounterexample (E : α → List SearchProcedure2) (a : α) : FiberChartCode ⊕ LocallyClosedCode → Prop :=
  Sum.elim (fun p => ∀ z, ¬IsChartCounterexample E (a, p) z) fun o => ∀ x, ¬(SatisfiesLocallyClosedCode o x ∧ HasAuxiliarySolution (E a) x)

theorem growth_params_rePred (T : AuxiliaryInputs) {E : α → List SearchProcedure2} (hE : Computable E) :
    REPred fun b : α × AtlasCode => Good E b.1 b.2 := by
  have hB := (T.empty _ _ (diophantine_witnessCondition T hE)).1
  have hSSpec : IsDiophantineRel fun (a : α) x => HasAuxiliarySolution (E a) x := ⟨E, hE, fun a x => Iff.rfl⟩
  have hProp4 : IsDiophantineRel fun (q : α × LocallyClosedCode) x => SatisfiesLocallyClosedCode q.2 x ∧ HasAuxiliarySolution (E q.1) x :=
    T.exElim.and (T.exElim.comp (decidableDiophantine_openSystem T).1 Computable.snd Computable.snd)
      (T.exElim.comp hSSpec Computable.fst Computable.snd)
  have hO := (T.empty _ _ hProp4).1
  have hAbsNormPos : IsDiophantineRel fun (q : (α × AtlasCode) × FiberChartCode) x => ¬SatisfiesLocallyClosedCode (q.2.1, q.2.2.2.2.1) x :=
    T.exElim.comp (decidableDiophantine_openSystem T).2 ((computable_equations.comp Computable.snd).pair (computable_leadingCoeff.comp Computable.snd))
      Computable.snd
  have hNO : IsDiophantineRel fun (q : (α × AtlasCode) × LocallyClosedCode) x => ¬SatisfiesLocallyClosedCode q.2 x :=
    T.exElim.comp (decidableDiophantine_openSystem T).2 Computable.snd Computable.snd
  have hCoverData2 : IsDiophantineRel fun (b : α × AtlasCode) x =>
      (∀ p ∈ b.2.1, ¬SatisfiesLocallyClosedCode (p.1, p.2.2.2.1) x) ∧ ∀ o ∈ b.2.2, ¬SatisfiesLocallyClosedCode o x :=
    T.exElim.and (T.exElim.all hAbsNormPos (Computable.fst.comp Computable.snd))
      (T.exElim.all hNO (Computable.snd.comp Computable.snd))
  have hC := (T.empty _ _ hCoverData2).1
  refine (T.enum.and
    (T.enum.all (P := fun bp : (α × AtlasCode) × FiberChartCode => ∀ z, ¬IsChartCounterexample E (bp.1.1, bp.2) z)
      (T.enum.comp hB ((Computable.fst.comp Computable.fst).pair Computable.snd))
      (Computable.fst.comp Computable.snd))
    (T.enum.and
      (T.enum.all (P := fun hRescale2 : (α × AtlasCode) × LocallyClosedCode => ∀ x, ¬(SatisfiesLocallyClosedCode hRescale2.2 x ∧ HasAuxiliarySolution (E hRescale2.1.1) x))
        (T.enum.comp hO ((Computable.fst.comp Computable.fst).pair Computable.snd))
        (Computable.snd.comp Computable.snd)) hC)).of_eq fun b => Iff.rfl

omit [Primcodable α] in
theorem exists_growth_params (T : AuxiliaryInputs) (hK : Compactness2) (localCover : OpenComplementCriterion) (hCover6 : PrimitiveElementElimination) (E : α → List SearchProcedure2)
    (a : α) : ∃ c, Good E a c := by
  classical
  obtain ⟨G, -, hG⟩ := (decidableDiophantine_openSystem T).2
  have hcov : ∀ x, ∃ s, HasNoCounterexample E a s ∧ SatisfiesLocallyClosedCode (baseCondition5 s) x := by
    intro x
    by_cases hx : HasAuxiliarySolution (E a) x
    · obtain ⟨A, w', r, d, n, hA, hd, hSection⟩ := hCover6 (E a) x hx
      refine ⟨Sum.inl (A, w', r, d, n), ?_, And.intro hA hd⟩
      rintro z ⟨⟨hA', hd'⟩, hRoot5, c, hc, hNonzero⟩
      apply hNonzero
      have := hSection (fun i => z (i + 1)) hA' hd' (z 0) hRoot5 c hc
      rwa [prepend_head_tail] at this
    · obtain ⟨A, d, hA, hd, hout⟩ := localCover (E a) x hx
      exact ⟨Sum.inr (A, d), fun x' h => hout x' h.1.1 h.1.2 h.2, And.intro hA hd⟩
  let E' : ℕ → List SearchProcedure2 := fun i =>
    (decode (α := FiberChartCode ⊕ LocallyClosedCode) i).elim [] fun s => if HasNoCounterexample E a s then G (baseCondition5 s) else []
  have triv : ∀ x, HasAuxiliarySolution [] x := fun x => ⟨x, by simp⟩
  have hEncodeEq : ∀ s, HasNoCounterexample E a s → E' (encode s) = G (baseCondition5 s) := fun s hs => by
    show Option.elim (decode (α := FiberChartCode ⊕ LocallyClosedCode) (encode s)) [] _ = _
    rw [encodek]
    exact ite_eq_left hs
  have hDecodeSpec : ∀ i x, ¬HasAuxiliarySolution (E' i) x →
      ∃ s, decode (α := FiberChartCode ⊕ LocallyClosedCode) i = some s ∧ HasNoCounterexample E a s ∧ SatisfiesLocallyClosedCode (baseCondition5 s) x := by
    intro i x h
    cases hd : decode (α := FiberChartCode ⊕ LocallyClosedCode) i with
    | none =>
      have e : E' i = [] := by
        show Option.elim (decode (α := FiberChartCode ⊕ LocallyClosedCode) i) [] _ = _
        rw [hd]
        rfl
      exact (h (e ▸ triv x)).elim
    | some s =>
      by_cases hs : HasNoCounterexample E a s
      · refine ⟨s, rfl, hs, ?_⟩
        have e : E' i = G (baseCondition5 s) := by
          show Option.elim (decode (α := FiberChartCode ⊕ LocallyClosedCode) i) [] _ = _
          rw [hd]
          exact ite_eq_left hs
        by_contra hn
        exact h (e ▸ (hG _ x).1 hn)
      · have e : E' i = [] := by
          show Option.elim (decode (α := FiberChartCode ⊕ LocallyClosedCode) i) [] _ = _
          rw [hd]
          exact ite_eq_right hs
        exact (h (e ▸ triv x)).elim
  have hfin : ∃ N, ∀ x, ∃ i ≤ N, ¬HasAuxiliarySolution (E' i) x := by
    by_contra h
    push Not at h
    obtain ⟨x, hx⟩ := hK E' h
    obtain ⟨s, hs, hxs⟩ := hcov x
    have := hx (encode s)
    rw [hEncodeEq s hs] at this
    exact (hG _ x).2 this hxs
  obtain ⟨N, hN⟩ := hfin
  let L : List (FiberChartCode ⊕ LocallyClosedCode) :=
    ((List.range (N + 1)).filterMap fun i => decode (α := FiberChartCode ⊕ LocallyClosedCode) i).filter fun s => decide (HasNoCounterexample E a s)
  have hL : ∀ s ∈ L, HasNoCounterexample E a s := fun s hs => of_decide_eq_true (List.mem_filter.1 hs).2
  refine ⟨(L.filterMap Sum.getLeft?, L.filterMap Sum.getRight?), ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨s, hsL, hs⟩ := List.mem_filterMap.1 hp
    cases s with
    | inl p' => cases hs; exact hL _ hsL
    | inr o => cases hs
  · intro o ho
    obtain ⟨s, hsL, hs⟩ := List.mem_filterMap.1 ho
    cases s with
    | inl p => cases hs
    | inr o' => cases hs; exact hL _ hsL
  · rintro x ⟨h1, h2⟩
    obtain ⟨i, hi, hFormula⟩ := hN x
    obtain ⟨s, hd, hs, hBounds2⟩ := hDecodeSpec i x hFormula
    have hsL : s ∈ L := List.mem_filter.2
      ⟨List.mem_filterMap.2 ⟨i, List.mem_range.2 (Nat.lt_succ_of_le hi), hd⟩, decide_eq_true hs⟩
    cases s with
    | inl p => exact h1 p (List.mem_filterMap.2 ⟨_, hsL, rfl⟩) hBounds2
    | inr o => exact h2 o (List.mem_filterMap.2 ⟨_, hsL, rfl⟩) hBounds2

end ArithmeticCore.Vojta.NegationClosureReduction
