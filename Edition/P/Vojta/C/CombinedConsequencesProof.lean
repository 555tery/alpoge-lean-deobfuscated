/- Reading edition
Combines compactness, negation closure and uniform bound inputs to prove that zero sets of
satisfiable code systems along a line are controlled by a bounded polynomial vanishing on
one side.
-/

import P.Vojta.T.TranscendentalNonvanishingTransfer

noncomputable section

namespace ArithmeticCore.Vojta

open V.SchemeSetting2 SearchHeights2 Encodable ParameterWitnessOfInputs

theorem combinedConsequences_holds : ParameterWitnessOfInputs := by
  intro T LiftConsistency SL hK hC hS
  have hSSpec : IsDiophantineRel fun (E : List SearchProcedure2) u => HasAuxiliarySolution E u := ⟨fun E =>
      E, Computable.id, fun _ _ => Iff.rfl⟩
  obtain ⟨hCoeffIdentity, -, hComponent⟩ := hC (List SearchProcedure2) _ hSSpec
  have hex : ∀ E x, ∃ p : SearchProcedure2, separatesValues (E, p) x := by
    intro E x
    obtain ⟨t₁, -, ht₁⟩ := LiftConsistency.avoid ℕ x ∅ Set.countable_empty
    by_cases h : HasAuxiliarySolution E (prepend t₁ x)
    · obtain ⟨p, hp, hWitness⟩ := exists_nontrivial_polynomial_vanishing T LiftConsistency hK
        (hCoeffIdentity E) x t₁ ht₁ fun h' => (hComponent E _).2 h' h
      exact ⟨p, hp, Or.inr fun t ht => hWitness t ((hComponent E _).1 ht)⟩
    · obtain ⟨p, hp, hWitness⟩ := exists_nontrivial_polynomial_vanishing T LiftConsistency hK E x t₁ ht₁ h
      exact ⟨p, hp, Or.inl hWitness⟩
  have hDLe4 : IsDiophantineRel fun (q : List SearchProcedure2 × ℕ) x => separatesValues (q.1,
      (decode₂ SearchProcedure2 q.2).getD []) x :=
    T.exElim.comp (diophantine_separatesValues T hC) (f := fun q : List SearchProcedure2 × ℕ => (q.1,
        (decode₂ SearchProcedure2 q.2).getD []))
      (Computable.fst.pair (Computable.option_getD (Primrec.decode₂.to_comp.comp Computable.snd)
        (Computable.const []))) (v := fun p : (List SearchProcedure2 × ℕ) × ℕ => p.2) Computable.snd
  obtain ⟨N, hN, hNBound3⟩ := hS (List SearchProcedure2) _ hDLe4 fun E x => by
    obtain ⟨p, hp⟩ := hex E x
    refine ⟨encode p, ?_⟩
    show separatesValues (E, (decode₂ SearchProcedure2 (encode p)).getD []) x
    rw [decode₂_encode]
    exact hp
  obtain ⟨G, hGAux4, hG⟩ := SL.prog (List SearchProcedure2) ℕ N hN
  refine ⟨G, hGAux4, fun E x => ?_⟩
  obtain ⟨c, hc, hGood⟩ := hNBound3 E x
  have hg : separatesValues (E, (decode₂ SearchProcedure2 c).getD []) x := hGood
  cases hd : decode₂ SearchProcedure2 c with
  | none =>
    rw [hd] at hg
    obtain ⟨⟨t, ht⟩, -⟩ := hg
    exact (ht (by simp [SearchProcedure2.val])).elim
  | some p =>
    rw [hd] at hg
    have hg' : separatesValues (E, p) x := hg
    refine ⟨p, ?_, hg'.1, hg'.2⟩
    have hpc : encode p = c := decode₂_eq_some.1 hd
    have hb : encode (N E) ≤ G (encode E) := hG E _ le_rfl
    rw [encode_nat] at hb
    omega

end ArithmeticCore.Vojta
