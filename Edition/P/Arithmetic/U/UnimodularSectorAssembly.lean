/- Reading edition
Proves soundness and completeness of sector witnesses, showing valid witnesses yield the
exceptional or height bound dichotomy and suitable witnesses exist, then assembles the
unimodular sector statement.
-/

import P.Arithmetic.S.SectorWitnessSemidecidability

noncomputable section

namespace ArithmeticCore.SearchHeights2

open MvPolynomial V.SchemeSetting2 V.Vojta

namespace UnimodularSectorStep

lemma exists_code_eval (hC : SignedPolynomialCorrectness) {N : ℕ} (f : MvPolynomial (Fin N) ℤ) :
    ∃ U : SearchProcedure2, ∀ η, ev N U η = aeval (fun i : Fin N => η i) f := by
  obtain ⟨r, hr, -⟩ := (hC [] []).2.2.2.2.2.2 (rename Fin.val f)
  refine ⟨r, fun η => ?_⟩
  unfold ev
  rw [(hC r []).2.2.2.2.2.1 ℂ (selectCoordinates (List.range N) η), hr, aeval_rename,
    show selectCoordinates (List.range N) η ∘ Fin.val = fun i : Fin N => η i from funext fun i => by simp [representativeOrZero_range, i.2]]

lemma ev_nil (N : ℕ) (η : ℕ → ℂ) : ev N [] η = 0 := by simp [ev, SearchProcedure2.val]

lemma ev_one3 (N : ℕ) (η : ℕ → ℂ) : ev N [(false, [])] η = 1 := by simp [ev, SearchProcedure2.val]

lemma sound (hCProp : PolyFamilyClosure) (hB : PolynomialBoundProperties) (hGDivE : GenericRealizationExists) {σ : List ℕ × Certificate → ℕ}
    (hσ : ∀ G : ℕ → ℕ, PairHeightBound G → ∀ N T c η x s, (∀ i ∈ T, i < N) → SelectedAlgebraicIndependent T η →
      Certificate.IsValidCertificate c N T η → PrefixSpecialises N η x → σ (T, c) ≤ s →
        IsExceptionalOn (G s + s) T x ∨ HasDiscriminantHeightBound (fun d => d * G (s + d)) N x)
    {N : ℕ} {E : List SearchProcedure2} {T : List ℕ} {Q : List SearchProcedure2} {s : ℕ} (hT : ∀ i ∈ T, i < N) {w : SectorWitness}
    (hw : IsValidSearchWitness σ ((((N, E), T, Q), s), w)) (G : ℕ → ℕ) (hG : PairHeightBound G) (hnd : T.Nodup) (x : ℕ → ℂ)
    (hx : HasAuxiliarySolution E x) (hr : HasCoordinateRelations N T Q x) : IsExceptionalOn (G s + s) T x ∨ HasDiscriminantHeightBound (fun d => d * G (s + d)) N x := by
  dsimp only [IsValidSearchWitness] at hw
  obtain ⟨hWidthBound, two_mul_dist_le_of_geodesics, hMul7, hScaleLe4, hAddBound⟩ := hw
  by_cases hz : ∃ L ∈ w.2.1, ∀ U ∈ L, ev N U x = 0
  · left
    have hD : w.2.2.val (selectCoordinates T x) = 0 := by
      by_contra hNonzero
      exact hAddBound x ⟨⟨hx, hr, hz⟩, hNonzero⟩
    exact bounded_relation_of_vanishing_code hCProp hB (s := G s + s) w.2.2 (two_mul_dist_le_of_geodesics.trans (Nat.le_add_left _ _)) hMul7 hD
  · obtain ⟨η, hSizeBound32, hScaleNorm, hEtaLeInvX⟩ := hGDivE N T Q x hnd hT hr
    have hc : ∃ c ∈ w.1, c.IsValidCertificate N T η := by
      by_contra hno
      refine hScaleLe4 η ⟨hScaleNorm, fun L hL => ?_, fun c hc hWitness => hno ⟨c, hc, hWitness⟩⟩ hSizeBound32
      by_contra imported_bound_spec
      exact hz ⟨L, hL, fun U hU => by_contra fun hNonzero => imported_bound_spec ⟨U, hU, fun h0 => hNonzero (ev_eq_zero_of_imported_below hEtaLeInvX U h0)⟩⟩
    obtain ⟨c, hc, hWitness⟩ := hc
    exact hσ G hG N T c η x s hT hSizeBound32 hWitness hEtaLeInvX (hWidthBound c hc)

lemma exists_eventually_valid_search_witness (hC : SignedPolynomialCorrectness) (hD : DiophantineRelationClosure) (hT : DefinableFunctionClosure) (hClosed4 : CommonDenominatorBound2) (hV : CertificateDefinability)
    (hComp12 : CertificateExistence2) (hCAux7 : FiniteSpecialisationClasses) (σ : List ℕ × Certificate → ℕ) {N : ℕ} {E : List SearchProcedure2} {T : List ℕ}
    {Q : List SearchProcedure2} (hT' : ∀ i ∈ T, i < N) (hNonzero : T ≠ []) (hgen : ∀ x, HasAuxiliarySolution E x → ImportedGeneralCase (prefixField N x)) :
    ∃ w : SectorWitness, ∀ s, (w.1.map fun c => σ (T, c)).sum + size w.2.2 ≤ s → IsValidSearchWitness σ ((((N, E), T, Q), s), w) := by
  classical
  obtain ⟨⟨Z, hDataZ⟩, hiso⟩ := hCAux7 N T Q hT'
  let good : (ℕ → ℂ) → Prop := fun ρ =>
    ∃ x, HasAuxiliarySolution E x ∧ SelectedAlgebraicIndependent T x ∧ HasCoordinateRelations N T Q x ∧ PrefixSpecialises N x ρ ∧ PrefixSpecialises N ρ x
  obtain ⟨BoundedWeightEigenbasis, -, hSizeAux⟩ := exists_list_of_witnesses Z.toList (fun ζ ρ =>
      (∃ η, SelectedAlgebraicIndependent T η ∧ HasCoordinateRelations N T Q η ∧ PrefixSpecialises N η ζ ∧ PrefixSpecialises N ζ η) →
        SelectedAlgebraicIndependent T ρ ∧ HasCoordinateRelations N T Q ρ ∧ PrefixSpecialises N ρ ζ ∧ PrefixSpecialises N ζ ρ) fun ζ _ => by
    by_cases h : ∃ η, SelectedAlgebraicIndependent T η ∧ HasCoordinateRelations N T Q η ∧ PrefixSpecialises N η ζ ∧ PrefixSpecialises N ζ η
    · obtain ⟨η, hη⟩ := h
      exact ⟨η, fun _ => hη⟩
    · exact ⟨ζ, fun h' => absurd h' h⟩
  have hRel : ∀ η, SelectedAlgebraicIndependent T η → HasCoordinateRelations N T Q η →
      ∃ ρ ∈ BoundedWeightEigenbasis, SelectedAlgebraicIndependent T ρ ∧ HasCoordinateRelations N T Q ρ ∧ PrefixSpecialises N ρ η ∧ PrefixSpecialises N η ρ := by
    intro η hg hr
    obtain ⟨ζ, hζ, h1, h2⟩ := hDataZ η hg hr
    obtain ⟨ρ, hρ, hp⟩ := hSizeAux ζ (Finset.mem_toList.2 hζ)
    obtain ⟨hg', hr', h3, h4⟩ := hp ⟨η, hg, hr, h1, h2⟩
    exact ⟨ρ, hρ, hg', hr', imported_below_trans h3 h2, imported_below_trans h1 h4⟩
  obtain ⟨cs, -, hcs⟩ := exists_list_of_witnesses BoundedWeightEigenbasis (fun ρ (c : Certificate) => good ρ →
      ∃ x, HasAuxiliarySolution E x ∧ SelectedAlgebraicIndependent T x ∧ HasCoordinateRelations N T Q x ∧ PrefixSpecialises N x ρ ∧ PrefixSpecialises N ρ x ∧ c.IsValidCertificate N T x) fun ρ _ => by
    by_cases h : good ρ
    · obtain ⟨x, hx, hg, hr, h1, h2⟩ := h
      obtain ⟨c, hc⟩ := hComp12 N T Q x hNonzero hT' hg hr (hgen x hx)
      exact ⟨c, fun _ => ⟨x, hx, hg, hr, h1, h2, hc⟩⟩
    · exact ⟨default, fun h' => absurd h' h⟩
  have hsep : ∀ ρ ρ', HasCoordinateRelations N T Q ρ → ¬ good ρ → good ρ' → ∃ U : SearchProcedure2, ev N U ρ = 0 ∧ ¬ ev N U ρ' = 0 := by
    rintro ρ ρ' hr hb ⟨x', hx', hg', hr', h1, h2⟩
    have hnb : ¬ PrefixSpecialises N ρ ρ' := by
      intro h
      obtain ⟨τ, hτ⟩ := hiso ρ x' hg' hr (imported_below_trans h h2)
      exact hb ⟨x', hx', hg', hr', imported_below_of_endomorphism τ hτ, imported_below_trans h h2⟩
    obtain ⟨f, hfNeZero2, hf1⟩ : ∃ f : MvPolynomial (Fin N) ℤ,
        aeval (fun i : Fin N => ρ i) f = 0 ∧ ¬ aeval (fun i : Fin N => ρ' i) f = 0 := by
      by_contra hno
      exact hnb fun f hf => by_contra fun h1 => hno ⟨f, hf, h1⟩
    obtain ⟨U, hU⟩ := exists_code_eval hC f
    exact ⟨U, (hU ρ).trans hfNeZero2, fun h => hf1 ((hU ρ').symm.trans h)⟩
  obtain ⟨IsUnipotentStable, hLower10, hUpper17⟩ := exists_list_of_witnesses BoundedWeightEigenbasis (fun ρ (L : List SearchProcedure2) =>
      ((HasCoordinateRelations N T Q ρ ∧ ¬ good ρ) → ∀ U ∈ L, ev N U ρ = 0) ∧
        ∀ ρ' ∈ BoundedWeightEigenbasis, good ρ' → ∃ U ∈ L, ¬ ev N U ρ' = 0) fun ρ _ => by
    by_cases h : HasCoordinateRelations N T Q ρ ∧ ¬ good ρ
    · obtain ⟨L, hLBound2, hL2⟩ := exists_list_of_witnesses BoundedWeightEigenbasis (fun ρ' (U : SearchProcedure2) =>
          ev N U ρ = 0 ∧ (good ρ' → ¬ ev N U ρ' = 0)) fun ρ' _ => by
        by_cases h' : good ρ'
        · obtain ⟨U, hStepLe2, hScaledSum4⟩ := hsep ρ ρ' h.1 h.2 h'
          exact ⟨U, hStepLe2, fun _ => hScaledSum4⟩
        · exact ⟨[], ev_nil N ρ, fun h'' => absurd h'' h'⟩
      refine ⟨L, fun _ U hU => ?_, fun ρ' hRhoBound2 hg => ?_⟩
      · obtain ⟨_, _, h1, _⟩ := hLBound2 U hU
        exact h1
      · obtain ⟨U, hU, _, h2⟩ := hL2 ρ' hRhoBound2
        exact ⟨U, hU, h2 hg⟩
    · refine ⟨[[(false, [])]], fun h' => absurd h' h, fun ρ' _ _ => ⟨_, List.mem_singleton_self _, ?_⟩⟩
      rw [ev_one3]
      exact one_ne_zero
  obtain ⟨isIntegralChart, -, hEMatrix⟩ := diophantine_degenerate hD hT hV
  have hB' : ∀ x, IsDegenerateSolution N E T Q IsUnipotentStable x ↔ HasAuxiliarySolution (isIntegralChart ((((N, E), T, Q), 0), ([], IsUnipotentStable, []))) x := fun x => hEMatrix ((((N, E), T, Q), 0), ([], IsUnipotentStable, [])) x
  obtain ⟨D, hD0, hDz⟩ := hClosed4 (isIntegralChart ((((N, E), T, Q), 0), ([], IsUnipotentStable, []))) T fun x hx hg => by
    obtain ⟨hxE, hxr, L, hL, hLinearAux2⟩ := (hB' x).2 hx
    obtain ⟨ρ, hρ, _, _, h1, h2⟩ := hRel x hg hxr
    obtain ⟨hRhoPositive, -, -, hL2⟩ := hLower10 L hL
    obtain ⟨U, hU, hNonzero⟩ := hL2 ρ hρ ⟨x, hxE, hg, hxr, h2, h1⟩
    exact hNonzero (ev_eq_zero_of_imported_below h2 U (hLinearAux2 U hU))
  refine ⟨(cs, IsUnipotentStable, D), fun s hs => ?_⟩
  dsimp only at hs
  have hsum : (cs.map fun c => σ (T, c)).sum ≤ s := le_trans (Nat.le_add_right _ _) hs
  refine ⟨fun c hc => le_trans (List.le_sum_of_mem (List.mem_map_of_mem (f := fun c => σ (T, c)) hc)) hsum,
    le_trans (Nat.le_add_left _ _) hs, hD0, ?_, ?_⟩
  · rintro η ⟨hr, hU, hc⟩ hg
    obtain ⟨ρ, hρ, _, hρr, h1, _⟩ := hRel η hg hr
    by_cases hgd : good ρ
    · obtain ⟨c, hc', hgx⟩ := hcs ρ hρ
      obtain ⟨x, -, -, hxr, hx1, -, hWitness⟩ := hgx hgd
      obtain ⟨τ, hτ⟩ := hiso x η hg hxr (imported_below_trans hx1 h1)
      exact hc c hc' (is_standard_of_endomorphism hD hV c hT' τ hτ hWitness)
    · obtain ⟨L, hL, hLBound2, -⟩ := hUpper17 ρ hρ
      obtain ⟨U, hU', hNonzero⟩ := hU L hL
      exact hNonzero (ev_eq_zero_of_imported_below h1 U (hLBound2 ⟨hρr, hgd⟩ U hU'))
  · rintro x ⟨hx, hNonzero⟩
    exact hNonzero (hDz x ((hB' x).1 hx))

end UnimodularSectorStep

open UnimodularSectorStep in
theorem unimodular_sector_proof : UnimodularSectorStep := by
  intro hC hB hCProp hE hD hT hClosed4 hEStep hV hSumAux2 hComp12 hGDivE hCAux7
  obtain ⟨σ, hSigma4, hσ⟩ := hSumAux2
  refine ⟨fun z => ∃ w : SectorWitness, IsValidSearchWitness σ (z, w), rePred_exists_witness hC hCProp hD hT hE hEStep hV hSigma4, fun N E T Q hT' => ⟨?_, ?_⟩⟩
  · rintro s ⟨w, hw⟩ G hG hnd x hx hr
    exact sound hCProp hB hGDivE hσ hT' hw G hG hnd x hx hr
  · intro hNonzero hgen
    obtain ⟨w, hw⟩ := exists_eventually_valid_search_witness hC hD hT hClosed4 hV hComp12 hCAux7 σ hT' hNonzero hgen
    exact ⟨_, fun s hs => ⟨w, hw s hs⟩⟩

end ArithmeticCore.SearchHeights2
