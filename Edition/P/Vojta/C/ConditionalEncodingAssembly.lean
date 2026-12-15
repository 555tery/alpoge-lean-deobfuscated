/- Reading edition
Shows the polynomial bound predicate is preserved under renaming variables along an
equivalence and uses it in assembling the conditional encoding statement.
-/

module
public import P.Vojta.R.RationalExtensionEliminationStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly.SubstMap
open MvPolynomial ArithmeticCore.V.Vojta
open Fintype (card)

private theorem polynomialBound_rename {ι κ : Type} (e : ι ≃ κ) {k Q : ℕ} {J : ℝ} {H : MvPolynomial ι ℤ}
    (h : ArithmeticCore.SmallHeight k Q J H) : ArithmeticCore.SmallHeight k Q J (rename e H) := by
  refine ⟨(totalDegree_rename_le _ _).trans h.1, fun d => ?_⟩
  have hd : d = Finsupp.mapDomain e (Finsupp.mapDomain e.symm d) := by
    rw [← Finsupp.mapDomain_comp, e.self_comp_symm, Finsupp.mapDomain_id]
  rw [hd, coeff_rename_mapDomain _ e.injective]
  exact h.2 _

theorem boundedRationalExtension : BoundedRationalExtensionReduction := by
  classical
  intro hWeight hAuxBound hExistence 𝒢 a X L A J τ _ ω hcard hA hEvent
  obtain ⟨hsa, hEventSpec, hL, hX, m, hm, hrel⟩ := hEvent
  obtain ⟨U, X', L', m', hXBound, hLLe, hUPrimeSpec, ⟨ρ, hρ, het⟩, hm', hVanish⟩ :=
    hExistence 𝒢.s τ a X L A m J (𝒢.z.val ∘ 𝒢.T) ω hcard hA hEventSpec hL hX hm hrel
  have hX' : 2 ≤ X' := hX.trans hXBound
  have hCardLe : card (Fin 𝒢.s) + card τ ≤ 2 ^ a := by
    rw [Fintype.card_fin]; exact hcard.trans (Nat.lt_two_pow_self).le
  obtain ⟨𝒢', ε, c, e, hc, he, hT, -⟩ :=
    hAuxBound ℚ ℚ 𝒢 a X' L' (Fin 𝒢.s) τ 𝒢.T U ρ ω hsa (hEventSpec.trans hLLe) hX' hCardLe
      (fun k => ((hWeight ℚ 𝒢 a X' L').2.1 hX').2 k) hρ het
  have hs' : 𝒢'.s ≤ 𝒢.s + card τ := by
    have h := Fintype.card_congr e
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe] at h
    rw [← h]
    exact Nat.add_le_add_left (Finset.card_le_univ U) _
  have hZComp : 𝒢'.z.val ∘ 𝒢'.T = Sum.elim (𝒢.z.val ∘ 𝒢.T) (ω ∘ Subtype.val) ∘ e.symm := by
    funext k
    obtain ⟨j, rfl⟩ := e.surjective k
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    rcases j with i | u
    · rw [he, ε.coord, (ε.val _ (𝒢.mem i)).2]
      rfl
    · rw [hT]
      exact (hc u).2
  refine ⟨𝒢', ε, c, X', L' + endpointCutWeight a 1, hXBound, hLLe.trans (Nat.le_add_right _ _), hUPrimeSpec, hs',
    fun i => (hc i), fun k hk => ?_, ?_⟩
  · obtain ⟨j, rfl⟩ := e.surjective k
    rcases j with i | u
    · exact absurd ⟨i, (he i).symm⟩ hk
    · exact ⟨u, (hT u).symm⟩
  · refine ⟨hs'.trans hcard, (hEventSpec.trans hLLe).trans (Nat.le_add_right _ _), by omega, hX', m', hm',
      fun H hH hHSpec => ?_⟩
    rw [hZComp, ← aeval_rename]
    exact hVanish _ ((rename_injective _ e.symm.injective).ne_iff.2 (by simpa using hH)) (polynomialBound_rename e.symm hHSpec)

end ArithmeticCore.V.AtlasAssembly.SubstMap
