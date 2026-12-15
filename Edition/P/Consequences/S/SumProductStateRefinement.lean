/- Reading edition
Shows that restricting a standard state to a nonempty subset and increasing its levels
preserves standardness and constructs forward steps with complementary or empty branches.
-/

module
public import P.Consequences.E.EntropySumProductStateDefinitions
public import P.Consequences.V.ValuationSubgroupsAndResidues

@[expose] public section

noncomputable section
namespace ArithmeticResults.SumProduct2.SumProductStateRefinement
open Finset NumberField IsDedekindDomain
open scoped Classical

variable {K : Type} [Field K] [NumberField K] (P : Finset (HeightOneSpectrum (𝓞 K))) (A C : Finset K)

theorem residue_eq_of_levels_le {n n' : HeightOneSpectrum (𝓞 K) → ℤ} (hn : n ≤ n') {a a' : K}
    (h : localBallFamily P n' a = localBallFamily P n' a') : localBallFamily P n a = localBallFamily P n a' := by
  funext q
  by_cases hq : q ∈ P
  · rw [ValuationSubgroups.residue_apply_eq_iff_sub_mem q n a a' hq]
    have h' := congrFun h q
    rw [ValuationSubgroups.residue_apply_eq_iff_sub_mem q n' a a' hq] at h'
    exact ValuationSubgroups.valuation_subgroup_antitone q (hn q) h'
  · simp [localBallFamily, hq]

theorem standard_of_subset_and_levels_le (σ : SumProductState K) (hσ : σ.IsStandard P A C) {A'' : Finset K} (hA :
    A'' ⊆ σ.A') (hNonzero : A''.Nonempty)
    {n' : HeightOneSpectrum (𝓞 K) → ℤ} (hn : σ.n ≤ n') :
    (⟨A'', n', σ.lam, σ.mu, σ.F⟩ : SumProductState K).IsStandard P A C := by
  obtain ⟨hsub, _, hF, hF₂, hGraded2⟩ := hσ
  refine ⟨hA.trans hsub, hNonzero, fun a ha a' ha' c hc c' hc' => hF a (hA ha) a' (hA ha') c hc c' hc',
    fun a ha a' ha' c hc c' hc' => hF₂ a (hA ha) a' (hA ha') c hc c' hc', fun a ha a' ha' c hc h => ?_⟩
  exact hGraded2 a (hA ha) a' (hA ha') c hc (residue_eq_of_levels_le P hn h)

theorem forward_step_increment_empty_right (σ : SumProductState K) (hσ : σ.IsStandard P A C) (q :
    HeightOneSpectrum (𝓞 K)) (τ₂ : SumProductState K)
    (h₂ : τ₂.A' = ∅) (hn₂ : σ.n ≤ τ₂.n) (hl₂ : τ₂.lam ≤ σ.lam) (hm₂ : τ₂.mu ≤ σ.mu) (hF₂ : τ₂.F ≤ σ.F) :
    SumProductState.ForwardStep P A C σ ⟨σ.A', Function.update σ.n q (σ.n q + 1), σ.lam, σ.mu, σ.F⟩ τ₂ := by
  have hle : σ.n ≤ Function.update σ.n q (σ.n q + 1) := by
    intro q'
    by_cases hq : q' = q
    · subst hq
      simp
    · simp [Function.update_of_ne hq]
  refine ⟨standard_of_subset_and_levels_le P A C σ hσ subset_rfl hσ.2.1 hle, Or.inl h₂, by simp [h₂], by simp [h₂], ?_⟩
  intro τ hτ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
  rcases hτ with rfl | rfl
  · exact ⟨hle, le_rfl, le_rfl, le_rfl⟩
  · exact ⟨hn₂, hl₂, hm₂, hF₂⟩

theorem forward_step_subset_complement (σ : SumProductState K) (hσ : σ.IsStandard P A C) {A₁ : Finset K} (hA :
    A₁ ⊆ σ.A') (hNonzero : A₁.Nonempty)
    {n₁ : HeightOneSpectrum (𝓞 K) → ℤ} (hn : σ.n ≤ n₁) :
    SumProductState.ForwardStep P A C σ ⟨A₁, n₁, σ.lam, σ.mu, σ.F⟩ ⟨σ.A' \ A₁, σ.n, σ.lam, σ.mu, σ.F⟩ := by
  refine ⟨standard_of_subset_and_levels_le P A C σ hσ hA hNonzero hn, ?_, disjoint_sdiff, union_sdiff_of_subset hA, ?_⟩
  · rcases (σ.A' \ A₁).eq_empty_or_nonempty with h | h
    · exact Or.inl h
    · exact Or.inr (standard_of_subset_and_levels_le P A C σ hσ sdiff_subset h le_rfl)
  · intro τ hτ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
    rcases hτ with rfl | rfl
    · exact ⟨hn, le_rfl, le_rfl, le_rfl⟩
    · exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩

end ArithmeticResults.SumProduct2.SumProductStateRefinement
