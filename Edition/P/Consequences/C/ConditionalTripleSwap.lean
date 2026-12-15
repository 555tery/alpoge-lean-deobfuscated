/- Reading edition
Shows that swapping the first two coordinates between conditional copies while retaining
their third coordinates is an involution preserving event probabilities.
-/

module
public import P.Consequences.E.EntropySumProductStateDefinitions

@[expose] public section

noncomputable section
namespace ArithmeticResults.SumProduct2.ConditionalTripleSwap
open Finset
open scoped Classical

variable {Ω₁ Ω₂ CommonField γ : Type}

def swapFirstTwoCoordinates (x : (Ω₁ × Ω₂ × CommonField) × (Ω₁ × Ω₂ × CommonField)) : (Ω₁ × Ω₂ × CommonField) × (Ω₁ × Ω₂ × CommonField) :=
  ((x.2.1, x.2.2.1, x.1.2.2), (x.1.1, x.1.2.1, x.2.2.2))

theorem swap_tagged_involutive (x : (Ω₁ × Ω₂ × CommonField) × (Ω₁ × Ω₂ × CommonField)) : swapFirstTwoCoordinates
    (swapFirstTwoCoordinates x) = x := rfl

theorem copy_prob_swap_tagged (A : Finset Ω₁) (B : Finset Ω₂) (C : Finset CommonField) (W : Ω₁ × Ω₂ → γ)
    (E : (Ω₁ × Ω₂ × CommonField) × (Ω₁ × Ω₂ × CommonField) → Prop) :
    ((FiniteDistribution.uniform2 (A ×ˢ B ×ˢ C)).copyFiltration fun ω => W (ω.1, ω.2.1)).hProb2 (fun x => E (swapFirstTwoCoordinates x)) =
      ((FiniteDistribution.uniform2 (A ×ˢ B ×ˢ C)).copyFiltration fun ω => W (ω.1, ω.2.1)).hProb2 E := by
  unfold FiniteDistribution.hProb2 FiniteDistribution.copyFiltration
  refine sum_nbij' swapFirstTwoCoordinates swapFirstTwoCoordinates ?_ ?_ (fun x _ => swap_tagged_involutive x) (fun x _ =>
      swap_tagged_involutive x) ?_
  · intro x hx
    simp only [mem_filter, mem_product, FiniteDistribution.uniform2, swapFirstTwoCoordinates] at hx ⊢
    exact ⟨⟨⟨⟨hx.1.1.2.1, hx.1.1.2.2.1, hx.1.1.1.2.2⟩, ⟨hx.1.1.1.1, hx.1.1.1.2.1, hx.1.1.2.2.2⟩⟩, hx.1.2.symm⟩, hx.2⟩
  · intro x hx
    simp only [mem_filter, mem_product, FiniteDistribution.uniform2, swapFirstTwoCoordinates] at hx ⊢
    exact ⟨⟨⟨⟨hx.1.1.2.1, hx.1.1.2.2.1, hx.1.1.1.2.2⟩, ⟨hx.1.1.1.1, hx.1.1.1.2.1, hx.1.1.2.2.2⟩⟩, hx.1.2.symm⟩, hx.2⟩
  · intro x hx
    simp only [mem_filter, mem_product] at hx
    simp only [swapFirstTwoCoordinates, FiniteDistribution.uniform2, hx.1.2]

end ArithmeticResults.SumProduct2.ConditionalTripleSwap
