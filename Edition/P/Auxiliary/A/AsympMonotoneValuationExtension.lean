/- Reading edition
Extends an asymptotically monotone tensor valuation from a label set to a disjoint union
while preserving monotonicity, restricting to the original valuation, and staying below a
convex combination of pullbacks.
-/

module

public import P.Auxiliary.A.AsymptoticRestrictionMonotone
import P.Auxiliary.S.SeparatingFunctionalForNu

@[expose] public section

open Finset Filter Topology

namespace AuxiliaryTheory

section
variable {P Z Ω : Type} [Fintype P] [DecidableEq P] [Nonempty P] [Fintype Z] [DecidableEq Z] [Fintype Ω]
  {F : TensorValuation P} {O : GrowthClass} {w : Ω → ℝ} {σ : Ω → Z → P} {X : P → Type} [∀ p, Fintype (X p)]
  {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → P ⊕ Z → Type} [∀ i v, Fintype (W i v)]

theorem TensorValuation.AsympMonotone.exists_convex_extension (hF : F.AsympMonotone O) (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω,
    w ω = 1) (σ : Ω → Z → P) :
    ∃ G : TensorValuation (P ⊕ Z), G.AsympMonotone O ∧ G.comap2 Sum.inl = F ∧
      ∀ x : LabeledTensor (P ⊕ Z), G.val x ≤ ∑ ω, w ω * (F.comap2 (Sum.elim id (σ ω))).val x := by
  inhabit P
  exact TensorValuationBounds.ComparisonData.exists_finite_firstMoment_extension ⟨O, F, w, σ, hF, hw, hw1⟩
end

theorem TensorValuation.exists_asympMonotone_extension {P Z Ω : Type} [Fintype Ω] (F : TensorValuation P) (O :
    GrowthClass) (hF : F.AsympMonotone O) (w : Ω → ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (σ : Ω → Z → P) :
    ∃ G : TensorValuation (P ⊕ Z), G.AsympMonotone O ∧ G.comap2 Sum.inl = F ∧
      ∀ x : LabeledTensor (P ⊕ Z), G.val x ≤ ∑ ω, w ω * (F.comap2 (Sum.elim id (σ ω))).val x := by
  rcases isEmpty_or_nonempty P with hP | hP
  · exact (TensorValuationExtension.exists_asymp_extension_empty F σ hw1).imp fun _ h => ⟨h.1 O hF, h.2⟩
  have fin : TensorValuationExtension.FirstMomentExtensionClass w fun G => G.AsympMonotone O :=
    ⟨fun f h => TensorValuation.AsympMonotone.comap2 h f, fun F σ h => TensorValuation.AsympMonotone.exists_convex_extension h hw hw1 σ⟩
  exact (fin.exists_extension_preserving_asymp F σ hF).imp fun _ h => ⟨h.1 O fun _ hH => hH, h.2⟩

end AuxiliaryTheory
