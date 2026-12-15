/- Reading edition
Characterizes membership in finite infima of submodules and proves dimension preservation
under coordinate permutations and matrix maps with trivial kernel.
-/

module

public import P.Auxiliary.D.DimensionTheoryOnSubobjectLattices
public import P.Auxiliary.C.CoordinateMatricesAndSubmoduleMaps

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u
open SubmoduleModel SubmoduleModel.Sub

namespace FiniteRankModel
variable {R : Type} [CommRing R] {M : FiniteRankModel.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem dim_comap_selection_matrix (e : κ ≃ ι) (X : M.Sub κ) : size2 (M := M) (X.comap2 (selectionMatrix R e)) = size2 X := by
  rw [dim_eq_map_add_ker (selectionMatrix R e)]
  have h₁ : (X.comap2 (selectionMatrix R e)).map (selectionMatrix R e) = X := ext2 fun y => by
    simp only [mem_map_reindex, mem_comap_reindex]
    exact ⟨fun ⟨x, hx, h⟩ => h ▸ hx, fun hy => ⟨y ∘ e.symm, by simpa [Function.comp_assoc] using hy,
      by simp [Function.comp_assoc]⟩⟩
  have h₂ : X.comap2 (selectionMatrix R e) ⊓ SubmoduleModel.Sub.comap2 (selectionMatrix R e) ⊥ = ⊥ :=
      bot_unique fun x hx => mem_bot2.2 <| by
    have : x ∘ e = 0 := mem_bot2.1 (mem_comap_reindex.1 hx.2)
    funext i
    simpa using congrFun this (e.symm i)
  rw [h₁, h₂, dim_bot, add_zero]

omit [Fintype κ] in
theorem mem_iInf_of_finite [Finite κ] {S : κ → M.Sub ι} {y} : y ∈ (⨅ j, S j).1 ↔ ∀ j, y ∈ (S j).1 := by
  refine ⟨fun h j => (iInf_le S j : (⨅ j, S j) ≤ S j) h, fun h => ?_⟩
  have := Fintype.ofFinite κ
  rw [← Finset.inf_univ_eq_iInf]
  exact Finset.inf_induction (p := fun T : M.Sub ι => y ∈ T.1) trivial (fun _ h _ h' => ⟨h, h'⟩) fun j _ => h j

theorem dim_map_of_comap_bot {t : Matrix κ ι R} (h : SubmoduleModel.Sub.comap2 (M := M.toSubmoduleModel) t ⊥ = ⊥) (A : M.Sub ι) :
    size2 (M := M) (A.map t) = size2 A := by
  rw [dim_eq_map_add_ker t A, h, inf_bot_eq, dim_bot, add_zero]

end FiniteRankModel
end AuxiliaryTheory
