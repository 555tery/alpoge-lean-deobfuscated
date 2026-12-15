/- Reading edition
Defines submodules built from a base set by single sums or kernels, relates stacked
submodule images to such sums, and reduces multiplicativity of dimension for generated
submodules to the basic ones.
-/

module

public import P.Auxiliary.G.GaussianFiltrationModelAxioms
import P.Auxiliary.T.TensorDimensionAndKernelImages

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation

inductive BasicGenerated {M : FiniteRankModel.{0} ℚ} (B : Set (M.Sub Unit)) : ∀ (ι : Type) [Fintype ι], M.Sub ι → Prop
  | sum {ι κ : Type} [Fintype ι] [Fintype κ] (v : Matrix ι κ ℚ) (U : κ → M.Sub Unit) :
      (∀ k, U k ∈ B ∨ U k = ⊤) → BasicGenerated B ι (⨆ k, SubmoduleModel.Sub.mapVector (fun i => v i k) (U k))
  | ker {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] (v : Matrix κ ι ℚ) (U : ι → M.Sub Unit) :
      (∀ i, U i ∈ B ∨ U i = ⊤) →
      BasicGenerated B ι ((⨆ i, SubmoduleModel.Sub.mapVector (Pi.single i 1) (U i)) ⊓ SubmoduleModel.Sub.comap2 v ⊥)

section
variable {M : FiniteRankModel.{0} ℚ} {B : Set (M.Sub Unit)} {J ρ : Type} [Fintype J] [Fintype ρ] {U : J → M.Sub Unit}

private theorem stack_map_eq_iSup (t : Matrix ρ (Unit × J) ℚ) (U : J → M.Sub Unit) :
    (SubmoduleModel.Sub.stack U).map t = (⨆ j, SubmoduleModel.Sub.mapVector (fun i => t i ((), j)) (U j) : M.Sub ρ) :=
  (FiniteRankModel.iSup_scaled_eq_map (fun i j => t i ((), j)) U).symm

private theorem basicGenerated_stack_map (hU : ∀ j, U j ∈ B ∨ U j = ⊤) (t : Matrix ρ (Unit × J) ℚ) :
    BasicGenerated B ρ ((SubmoduleModel.Sub.stack U).map t) :=
  stack_map_eq_iSup t U ▸ BasicGenerated.sum (fun i j => t i ((), j)) U hU

private theorem basicGenerated_stack_inf_comap (hU : ∀ j, U j ∈ B ∨ U j = ⊤) (t : Matrix ρ (Unit × J) ℚ) :
    BasicGenerated B (Unit × J) (SubmoduleModel.Sub.stack U ⊓ SubmoduleModel.Sub.comap2 t ⊥) := by
  classical
  have sum : (⨆ i : Unit × J, SubmoduleModel.Sub.mapVector (Pi.single i 1) (U i.2) : M.Sub (Unit × J)) = SubmoduleModel.Sub.stack U := by
    rw [← SubmoduleModel.Sub.map_one2 (SubmoduleModel.Sub.stack U), stack_map_eq_iSup, iSup_prod, iSup_unique]
    refine iSup_congr fun j => congrArg (SubmoduleModel.Sub.mapVector · (U j)) (funext fun i => ?_)
    rw [Matrix.one_apply, Pi.single_apply]
  exact sum ▸ BasicGenerated.ker t (fun i => U i.2) fun i => hU i.2

private theorem multiplicative_of_basicGenerated {ι κ : Type} [Fintype ι] [Fintype κ] {T : M.Sub κ}
    (h : ∀ {ρ : Type} [Fintype ρ] (S : M.Sub ρ), BasicGenerated B ρ S → TensorDimension.TensorDimMultiplicative T S)
        {S : M.Sub ι} (hS : SubmoduleModel.Generated B ι S) :
    TensorDimension.TensorDimMultiplicative T S := by
  obtain ⟨n, m, U, k, p, hU, rfl⟩ := hS.exists_gaussian_dim
  exact TensorDimension.multiplicative_map_inf_kernel (fun t => h _ (basicGenerated_stack_map hU t)) (fun t =>
      h _ (basicGenerated_stack_inf_comap hU t)) k p

end

theorem dim_mul_of_basicGenerated {M : FiniteRankModel.{0} ℚ} (B B' : Set (M.Sub Unit))
    (h : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (S : M.Sub ι) (T : M.Sub κ), BasicGenerated B ι S → BasicGenerated B' κ T →
      FiniteRankModel.size2 (M := M) (S.vectorTimesRow T) = FiniteRankModel.size2 S * FiniteRankModel.size2 T)
    {ι κ : Type} [Fintype ι] [Fintype κ] (S : M.Sub ι) (T : M.Sub κ) (hS : SubmoduleModel.Generated B ι S)
    (hT : SubmoduleModel.Generated B' κ T) : FiniteRankModel.size2 (M := M) (S.vectorTimesRow T) =
        FiniteRankModel.size2 S * FiniteRankModel.size2 T := by
  have left : ∀ {ρ : Type} [Fintype ρ] (T : M.Sub ρ), BasicGenerated B' ρ T →
      TensorDimension.TensorDimMultiplicative S T := fun T hT => by
    have : TensorDimension.TensorDimMultiplicative T S := multiplicative_of_basicGenerated (fun A hA => h A T hA hT) hS
    rw [TensorDimension.TensorDimMultiplicative, TensorDimension.dim_tensor_comm, this, mul_comm]
  rw [TensorDimension.dim_tensor_comm, multiplicative_of_basicGenerated left hT, mul_comm]

end AuxiliaryTheory.PlanarValuation
