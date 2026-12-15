/- Reading edition
Establishes relative measure identities, characterizes completeness through Cauchy
sequences, and constructs maps into strict measured systems that preserve relative
measure.
-/

module

public import P.Auxiliary.M.MeasuredSubmoduleSystems
public import P.Auxiliary.G.GeneratedSubmodulesAndHomDescent
public import P.Auxiliary.S.SubmoduleSystemOrderQuotient
import P.Auxiliary.M.MeasuredSystemUltrafilterCompletion

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

namespace MeasuredSystem
variable {R : Type} [CommRing R] (M : MeasuredSystem.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ]
theorem rel_triangle (A B C : M.toSubmoduleModel.Sub ι) : M.rel A C ≤ M.rel A B + M.rel B C := MeasuredSystem2.rel_triangle M A B C
theorem rel_inf_le (A B C : M.toSubmoduleModel.Sub ι) : M.rel (A ⊓ C) (B ⊓ C) ≤ M.rel A B := MeasuredSystem2.rel_inf_le M A B C
theorem rel_sup_le (A B C : M.toSubmoduleModel.Sub ι) : M.rel (A ⊔ C) (B ⊔ C) ≤ M.rel A B := MeasuredSystem2.rel_sup_le M A B C
theorem rel_map_le (t : Matrix κ ι R) (A B : M.toSubmoduleModel.Sub ι) : M.rel (A.map t) (B.map t) ≤ M.rel A B :=
  MeasuredSystem2.rel_map_le M t A B
theorem rel_comap_le (t : Matrix κ ι R) (A B : M.toSubmoduleModel.Sub κ) : M.rel (A.comap2 t) (B.comap2 t) ≤ M.rel A B :=
  MeasuredSystem2.rel_comap_le M t A B
end MeasuredSystem
namespace MeasuredSystem
variable {R : Type} [CommRing R]
theorem exists_surjective_strict_of_complete (M : MeasuredSystem.{u} R) (h : M.Complete2) : ∃ (N :
    StrictMeasuredSystem.{u} R) (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel),
    (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
    ∀ ι [Fintype ι] (A B : M.toSubmoduleModel.Sub ι), N.rel (φ.app ι A) (φ.app ι B) = M.rel A B :=
        MeasuredSystem2.exists_surjective_strict_of_complete M h
def _root_.AuxiliaryTheory.SubmoduleModel.Hom.HasDenseRange {M : SubmoduleModel.{u} R} {N : MeasuredSystem.{u} R}
    (φ : M.Hom N.toSubmoduleModel) : Prop :=
  ∀ ι [Fintype ι] (B : N.toSubmoduleModel.Sub ι), ∀ ε > 0, ∃ A, N.rel (φ.app ι A) B + N.rel B (φ.app ι A) < ε
theorem Complete2.exists_limit_of_cauchy {M : MeasuredSystem.{u} R} (h : M.Complete2) {ι : Type} [Fintype ι]
    (A : ℕ → M.toSubmoduleModel.Sub ι) (hA : ∀ ε > 0, ∃ k, ∀ m ≥ k, ∀ n ≥ k, M.rel (A m) (A n) ≤ ε) :
    ∃ B, Tendsto (fun n => M.rel (A n) B + M.rel B (A n)) atTop (𝓝 0) :=
  (MeasuredSystem2.exists_limit_of_cauchy h (MeasuredSystem2.cauchySeq_iff_rel_le.2 hA)).imp fun _ =>
      MeasuredSystem2.tendsto_iff_rel_add_rel.1
theorem complete_of_cauchy_converges {M : MeasuredSystem.{u} R} (h : ∀ ι [Fintype ι] (A : ℕ → M.toSubmoduleModel.Sub ι),
    (∀ ε > 0, ∃ k, ∀ m ≥ k, ∀ n ≥ k, M.rel (A m) (A n) ≤ ε) →
    ∃ B, Tendsto (fun n => M.rel (A n) B + M.rel B (A n)) atTop (𝓝 0)) : M.Complete2 :=
  MeasuredSystem2.complete_of_cauchy_converges fun ι _ A hA => (h ι A (MeasuredSystem2.cauchySeq_iff_rel_le.1 hA)).imp fun _ =>
      MeasuredSystem2.tendsto_iff_rel_add_rel.2
theorem _root_.AuxiliaryTheory.SubmoduleModel.Hom.HasDenseRange.extend2 {M : SubmoduleModel.{u} R} {N P :
    StrictMeasuredSystem.{u} R} {φ : M.Hom N.toSubmoduleModel}
    (hφ : SubmoduleModel.Hom.HasDenseRange (N := N.toMeasuredSystem) φ) (ψ : M.Hom P.toSubmoduleModel) (c : ℝ≥0)
    (h : ∀ ι [Fintype ι] A B, P.rel (ψ.app ι A) (ψ.app ι B) = c * N.rel (φ.app ι A) (φ.app ι B)) :
    ∃! χ : N.toSubmoduleModel.Hom P.toSubmoduleModel, (∀ ι [Fintype ι] A, χ.app ι (φ.app ι A) = ψ.app ι A) ∧
      ∀ ι [Fintype ι] A B, P.rel (χ.app ι A) (χ.app ι B) = c * N.rel A B := MeasuredSystem2.reduction_baseChange hφ h
theorem rel_sup_map_end_matrix_eq_comap (M : MeasuredSystem.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ] (t :
    Matrix κ ι M.toSubmoduleModel.endomorphismAlgebra)
    (A : M.toSubmoduleModel.Sub ι) (B : M.toSubmoduleModel.Sub κ) : M.rel (A.mapEndMatrix t ⊔ B) B = M.rel A (B.comapEndMatrix t) :=
  (MeasuredSystem2.rel_sup_left M _ B).trans (MeasuredSystem2.rel_endMatrixMap_eq_rel_endMatrixComap M t A B)
theorem rel_sup_map_end_eq_comap (M : MeasuredSystem.{u} R) {ι : Type} [Fintype ι] (f :
    M.toSubmoduleModel.endomorphismAlgebra) (A B : M.toSubmoduleModel.Sub ι) :
    M.rel (A.mapEnd f ⊔ B) B = M.rel A (B.comapEnd f) :=
  (MeasuredSystem2.rel_sup_left M _ B).trans (MeasuredSystem2.rel_endMap_eq_rel_endComap M f A B)
theorem rel_stack (M : MeasuredSystem.{u} R) {ι J : Type} [Fintype ι] [Fintype J] (A B : J → M.toSubmoduleModel.Sub ι) :
    M.rel (SubmoduleModel.Sub.stack A) (SubmoduleModel.Sub.stack B) = ∑ j, M.rel (A j) (B j) := MeasuredSystem2.rel_stack M A B
theorem rel_replicate (M : MeasuredSystem.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ] (A B : M.toSubmoduleModel.Sub κ) :
    M.rel (A.rowProductSubmodule ι) (B.rowProductSubmodule ι) = Fintype.card ι * M.rel A B := MeasuredSystem2.rel_replicate M A B
theorem exists_dense_strict_completion (M : MeasuredSystem.{u} R) :
    ∃ (N : StrictMeasuredSystem.{u} R) (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel),
        SubmoduleModel.Hom.HasDenseRange (N := N.toMeasuredSystem) φ ∧
      ∀ ι [Fintype ι] (A B : M.toSubmoduleModel.Sub ι), N.rel (φ.app ι A) (φ.app ι B) = M.rel A B :=
          MeasuredSystem2.exists_strict_preserving_rel M
theorem exists_strict_preserving_rel (M : MeasuredSystem.{u} R) : ∃ (N : StrictMeasuredSystem.{u} R) (φ :
    M.toSubmoduleModel.Hom N.toSubmoduleModel),
    ∀ ι [Fintype ι] (A B : M.toSubmoduleModel.Sub ι), N.rel (φ.app ι A) (φ.app ι B) = M.rel A B :=
  let ⟨N, φ, h⟩ := M.exists_dense_strict_completion
  ⟨N, φ, h.2⟩
end MeasuredSystem

end AuxiliaryTheory
