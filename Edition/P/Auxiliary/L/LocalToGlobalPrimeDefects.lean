/- Reading edition
Establishes additivity and diagonal normalization for integrated column dimension and
turns compatible finite prime-defect existence hypotheses into a global family of prime
defects.
-/

module

public import P.Auxiliary.S.SchemeUltralimitsAndPrimeAxioms
import P.Auxiliary.I.IntegratedColumnDimensionCalculus
import P.Auxiliary.A.AdaptedPathsMomentVanishing
import P.Auxiliary.U.UltralimitsOfLocalFunctionals

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation

theorem SchemeDimensionModel.integrated_column_dimension_sum {F : Flat} (Z : SchemeDimensionModel F) (I :
    Finset BinaryIndex) (E : Finset ℝ) :
    IsSumAdditive I E (integratedColumnDimension Z.F) := fun s s' hs hs' =>
        AuxiliaryTheory.integrated_column_dimension_sum Z.mass _ Z.F s s' hs hs'

theorem SchemeDimensionModel.integrated_dimension_diagonal {F : Flat} (Z : SchemeDimensionModel F) (I :
    Finset BinaryIndex) (E : Finset ℝ) :
    IsDiagonalNormalized I E (integratedColumnDimension Z.F) := fun x β hx => by
  refine (integrated_column_dimension_eq_integral Z.F _).trans ((identity_column_integral_eq_sum Z.mass (fun j =>
      Z.F (x j)) β).trans (sum_congr rfl fun j _ => ?_))
  rw [FunctionalUltralimits.firstMoment_eq_zero_of_adapted Z.normal (hx j).1 (hx j).2.1, zero_add]

theorem exists_prime_defects_of_local (J : Functional BinaryIndex)
    (h : ∀ (I : Finset BinaryIndex) (E : Finset ℝ) (P : Finset ℕ), (∀ ℓ ∈ P, ℓ.Prime) → ∃ Δ : ℕ → Functional BinaryIndex,
      (∀ ℓ ∈ P, LocalPrimeAxioms I E (Δ ℓ) J ℓ ∧ IsSumAdditive I E (Δ ℓ) ∧ IsDiagonalNormalized I E (Δ ℓ)) ∧
          HasDefectEntropyBound I E J P Δ) :
    ∃ Δ, PrimeDefects PartitionPath.ImportedChain J Δ := by
  let U : Ultrafilter (Finset BinaryIndex × Finset ℝ × Finset ℕ) := Ultrafilter.of atTop
  have hEventuallyGe : ∀ a₀, ∀ᶠ a in U.toFilter, a₀ ≤ a := fun a₀ =>
    (eventually_ge_atTop a₀).filter_mono (Ultrafilter.of_le _)
  have ex : FunctionalUltralimits.ExhaustiveFamily U (fun a => a.1) fun a => a.2.1.filter (0 < ·) :=
    { names := fun I₀ => (hEventuallyGe (I₀, ∅, ∅)).mono fun _ le => le.1
      levels := fun E₀ pos => (hEventuallyGe (∅, E₀, ∅)).mono fun _ le e he => mem_filter.2 ⟨le.2.1 he, pos e he⟩
      pos := fun _ _ he => (mem_filter.1 he).2 }
  choose Δ scaledGermValuation star using fun a : Finset BinaryIndex × Finset ℝ × Finset ℕ =>
    h a.1 (a.2.1.filter (0 < ·)) (a.2.2.filter Nat.Prime) fun _ hℓ => (mem_filter.1 hℓ).2
  exact ⟨_, FunctionalUltralimits.ultralimit_primeDefects ex (fun ℓ hℓ => (hEventuallyGe (∅, ∅, {ℓ})).mono fun _ le =>
    mem_filter.2 ⟨le.2.2 (mem_singleton_self ℓ), hℓ⟩) scaledGermValuation star⟩

end AuxiliaryTheory.PlanarValuation
