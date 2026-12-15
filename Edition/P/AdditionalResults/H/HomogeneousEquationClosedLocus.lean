/- Reading edition
Proves that vanishing of a homogeneous polynomial in chart coordinates of an abelian
variety is represented by a closed subset of the variety.
-/

import P.AdditionalResults.C.ClosedLociAndHeightTransferCriteria
import P.AdditionalResults.F.FiniteHomogeneousCutsForClosedSets

namespace AbelianSetting2

namespace ClosedLocusAndInclusionProperties

open CategoryTheory AlgebraicGeometry MvPolynomial AbelianVariety2

variable {K : Ground2} {A : AbelianVariety2 K} {r : ℕ}

theorem exists_closed_locus_of_homogeneous (c : A.importedCharts (r + 1)) (q : MvPolynomial (Fin (r + 1)) K) (m : ℕ) (hq : q.IsHomogeneous m) :
    ∃ Z : Set A.X.left, IsClosed Z ∧ ∀ P y, c.RepresentsPoint P y → (Set.range P.left ⊆ Z ↔ aeval y q = 0) := by
  classical
  let V : A.X.left.Opens := ⨆ j, A.X.left.basicOpen (c.chartEvalHom3 j q)
  refine ⟨(V : Set A.X.left)ᶜ, V.isOpen.isClosed_compl, ?_⟩
  rintro P y ⟨j₀, h₀, hAux4, hy⟩
  obtain ⟨x₀⟩ : Nonempty (Spec (.of Algebraic2)) := inferInstanceAs (Nonempty (PrimeSpectrum Algebraic2))
  have hsub : Subsingleton (Spec (.of Algebraic2)) := inferInstanceAs (Subsingleton (PrimeSpectrum Algebraic2))
  have htop : ∀ W : A.X.left.Opens, ⊤ ≤ P.left ⁻¹ᵁ W ↔ P.left x₀ ∈ W := fun W =>
    ⟨fun H => H (Set.mem_univ x₀), fun H x _ => Subsingleton.elim x₀ x ▸ H⟩
  have hrange : Set.range P.left ⊆ (V : Set A.X.left)ᶜ ↔ P.left x₀ ∉ V :=
    ⟨fun H => H ⟨x₀, rfl⟩, fun H _ ⟨x, hx⟩ => hx ▸ Subsingleton.elim x₀ x ▸ H⟩
  have hVal2 : ∀ j (h : ⊤ ≤ P.left ⁻¹ᵁ c.domain j),
      aeval y q = y j ^ m * value2 P.left _ (c.chartEvalHom3 j q) := by
    intro j h
    have hyw : y = fun i => y j * value2 P.left _ (c.ratio j i) := funext fun i => by
      rw [hy i, hy j, c.ratio_mul Algebraic2 P.left j j₀ i h h₀, _root_.mul_assoc]
    rw [c.value_residue_alg_hom P h]
    conv_lhs => rw [hyw]
    rw [aeval_def, ClosedSetHomogeneousCuts.eval_smul_of_isHomogeneous16 _ hq]
  rw [hrange]
  simp only [V, TopologicalSpace.Opens.mem_iSup, not_exists]
  constructor
  · intro H
    have hn := H j₀
    rw [← htop, preimage_basic_open_iff_is_unit_value h₀, isUnit_iff_ne_zero, not_not] at hn
    rw [hVal2 j₀ h₀, hn, mul_zero]
  · intro H j hj
    have hdj : ⊤ ≤ P.left ⁻¹ᵁ c.domain j := (htop _).2 (A.X.left.basicOpen_le _ hj)
    have hu := (preimage_basic_open_iff_is_unit_value hdj _).1 ((htop _).2 hj)
    have hyAux6 : y j ≠ 0 := by
      rw [hy j]
      exact mul_ne_zero hAux4.ne_zero ((c.mem_chart_iff_is_unit_ratio h₀ j).1 hdj).ne_zero
    rw [hVal2 j hdj] at H
    exact hu.ne_zero ((mul_eq_zero.1 H).resolve_left (pow_ne_zero _ hyAux6))

end ClosedLocusAndInclusionProperties

end AbelianSetting2
