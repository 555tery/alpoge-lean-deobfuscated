/- Reading edition
Uses atlas coordinates to establish finite generation of the function field and, under the
derivation hypothesis, identifies the atlas tuple as a transcendence basis.
-/

module
public import P.Arithmetic.A.ArithmeticReductionStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.Complete2.BigByReduction
open ArithmeticCore.Complete2 ArithmeticCore.Complete2.Variety2 ArithmeticCore.V Module

variable {k : Type} [Field k] {V : Variety2 k}

variable [NumberField k]

theorem atlas_is_transcendence_basis (hD : DualBasisAndAlgebraicRelations) {q s : ℕ} (𝒜 : V.Atlas2 q s) : IsTranscendenceBasis k 𝒜.τ := by
  have h1 : AlgebraicIndependent ℚ 𝒜.τ := 𝒜.independent
  have hQ : IsTranscendenceBasis ℚ 𝒜.τ := by
    refine h1.isTranscendenceBasis_iff_isAlgebraic.mpr ⟨fun f => ?_⟩
    by_contra hf
    have hind := (h1.option_iff_transcendental f).mpr hf
    obtain ⟨H, hHNonneg, -, hH⟩ := ((hD k V 𝒜.τ h1).1 f).choose_spec
    apply hHNonneg
    apply MvPolynomial.map_injective (algebraMap ℤ ℚ) (RingHom.injective_int _)
    rw [map_zero]
    apply hind
    rw [map_zero, MvPolynomial.aeval_map_algebraMap]
    exact hH
  exact (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ k).mp hQ

theorem function_field_fg_of_atlas {q s : ℕ} (𝒜 : V.Atlas2 q s) : (⊤ : IntermediateField k V.K).FG := by
  have hle : IntermediateField.adjoin ℚ (Set.range (𝒜.t 0)) ≤
      (IntermediateField.adjoin k (Set.range (𝒜.t 0))).restrictScalars ℚ :=
    IntermediateField.adjoin_le_iff.mpr (IntermediateField.subset_adjoin k _)
  have htop : IntermediateField.adjoin k (Set.range (𝒜.t 0)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ IntermediateField.adjoin ℚ (Set.range (𝒜.t 0)) := by
      rw [show IntermediateField.adjoin ℚ (Set.range (𝒜.t 0)) = ⊤ from 𝒜.adjoinTop]
      trivial
    exact hle hx
  exact IntermediateField.fg_def.mpr ⟨_, Set.finite_range _, htop⟩

end ArithmeticCore.Complete2.BigByReduction
