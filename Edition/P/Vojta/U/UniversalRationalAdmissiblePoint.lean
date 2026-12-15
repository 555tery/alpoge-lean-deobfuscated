/- Reading edition
Constructs a rational point with empty coordinate and derivation families and proves its
admissibility whenever the height parameter dominates the prescribed growth value.
-/

module
public import P.Vojta.R.RationalExtensionAndRelationReductions

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Main7.SubstMap
open MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.Field

namespace ExistsUniversallyAdmissibleSpecialization

abbrev base_proof : IntermediateField ℚ ℚ := IntermediateField.adjoin ℚ (Set.range fun e : Empty => e.elim)

theorem rat_mem_adjoin (s : Set ℚ) (x : ℚ) : x ∈ IntermediateField.adjoin ℚ s := by
  simpa using (IntermediateField.adjoin ℚ s).algebraMap_mem x

theorem empty_transcendence_basis : IsTranscendenceBasis base_proof (Fin.elim0 : Fin 0 → ℚ) := by
  rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
  refine ⟨algebraicIndependent_empty_type, ⟨fun x => ?_⟩⟩
  have h := Subalgebra.algebraMap_mem (Algebra.adjoin base_proof (Set.range (Fin.elim0 : Fin 0 → ℚ)))
    (⟨x, rat_mem_adjoin _ x⟩ : base_proof)
  exact isAlgebraic_algebraMap (⟨x, h⟩ : Algebra.adjoin base_proof (Set.range (Fin.elim0 : Fin 0 → ℚ)))

theorem rat_top_finitely_generated : (⊤ : IntermediateField base_proof ℚ).FG := by
  refine ⟨∅, ?_⟩
  rw [Finset.coe_empty, IntermediateField.adjoin_empty, eq_comm, eq_bot_iff]
  intro x _
  exact (⊥ : IntermediateField base_proof ℚ).algebraMap_mem ⟨x, rat_mem_adjoin _ x⟩

abbrev rationalDerivationFrame : DerivationFrame where
  K := ℚ
  κ := base_proof
  finiteSet := ⟨∅, by
    show _ = IntermediateField.adjoin ℚ _
    rw [Finset.coe_empty, Set.range_eq_empty, IntermediateField.adjoin_empty]⟩
  fg := rat_top_finitely_generated
  s := 0
  T := Fin.elim0
  basis := empty_transcendence_basis
  D := Fin.elim0
  vertical := fun i => i.elim0
  dual := fun i => i.elim0

abbrev chart2 : GaussianRayAgreement where
  toDerivationFrame := rationalDerivationFrame
  γ := Empty
  ι := Empty
  c := fun e => e.elim
  w := fun e => e.elim
  m := 0
  j := Fin.elim0
  z := ⟨⊤, (⊤ : Subring ℚ).subtype⟩
  isLocal := fun f _ _ => Subring.mem_top f⁻¹
  mem := ⟨fun e => e.elim, fun e => e.elim, fun i => i.elim0⟩

theorem eq_zero_of_aeval_eq_zero_of_isEmpty {σ R : Type} [CommRing R] [Algebra R ℚ] [IsEmpty σ] (H : MvPolynomial σ R)
    (t : σ → ℚ) (hR : Function.Injective (algebraMap R ℚ)) (h : aeval t H = 0) : H = 0 := by
  rw [MvPolynomial.eq_C_of_isEmpty H] at h ⊢
  rw [aeval_C] at h
  rw [hR (h.trans (map_zero _).symm), map_zero]

theorem size (g : ℕ) : chart2.Size2 g where
  indep := algebraicIndependent_empty_type
  base := rfl
  top := by
    rw [eq_top_iff]
    intro x _
    exact rat_mem_adjoin _ x
  card_le := by simp
  size := ⟨fun e => e.elim, fun e => e.elim, fun i => i.elim0⟩

theorem not_exceptional_or_low_relation (e : ℕ) (r : ℝ) : ¬ chart2.ExceptionalOrSmallAuxPolynomial e r := by
  rintro (⟨H, hH, -, h⟩ | ⟨H, hH, -, -, h⟩)
  · exact hH (eq_zero_of_aeval_eq_zero_of_isEmpty (σ := Fin 0 ⊕ Fin 0) H _ (algebraMap ℤ ℚ).injective_int h)
  · exact hH (eq_zero_of_aeval_eq_zero_of_isEmpty (σ := Fin 0) H _ (algebraMap ℚ ℚ).injective h)

end ExistsUniversallyAdmissibleSpecialization

open ExistsUniversallyAdmissibleSpecialization in
theorem universal_admissible_point : ExistsUniversallyAdmissibleSpecialization :=
  ⟨chart2, fun _ g _ hIndexJ => ⟨size g, ⟨fun e => e.elim, fun i => i.elim0⟩, g, le_rfl, ⟨hIndexJ, fun e => e.elim⟩,
    not_exceptional_or_low_relation _ _⟩⟩

end ArithmeticCore.V.Main7.SubstMap
