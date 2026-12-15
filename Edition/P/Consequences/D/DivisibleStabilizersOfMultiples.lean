/- Reading edition
Shows that a divisible subgroup stabilizing the specialisations of a point also stabilizes
those of every positive integer multiple.
-/

module
public import P.Consequences.S.SpecialisationLocusInterface

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.UniformArithmeticBoundsReduction
open Pointwise

theorem le_stabilizer_nsmul_of_divisible (S : ProductCompatibility) {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K]
    [IsScalarTower S.k S.E K] {P : S.G.RationalPoint2 K} {H : AddSubgroup (S.G.RationalPoint2 S.E)} (hH :
        H ≤ S.specialisationStabilizer P)
    (hDivEq2 : isDivisibleSubgroup H) {R : ℕ} (hR : R ≠ 0) : H ≤ S.specialisationStabilizer (R • P) := by
  obtain ⟨K₀, P₀, hgen, rfl⟩ := S.exists_generating_model P
  intro s hs
  obtain ⟨s', hLiftMem8, rfl⟩ := hDivEq2 R hR s hs
  have hStabilizerMem : s' ∈ S.specialisationStabilizer P₀ := by
    have h := hH hLiftMem8
    rwa [ProductCompatibility.specialisationStabilizer, S.locus_map_eq] at h
  obtain ⟨τ, hτ⟩ := ProductCompatibility.Generates2.exists_stabilizer_galois_action S hgen
  have key : S.G.map S.homogeneous ((τ (.ofAdd ⟨s', hStabilizerMem⟩) : K₀ →ₐ[S.E] K₀).restrictScalars S.k) (R • P₀) =
      R • P₀ + S.const K₀ (R • s') := by
    rw [map_nsmul, hτ, nsmul_add, map_nsmul]
  rw [ProductCompatibility.specialisationStabilizer, AddAction.mem_stabilizer_iff, ← map_nsmul, S.locus_map_eq,
    ← ProductCompatibility.TranslationStabilizer.specialisations_add_const, ← key, S.locus_map_eq]

end ArithmeticResults.LogCotangent2.UniformArithmeticBoundsReduction
