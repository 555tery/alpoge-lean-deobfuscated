/- Reading edition
Shows that degree-zero homogeneous generators with no nonzero common zero in positive
dimension include a nonzero constant and hence generate the whole ring.
-/

module
public import P.Arithmetic.H.HomogeneousIdealEliminationStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.WeightedCopyFamily.HasJacobianPowerIdentity

open MvPolynomial

namespace DegreeZeroGeneratorIdealBound

theorem homogeneous_zero_eq_constant {σ K : Type} [Field K] {f : MvPolynomial σ K} (hf : f.IsHomogeneous 0) :
    f = C (f.coeff 0) :=
  (totalDegree_eq_zero_iff_eq_C).mp (Nat.le_zero.mp (hf.totalDegree_le))

end DegreeZeroGeneratorIdealBound

theorem degree_zero_generator_ideal_bound : DegreeZeroGeneratorIdealBound := by
  intro q N ι K _ _ _ f hf hz g _
  have hc : ∀ a, f a = C ((f a).coeff 0) := fun a => DegreeZeroGeneratorIdealBound.homogeneous_zero_eq_constant (hf a)
  obtain ⟨a, ha⟩ : ∃ a, (f a).coeff 0 ≠ 0 := by
    by_contra h
    push Not at h
    have h1 := hz (fun _ => 1) (fun a => by rw [hc a, h a]; simp)
    exact one_ne_zero (congrFun h1 0)
  have hu : IsUnit (f a) := by
    rw [hc a]
    exact ha.isUnit.map C
  have hmem : f a ∈ Ideal.span (Set.range f) := Ideal.subset_span (Set.mem_range_self a)
  rw [Ideal.eq_top_of_isUnit_mem _ hmem hu]
  exact Submodule.mem_top

end ArithmeticCore.WeightedCopyFamily.HasJacobianPowerIdentity
