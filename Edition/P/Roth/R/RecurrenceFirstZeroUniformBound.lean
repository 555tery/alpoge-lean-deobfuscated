/- Reading edition
Shows integer recurrences with bounded coefficients and initial values form a finite
family, so the index of the first zero admits a uniform bound depending only on length and
size.
-/

module
public import P.Roth.S.SkolemProblemSpecifications

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2

private theorem bounded_coeff_pairs_finite (N M : ℕ) :
    {p : (Fin N → ℤ) × (Fin N → ℤ) | (∀ i, |p.1 i| ≤ M) ∧ ∀ i, |p.2 i| ≤ M}.Finite := by
  have hI : (Set.pi Set.univ fun _ : Fin N => Set.Icc (-(M : ℤ)) M).Finite :=
    Set.Finite.pi fun _ => Set.finite_Icc _ _
  refine (hI.prod hI).subset ?_
  rintro ⟨c, u⟩ ⟨hc, hu⟩
  exact ⟨fun i _ => abs_le.mp (hc i), fun i _ => abs_le.mp (hu i)⟩

open Classical in
private def firstZeroIndex (N : ℕ) (p : (Fin N → ℤ) × (Fin N → ℤ)) : ℕ :=
  if h : ∃ k, reverseStateRecurrenceTerm N p.1 p.2 k = 0 then Nat.find h else 0

private def maxFirstZeroIndex (N M : ℕ) : ℕ :=
  Classical.choose ((bounded_coeff_pairs_finite N M).image (firstZeroIndex N)).bddAbove

private theorem first_zero_index_le_max (N M : ℕ) (c u0 : Fin N → ℤ)
    (hc : ∀ i, |c i| ≤ M) (hu : ∀ i, |u0 i| ≤ M) :
    firstZeroIndex N (c, u0) ≤ maxFirstZeroIndex N M :=
  Classical.choose_spec ((bounded_coeff_pairs_finite N M).image (firstZeroIndex N)).bddAbove
    ⟨(c, u0), ⟨hc, hu⟩, rfl⟩

theorem exists_uniform_first_zero_bound : ExistsSkolemBound := by
  refine ⟨maxFirstZeroIndex, fun N M c u0 hc hu h => ⟨firstZeroIndex N (c, u0), ?_, ?_⟩⟩
  · exact first_zero_index_le_max N M c u0 hc hu
  · simp only [firstZeroIndex, h, ↓reduceDIte]
    exact Nat.find_spec h

end ArithmeticCore.Roth2.Subspace2
