/- Reading edition
Uses the Eisenstein series coefficient formula and the fourth Bernoulli number to prove
that every q-coefficient of E4 is integral.
-/

module
public import P.AdditionalResults.B.BoundedPoleQExpansionPredicates

@[expose] public section

namespace ModularForm

open UpperHalfPlane Function.Periodic
open scoped MatrixGroups

theorem eisenstein_four_q_coeff_integral (n : ℕ) : ∃ z : ℤ, (qExpansion 1 E₄).coeff n = z := by
  rw [EisensteinSeries.E_qExpansion_coeff _ ⟨2, rfl⟩, show bernoulli 4 = -1 / 30 by decide +kernel]
  split_ifs
  · exact ⟨1, by simp⟩
  · exact ⟨240 * (ArithmeticFunction.sigma 3 n : ℤ), by push_cast; norm_num⟩

end ModularForm
