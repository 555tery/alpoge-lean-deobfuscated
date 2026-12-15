/- Reading edition
Defines the exclusion of four-term estimates with exponent below three and derives an
estimate with exponent n choose two plus 1/(t + 1).
-/

module
public import P.Roth.U.UnitEquationAndIntegerRadicalReductions
public import P.Consequences.N.NTermAbcApplications

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField

def FourTermExponentLowerBound : Prop := ∀ κ C : ℝ, κ < 3 → ¬ ArithmeticResults.NTermAbcBound 4 κ C

theorem radical_estimate_of_explicit_constant {A : ℕ → ℕ → ℕ → ℕ} (hN : UniformZeroSumRadicalBound A) (hDataZ : PrimitiveIntegerHeightRadicalBounds)
    (h2 : PrimitivePairAndDiscriminantFacts) (n t : ℕ) (hn : 2 ≤ n) :
    ArithmeticResults.NTermAbcBound (n + 1) ((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) (Real.exp (A n 1 t)) := by
  intro a hsum hgcd hCond i
  have hANe : ∀ j, a j ≠ 0 := by
    intro j hj
    have := hCond {j} (Finset.singleton_nonempty j) (by
      intro h; have := congrArg Finset.card h; simp at this <;> omega)
    simp [hj] at this
  obtain ⟨hH, hU, hR, hle⟩ := hDataZ n a hgcd hANe
  have hSumCast : ∑ j, (a j : ℚ) = 0 := by exact_mod_cast hsum
  have hNondeg : NoVanishingSubsum (fun j => (a j : ℚ)) := by
    intro I hI hIProp h
    apply hCond I hI hIProp
    simp only at h
    exact_mod_cast h
  have key := hN n 1 t hn ℚ (Module.finrank_self ℚ) (fun j => (a j : ℚ)) hSumCast hNondeg
  rw [hH, h2.2] at key
  have hProdNatAbs : StatementData.abcRadical ((∏ j, a j).natAbs) = primeRadical (∏ j, (a j).natAbs) := by
    have : (∏ j, a j).natAbs = ∏ j, (a j).natAbs := map_prod Int.natAbsHom a Finset.univ
    rw [this]; rfl
  rw [hProdNatAbs]
  have hr0 : (0 : ℝ) < primeRadical (∏ j, (a j).natAbs) := by linarith
  have hChooseNonneg : (0 : ℝ) ≤ (n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1) := by positivity
  have hai : (1 : ℝ) ≤ |(a i : ℝ)| := by exact_mod_cast Int.one_le_abs (hANe i)
  have hsup : 0 < intSupNorm a := lt_of_lt_of_le (by linarith) (hle i)
  have hU' := mul_le_mul_of_nonneg_left hU hChooseNonneg
  calc |(a i : ℝ)| ≤ intSupNorm a := hle i
    _ = Real.exp (Real.log (intSupNorm a)) := (Real.exp_log hsup).symm
    _ ≤ Real.exp ((A n 1 t : ℝ) + ((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) *
          Real.log (primeRadical (∏ j, (a j).natAbs) : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp (A n 1 t) * (primeRadical (∏ j, (a j).natAbs) : ℝ) ^ ((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) := by
          rw [Real.exp_add, Real.rpow_def_of_pos hr0, mul_comm (Real.log _)]

end ArithmeticCore.Roth2.Subspace2
