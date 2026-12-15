/- Reading edition
Combines a quantitative polynomial estimate with filtered chart tree properties to obtain
a transfer estimate at scale J divided by m using nine growth jumps.
-/

module
public import P.Arithmetic.L.LatticePairFromFamilyStatement
public import P.Arithmetic.Q.QuantitativeReducedBasisFamilyConstruction
public import P.Arithmetic.R.ReducedBasisWeightFourMinimumBound
public import P.Arithmetic.E.ExponentialLowerBoundForReducedMinima
public import P.Arithmetic.C.ControlledLatticePairsFromReducedBases

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module StatementData Polynomial IntermediateField coordinateData.V FunctionFields
open ArithmeticCore.V.Vojta
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {Γ : ℕ → ℕ} {hT : ChartTreeHypotheses} {s : WeightedBasisSetup} {d b m : ℕ}

private theorem two_mul_le_shifted_cube {x y c : ℕ} (hx : x ≤ c) (hy : y ≤ c) : 2 * x * y ≤ (c + 2) ^ 3 := by
  nlinarith [Nat.mul_le_mul hx hy, Nat.zero_le c]

private theorem ReducedBasisFamily.transfer_of_size_and_cost_bounds (hΓ : IsWittGluingLogBound Γ) (hs : s.Admissible5)
    (hb : s.PolynomialSizeBound b) (hd : d ≤ b) {V : ReducedBasisFamily hT s d Unit} (hV : V.PolynomialSizeBound b) (hm : 0 < m)
    (hmb : m ≤ b) (hIndexJ : (jump2^[8] Γ b : ℕ) * (V.X ()).size ≤ V.J ())
    (hTotalBound2 : ((2 * V.transferCost * m : ℕ) : ℝ) * (V.X ()).size ≤ V.J ()) :
    (V.X ()).hasControlledLatticePair (V.J () / m) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  rw [div_eq_inv_mul]
  have hJ₀ : 0 ≤ V.J () := zero_le_one.trans ((V.X ()).one_le_size.trans (V.size_le ()))
  refine V.controlled_lattice_pair_of_bounds () (mul_nonneg (inv_nonneg.2 hm'.le) hJ₀) ((V.transferCost_discr_le_exp
      ()).trans (Real.exp_le_exp.2 ?_))
    (hV.lam_four_le_exp hΓ hs hb hd hm hmb hIndexJ) (hV.exp_neg_le_lam_fourfold_degree hΓ hs hb hd hm hmb hIndexJ)
  rw [← div_eq_inv_mul, le_div_iff₀ hm']
  push_cast at hTotalBound2
  linarith

theorem chart_transfer_of_nine_jumps {Γ : ℕ → ℕ} (hΓ : IsWittGluingLogBound Γ) (hT : ChartTreeHypotheses) :
    UniformDatumThreshold (jump2^[9] Γ) := by
  intro g d m b hg hm hgb hdb hmb X hX J e he hIndexJ
  have hG := hΓ.1
  set K := jump2^[8] Γ
  have hK : Good K := hG.jump_iterate_step_bounded 8
  have hsize : (0 : ℝ) ≤ X.size := zero_le_one.trans X.one_le_size
  have hJ₀ : X.size ≤ J := by
    have h1 : (1 : ℝ) ≤ (jump2^[9] Γ b : ℕ) := Nat.one_le_cast.2 ((hG.jump_iterate_step_bounded 9).lowerTail b).pos
    nlinarith
  refine X.lattice_pair_of_family_statement hG hg hgb hdb hX hJ₀ he fun s hs hsb V hV hVJBound hIndepAux3 => ?_
  set b₁ := jump2^[6] Γ b
  have hbLe2 : b ≤ b₁ := hG.le_iterated_jump_of_le 6 le_rfl
  obtain ⟨W, rfl, hW⟩ := hV.exists_reduced_basis_family hG hT hsb (hdb.trans hbLe2)
  set b₂ := jump2^[6] Γ b₁
  have hb₁₂ : b₁ ≤ b₂ := hG.le_iterated_jump_of_le 6 le_rfl
  have h₁ : b₁ ≤ K b := hG.le_jump_iterate_of_le_count (k := 6) (l := 8) le_rfl (by norm_num)
  have h₂ : b₂ ≤ K b₁ := hG.le_jump_iterate_of_le_count (k := 6) (l := 8) le_rfl (by norm_num)
  have hb₂ : b₂ ≤ K (K b) := h₂.trans (hK.1 h₁)
  have h₃ : K b₂ ≤ K^[3] b := by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one]
    exact hK.1 hb₂
  have hJumpBound : K b₂ ≤ jump2^[9] Γ b := by exact hG.le_next_jump_of_billion_iterates (k := 8) (n := 3) (by norm_num) h₃
  have hTotalBound2 : 2 * W.transferCost * m ≤ jump2^[9] Γ b := by
    have h2 : (b₂ + 2) ^ 3 ≤ K b₂ := (Nat.pow_le_pow_right (by omega) (by omega)).trans (hK.2 b₂)
    exact (two_mul_le_shifted_cube hW.transferCost (hmb.trans (hbLe2.trans hb₁₂))).trans (h2.trans hJumpBound)
  have hScale9 : ∀ n : ℕ, n ≤ jump2^[9] Γ b → (n : ℝ) * (W.X ()).size ≤ W.J () := fun n hn => by
    rw [hVJBound, hIndepAux3]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hn) hsize).trans hIndexJ
  have := ReducedBasisFamily.transfer_of_size_and_cost_bounds hΓ hs (hsb.mono hb₁₂) (hdb.trans (hbLe2.trans hb₁₂)) hW hm
    (hmb.trans (hbLe2.trans hb₁₂)) (hScale9 _ hJumpBound) (hScale9 _ hTotalBound2)
  rwa [hVJBound] at this

end ArithmeticCore.FrobeniusProjectiveFiltration
