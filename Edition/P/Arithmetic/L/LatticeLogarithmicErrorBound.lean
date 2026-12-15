/- Reading edition
Combines lattice fixedness and Lipschitz estimates with the quadratic upper bound cR
log(2R) ≤ 2cR².
-/

import P.Arithmetic.I.InfiniteDepthScalingReductionDependencies
import P.Arithmetic.V.ValueContextPowerAndErrorArithmetic

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.InfiniteDepthScaling
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.E.DegreeCompatible ArithmeticCore.E.IsAdmissibleZeta

theorem mul_log_le_sq {c : ℝ} (hc : 0 ≤ c) {R : ℕ} (hR : 1 ≤ R) :
    c * R * Real.log (2 * R) ≤ 2 * c * (R : ℝ) ^ 2 := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hLogTwoRLe : Real.log (2 * R) ≤ 2 * R := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * R)
    linarith
  have hcR : 0 ≤ c * R := mul_nonneg hc (by positivity)
  calc c * R * Real.log (2 * R) ≤ c * R * (2 * R) := mul_le_mul_of_nonneg_left hLogTwoRLe hcR
    _ = 2 * c * (R : ℝ) ^ 2 := by ring

theorem latticeLipschitz_holds : LatticeLipschitzReduction := by
  intro hBase lattice A d n ι _ _ K dep τ hK hS R q m hG
  obtain ⟨-, hfix, hlip⟩ := lattice K dep τ hK hS R q m hG
  have hvol : (A.pl q).volume3 (R.point2 q m) = 0 := ((A.pl q).center_properties _ 0).2.1
  have t1 := hBase.exact.t1
  have t2 := hBase.exact.t2
  have hEstimate13 := hBase.exact.hEstimate13
  refine ⟨?_, ?_, ?_⟩
  · intro y z hy hz
    have h := (hEstimate13 A d q (R.point2 q m) hvol).2 K.S.c₀ y z K.S.depth5 K.S.hA.box K.S.one_le hy.1 hz.1 hy.2.1 hz.2.1
    have hm := mul_log_le_sq K.S.hA.nonneg K.S.one_le
    have hKBound := hK.sizeLogCost
    linarith
  · intro g y hg hy
    obtain ⟨J', hdisj, hJPrimeSpec⟩ := hg
    have hFixInl : renameFamily2 g (R.Z ∘ Sum.inl) = R.Z ∘ Sum.inl :=
      funext fun x => PrimeCoordinates.Renaming.rename_eq_of_disjoint hJPrimeSpec hdisj.symm (R.hBasis16 x)
    have hRelInl : IsAdapted (renameFamily2 g (R.Z ∘ Sum.inl)) (R.Z ∘ Sum.inl) K.π := by
      rw [hFixInl]
      have h0 : IsAdapted (R.Z ∘ Sum.inl) (R.Z ∘ Sum.inl) 0 := by simp [IsAdapted, PrimeCoordinates.prob]
      exact h0.trans hK.piBound2.1.le
    have hd := hfix g hRelInl
    have e1 := (t1 A d q g (g⁻¹ • R.point2 q m)).2.2.1 y hy.1
    rw [smul_inv_smul] at e1
    have e2 := (t2 A d q (g⁻¹ • R.point2 q m) (R.point2 q m) ((A.height_smul_origin_fixed q g⁻¹ _).1.trans hvol) hvol).2.1 y
    have hdist : dist (g⁻¹ • R.point2 q m) (R.point2 q m) = dist (g • R.point2 q m) (R.point2 q m) := by
      rw [← dist_smul g, smul_inv_smul, dist_comm]
    have hLogQNonneg : 0 ≤ Real.log ((q : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
    have hn : 0 ≤ norm2 y.center2 := dist_nonneg
    have hKValNonneg : 0 ≤ K.invLogPow 60 := (hK.errorBound_pos 60).le
    have hThreeMLogQLeJ : 3 * (m * Real.log ((q : ℕ) : ℝ)) ≤ K.J := by
      have h13 : (100 : ℝ) ≤ (K.Q : ℝ) ^ 13 := by simpa using hK.hundred_mul_q_pow_le_of_lt_real (i := 0) (j := 13) (by norm_num)
      have hL := hK.q_pow_thirteen_mul_l_eq_j
      have hLp := hK.l_pos
      have hThreeKLLe : 3 * K.L ≤ (K.Q : ℝ) ^ 13 * K.L := mul_le_mul_of_nonneg_right (by linarith) hLp.le
      linarith [hG.hi, hK.xs2.1]
    have hLogQDistLe : Real.log ((q : ℕ) : ℝ) * (norm2 y.center2 * dist (g⁻¹ • R.point2 q m) (R.point2 q m)) ≤
        K.invLogPow 60 * K.J * norm2 y.center2 := by
      rw [hdist]
      calc Real.log ((q : ℕ) : ℝ) * (norm2 y.center2 * dist (g • R.point2 q m) (R.point2 q m))
          ≤ Real.log ((q : ℕ) : ℝ) * (norm2 y.center2 * (m * (3 * K.invLogPow 60))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd hn) hLogQNonneg
        _ = K.invLogPow 60 * norm2 y.center2 * (3 * (m * Real.log ((q : ℕ) : ℝ))) := by ring
        _ ≤ K.invLogPow 60 * norm2 y.center2 * K.J := mul_le_mul_of_nonneg_left hThreeMLogQLeJ (mul_nonneg hKValNonneg hn)
        _ = K.invLogPow 60 * K.J * norm2 y.center2 := by ring
    have hSmulEq : g • y = A.toEquivariantModel.modularAction g y := rfl
    rw [hSmulEq, e1]
    have := (abs_le.1 e2).2
    linarith
  · intro y hy
    have h4 := (t2 A d q (R.point2 q m) (R.point2 q m) hvol hvol).2.2.2.1 y hy.1
    have hn : 0 ≤ norm2 y.center2 := dist_nonneg
    calc -localFiltrationValue d q (R.point2 q m) y ≤ Real.log ((q : ℕ) : ℝ) * dist (R.point2 q m) ImportedChain.o * norm2 y.center2 := h4
      _ ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J * norm2 y.center2 := mul_le_mul_of_nonneg_right hlip hn

end ArithmeticCore.E.InfiniteDepthScaling
