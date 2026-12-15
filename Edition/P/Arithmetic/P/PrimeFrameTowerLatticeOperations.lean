/- Reading edition
Combines distance inequalities for joins and meets with a degree error estimate to
establish closure properties of prime frame approximation bounds.
-/

import P.Arithmetic.I.InfiniteDepthScalingReductionDependencies
import P.Arithmetic.V.ValueContextPowerAndErrorArithmetic
import P.Auxiliary.P.PrimeLocalShiftedRelationBounds

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.InfiniteDepthScaling
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.E.DegreeCompatible ArithmeticCore.E.IsAdmissibleZeta

private theorem dist_sup_le_add {L : Type*} [Lattice L] [ValuedLattice L] (a a' b b' : L) :
    ValuedLattice.dist2 (a ⊔ a') (b ⊔ b') ≤ ValuedLattice.dist2 a b + ValuedLattice.dist2 a' b' := by
  have right := ValuedLattice.valDist_sup_le a' b' b
  rw [sup_comm a', sup_comm b'] at right
  linarith [ValuedLattice.valDist_triangle (a ⊔ a') (b ⊔ a') (b ⊔ b'), ValuedLattice.valDist_sup_le a b a']

private theorem dist_inf_le_add {L : Type*} [Lattice L] [ValuedLattice L] (a a' b b' : L) :
    ValuedLattice.dist2 (a ⊓ a') (b ⊓ b') ≤ ValuedLattice.dist2 a b + ValuedLattice.dist2 a' b' := by
  have right := ValuedLattice.valDist_inf_le a' b' b
  rw [inf_comm a', inf_comm b'] at right
  linarith [ValuedLattice.valDist_triangle (a ⊓ a') (b ⊓ a') (b ⊓ b'), ValuedLattice.valDist_inf_le a b a']

private theorem count_mul_D0_div_le_mu {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {K : ValueContext d n} (hK : K.Admissible6) {c c' : ℕ}
    (hcc : c + c' ≤ K.Q ^ 9) : 2 * (((c : ℝ) + c') * K.D₀) / (1 / (K.Q : ℝ) ^ 60) ≤ K.μ := by
  have hSumLeQPow : (c : ℝ) + c' ≤ (K.Q : ℝ) ^ 9 := by exact_mod_cast hcc
  have hD := hK.d_zero_pos
  have hμ := hK.mu_nonneg
  have hq := hK.prime_pow_real_pos 60
  have hPowLe := hK.hundred_mul_q_pow_le_of_lt_real (i := 9) (j := 20) (by norm_num)
  have hPowNineLe := (hK.prime_pow_real_pos 9).le
  have e1 : K.S.η * K.μ ≤ K.μ / (K.Q : ℝ) ^ 60 := by
    rw [div_eq_mul_one_div, mul_comm K.μ]
    exact mul_le_mul_of_nonneg_right hK.tr.2 hμ
  have e2 : (K.Q : ℝ) ^ 20 * K.D₀ * (K.Q : ℝ) ^ 60 ≤ K.μ := (le_div_iff₀ hq).1 (hK.levelBounds3.2.2.trans e1)
  have hTwoMulLe : 2 * (((c : ℝ) + c') * K.D₀) ≤ (K.Q : ℝ) ^ 20 * K.D₀ := by
    calc 2 * (((c : ℝ) + c') * K.D₀) = (2 * ((c : ℝ) + c')) * K.D₀ := by ring
      _ ≤ (K.Q : ℝ) ^ 20 * K.D₀ := mul_le_mul_of_nonneg_right (by linarith) hD.le
  rw [div_div_eq_mul_div, div_one]
  exact (mul_le_mul_of_nonneg_right hTwoMulLe hq.le).trans e2

theorem intersectionBound_holds : IntersectionBoundReduction := by
  intro hMain A d n ι _ _ K dep τ a hK _ T T' U U' ϱ hRhoProp c c' hT
  obtain ⟨-, -, -, -, -, -, -, mono, both, -, -, -, hMonotoneAux, -⟩ := hMain.isWellFormed
  obtain ⟨-, -, hI, -, -, -, -, hR, -⟩ := hMain.steps
  obtain ⟨wLift, hTAux, hMeas⟩ := hT
  have hD := hK.d_zero_pos
  have hμ := hK.mu_nonneg
  refine ⟨fun hT2 hc => ?_, fun hT' hcc => ?_⟩
  · have hc' : (c : ℝ) ≤ c' := by exact_mod_cast hc
    refine ⟨wLift, hTAux.trans (mul_le_mul_of_nonneg_right hc' hD.le),
      mono K.S _ _ _ _ hMeas (mul_le_mul_of_nonneg_right hc' hμ) fun P _ hP => ⟨hP.1, fun E hE => (hP.2 E hE).trans hT2⟩⟩
  obtain ⟨hSub, hTAux2, hBoxLe⟩ := hT'
  obtain ⟨-, hi, hsup, hinf⟩ := hI A d T T' wLift hSub
  have hsum : ∀ s : Finset Nat.Primes, ∑ P ∈ s, A.localJoinDefect P T T' * Real.log (P : ℕ) ≤ ((c : ℝ) + c') * K.D₀ := by
    intro s
    have le := (AuxiliaryTheory.LocalRelations.summable_log_mul_join_defect d wLift hSub).sum_le_tsum s
      fun P _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
    unfold Preliminaries.globalJoinDefect at hi
    calc ∑ P ∈ s, A.localJoinDefect P T T' * Real.log (P : ℕ) = ∑ P ∈ s, Real.log (P : ℕ) * A.localJoinDefect P T T' :=
          Finset.sum_congr rfl fun _ _ => mul_comm _ _
      _ ≤ 4 - d.deg T - d.deg T' := le.trans hi
      _ ≤ ((c : ℝ) + c') * K.D₀ := by linarith
  have hCountBound := hMonotoneAux K.S (fun P => A.localJoinDefect P T T') (((c : ℝ) + c') * K.D₀) (1 / (K.Q : ℝ) ^ 60)
    (fun _ => ENNReal.toReal_nonneg) (by have := hK.prime_pow_real_pos 60; positivity) hsum
  have hBoth := both K.S _ _ _ _ (both K.S _ _ _ _ hMeas hBoxLe) hCountBound
  have hEstimate := count_mul_D0_div_le_mu hK hcc
  have count : (c : ℝ) * K.μ + c' * K.μ + 2 * (((c : ℝ) + c') * K.D₀) / (1 / (K.Q : ℝ) ^ 60) ≤
      ((c + c' + 1 : ℕ) : ℝ) * K.μ := by
    push_cast; linarith
  refine ⟨⟨ArithmeticModel.generated_sup wLift hSub, ?_, mono K.S _ _ _ _ hBoth count fun P _ hP => ⟨hP.1.1.1, fun E hE => ?_⟩⟩,
    ⟨ArithmeticModel.generated_inf wLift hSub, ?_, mono K.S _ _ _ _ hBoth count fun P _ hP => ⟨hP.1.1.1, fun E hE => ?_⟩⟩⟩
  · push_cast; linarith
  · have r := (hR A d P T T' wLift hSub).1
    have s := dist_sup_le_add (A.red P T) (A.red P T') (U P E) (U' P E)
    linarith [ValuedLattice.valDist_triangle (A.red P (T ⊔ T')) (A.red P T ⊔ A.red P T') (U P E ⊔ U' P E),
      hP.1.1.2 E hE, hP.1.2.2 E hE, hP.2]
  · push_cast; linarith
  · have r := (hR A d P T T' wLift hSub).2
    have s := dist_inf_le_add (A.red P T) (A.red P T') (U P E) (U' P E)
    linarith [ValuedLattice.valDist_triangle (A.red P (T ⊓ T')) (A.red P T ⊓ A.red P T') (U P E ⊓ U' P E),
      hP.1.1.2 E hE, hP.1.2.2 E hE, hP.2]

end ArithmeticCore.E.InfiniteDepthScaling
