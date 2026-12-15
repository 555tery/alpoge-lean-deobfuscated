/- Reading edition
Bounds the distance between a reduced generic fiber and a finite field interpolation by
the sum of the input distances plus one for most good primes.
-/

import P.Arithmetic.L.LevelInductionApproximationFrameworkPart2
import P.PrimeCoordinates.G.GenericFiberDegreeAndPrimeAvoidance
import P.PrimeCoordinates.S.ShiftedStepInterpolationDefect

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.PrimeLifting
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone
open AuxiliaryTheory.PrimeCoordinates.LevelStepLifting (branchSpace chartData mem_of_unipotent nodeIntegralSupportData)
open ArithmeticCore.Scales (logT)

theorem reduction_distance : combinationReductionEstimate := by
  intro _ A d C s _ _ k z R Q hf hz hA hValid hQ hk hR hRAux hD
  haveI : Scales.Control (2 : ℝ) := ⟨(by norm_num : (2 : ℝ) ≤ ((10 : ℕ) : ℝ)).trans
      (Scales.Control.le (x := ((10 : ℕ) : ℝ)))⟩
  have h₀ : (10 : ℕ) ≤ 10 := le_rfl
  have hdvd := Scales.eventually_scale_iff.1 (Scales.eventually_not_dvd_of_exp_bound h₀ 2) s hValid
  obtain ⟨_, _, _, anti⟩ := Scales.eventually_scale_iff.1 Scales.eventually_invPowers_pos_antitone s hValid
  obtain ⟨ht, hScaleAux, hScalePos⟩ := Scales.eventually_scale_iff.1 Scales.eventually_scale_pos s hValid
  have hl : 2 ≤ s.lam := ht.trans hScaleAux
  have degree2 : ((nodeIntegralSupportData z R hf hz).degree2 : ℝ) ≤ s.lam * s.lam ^ 2 := by
    have : (nodeIntegralSupportData z R hf hz).degree2 = k * R := by simp [LocalModels.Data2.degree2, nodeIntegralSupportData, chartData]
    rw [this, Nat.cast_mul]
    gcongr
  have hEventuallyAtScale := Scales.eventually_scale_iff.1 (Scales.reduction_genericFiber_close hA h₀ 5
      (Scales.affineLineGrading (by intro _ _; omega))) s hValid
    (nodeIntegralSupportData z R hf hz) (degree2.trans (by rw [← pow_succ']; gcongr <;> linarith))
    ((Real.log_le_self (by positivity)).trans ?_) hD
  · refine (hEventuallyAtScale.conj2 (hdvd k Q hQ hk hRAux)).mono
        (by linarith [anti (show 1 ≤ 5 by norm_num)]) fun p hp x => ?_
    have hkp : k ≤ p.1 := by
      have : s.J ≤ s.J ^ 10 := le_self_pow₀ (by linarith) (by omega)
      exact_mod_cast hk.trans (hScalePos.trans (this.trans p.2.1))
    have hc := LevelStepLifting.nodeIndex_cast_injective (AlgebraicClosure (ZMod p.1)) p.1 hkp
    let D := chartData (M := (A.res p.1).M) hc (fun v => A.restrictValue p.1 (z v)) R
      fun v => ArithmeticModel.bounded_by_reduce _ (hz v)
    have off : D.IsAdapted ((Q : ℤ), (1 : ℤ)) := mem_of_unipotent D (fun _ => rfl) fun v h =>
      hp.2 v ((CharP.intCast_eq_zero_iff _ _ _).1 h)
    have h₁ := hp.1 D ⟨fun _ => rfl, fun _ => rfl, rfl⟩ (Q, 1) off
    have e : D.eval2 ((Q : ℤ), (1 : ℤ)) = hDataZ p.1 (branchSpace k) D.z Q := by
      rw [eval_int_eq_generic_fiber p.1 hc (A.res p.1).mass D (fun v => LevelStepLifting.cast_matrix_eq_node_chart _ v),
          ← D.supportFiltration_eval_of_adapted off,
          Int.cast_one]
    have h₂ := dist_eval_int_le_sum p.1 hc D.z x Q
    have h₃ : s.invLambdaPow 5 ≤ 1 := by simpa [Sc.invLambdaPow] using anti (Nat.zero_le 5)
    rw [e] at h₁
    exact (dist_triangle _ _ _).trans ((add_le_add (h₁.trans h₃) h₂).trans_eq (add_comm _ _))
  · calc 2 * ((nodeIntegralSupportData z R hf hz).H : ℝ) * (nodeIntegralSupportData z R hf hz).degree2 ≤
          s.lam * s.lam * (s.lam * s.lam ^ 2) := by
          gcongr
          exact hk
      _ = s.lam ^ 5 := by ring
