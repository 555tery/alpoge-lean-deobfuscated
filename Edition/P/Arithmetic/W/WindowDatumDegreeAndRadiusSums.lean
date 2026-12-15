/- Reading edition
Shows that the summed degrees and total radius of a window datum equal k times the
original degree and radius, respectively, and derives a further estimate.
-/

import P.Arithmetic.W.WindowWeightEstimateDependencies
import P.Arithmetic.L.LimitEstimatesAndPrimeSelection

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.WindowWeightTheory.isWindowWeight.DegreeEstimate
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.E ArithmeticCore.E.DegreeCompatible ArithmeticCore.E.WindowWeightTheory

theorem sum_degree_eq_card_mul_degree {A : ArithmeticModel} (d : DegreeTheory A) {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → IntegerObservable}
    {α γ : σ}
    {y : A.M.F} {ρ k H : ℕ} {N : Fin k → ℤ} {π' : ℝ} (F : Datum3 Z α γ y ρ k N H π') :
    ∑ v, d.D (F.E.z v) = k * d.D y := by
  have h : ∀ v, d.D (F.E.z v) = d.D y := by
    intro v
    have e := d.D_modularAction (F.g v)⁻¹ (F.E.fin v)
    rw [F.component2 v] at e ⊢
    have back : A.toEquivariantModel.modularAction (F.g v)⁻¹ (F.g v • y) = y := inv_smul_smul (F.g v) y
    rw [back] at e
    exact e.symm
  simp [h]

theorem total_radius_eq_card_mul_radius {A : ArithmeticModel} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → IntegerObservable} {α γ : σ}
    {y : A.M.F} {ρ k H : ℕ} {N : Fin k → ℤ} {π' : ℝ} (F : Datum3 Z α γ y ρ k N H π') :
    (F.E.degree2 : ℝ) = k * ρ := by
  show ((∑ v, F.E.R v : ℕ) : ℝ) = _
  simp [F.range]

theorem degree_estimate_of_adaptedness : ReductionEstimateOfFiberBounds := by
  intro _hV hW hEstimates5 hReductionAux9 hFinKaehler
  obtain ⟨-, -, -, -, -, -, -, -, -, most_primes_finset_forall, -, -, most_primes_of_log_weighted_bound, most_primes_unit_criterion, -⟩ := hW
  intro A σ _ _ Z α γ y ρ k H N π' F d n S s T hData hH hT
  obtain ⟨-, hDenNeZero, hDenBound⟩ := hData
  obtain ⟨reductionDefect, hReduction, hReductionBound, hHeightGap⟩ := S.hA.goodReduction F.E
  have hRadius : (F.E.degree2 : ℝ) = k * ρ := total_radius_eq_card_mul_radius F
  have hsum : ∀ t : Finset Nat.Primes, ∑ P ∈ t, reductionDefect P * Real.log (P : ℕ) ≤
      2 * ((k : ℝ) * ρ) * F.UpperStack S := by
    intro t
    refine (hReductionBound t).trans (le_of_eq ?_)
    rw [hRadius, sum_degree_eq_card_mul_degree d F, F.H_eq_map_weight]
    unfold Datum3.UpperStack
    ring
  have m1 := most_primes_of_log_weighted_bound S reductionDefect (2 * ((k : ℝ) * ρ) * F.UpperStack S) S.η hReduction S.inv_sq_pos hsum
  have hM : ((max s.1.natAbs s.2.natAbs : ℕ) : ℝ) = Real.exp (ht s) := by
    unfold ht
    rw [Real.exp_log]
    exact Nat.cast_pos.2 (lt_of_lt_of_le (Int.natAbs_pos.2 hDenNeZero) (le_max_right _ _))
  have habs : ∀ x : ℤ, x.natAbs ≤ max s.1.natAbs s.2.natAbs → |(x : ℝ)| ≤ Real.exp (ht s) := by
    intro x hx
    have c : ((x.natAbs : ℕ) : ℝ) ≤ ((max s.1.natAbs s.2.natAbs : ℕ) : ℝ) := Nat.cast_le.2 hx
    rw [Nat.cast_natAbs] at c
    rw [← hM, ← Int.cast_abs]
    exact c
  have hLogSuccNonneg : 0 ≤ Real.log ((H : ℝ) + 1) :=
      Real.log_nonneg (by linarith [(Nat.cast_nonneg H : (0 : ℝ) ≤ H)])
  have e1 := habs s.1 (le_max_left _ _)
  have e2 := habs s.2 (le_max_right _ _)
  have hb2 : |(s.2 : ℝ)| ≤ Real.exp T := e2.trans (Real.exp_le_exp.2 (by linarith))
  have hbv : ∀ v, |((s.1 - N v * s.2 : ℤ) : ℝ)| ≤ Real.exp T := by
    intro v
    have hAbsNvLe : |((N v : ℤ) : ℝ)| ≤ H := by
      rw [← Int.cast_abs]
      exact_mod_cast F.le v
    have hm : |((N v : ℤ) : ℝ) * s.2| ≤ H * Real.exp (ht s) := by
      rw [abs_mul]
      exact mul_le_mul hAbsNvLe e2 (abs_nonneg _) (Nat.cast_nonneg _)
    have hsub : |((s.1 - N v * s.2 : ℤ) : ℝ)| ≤ Real.exp (ht s) + H * Real.exp (ht s) := by
      push_cast
      have a1 := le_abs_self (s.1 : ℝ)
      have a2 := neg_abs_le (s.1 : ℝ)
      have a3 := le_abs_self (((N v : ℤ) : ℝ) * s.2)
      have hNegAbsMulLe := neg_abs_le (((N v : ℤ) : ℝ) * s.2)
      exact abs_le.2 ⟨by linarith, by linarith⟩
    calc |((s.1 - N v * s.2 : ℤ) : ℝ)| ≤ Real.exp (ht s) + H * Real.exp (ht s) := hsub
      _ = Real.exp (Real.log ((H : ℝ) + 1) + ht s) := by
        rw [Real.exp_add, Real.exp_log (by positivity)]
        ring
      _ ≤ Real.exp T := Real.exp_le_exp.2 (by linarith)
  have hMostPrimesDenUnit := most_primes_unit_criterion S s.2 T hDenNeZero (by push_cast; exact hb2)
  have hMostPrimesAllIndices := most_primes_finset_forall S (Finset.univ : Finset (Fin k)) (2 * T)
    (fun v P => ¬ ((P : ℕ) : ℤ) ∣ (s.1 - N v * s.2) ∧
        IsUnit ((s.1 - N v * s.2 : ℤ) : ZMod ((P : ℕ) ^ n)))
    (fun v _ => most_primes_unit_criterion S (s.1 - N v * s.2) T (sub_ne_zero.2 (hDenBound v))
        (by push_cast at hbv ⊢; exact hbv v))
  obtain ⟨defectExceptions, c1, h1⟩ := m1
  obtain ⟨unitExceptions, c2, h2⟩ := hMostPrimesDenUnit
  obtain ⟨indexExceptions, hIndexExceptionsCard, h3⟩ := hMostPrimesAllIndices
  refine ⟨defectExceptions ∪ unitExceptions ∪ indexExceptions, ?_, ?_⟩
  · have u1 := Finset.card_union_le (defectExceptions ∪ unitExceptions) indexExceptions
    have hCardUnionLe := Finset.card_union_le defectExceptions unitExceptions
    have hc : ((defectExceptions ∪ unitExceptions ∪ indexExceptions).card : ℝ) ≤ defectExceptions.card + unitExceptions.card + indexExceptions.card := by
      have : (defectExceptions ∪ unitExceptions ∪ indexExceptions).card ≤ defectExceptions.card + unitExceptions.card + indexExceptions.card := by omega
      exact_mod_cast this
    simp only [Finset.card_univ, Fintype.card_fin] at hIndexExceptionsCard
    calc ((defectExceptions ∪ unitExceptions ∪ indexExceptions).card : ℝ) ≤ defectExceptions.card + unitExceptions.card + indexExceptions.card := hc
      _ ≤ 2 * (2 * ((k : ℝ) * ρ) * F.UpperStack S) / S.η + 2 * T + k * (2 * T) := by linarith
      _ = _ := by ring
  · intro P hP hB
    simp only [Finset.mem_union, not_or] at hB
    obtain ⟨⟨hB1, hOutsideUnitExceptions⟩, hOutsideIndexExceptions⟩ := hB
    have hDefectLeEta : reductionDefect P ≤ S.η := h1 P hP hB1
    obtain ⟨hPrimeNotDvdDen, -⟩ := h2 P hP hOutsideUnitExceptions
    have hDeltaLe4 := h3 P hP hOutsideIndexExceptions
    have hP2 : ((s.2 : ℤ) : ZMod (P : ℕ)) ≠ 0 :=
        fun e => hPrimeNotDvdDen ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e)
    have hP1 : ∀ v, ((s.1 - N v * s.2 : ℤ) : ZMod (P : ℕ)) ≠ 0 := fun v e =>
      (hDeltaLe4 v (Finset.mem_univ _)).1 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e)
    have hp : 2 * (H : ℤ) < ((P : ℕ) : ℤ) := by
      have := (S.hP P hP).1
      omega
    have hinj : Function.Injective (fun v => (N v : ZMod (P : ℕ))) := by
      intro v w e
      have e' : ((N v : ℤ) : ZMod (P : ℕ)) = ((N w : ℤ) : ZMod (P : ℕ)) := e
      have hd : ((P : ℕ) : ℤ) ∣ N w - N v := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e'
      obtain ⟨a1, a2⟩ := abs_le.1 (F.le v)
      obtain ⟨hNwLower, hNwUpper⟩ := abs_le.1 (F.le w)
      have hlt : |N w - N v| < ((P : ℕ) : ℤ) := abs_lt.2 ⟨by omega, by omega⟩
      exact F.inj (Int.eq_of_sub_eq_zero (Int.eq_zero_of_abs_lt_dvd hd hlt)).symm
    have hPrimeEstimate := ClassWordReduction.dist_reduced_fiber_eval_sq_le F.E F.mappedLift P (b := 4 * ((k : ℝ) * ρ) * S.η)
      (fun E' red off => ((hHeightGap P E' red).2 s off).trans (by
        rw [hRadius]
        exact mul_le_mul_of_nonneg_left hDefectLeEta (by positivity))) hinj hP2 hP1
    exact ⟨hPrimeNotDvdDen, hinj, hP1, Real.le_sqrt_of_sq_le hPrimeEstimate⟩

end ArithmeticCore.E.WindowWeightTheory.isWindowWeight.DegreeEstimate
