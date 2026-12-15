/- Reading edition
Shows an integer's absolute value is at most the exponential of its log-house, that
evaluation of a constant monomial family returns that integer, and assembles a related
reduction.
-/

import P.NumberFields.B.BoundedSlopeProofDependencies
import P.NumberFields.A.AdmissibleValueContextInequalitiesPart3

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone NumberField HeightElimination

namespace EvaluationInput

theorem abs_le_exp_logHouse {F : Type} [Field F] [NumberField F] (c : ℤ) :
    |(c : ℝ)| ≤ Real.exp (logHouse (c : 𝓞 F)) := by
  unfold logHouse
  have h : ((c : 𝓞 F) : F) = ((c : ℤ) : F) := rfl
  rw [h, house_intCast, Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  push_cast
  exact le_max_right _ _

theorem val_const {A : LocalExpansionData} {n : ℕ} (K : ValueContext A n) (k : ℤ) :
    K.val (fun I => if I = ∅ then k else 0) = (k : A.CoordPolynomial) := by
  unfold ValueContext.val
  rw [Finset.sum_eq_single ∅ (fun I _ hI => by simp [hI]) (fun h => absurd (Finset.mem_univ _) h)]
  simp [K.unitSection]

end EvaluationInput

theorem evaluation_input_reduction : constantValuationStatement2 := by
  classical
  intro hFBound hH A T K a Q' M vertexAtPlace y e hK hQ hMSpec6 _hι hV
  have hN := hK.num
  have hF := hFBound A.CoordPolynomial T.n
  have hQNatCastPos : (0 : ℝ) < ((a.q : ℕ) : ℝ) := by exact_mod_cast a.q.2.pos
  have hLogQPos : 0 < Real.log ((a.q : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast a.q.2.one_lt)
  have hQR : (K.Q : ℝ) ^ 13 ≤ (Q' : ℝ) := by exact_mod_cast hQ
  have hQPrimePos : (0 : ℝ) < (Q' : ℝ) := (hN.prime_pow_real_pos 13).trans_le hQR
  have hQPrimeBound7 : K.J / (Q' : ℝ) ≤ K.J / (K.Q : ℝ) ^ 13 :=
    div_le_div_of_nonneg_left hN.j_pos.le (hN.prime_pow_real_pos 13) hQR
  have hJDivNonneg : 0 ≤ K.J / (Q' : ℝ) := div_nonneg hN.j_pos.le hQPrimePos.le
  have h12 : 100 * (K.J / (K.Q : ℝ) ^ 13) ≤ K.J / (K.Q : ℝ) ^ 12 :=
    hN.hundred_mul_div_pow_le hN.j_pos.le (by norm_num)
  have h13 : 0 ≤ K.J / (K.Q : ℝ) ^ 13 := (div_pos hN.j_pos (hN.prime_pow_real_pos 13)).le
  have hx0 : 0 ≤ K.x := hN.xs2.2.2.2.2.2
  have hoff : ∀ I, K.agreeOff I ≤ K.x := fun I => by unfold ValueContext.agreeOff; split_ifs <;> linarith
  have hIterateAux2 : K.agreeOff ∅ = 0 := by simp [ValueContext.agreeOff]
  have hLowerBound16 : ∀ l, 3 * K.x ≤ a.SubmodulesInCoordinateSpan l * Real.log ((a.q : ℕ) : ℝ) := fun l =>
    hN.flat.1.trans ((hV.flat.2.1 l).trans (a.hMax2 l).1)
  have hApply : ∀ l I, K.width_params_exist (a.SubmodulesInCoordinateSpan l * Real.log ((a.q : ℕ) : ℝ)) I =
      K.J / (K.Q : ℝ) ^ 12 - K.agreeOff I := fun l I => by
    unfold ValueContext.width_params_exist; simp only [hLowerBound16 l, ↓reduceIte]
  have he : ∀ v l, e v l ≤ a.SubmodulesInCoordinateSpan l := by
    intro v l
    have h1 := (hV.adm v l).1
    have h2 := (a.hMax2 l).1
    have hk : 0 ≤ 1 / (T.k : ℝ) * K.J := mul_nonneg (by positivity) hN.j_pos.le
    have h3 : (e v l : ℝ) * Real.log ((a.q : ℕ) : ℝ) ≤ (a.SubmodulesInCoordinateSpan l : ℝ) * Real.log ((a.q : ℕ) : ℝ) := by
      nlinarith
    exact_mod_cast le_of_mul_le_mul_right h3 hLogQPos
  have hlBound3 : ∀ v l, logHouse (y v l) ≤ e v l * Real.log ((a.q : ℕ) : ℝ) + K.J / Q' := by
    intro v l
    have h := (le_div_iff₀' hQPrimePos).2 (hV.adm v l).2
    linarith
  have hlq : ∀ k : ℕ, logHouse (((a.q : ℕ) : A.CoordPolynomial) ^ k) ≤ k * Real.log ((a.q : ℕ) : ℝ) := by
    intro k
    have h := (hH (F := A.F) 0 0).2.2.2.2.2.2.1 (((a.q : ℕ) : ℤ) ^ k) (k * Real.log ((a.q : ℕ) : ℝ))
      (mul_nonneg (Nat.cast_nonneg _) hLogQPos.le) (by
        rw [Real.exp_nat_mul, Real.exp_log hQNatCastPos]; push_cast
        exact (abs_of_nonneg (by positivity)).le)
    push_cast at h
    exact h
  have hw : ∀ v l, ∃ c : K.C → ℤ, K.val c = 1 * ((a.q : ℕ) : A.CoordPolynomial) ^ (a.SubmodulesInCoordinateSpan l - e v l) * y v l ∧
      (y v l = 0 → c = 0) ∧ ∀ I, |(c I : ℝ)| ≤ ((a.q : ℕ) : ℝ) ^ a.SubmodulesInCoordinateSpan l *
        Real.exp (K.width_params_exist (a.SubmodulesInCoordinateSpan l * Real.log ((a.q : ℕ) : ℝ)) I) := by
    intro v l
    have hfl : HasConstantTaylorJet T.n (((a.q : ℕ) : A.CoordPolynomial) ^ (a.SubmodulesInCoordinateSpan l - e v l) * y v l) := by
      have h1 : HasConstantTaylorJet T.n (((((a.q : ℕ) : ℤ) ^ (a.SubmodulesInCoordinateSpan l - e v l) : ℤ) : A.CoordPolynomial)) := hF.1 _
      push_cast at h1
      exact ((hF.2.1 _ _ h1 (hV.flat.2.2.1 v l)).2.2)
    have hz : logHouse (((a.q : ℕ) : A.CoordPolynomial) ^ (a.SubmodulesInCoordinateSpan l - e v l) * y v l) ≤
        a.SubmodulesInCoordinateSpan l * Real.log ((a.q : ℕ) : ℝ) + K.J / Q' := by
      have h1 := (hH (F := A.F) (((a.q : ℕ) : A.CoordPolynomial) ^ (a.SubmodulesInCoordinateSpan l - e v l)) (y v l)).2.2.1
      have h2 := hlq (a.SubmodulesInCoordinateSpan l - e v l)
      have h3 := hlBound3 v l
      have h4 : ((a.SubmodulesInCoordinateSpan l - e v l : ℕ) : ℝ) = a.SubmodulesInCoordinateSpan l - e v l := Nat.cast_sub (he v l)
      rw [h4] at h2
      have h5 : ((a.SubmodulesInCoordinateSpan l : ℝ) - e v l) * Real.log ((a.q : ℕ) : ℝ) + e v l * Real.log ((a.q : ℕ) : ℝ) =
          a.SubmodulesInCoordinateSpan l * Real.log ((a.q : ℕ) : ℝ) := by ring
      linarith
    obtain ⟨c, hc, hc0, hcb⟩ := hK.coeffRepresentation _ _ hfl hz (by linarith [hLowerBound16 l])
    refine ⟨c, by rw [one_mul, ← hc], fun hy => hc0 (by rw [hy, mul_zero]), fun I => ?_⟩
    rw [hApply l I]
    calc |(c I : ℝ)|
        ≤ Real.exp (a.SubmodulesInCoordinateSpan l * Real.log ((a.q : ℕ) : ℝ) + K.J / Q' + K.J / (K.Q : ℝ) ^ 13 - K.x) := hcb I
      _ ≤ Real.exp (a.SubmodulesInCoordinateSpan l * Real.log ((a.q : ℕ) : ℝ) + (K.J / (K.Q : ℝ) ^ 12 - K.agreeOff I)) :=
          Real.exp_le_exp.2 (by linarith [hoff I])
      _ = ((a.q : ℕ) : ℝ) ^ a.SubmodulesInCoordinateSpan l * Real.exp (K.J / (K.Q : ℝ) ^ 12 - K.agreeOff I) := by
          rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log hQNatCastPos]
  choose hCompat7 hcBound using hw
  choose c0 hc0 using hV.flat.2.2.2
  have hCoeffBound25 : ∀ v (h : v ∈ T.small) l, |(c0 v h l : ℝ)| ≤ Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
    intro v h l
    have h1 := EvaluationInput.abs_le_exp_logHouse (F := A.F) (c0 v h l)
    have h2 := hlBound3 v l
    have he0 : e v l = 0 := by simp [hV.small v h]
    rw [he0, hc0 v h l, Nat.cast_zero, zero_mul, zero_add] at h2
    exact h1.trans (Real.exp_le_exp.2 (h2.trans (hQPrimeBound7.trans (by linarith))))
  let c : T.V → T.ι → K.C → ℤ := fun v l =>
    if h : v ∈ T.small then fun I => if I = ∅ then c0 v h l * ((a.q : ℕ) : ℤ) ^ a.SubmodulesInCoordinateSpan l else 0
    else hCompat7 v l
  refine ⟨1, c, ⟨one_ne_zero, ?_⟩, he, fun v l I => ?_, fun v l hy => ?_, fun v hWitness => ?_, fun v _ l => ?_⟩
  ·
    have h := (hH (F := A.F) 0 0).2.2.2.2.2.2.1 1 0 le_rfl (by simp)
    push_cast at h
    exact h.trans hN.j_pos.le
  ·
    show |(((c v l I : ℤ)) : ℝ)| ≤ ((1 : ℕ) : ℝ) *
      (((a.q : ℕ) : ℝ) ^ a.SubmodulesInCoordinateSpan l * Real.exp (K.width_params_exist (a.SubmodulesInCoordinateSpan l * Real.log ((a.q : ℕ) : ℝ)) I))
    rw [Nat.cast_one, one_mul]
    by_cases hWitness : v ∈ T.small
    · simp only [c, hWitness, ↓reduceDIte]
      rw [hApply l I]
      split_ifs with hI
      · subst hI
        push_cast
        rw [abs_mul, abs_of_nonneg (pow_nonneg hQNatCastPos.le _), mul_comm, hIterateAux2, sub_zero]
        exact mul_le_mul_of_nonneg_left (hCoeffBound25 v hWitness l) (pow_nonneg hQNatCastPos.le _)
      · simp only [Int.cast_zero, abs_zero]
        positivity
    · simp only [c, hWitness, ↓reduceDIte]
      exact (hcBound v l).2.2 I
  ·
    by_cases hWitness : v ∈ T.small
    · have h0 : c0 v hWitness l = 0 := by
        have h := hc0 v hWitness l
        rw [hy] at h
        exact_mod_cast h.symm
      funext I
      simp [c, hWitness, h0]
    · simp only [c, hWitness, ↓reduceDIte]
      exact (hcBound v l).2.1 hy
  ·
    refine ⟨fun l I => if I = ∅ then c0 v hWitness l else 0, fun l I => ?_, ?_⟩
    · dsimp only
      rw [hApply l ∅, hIterateAux2, sub_zero]
      split_ifs with hI
      · exact hCoeffBound25 v hWitness l
      · simp
    · funext l I
      simp only [c, hWitness, ↓reduceDIte]
      split_ifs <;> simp
  ·
    by_cases hWitness : v ∈ T.small
    · simp only [c, hWitness, ↓reduceDIte]
      have he0 : e v l = 0 := by simp [hV.small v hWitness]
      rw [EvaluationInput.val_const, hc0 v hWitness l, he0, Nat.sub_zero]
      push_cast
      ring
    · simp only [c, hWitness, ↓reduceDIte]
      exact (hcBound v l).1

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
