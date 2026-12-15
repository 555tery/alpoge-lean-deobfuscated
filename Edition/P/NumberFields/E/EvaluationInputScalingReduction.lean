/- Reading edition
Combines integer linearity of evaluation with an exponential estimate converting a
logarithmic constraint into a power bound to establish the evaluation input reduction.
-/

import P.NumberFields.P.ProofStepStatementRegistry
import P.NumberFields.A.AdmissibleValueContextInequalities

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone NumberField HeightElimination

namespace EvaluationInput

theorem val_int_mul {A : LocalExpansionData} {n : ℕ} (K : ValueContext A n) (k : ℤ) (f : K.C → ℤ) :
    K.val (fun I => k * f I) = (k : A.CoordPolynomial) * K.val f := by
  simp only [ValueContext.val, Int.cast_mul, Finset.mul_sum, mul_assoc]

theorem scaled_bound_le {A : LocalExpansionData} {n : ℕ} {K : ValueContext A n} (hK : K.Admissible6) {Q' : ℕ} (hQ : K.Q ^ 13 ≤ Q')
    {q x : ℝ} (hq : 0 < q) (e : ℕ) (h : (Q' : ℝ) * (x - e * Real.log q) ≤ K.J) :
    Real.exp (K.J / (K.Q : ℝ) ^ 13 + x) ≤ q ^ e * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
  have hQR : (K.Q : ℝ) ^ 13 ≤ (Q' : ℝ) := by exact_mod_cast hQ
  have hQCastPos : (0 : ℝ) < (Q' : ℝ) := (hK.prime_pow_real_pos 13).trans_le hQR
  have h13 : 0 ≤ K.J / (K.Q : ℝ) ^ 13 := (div_pos hK.j_pos (hK.prime_pow_real_pos 13)).le
  have h1 : x - e * Real.log q ≤ K.J / (K.Q : ℝ) ^ 13 :=
    ((le_div_iff₀' hQCastPos).2 h).trans (div_le_div_of_nonneg_left hK.j_pos.le (hK.prime_pow_real_pos 13) hQR)
  have h2 : 100 * (K.J / (K.Q : ℝ) ^ 13) ≤ K.J / (K.Q : ℝ) ^ 12 :=
    hK.hundred_mul_div_pow_le hK.j_pos.le (by norm_num)
  calc Real.exp (K.J / (K.Q : ℝ) ^ 13 + x) ≤ Real.exp (e * Real.log q + K.J / (K.Q : ℝ) ^ 12) :=
        Real.exp_le_exp.2 (by linarith)
    _ = q ^ e * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
        rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log hq]

end EvaluationInput

theorem evaluation_input_reduction : constantValuationStatement := by
  classical
  intro A T K a Q' M embedding y e hK hQ hM hι hV
  have hN := hK.num
  have hQNatCastPos : (0 : ℝ) < ((a.q : ℕ) : ℝ) := by exact_mod_cast a.q.2.pos
  have hLogQPos : 0 < Real.log ((a.q : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast a.q.2.one_lt)
  obtain ⟨m, c', hm0, hm, hc'⟩ :=
    hK.coeffRepresentation (Fin embedding.length × T.ι) (fun p => y (embedding.get p.1) p.2) (by
    rw [Fintype.card_prod, Fintype.card_fin, sq]
    exact Nat.mul_le_mul hM hι)
  let d : T.V → T.ι → K.C → ℤ := fun v l =>
    if h : v ∈ embedding then c' ((List.mem_iff_get.1 h).choose, l) else 0
  have hd : ∀ v ∈ embedding, ∀ l, m * y v l = K.val (d v l) ∧ (y v l = 0 → d v l = 0) ∧
      ∀ I, |(d v l I : ℝ)| ≤ Real.exp (K.J / (K.Q : ℝ) ^ 13 + logHouse (y v l)) := by
    intro v hWitness l
    have hs := (List.mem_iff_get.1 hWitness).choose_spec
    have := hc' ((List.mem_iff_get.1 hWitness).choose, l)
    simp only [hs] at this
    simp only [d, hWitness, ↓reduceDIte]
    exact this
  have hb : ∀ v l I,
      |(d v l I : ℝ)| ≤ ((a.q : ℕ) : ℝ) ^ e v l * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
    intro v l I
    have hx := EvaluationInput.scaled_bound_le hN hQ hQNatCastPos (e v l) (hV.adm v l).2
    by_cases hWitness : v ∈ embedding
    · exact ((hd v hWitness l).2.2 I).trans hx
    · simp only [d, hWitness, ↓reduceDIte, Pi.zero_apply, Int.cast_zero, abs_zero]
      positivity
  have he : ∀ v l, e v l ≤ a.SubmodulesInCoordinateSpan l := by
    intro v l
    have h1 := (hV.adm v l).1
    have h2 := (a.hMax2 l).1
    have hk : 0 ≤ 1 / (T.k : ℝ) * K.J := mul_nonneg (by positivity) hN.j_pos.le
    have h3 : (e v l : ℝ) * Real.log ((a.q : ℕ) : ℝ) ≤ (a.SubmodulesInCoordinateSpan l : ℝ) * Real.log ((a.q : ℕ) : ℝ) := by
      nlinarith
    exact_mod_cast le_of_mul_le_mul_right h3 hLogQPos
  refine ⟨m, fun v l I => ((a.q : ℕ) : ℤ) ^ (a.SubmodulesInCoordinateSpan l - e v l) * d v l I,
    ⟨⟨hm0, hm⟩, he, fun v l I => ?_, fun v l hy => ?_, fun v hWitness => ?_, fun v hWitness l => ?_⟩⟩
  ·
    show |(((((a.q : ℕ) : ℤ) ^ (a.SubmodulesInCoordinateSpan l - e v l) * d v l I : ℤ)) : ℝ)| ≤
      ((1 : ℕ) : ℝ) * (((a.q : ℕ) : ℝ) ^ a.SubmodulesInCoordinateSpan l * Real.exp (K.J / (K.Q : ℝ) ^ 12))
    push_cast
    rw [one_mul, abs_mul, abs_of_nonneg (pow_nonneg hQNatCastPos.le _)]
    calc ((a.q : ℕ) : ℝ) ^ (a.SubmodulesInCoordinateSpan l - e v l) * |(d v l I : ℝ)|
        ≤ ((a.q : ℕ) : ℝ) ^ (a.SubmodulesInCoordinateSpan l - e v l) *
            (((a.q : ℕ) : ℝ) ^ e v l * Real.exp (K.J / (K.Q : ℝ) ^ 12)) :=
          mul_le_mul_of_nonneg_left (hb v l I) (pow_nonneg hQNatCastPos.le _)
      _ = ((a.q : ℕ) : ℝ) ^ a.SubmodulesInCoordinateSpan l * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
          rw [← mul_assoc, pow_sub_mul_pow _ (he v l)]
  ·
    have h0 : d v l = 0 := by
      by_cases hWitness : v ∈ embedding
      · exact (hd v hWitness l).2.1 hy
      · funext I
        simp only [d, hWitness, ↓reduceDIte, Pi.zero_apply]
    funext I
    simp [h0]
  ·
    have hs : e v = 0 := hV.small v hWitness
    refine ⟨d v, fun l I => ?_, ?_⟩
    · simpa [hs] using hb v l I
    · funext l I
      simp [hs, mul_comm]
  ·
    have h1 := (hd v hWitness l).1
    rw [EvaluationInput.val_int_mul, ← h1]
    push_cast
    ring

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
