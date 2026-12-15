/- Reading edition
Combines individual estimates valid for most good primes into a simultaneous list estimate
with summed costs and applies it to normalization and ideal reduction.
-/

import P.Arithmetic.I.InfiniteDepthScalingReductionDependencies
import P.Arithmetic.V.ValueContextPowerAndErrorArithmetic

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.InfiniteDepthScaling
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.E.DegreeCompatible ArithmeticCore.E.IsAdmissibleZeta
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)
open AuxiliaryTheory.CoordinateModels (LatticeExpression)
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate (atomCount)

private theorem le_sum_map_of_mem {α : Type} (f : α → ℕ) : ∀ {l : List α} {x : α}, x ∈ l → f x ≤ (l.map f).sum
  | [], _, h => absurd h (by simp)
  | y :: l, x, h => by
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · rw [List.map_cons, List.sum_cons]
      exact (le_sum_map_of_mem f h).trans (Nat.le_add_left _ _)

private theorem forMostGoodPrimes_list_sum {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : FrobeniusData d n) (hSpecialLinear5 : mostPrimesMonotonicity) (hAnd : mostPrimesConjunction)
    (projectiveStar : mostPrimesOfUniversal) {α : Type} (sz : α → ℕ) (c : ℝ) (r : α → Nat.Primes → Prop) :
    ∀ l : List α, (∀ x ∈ l, S.ForMostGoodPrimes (sz x * c) (r x)) → S.ForMostGoodPrimes ((l.map sz).sum * c) fun P => ∀ x ∈ l, r x P
  | [], _ => hSpecialLinear5 S 0 _ (fun _ => True) _ (projectiveStar S _ fun _ _ => trivial) (by simp)
      (fun _ _ _ x hx => absurd hx (by simp))
  | x :: l, h => by
    refine hSpecialLinear5 S _ _ _ _ (hAnd S _ _ _ _ (h x (List.mem_cons.2 (Or.inl rfl)))
      (forMostGoodPrimes_list_sum S hSpecialLinear5 hAnd projectiveStar sz c r l fun y hy => h y (List.mem_cons.2 (Or.inr hy))))
      (le_of_eq (by simp only [List.map_cons, List.sum_cons, Nat.cast_add]; ring)) ?_
    intro P _ hP y hy
    rcases List.mem_cons.1 hy with rfl | hy
    exacts [hP.1, hP.2 y hy]

theorem weightedColumn_holds : WeightedColumnReduction := by
  intro hDepthScaling hChainIndex weightedColumnBlocks initialJointConseq linkedStepConseq A d n ι _ _ K dep τ a hK hS V 𝒲 M hWithin hsum hM hMPowerBound
  obtain ⟨-, -, -, -, -, -, -, hSpecialLinear5, hAnd, -, hJoint, projectiveStar, -, hProjAux, -⟩ := hDepthScaling.isWellFormed
  have hμ : 0 ≤ K.μ := hK.mu_nonneg
  have hWBound : ∀ x ∈ 𝒲, K.S.ForMostGoodPrimes (atomCount x * (4 * K.μ)) fun P => P ≠ a.q ∧
      ∀ E, ModApprox ((P : ℕ) ^ n) a.F E (90 * K.π) →
        ValuedLattice.dist2 (A.red P (x.eval V.val)) (x.eval fun i => a.exponent_arith_bound i.y i.s i.t (i.β * K.sig) P E) ≤
          atomCount x * (5 / (K.Q : ℝ) ^ 4 + 1 / (K.Q : ℝ) ^ 60) := by
    intro x hx
    have hle : atomCount x ≤ K.Q := (le_sum_map_of_mem atomCount hx).trans hsum
    have hQPowBound : 100 * K.Q ^ 1 ≤ K.Q ^ 9 := hK.hundred_mul_q_pow_le_of_lt (by norm_num)
    have hAtomCountMulLe : atomCount x * (3 + 1) ≤ K.Q ^ 9 := by rw [pow_one] at hQPowBound; omega
    have hInitial := (initialJointConseq a hK hS).1 V.val (fun i => a.exponent_arith_bound i.y i.s i.t (i.β * K.sig)) (5 / (K.Q : ℝ) ^ 4) 3 x
      (LatticeExpression.everyAtom.mono (fun i hi => ((linkedStepConseq a hK hS V).2 i hi).2) (hWithin x hx)) hAtomCountMulLe
    exact hSpecialLinear5 K.S _ _ _ _ hInitial.2.2 (le_of_eq (by push_cast; ring)) fun P _ hP => hP
  have hCombined := forMostGoodPrimes_list_sum K.S hSpecialLinear5 hAnd projectiveStar atomCount (4 * K.μ) _ 𝒲 hWBound
  have hdvd := hProjAux K.S M (K.Q * K.J) hM hMPowerBound
  have hAvoidQ : K.S.ForMostGoodPrimes 1 fun P => P ≠ a.q :=
    ⟨{a.q}, by simp, fun P _ hP => by simpa using hP⟩
  have hColumns := (weightedColumnBlocks K hK a.F a.F a.finiteBlockFiltration 1 a.hCoordFamily (fun α => (a.size α).2) (hChainIndex K dep τ hK hS).card.2.2).1
  obtain ⟨P, hPBound, ⟨⟨hPLower, hTwoPLe⟩, hPrimeBound⟩, E, hE⟩ :=
    hJoint K.S _ _ (hAnd K.S _ _ _ _ (hAnd K.S _ _ _ _ (hAnd K.S _ _ _ _ hCombined hdvd) hAvoidQ) hColumns) (hK.lt_card_of_le_q_pow_mul_mu (by
      have h1 : ((𝒲.map atomCount).sum : ℝ) * (4 * K.μ) ≤ K.Q * (4 * K.μ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hsum) (by linarith)
      have h2 : (K.Q : ℝ) * K.J ≤ K.μ := by
        have := mul_le_mul_of_nonneg_right (hK.pow_mono2 (i := 1) (j := 20) (by norm_num)) hK.j_pos.le
        rw [pow_one] at this
        exact this.trans hK.q_pow_twenty_mul_j_le_mu2
      have h3 : 1 ≤ K.μ := hK.one_le_mu
      have h4 : 100 * (K.Q : ℝ) ^ 1 ≤ (K.Q : ℝ) ^ 60 := hK.hundred_mul_q_pow_le_of_lt_real (by norm_num)
      rw [pow_one] at h4
      have h5 : (4 * (K.Q : ℝ) + 3) * K.μ ≤ (K.Q : ℝ) ^ 60 * K.μ :=
        mul_le_mul_of_nonneg_right (by linarith [hK.hundred_le_q_real2]) hμ
      linarith))
  refine ⟨P, hPBound, hPrimeBound, hTwoPLe.1, E, hE.1, fun x hx => ?_⟩
  have hd := (hPLower x hx).2 E ⟨hE.1, hE.2.trans (by linarith [hK.piBound2.1])⟩
  have hValRed : ValuedLattice.val (A.red P (x.eval V.val)) = ValuedLattice.val (x.eval V.val) := A.dim_red P _
  have hQ : 1 / (K.Q : ℝ) ^ 60 ≤ 1 / (K.Q : ℝ) ^ 4 :=
    one_div_le_one_div_of_le (hK.prime_pow_real_pos 4) (hK.pow_mono2 (by norm_num))
  rw [← hValRed]
  refine (ValuedLattice.abs_val_sub_le_valDist _ _).trans (hd.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))
  have : (6 : ℝ) / (K.Q : ℝ) ^ 4 = 5 / (K.Q : ℝ) ^ 4 + 1 / (K.Q : ℝ) ^ 4 := by ring
  linarith

end ArithmeticCore.E.InfiniteDepthScaling
