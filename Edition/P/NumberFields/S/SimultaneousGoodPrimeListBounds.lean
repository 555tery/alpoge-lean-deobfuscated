/- Reading edition
Combines good prime estimates indexed by a list into a simultaneous estimate whose
exceptional budget is proportional to the sum of the individual sizes.
-/

import P.NumberFields.P.ProofStepStatementRegistryCopy
import P.NumberFields.A.AdmissibleValueContextInequalitiesPart2

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone NumberField HeightElimination
open ArithmeticCore.E (ModApprox)
open AuxiliaryTheory.CoordinateModels (LatticeExpression)
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate (atomCount)

private theorem le_sum_map_of_mem {α : Type} (f : α → ℕ) :
    ∀ {l : List α} {x : α}, x ∈ l → f x ≤ (l.map f).sum
  | [], _, h => absurd h (by simp)
  | y :: l, x, h => by
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · rw [List.map_cons, List.sum_cons]
      exact (le_sum_map_of_mem f h).trans (Nat.le_add_left _ _)

private theorem for_most_good_primes_forall_mem_list {A : LocalExpansionData} {n : ℕ} {S : IntervalDimensionModel A n} (hS : ForMostGoodPrimesLaws S) {α : Type}
    (sz : α → ℕ) (c : ℝ) (r : α → A.pairConsistencyIndicator → Prop) :
    ∀ l : List α, (∀ x ∈ l, S.ForMostGoodPrimes (sz x * c) (r x)) →
      S.ForMostGoodPrimes ((l.map sz).sum * c) fun P => ∀ x ∈ l, r x P
  | [], _ => hS.mono (hS.of_forall (q := fun _ => True) fun _ _ => trivial) (by simp)
      fun _ _ _ x hx => absurd hx (by simp)
  | x :: l, h => by
    refine hS.mono (hS.and (h x (List.mem_cons.2 (Or.inl rfl)))
      (for_most_good_primes_forall_mem_list hS sz c r l fun y hy => h y (List.mem_cons.2 (Or.inr hy))))
      (le_of_eq (by simp only [List.map_cons, List.sum_cons, Nat.cast_add]; ring)) ?_
    intro P _ hP y hy
    rcases List.mem_cons.1 hy with rfl | hy
    exacts [hP.1, hP.2 y hy]

theorem normalization_to_ideal_reduction : frobeniusPointReductionChain := by
  intro hScalingLaws house hAuxHyp hBoxBounds hInitialJoint hLinkedStep A n ι _ _ K dep τ a hK hS V 𝒲 M hWithin hsum hM hMulLe
    M' hM' hHouseLe9
  have hL := hScalingLaws K.S
  have hμ : 0 ≤ K.μ := hK.mu_nonneg
  have hForallW : ∀ x ∈ 𝒲, K.S.ForMostGoodPrimes (atomCount x * (4 * K.μ)) fun P =>
      ∀ E, ModApprox ((P.1 : ℕ) ^ n) a.F E (90 * K.π) →
        ValuedLattice.dist2 (A.reduce2 P (x.eval V.val)) (x.eval fun i => exponent_arith_bound K i.y i.s i.t (i.β * K.sig) P E) ≤
          atomCount x * (5 / (K.Q : ℝ) ^ 4 + 1 / (K.Q : ℝ) ^ 60) := by
    intro x hx
    have hle : atomCount x ≤ K.Q := (le_sum_map_of_mem atomCount hx).trans hsum
    have hQPowBound : 100 * K.Q ^ 1 ≤ K.Q ^ 9 := hK.hundred_mul_pow_le_pow_nat (by norm_num)
    have hAtomCountMulLe : atomCount x * (3 + 1) ≤ K.Q ^ 9 := by rw [pow_one] at hQPowBound; omega
    have hInitial := (hInitialJoint a hK hS).1 V.val (fun i => exponent_arith_bound K i.y i.s i.t (i.β * K.sig))
      (5 / (K.Q : ℝ) ^ 4) 3 x
      (LatticeExpression.everyAtom.mono (fun i hi => ((hLinkedStep a hK hS V).2 i hi).2) (hWithin x hx)) hAtomCountMulLe
    exact hL.mono hInitial.2.2 (le_of_eq (by push_cast; ring)) fun P _ hP => hP
  have hApplyW := for_most_good_primes_forall_mem_list hL atomCount (4 * K.μ) _ 𝒲 hForallW
  have hunit := hL.unit M (K.Q * K.J) hM hMulLe
  have hUnitMPrime := hL.unit M' K.J hM' ((house M' M').2.1.trans hHouseLe9)
  obtain ⟨P, hPBound, ⟨⟨hPLower, hTwoPLe⟩, hPSpec11⟩, hPrimeBound⟩ :=
    hL.exists_of_lt_card (hL.and (hL.and (hL.and hApplyW hunit) hUnitMPrime) (hL.ne a.q)) (hK.lt_card_of_le (by
      have h1 : ((𝒲.map atomCount).sum : ℝ) * (4 * K.μ) ≤ K.Q * (4 * K.μ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hsum) (by linarith)
      have hQJLeMu : (K.Q : ℝ) * K.J ≤ K.μ := by
        have := mul_le_mul_of_nonneg_right (hK.pow_mono2 (i := 1) (j := 20) (by norm_num))
          hK.j_pos.le
        rw [pow_one] at this
        exact this.trans hK.Q_pow_mul_J_le_mu
      have hJ' : K.J ≤ (K.Q : ℝ) * K.J := le_mul_of_one_le_left hK.j_pos.le hK.one_le_Q2
      have h3 : 1 ≤ K.μ := hK.one_le_mu
      have h4 : 100 * (K.Q : ℝ) ^ 1 ≤ (K.Q : ℝ) ^ 60 := hK.hundred_mul_pow_le_pow (by norm_num)
      rw [pow_one] at h4
      have h5 : (4 * (K.Q : ℝ) + 5) * K.μ ≤ (K.Q : ℝ) ^ 60 * K.μ :=
        mul_le_mul_of_nonneg_right (by linarith [hK.hundred_le_Q]) hμ
      linarith))
  have hcard := (hAuxHyp K dep τ hK hS).card.2.2
  obtain ⟨E, hE⟩ :=
    ((hBoxBounds K hK).2 a.F a.finiteBlockFiltration a.hCoordFamily hcard).1 (fun α => (a.size α).2) 90 (by norm_num) P hPBound
  have hDivisible : ModApprox ((P.1 : ℕ) ^ n) a.F E (90 * K.π) := by exact_mod_cast hE
  refine ⟨P, hPBound, hPrimeBound, hTwoPLe, hPSpec11, E, hDivisible.1, fun x hx => ?_⟩
  have hd := hPLower x hx E hDivisible
  have hEvalValEq : ValuedLattice.val (A.reduce2 P (x.eval V.val)) = ValuedLattice.val (x.eval V.val) := A.dim_red P _
  have hQ : 1 / (K.Q : ℝ) ^ 60 ≤ 1 / (K.Q : ℝ) ^ 4 :=
    one_div_le_one_div_of_le (hK.prime_pow_real_pos 4) (hK.pow_mono2 (by norm_num))
  rw [← hEvalValEq]
  refine (ValuedLattice.abs_val_sub_le_valDist _ _).trans
    (hd.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))
  have : (6 : ℝ) / (K.Q : ℝ) ^ 4 = 5 / (K.Q : ℝ) ^ 4 + 1 / (K.Q : ℝ) ^ 4 := by ring
  linarith

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
