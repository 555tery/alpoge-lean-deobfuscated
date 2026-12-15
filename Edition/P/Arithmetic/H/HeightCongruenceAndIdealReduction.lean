/- Reading edition
Combines exponential bounds from integer logarithmic heights and modular power identities
with congruence, Liouville and ideal reduction hypotheses.
-/

import P.Arithmetic.I.InfiniteDepthScalingReductionDependencies
import P.Arithmetic.V.ValueContextPowerAndErrorArithmetic

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.InfiniteDepthScaling
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.E.DegreeCompatible ArithmeticCore.E.IsAdmissibleZeta
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)
open AuxiliaryTheory.CoordinateModels (LatticeExpression)
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate (atomCount atomCount_map)

theorem abs_le_exp_of_integerLogHeight_le {M : ℤ} {c : ℝ} (h : ArithmeticCore.integerLogHeight M ≤ c) : |(M : ℝ)| ≤ Real.exp c := by
  have hpos : (0 : ℝ) < max 1 |(M : ℝ)| := lt_of_lt_of_le one_pos (le_max_left _ _)
  calc |(M : ℝ)| ≤ max 1 |(M : ℝ)| := le_max_right _ _
    _ = Real.exp (ArithmeticCore.integerLogHeight M) := (Real.exp_log hpos).symm
    _ ≤ Real.exp c := Real.exp_le_exp.2 h

theorem zmod_pow_mul_eq {N q k e : ℕ} {y y' : ℤ} (he : e ≤ k)
    (h : (q : ℤ) ^ e * y' ≡ y [ZMOD (N : ℤ)]) :
    (q : ZMod N) ^ k * ((y' : ℤ) : ZMod N) = ((y * (q : ℤ) ^ (k - e) : ℤ) : ZMod N) := by
  have h₂ : (((q : ℤ) ^ e * y' : ℤ) : ZMod N) = ((y : ℤ) : ZMod N) :=
    (ZMod.intCast_eq_intCast_iff _ _ N).2 h
  have hk : (q : ZMod N) ^ k = (q : ZMod N) ^ (k - e) * (q : ZMod N) ^ e := by
    rw [← pow_add, Nat.sub_add_cancel he]
  push_cast at h₂ ⊢
  rw [hk, mul_assoc, h₂, mul_comm]

theorem liouvilleCongruence_holds : liouvilleChainImplication := by
  intro scalingLaws firstIngredient secondIngredient hPairedProcess hPrimeFrame hFrameEvaluation independentConsequence jointStepConsequence congruence
    liouville reduction pairedConsequence
  intro A d T K s m Q' hK hT hQ hQ'
  have hN : K.Admissible6 := hK.num
  obtain ⟨seq, hlen, -⟩ := firstIngredient T K s m hT hQ
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · have h := hT.hOneLeMulN2
      rw [h0] at h
      norm_num at h
    · exact h0
  have hMLeQ : m ≤ K.Q := by
    rw [hQ]
    calc m ≤ m ^ 3 := Nat.le_self_pow (by norm_num) m
      _ ≤ 100 * m ^ 3 := Nat.le_mul_of_pos_left _ (by norm_num)
  intro M hM hMBound
  have hAbsMLe : |(M : ℝ)| ≤ Real.exp (K.Q * K.J) :=
    (abs_le_exp_of_integerLogHeight_le hMBound).trans
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast hMLeQ) hN.j_pos.le))
  obtain ⟨a, haM, hAProp⟩ := hPrimeFrame K T.dep T.τ hK seq (T.rules.map (·.ω)) M
    (by rw [List.length_map]; exact hlen) hM hAbsMLe
  refine ⟨a.q, a.q.2, haM, (hN.joinShiftedUnit a.q a.mem).2, ?_⟩
  intro y e hy
  obtain ⟨hle, hadm, -, -⟩ := secondIngredient T a Q' y e hN hQ' hy
  obtain ⟨V⟩ := hFrameEvaluation a hK seq
  have hRulesValid : ∀ r ∈ T.rules, a.HasAlmostFixedWeightedPoint r.ω := fun r hr =>
    hAProp r.ω (List.mem_map.2 ⟨r, hr, rfl⟩) fun l => (hy.wt r hr l).imp_right And.left
  obtain ⟨L, hL⟩ := pairedConsequence T a V s m Q' y e hN hT hQ hQ' hy hRulesValid (independentConsequence a hN seq V)
    (jointStepConsequence a hN seq V) (congruence a hK seq V) (liouville a hN seq V)
  refine ⟨L, ?_⟩
  obtain ⟨hw, hsum, -⟩ := scalingLaws.cmFieldPropertiesProof T s m hT
  let g : LiftedConstraints.FieldInequalityAt T → G.StageDatum T.dep (T.ι → ℤ) :=
    G.StageDatum.map fun v : LiftedConstraints.CoordinateFamily T => rescaledVector a.q a.SubmodulesInCoordinateSpan y e v.1
  have hMapped : ∀ x ∈ (LiftedConstraints.cmFieldPropertiesProof T s).map (fun x => x.map g), x.everyAtom a.withinBounds := by
    intro x hx
    obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.1 hx
    exact LatticeExpression.everyAtom.compose_sum (q := fun i => a.withinBounds (g i)) (fun i hi => (LatticeExpression.everyAtom_atom _ _).2 hi)
      ((hw x₀ hx₀).1.mono fun i hi => ⟨hadm i.y.1, ⟨hi.1, hi.2.1⟩⟩)
  have hSumLe : (((LiftedConstraints.cmFieldPropertiesProof T s).map fun x => x.map g).map atomCount).sum ≤ K.Q := by
    rw [List.map_map]
    have hf : (atomCount ∘ fun x : LatticeExpression (LiftedConstraints.FieldInequalityAt T) => x.map g) = atomCount := funext fun x => atomCount_map g x
    rw [hf, hQ]
    exact hsum.trans (Nat.mul_le_mul_right _ (by norm_num))
  obtain ⟨P, hPBound, hPrimeBound, hTwoPLe, E', hEPrime, hReductionBound⟩ :=
    reduction a hN seq V ((LiftedConstraints.cmFieldPropertiesProof T s).map fun x => x.map g) M hMapped hSumLe hM hAbsMLe
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  haveI : NeZero (P : ℕ) := ⟨P.2.ne_zero⟩
  haveI : NeZero ((P : ℕ) ^ T.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have hunit : IsUnit ((a.q : ℕ) : ZMod ((P : ℕ) ^ T.n)) := by
    have hcop : Nat.Coprime (a.q : ℕ) ((P : ℕ) ^ T.n) :=
      Nat.Coprime.pow_right _ ((Nat.coprime_primes a.q.2 P.2).2 fun h => hPrimeBound (Subtype.ext h.symm))
    exact (ZMod.isUnit_iff_coprime _ _).2 hcop
  have hσ := hN.sig_bounds_in_terms_of_lam
  refine ⟨(P : ℕ), inferInstance, inferInstance, A.res P, K.S.ζ' P, K.sig, linear_theta_comparison a.q a.SubmodulesInCoordinateSpan 0 E',
    ?_, ?_, (hPairedProcess ((P : ℕ) ^ T.n) a.q a.SubmodulesInCoordinateSpan 0 E' hunit).1 hEPrime, ?_, ?_, ?_⟩
  · intro hdvd
    have hPp : Prime ((P : ℕ) : ℤ) := Nat.prime_iff_prime_int.1 P.2
    rcases hPp.dvd_or_dvd hdvd with h | h
    · exact hPrimeBound (Subtype.ext ((Nat.prime_dvd_prime_iff_eq P.2 a.q.2).1 (Int.natCast_dvd_natCast.1 h)))
    · exact hTwoPLe h
  · rw [hN.sig_sq_eq_kappa_prime]
    exact K.S.exact P hPBound
  · have h1 : (m : ℝ) ≤ K.Q := by exact_mod_cast hMLeQ
    have h2 : 100 * (K.Q : ℝ) ≤ K.lam := by
      have h := hN.hundred_mul_q_pow_le_of_lt_real (i :=   1) (j := 60) (by norm_num)
      rw [pow_one] at h
      exact h.trans hN.logEventually
    linarith [hσ.1, hN.qpow_pos]
  · calc K.sig ^ 3 ≤ K.lam ^ 3 :=
          pow_le_pow_left₀ hN.sig_pos.le (by linarith [hσ.2, hN.eventually_lam_pos]) 3
      _ ≤ _ := (hN.joinShiftedUnit P hPBound).1
  · intro y' hy'
    have hfr : ∀ v, G.survives T.dep (fun l => ((y' v l : ℤ) : ZMod ((P : ℕ) ^ T.n))) (linear_theta_comparison a.q a.SubmodulesInCoordinateSpan 0 E') =
        linear_theta_comparison a.q a.SubmodulesInCoordinateSpan (rescaledVector a.q a.SubmodulesInCoordinateSpan y e v) E' := fun v =>
      (hPairedProcess ((P : ℕ) ^ T.n) a.q a.SubmodulesInCoordinateSpan (rescaledVector a.q a.SubmodulesInCoordinateSpan y e v) E' hunit).2 _ fun l =>
        zmod_pow_mul_eq (hle v l) (by rw [Nat.cast_pow]; exact hy' v l)
    have h3 : (6 : ℝ) / (K.Q : ℝ) ^ 4 ≤ 1 / (1200 * (m : ℝ) ^ 6) := by
      have hQEq : (K.Q : ℝ) = 100 * (m : ℝ) ^ 3 := by exact_mod_cast hQ
      have hOneLeM6 : (1 : ℝ) ≤ (m : ℝ) ^ 6 := one_le_pow₀ (by exact_mod_cast hm1)
      rw [div_le_div_iff₀ (hN.prime_pow_real_pos 4) (by positivity), hQEq]
      have hPowExpand : (100 * (m : ℝ) ^ 3) ^ 4 = 10 ^ 8 * ((m : ℝ) ^ 6 * (m : ℝ) ^ 6) := by ring
      rw [hPowExpand]
      nlinarith [mul_le_mul_of_nonneg_left hOneLeM6 (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 6)]
    intro x hx
    have h1 := hReductionBound _ (List.mem_map.2 ⟨x, hx, rfl⟩)
    rw [atomCount_map] at h1
    have h2 : (x.map g).eval (fun i => a.exponent_arith_bound i.y i.s i.t (i.β * K.sig) P E') =
        (x.map (G.StageDatum.map fun v : LiftedConstraints.CoordinateFamily T => fun l => ((y' v.1 l : ℤ) : ZMod ((P : ℕ) ^ T.n)))).eval
          (G.stageSubspace (K.S.ζ' P) (linear_theta_comparison a.q a.SubmodulesInCoordinateSpan 0 E') K.sig) := by
      rw [LatticeExpression.eval_map2, LatticeExpression.eval_map2]
      congr 1
      funext i
      show (K.S.ζ' P (linear_theta_comparison a.q a.SubmodulesInCoordinateSpan (rescaledVector a.q a.SubmodulesInCoordinateSpan y e i.y.1) E') (G.wt T.dep i.s i.t)).step (i.β * K.sig) =
        (K.S.ζ' P (G.survives T.dep (fun l => ((y' i.y.1 l : ℤ) : ZMod ((P : ℕ) ^ T.n))) (linear_theta_comparison a.q a.SubmodulesInCoordinateSpan 0 E'))
          (G.wt T.dep i.s i.t)).step (i.β * K.sig)
      rw [hfr]
    have hb := h1.trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _))
    rw [h2] at hb
    rw [hL x]
    exact hb

end ArithmeticCore.E.InfiniteDepthScaling
