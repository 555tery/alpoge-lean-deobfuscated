/- Reading edition
Shows that evaluating a lattice expression depends only on values at atoms satisfying a
predicate, and combines frame, Liouville, congruence and paired-process ingredients into
the final bounded slope conclusion.
-/

import P.NumberFields.B.BoundedSlopeProofDependencies
import P.NumberFields.A.AdmissibleValueContextInequalitiesPart3
import P.Arithmetic.I.InfiniteDepthScalingLawAssemblyPart2

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone NumberField HeightElimination
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)
open AuxiliaryTheory.CoordinateModels (LatticeExpression)
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate (atomCount atomCount_map)

namespace BoundedSlopeConclusion

theorem eval_congr_of_atoms {α L : Type} [Lattice L] {f f' : α → L} {q : α → Prop} {x : LatticeExpression α} (hx : x.everyAtom q)
    (h : ∀ i, q i → f i = f' i) : x.eval f = x.eval f' := by
  induction x with
  | atom i => exact h i hx
  | sup x y ih ih' => exact congrArg₂ (· ⊔ ·) (ih hx.1) (ih' hx.2)
  | inf x y ih ih' => exact congrArg₂ (· ⊓ ·) (ih hx.1) (ih' hx.2)

theorem is_unit_cast_prime_of_ne {p q : ℕ} [Fact p.Prime] (hq : q.Prime) (hNonzero : q ≠ p) :
    IsUnit ((q : ℕ) : ResidueClosureWittVectors p) := by
  refine WittVector.isUnit_of_coeff_zero_ne_zero _ ?_
  rw [← WittVector.constantCoeff_apply, map_natCast]
  intro h
  have h' := (CharP.cast_eq_zero_iff (PrimeCoordinates.PrimeFieldClosure p) p q).1 h
  exact hNonzero ((Nat.prime_dvd_prime_iff_eq Fact.out hq).1 h').symm

end BoundedSlopeConclusion

open BoundedSlopeConclusion in
theorem frame_and_liouville_assembly : liouvilleChainImplication := by
  intro hFirstIngredient hSecondIngredient hPairedProcess hPrimeFrame hFrameEvaluation hIndependentConseq hJointStepConseq congruence
    liouville reduction pairedConsequence A T K s m Q' hK hT hSetup20 hQ hQ' M hM hLogHeight2
  have hN : K.Admissible6 := hK.num
  obtain ⟨hFormula, hlen, hcard, -, vertexAtPlace, hVertexProp, hPathAux, hPathSpec⟩ := hFirstIngredient T K s m hT hQ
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
  have hMBound : logNorm2 M ≤ K.Q * K.J :=
    hLogHeight2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hMLeQ) hN.j_pos.le)
  obtain ⟨a, haM, hAProp⟩ := hPrimeFrame K T.dep T.τ hK hFormula (T.rules.map (·.ω)) M
    (by rw [List.length_map]; exact hlen) hM hMBound
  refine ⟨a.q, a.q.2, a.le, ?_⟩
  intro y e hy
  obtain ⟨m₀, c, hc⟩ := hSecondIngredient T a Q' M vertexAtPlace y e hK hQ' hVertexProp hcard hy
  obtain ⟨V⟩ := hFrameEvaluation a hK hFormula
  have hRuleMem : ∀ r ∈ T.rules, r.z ∈ vertexAtPlace ∧ a.HasAlmostFixedWeightedPoint r.ω := fun r hr =>
    ⟨hPathAux r hr, hAProp r.ω (List.mem_map.2 ⟨r, hr, rfl⟩) fun l => (hy.wt r hr l).imp_right And.left⟩
  obtain ⟨L, hL⟩ := pairedConsequence T a V s m Q' M m₀ vertexAtPlace y e c hN hT hSetup20 hQ hM haM hy hRuleMem hc
    (hIndependentConseq a hN hFormula V) (hJointStepConseq a hN hFormula V) (congruence a hN hFormula V) (liouville a hN hFormula V)
  refine ⟨L, ?_⟩
  obtain ⟨hw, hsum, -⟩ := ArithmeticCore.E.InfiniteDepthScaling.infinite_depth_scaling_laws.cmFieldPropertiesProof T s m hT
  let g : E.LiftedConstraints.FieldInequalityAt T → G.StageDatum T.dep (T.ι → K.C → ℤ) :=
    G.StageDatum.map fun v : E.LiftedConstraints.CoordinateFamily T => c v.1
  have hMapProp : ∀ x ∈ (E.LiftedConstraints.cmFieldPropertiesProof T s).map (fun x => x.map g), x.everyAtom a.withinBounds := by
    intro x hx
    obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.1 hx
    exact LatticeExpression.everyAtom.compose_sum (q := fun i => a.withinBounds (g i)) (fun i hi => (LatticeExpression.everyAtom_atom _ _).2 hi)
      ((hw x₀ hx₀).1.mono fun i hi => ⟨hc.adm i.y.1, ⟨hi.1, hi.2.1⟩⟩)
  have hSumLe : (((E.LiftedConstraints.cmFieldPropertiesProof T s).map fun x => x.map g).map atomCount).sum ≤ K.Q := by
    rw [List.map_map]
    have hf : (atomCount ∘ fun x : LatticeExpression (E.LiftedConstraints.FieldInequalityAt T) => x.map g) = atomCount :=
      funext fun x => atomCount_map g x
    rw [hf, hQ]
    exact hsum.trans (Nat.mul_le_mul_right _ (by norm_num))
  obtain ⟨P, hPBound, hPrimeBound, hTwoPLe, hPm, E', hEPrime, hReductionBound⟩ :=
    reduction a hN hFormula V ((E.LiftedConstraints.cmFieldPropertiesProof T s).map fun x => x.map g) M hMapProp hSumLe hM hMBound m₀ hc.ne.1
      hc.ne.2
  have hQUnit : IsUnit (((a.q : ℕ) : ℕ) : ResidueClosureWittVectors P.1) :=
    is_unit_cast_prime_of_ne a.q.2 fun h => hPrimeBound (Subtype.ext h.symm)
  obtain ⟨w, hWSpec, hWVal⟩ :=
    hPairedProcess K T.dep P E' (fun l => P.2 m₀ * ((a.q : ℕ) : ResidueClosureWittVectors P.1) ^ a.SubmodulesInCoordinateSpan l) hPBound hEPrime fun l =>
      hPm.mul (hQUnit.pow _)
  have hσ := hN.sig_bounds
  refine ⟨(P.1 : ℕ), inferInstance, ⟨P.1.2.ne_zero⟩, A.upper_companion P, K.S.ζ P.1, K.S.ξ P.1, K.sig, K.S.lam,
    P.2, IsPlaneNorm T.dep × K.C, inferInstance, inferInstance, E', w, fun h => hPrimeBound (Subtype.ext h), hTwoPLe,
    ?_, hEPrime, hWSpec, ?_, ?_, ?_⟩
  · rw [ValueContext.Admissible6.sig_sq]
    exact K.S.cont P hPBound
  · have h1 : (m : ℝ) ≤ K.Q := by exact_mod_cast hMLeQ
    have h2 : 100 * (K.Q : ℝ) ≤ K.lam := by
      have h := hN.hundred_mul_pow_le_pow (i :=   1) (j := 60) (by norm_num)
      rw [pow_one] at h
      exact h.trans hN.logEventually
    linarith [hσ.1, hN.qpow_pos]
  · calc K.sig ^ 3 ≤ K.lam ^ 3 :=
          pow_le_pow_left₀ hN.sig_pos.le (by linarith [hσ.2, hN.eventually_lam_pos]) 3
      _ ≤ _ := (hN.joinShiftedUnit P hPBound).1
  · intro y' hy' x hx
    have hyz : ∀ v ∈ vertexAtPlace, ∀ l, P.2 m₀ * ((a.q : ℕ) : ResidueClosureWittVectors P.1) ^ a.SubmodulesInCoordinateSpan l * y' v l =
        P.2 (K.val (c v l)) := by
      intro v hVMem l
      rw [hc.val v hVMem l, map_mul, map_mul, map_pow, map_natCast, ← hy' v l,
        ← pow_sub_mul_pow _ (hc.le v l)]
      ring
    have h3 : (6 : ℝ) / (K.Q : ℝ) ^ 4 ≤ 1 / (1200 * (m : ℝ) ^ 6) := by
      have hQEq : (K.Q : ℝ) = 100 * (m : ℝ) ^ 3 := by exact_mod_cast hQ
      have hOneLeM6 : (1 : ℝ) ≤ (m : ℝ) ^ 6 := one_le_pow₀ (by exact_mod_cast hm1)
      rw [div_le_div_iff₀ (hN.prime_pow_real_pos 4) (by positivity), hQEq]
      have hPowExpand : (100 * (m : ℝ) ^ 3) ^ 4 = 10 ^ 8 * ((m : ℝ) ^ 6 * (m : ℝ) ^ 6) := by ring
      rw [hPowExpand]
      nlinarith [mul_le_mul_of_nonneg_left hOneLeM6 (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 6)]
    have h1 := hReductionBound _ (List.mem_map.2 ⟨x, hx, rfl⟩)
    rw [atomCount_map] at h1
    have h2 : (x.map g).eval (fun i => exponent_arith_bound K i.y i.s i.t (i.β * K.sig) P E') =
        (x.map (G.StageDatum.map fun v : E.LiftedConstraints.CoordinateFamily T => y' v.1)).eval
          (stageSubmodule2 (K.S.ξ P.1) E' w K.sig) := by
      rw [LatticeExpression.eval_map2, LatticeExpression.eval_map2]
      exact eval_congr_of_atoms (hPathSpec x hx) fun i hi => (hWVal (c i.y.1) (y' i.y.1) i.s i.t i.β
        (hyz i.y.1 hi)).symm
    have hb := h1.trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _))
    rw [h2] at hb
    rw [hL x]
    exact hb

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
