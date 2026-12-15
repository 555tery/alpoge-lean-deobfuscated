/- Reading edition
Defines a prime selection property with simultaneous lattice approximation for bounded
expression lists and derives it from explicit or canonical scale hypotheses.
-/

import P.ExplicitBounds.P.PolynomialEvaluationHeightBound
import P.ExplicitBounds.C.CoreHypothesisConstruction
import P.ExplicitBounds.P.PrimeFrameAssembly
import P.ExplicitBounds.P.PairDefectAndFinitePrimeApproximation
import P.ExplicitBounds.E.ExistenceOfStageRepresentatives
import P.ExplicitBounds.M.ModularShearNondegeneracyAndInvariance
import P.ExplicitBounds.R.RuleSystemPrimeShiftBounds
import P.ExplicitBounds.C.CanonicalScaleNumericalBounds
import P.ExplicitBounds.W.WeightedMassBounds
import P.ExplicitBounds.S.StepApproximationParameterBounds
import P.ExplicitBounds.H.HeightAndExponentialParameterBounds
import P.Arithmetic.A.ArithmeticConstraintAndVanishingData
import P.Arithmetic.L.LiftedConstraintLatticeModel
import P.PrimeSelection.L.LatticeRealizationConversions
import P.CoordinateModels.S.SevenSlotWittConstraintDimensions
import P.CoordinateModels.V.ValuedLatticeExpressionError
import P.CoordinateModels.F.FrobeniusDescentForWittPolynomials

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.PrimeBounds
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.E
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)
open AuxiliaryTheory.CoordinateModels (LatticeExpression)
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate (atomCount atomCount_map)

def primeLatticeApproximation (T : RuleSystem) (s : CoordinateModels.InfiniteDepthScaling) (m Q : ℕ) (J :
    ℝ) (𝒲 : List (LatticeExpression (LiftedConstraints.FieldInequalityAt T))) : Prop :=
  ∀ M : ℤ, M ≠ 0 → ArithmeticCore.integerLogHeight M ≤ m * J → ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y e, ArithmeticCore.E.AdmissibleCoordinates T Q J q y e →
    ∃ L : LiftedConstraints.LatticeModel2 T s m (fun v l => ArithmeticCore.integerLogHeight (y v l) / J)
        (35 * m ^ 3) (1 / (1200 * (m : ℝ) ^ 6)),
        ∃ (p : ℕ) (_ : Fact p.Prime) (_ : NeZero p) (W : PrimeCoordinates.ResidueClosureModel p) (ζ :
            EffectiveMixedShimuraModelForm.PrimePowerCombination W T.n) (σ : ℝ)
          (E : G.IsPlaneNorm T.dep → PrimeCoordinates.SampleDomain → ZMod (p ^ T.n)), ¬ (p : ℤ) ∣ q * M ∧
              CoordinateModels.IsAdmissibleZeta ζ (σ ^ 2) ∧
          PrimeCoordinates.Uniform2 (fun ω α => E α ω) ∧ (m : ℝ) ≤ σ ∧ σ ^ 3 ≤ p ∧
          ∀ y' : T.V → T.ι → ℤ, (∀ v, ArithmeticCore.E.scaledCongruence q ((p : ℤ) ^ T.n) (y v) (e v) (y' v)) →
            L.approximatesStageValues T 𝒲 ζ σ E fun v l => ((y' v l : ℤ) : ZMod (p ^ T.n))

variable {A : ArithmeticModel} {d : DegreeTheory A} {T : RuleSystem} {s : CoordinateModels.InfiniteDepthScaling}
    {m Q' : ℕ} {𝒲 : List (LatticeExpression (LiftedConstraints.FieldInequalityAt T))}

theorem prime_approx_of_scale_hypotheses (K : ArithBounds.InfiniteDepthScaling.ScaleParameters d T.n) (hK :
    K.ScaleHypotheses2) (hT : LiftedConstraints.satisfiesStageHypotheses T s m) (hQ : K.Q = 100 * m ^ 3)
    (hQ' : K.Q ^ 12 ≤ Q') (hw : ∀ x ∈ 𝒲, x.everyAtom (LiftedConstraints.FieldInequalityAt.withinBounds T m))
        (hsum : (𝒲.map atomCount).sum ≤ 35 * m ^ 3) :
    primeLatticeApproximation T s m Q' K.J 𝒲 := by
  have hN : K.NumericalBounds3 := hK.numerical_bounds
  obtain ⟨hExplicitBound, hlen, -⟩ := ArithBounds.InfiniteDepthScaling.rule_system_scale_bounds (K :=
      K) (standing_assumptions_of_compatible hT) hQ
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.2 fun h0 => by
    have := hT.hOneLeMulN
    norm_num [h0] at this
  have hMLeQ : m ≤ K.Q :=
    hQ ▸ (Nat.le_self_pow three_ne_zero m).trans (Nat.le_mul_of_pos_left _ (by norm_num))
  intro M hM hMHeightBound
  have hMAbsLe : |(M : ℝ)| ≤ Real.exp (K.Q * K.J) := (ArithBounds.abs_le_exp_of_log_height_le hMHeightBound).trans
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast hMLeQ) hN.j_pos.le))
  obtain ⟨a, haM, haSpec⟩ := hK.exists_primeFrame_for_weights hExplicitBound (T.rules.map (·.ω)) M
    (by rwa [List.length_map]) hM hMAbsLe
  refine ⟨a.q, a.q.2, haM, (hN.parameter_bounds a.q a.mem).2, fun y e hy => ?_⟩
  obtain ⟨hle, hadm, -, -⟩ := ArithBounds.InfiniteDepthScaling.rescaled_shift_bounds T a Q' y e hN hQ' hy
  obtain ⟨V⟩ := a.nonempty_stage_representatives hK hExplicitBound
  obtain ⟨L, hL⟩ := V.exists_coreHypothesis_matching_eval T s m Q' y e hK (standing_assumptions_of_compatible hT) hQ hQ' hy fun r hr =>
    haSpec r.ω (List.mem_map.2 ⟨r, hr, rfl⟩) fun l => (hy.wt r hr l).imp_right And.left
  refine ⟨toCompatLattice L, ?_⟩
  let g : LiftedConstraints.FieldInequalityAt T → G.StageDatum T.dep (T.ι → ℤ) :=
    G.StageDatum.map fun v : LiftedConstraints.CoordinateFamily T =>
        ArithBounds.InfiniteDepthScaling.scaleCoordinates a.q a.exponent2 y e v.1
  have hMappedValid : ∀ x ∈ 𝒲.map (·.map g), x.everyAtom a.admissibleStage := by
    intro x hx
    obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.1 hx
    exact LatticeExpression.everyAtom.compose_sum (q := fun i => a.admissibleStage (g i)) (fun i hi =>
        (LatticeExpression.everyAtom_atom _ _).2 hi)
      ((hw x₀ hx₀).mono fun i hi => ⟨hadm i.y.1, hi.1, hi.2.1⟩)
  have hMappedSumLe : ((𝒲.map (·.map g)).map atomCount).sum ≤ K.Q := by
    simp only [List.map_map, Function.comp_def, atomCount_map, hQ]
    exact hsum.trans (Nat.mul_le_mul_right _ (by norm_num))
  obtain ⟨P, hPBound, hPrimeBound, hTwoPLe, E, hE, hReductionBound⟩ :=
    V.exists_prime_approx_eval_vals hN hExplicitBound (𝒲.map (·.map g)) M hMappedValid hMappedSumLe hM hMAbsLe
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have : NeZero (P : ℕ) := ⟨P.2.ne_zero⟩
  have : NeZero ((P : ℕ) ^ T.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have hunit : IsUnit ((a.q : ℕ) : ZMod ((P : ℕ) ^ T.n)) :=
    (ZMod.isUnit_iff_coprime _ _).2 <| Nat.Coprime.pow_right _ <|
      (Nat.coprime_primes a.q.2 P.2).2 fun hq => hPrimeBound (Subtype.ext hq.symm)
  have hσ := hN.level_scale_bounds
  refine ⟨P, inferInstance, inferInstance, A.res P, K.level.frame2 P, K.levelScale,
    ArithBounds.InfiniteDepthScaling.shearAndScaleResidues a.q a.exponent2 0 E, ?_, ?_,
    ArithBounds.InfiniteDepthScaling.nondegenerate_scaledShiftMod a.exponent2 0 E hunit hE, ?_, ?_, ?_⟩
  · intro hdvd
    rcases (Nat.prime_iff_prime_int.1 P.2).dvd_or_dvd hdvd with hd | hd
    · exact hPrimeBound <| Subtype.ext <|
        (Nat.prime_dvd_prime_iff_eq P.2 a.q.2).1 (Int.natCast_dvd_natCast.1 hd)
    · exact hTwoPLe hd
  · rw [hN.level_scale_sq]
    exact K.level.isExact P hPBound
  · have h2 : 100 * (K.Q : ℝ) ≤ K.lambdaScale := by
      simpa using (hN.hundred_mul_q_pow_le_real (i := 1) (j := 60) (by norm_num)).trans hN.hQPowLower
    have h1 : (m : ℝ) ≤ K.Q := by exact_mod_cast hMLeQ
    linarith [hσ.1, hN.qpow_pos]
  · calc K.levelScale ^ 3 ≤ K.lambdaScale ^ 3 :=
          pow_le_pow_left₀ hN.level_scale_pos.le (by linarith [hσ.2, hN.lambda_pos]) 3
      _ ≤ _ := (hN.parameter_bounds P hPBound).1
  · intro y' hy' x hx
    have hPowMulCongr : ∀ {N k e : ℕ} {z z' : ℤ}, e ≤ k → (a.q : ℤ) ^ e * z' ≡ z [ZMOD (N : ℤ)] →
        ((a.q : ℕ) : ZMod N) ^ k * ((z' : ℤ) : ZMod N) =
          ((z * ((a.q : ℕ) : ℤ) ^ (k - e) : ℤ) : ZMod N) := by
      intro N k e z z' he h
      have h₂ := (ZMod.intCast_eq_intCast_iff _ _ N).2 h
      push_cast at h₂ ⊢
      rw [← Nat.sub_add_cancel he, pow_add, mul_assoc, h₂, Nat.add_sub_cancel, mul_comm]
    have hfr : ∀ v, G.survives T.dep (fun l => ((y' v l : ℤ) : ZMod ((P : ℕ) ^ T.n)))
        (ArithBounds.InfiniteDepthScaling.shearAndScaleResidues a.q a.exponent2 0 E) =
          ArithBounds.InfiniteDepthScaling.shearAndScaleResidues a.q a.exponent2
              (ArithBounds.InfiniteDepthScaling.scaleCoordinates a.q a.exponent2 y e v) E :=
      fun v => ArithBounds.InfiniteDepthScaling.survives_scaledShiftMod_zero a.exponent2 _ E hunit _ fun l =>
        hPowMulCongr (hle v l) (by rw [Nat.cast_pow]; exact hy' v l)
    have h3 : (6 : ℝ) / (K.Q : ℝ) ^ 4 ≤ 1 / (1200 * (m : ℝ) ^ 6) := by
      have hQEq : (K.Q : ℝ) = 100 * (m : ℝ) ^ 3 := by exact_mod_cast hQ
      have hOneLeM6 : (1 : ℝ) ≤ (m : ℝ) ^ 6 := one_le_pow₀ (by exact_mod_cast hm1)
      rw [div_le_div_iff₀ (hN.q_pow_pos 4) (by positivity), hQEq]
      nlinarith [mul_le_mul_of_nonneg_left hOneLeM6 (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 6)]
    have hb := (hReductionBound _ (List.mem_map.2 ⟨x, hx, rfl⟩)).trans
      (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _))
    have h2 : (x.map g).eval (fun i => a.residueStep i.y i.s i.t (i.β * K.levelScale) P E) =
        (x.map (G.StageDatum.map fun v : LiftedConstraints.CoordinateFamily T =>
            fun l => ((y' v.1 l : ℤ) : ZMod ((P : ℕ) ^ T.n)))).eval
          (G.stageSubspace (K.level.frame2 P) (ArithBounds.InfiniteDepthScaling.shearAndScaleResidues a.q
              a.exponent2 0 E) K.levelScale) := by
      rw [LatticeExpression.eval_map2, LatticeExpression.eval_map2]
      congr 1
      funext i
      exact congrArg
          (fun F => (K.level.frame2 P F (G.wt T.dep i.s i.t)).step (i.β * K.levelScale))
        (hfr i.y.1).symm
    rw [atomCount_map] at hb
    have hL' : ValuedLattice.val (x.eval (toCompatLattice L).val) =
        ValuedLattice.val ((x.map g).eval V.stageSubobject) := hL x
    rwa [hL', ← h2]

theorem prime_approx_of_canonical_scale {S : ArithBounds.PrimeFrameData d T.n} {b C : ℕ} {J t : ℝ} (pre :
    ArithBounds.InfiniteDepthScaling.CanonicalScaleConditions S b C J t (100 * m ^ 3))
    (hT : LiftedConstraints.satisfiesStageHypotheses T s m) (tol : (100 * m ^ 3) ^ 12 ≤ Q') (hw : ∀ x ∈ 𝒲,
        x.everyAtom (LiftedConstraints.FieldInequalityAt.withinBounds T m))
    (hsum : (𝒲.map atomCount).sum ≤ 35 * m ^ 3) : primeLatticeApproximation T s m Q' J 𝒲 :=
  prime_approx_of_scale_hypotheses (ArithBounds.InfiniteDepthScaling.canonicalParameters S b J t (100 * m ^ 3))
    ⟨pre.numerical_bounds, pre.weightedMass_scale_spec, pre.params_step_approx_spec, pre.params_height_approx_spec⟩
    hT rfl tol hw hsum

end ArithmeticCore.PrimeBounds
