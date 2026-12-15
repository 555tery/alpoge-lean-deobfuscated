/- Reading edition
Uses averaged discretizations and finite enumerations of projective points to establish
supermodularity and pushforward inequalities for family scores and their Frobenius
normalizations.
-/

module

public import P.Auxiliary.P.ProjectiveFiltrationPairingTransformations
public import P.AdditionalResults.S.SingleModuleReexportJ
public import P.Auxiliary.F.FiltrationDiscretizationAndMetricBounds

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace LocalModels
namespace FiltrationScoreEstimates
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {k : ℕ}

theorem chartMatrix_det_ne_zero (v : OnePoint K) : (chartMatrix v).det ≠ 0 := by
  rw [det_chartMatrix]
  exact one_ne_zero

theorem chartMatrix_rows_independent {v w : OnePoint K} (h : v ≠ w) :
    chartMatrix v 0 0 * chartMatrix w 0 1 ≠ chartMatrix v 0 1 * chartMatrix w 0 0 := by
  induction v using OnePoint.rec <;> induction w using OnePoint.rec
  · exact absurd rfl h
  · simp [chartMatrix]
  · simp [chartMatrix]
  · simpa [chartMatrix] using fun e => h (congrArg _ e.symm)

structure PointEnumeration (N : Finset (OnePoint K)) (nd : Fin k → OnePoint K) : Prop where
  inj : Function.Injective nd
  mem : ∀ v, v ∈ N ↔ v ∈ Set.range nd

omit [Field K] in
theorem canonical_point_enumeration (N : Finset (OnePoint K)) : PointEnumeration N fun i : Fin N.card => (N.equivFin.symm i).1 where
  inj := Subtype.val_injective.comp N.equivFin.symm.injective
  mem v := ⟨fun h => ⟨N.equivFin ⟨v, h⟩, by simp⟩, by rintro ⟨i, rfl⟩; exact (N.equivFin.symm i).2⟩

omit [Field K] in
theorem PointEnumeration.sum_eq_sum_enum {N : Finset (OnePoint K)} {nd : Fin k → OnePoint K} (h :
    PointEnumeration N nd) (F : OnePoint K → ℝ) :
    ∑ v ∈ N, F v = ∑ i, F (nd i) :=
  (Finset.sum_bij (fun i _ => nd i) (fun i _ => (h.mem _).2 ⟨i, rfl⟩) (fun _ _ _ _ e => h.inj e)
    (fun v hVMem => by simpa using (h.mem v).1 hVMem) fun _ _ => rfl).symm

def chartData {nd : Fin k → OnePoint K} (inj : Function.Injective nd) (z : Fin k → M.F) (R : Fin k → ℕ)
    (int : ∀ v, IsIntegerStep (z v) (R v)) : Data2 M k where
  g v := chartMatrix (nd v)
  det _ := chartMatrix_det_ne_zero _
  pairwise_first_rows_independent _ _ h := chartMatrix_rows_independent (inj.ne h)
  z := z
  R := R
  int := int

def familyScore (nd : Fin k → OnePoint K) (z : Fin k → M.F) (𝔟 : SaturatedFamily M) : ℝ :=
  ∑ v, 𝔟.localPairing (chartMatrix (nd v)) (z v) - 𝔟.degree4

theorem chartData_familyScore {nd : Fin k → OnePoint K} (inj : Function.Injective nd) (z : Fin k → M.F) (R : Fin k → ℕ)
    (int : ∀ v, IsIntegerStep (z v) (R v)) (𝔟 : SaturatedFamily M) : (chartData inj z R int).familyScore 𝔟 = familyScore nd z 𝔟 := by
  simp only [familyScore, 𝔟.localPairing_eq_truncated (chartMatrix_det_ne_zero _) (int _)]
  rfl

def shiftDiscretize (θ : ℝ) (z : M.F) : M.F := (z.translate2 θ).discretize 1 0 one_pos

theorem shiftDiscretize_step (θ : ℝ) (z : M.F) (a : ℝ) : (shiftDiscretize θ z).step a = z.step (⌈a⌉ - θ) := by
  simp [shiftDiscretize]

theorem shiftDiscretize_boundedBy {z : M.F} {R : ℝ} (h : z.SupportedIn R) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    IsIntegerStep (shiftDiscretize θ z) (⌈R⌉₊ + 1) := by
  refine ⟨fun a => by simp only [shiftDiscretize_step, Int.ceil_intCast], ?_, ?_⟩ <;> rw [shiftDiscretize_step]
  · refine h.low _ ?_
    rw [← Int.cast_natCast, ← Int.cast_neg, Int.ceil_intCast]
    push_cast
    linarith [Nat.le_ceil R, hθ.1]
  · refine h.high _ ?_
    have := Int.le_ceil (((⌈R⌉₊ + 1 : ℕ) : ℝ) + 1)
    push_cast at this ⊢
    linarith [Nat.le_ceil R, hθ.2]

theorem intervalIntegrable_localPairing (𝔟 : SaturatedFamily M) (v : OnePoint K) (z : M.F) :
    IntervalIntegrable (fun θ => 𝔟.localPairing (chartMatrix v) (shiftDiscretize θ z)) volume 0 1 := by
  refine Monotone.intervalIntegrable fun θ θ' h => 𝔟.localPairing_mono2 (chartMatrix_det_ne_zero v) fun a => ?_
  rw [shiftDiscretize_step, shiftDiscretize_step]
  exact z.anti (sub_le_sub_left h _)

theorem intervalIntegrable_sum_localPairing (nd : Fin k → OnePoint K) (z : Fin k → M.F) (𝔟 : SaturatedFamily M) :
    IntervalIntegrable (fun θ => ∑ v, 𝔟.localPairing (chartMatrix (nd v)) (shiftDiscretize θ (z v))) volume 0 1 := by
  simpa only [Finset.sum_fn] using IntervalIntegrable.sum Finset.univ
    fun v _ => intervalIntegrable_localPairing 𝔟 (nd v) (z v)

theorem intervalIntegrable_familyScore (nd : Fin k → OnePoint K) (z : Fin k → M.F) (𝔟 : SaturatedFamily M) :
    IntervalIntegrable (fun θ => familyScore nd (fun v => shiftDiscretize θ (z v)) 𝔟) volume 0 1 :=
  (intervalIntegrable_sum_localPairing nd z 𝔟).sub intervalIntegrable_const

theorem familyScore_eq_integral (nd : Fin k → OnePoint K) (z : Fin k → M.F) (𝔟 : SaturatedFamily M) :
    familyScore nd z 𝔟 = ∫ θ in (0 : ℝ)..1, familyScore nd (fun v => shiftDiscretize θ (z v)) 𝔟 := by
  simp only [familyScore]
  rw [intervalIntegral.integral_sub (intervalIntegrable_sum_localPairing nd z 𝔟) intervalIntegrable_const,
    intervalIntegral.integral_finsetSum fun v _ => intervalIntegrable_localPairing 𝔟 (nd v) (z v)]
  simp only [𝔟.localPairing_eq_integral_discretize (chartMatrix_det_ne_zero _) (z _), shiftDiscretize,
      intervalIntegral.integral_const, sub_zero, one_smul]

variable [Infinite K] {nd : Fin k → OnePoint K} {z : Fin k → M.F} {R : ℝ} {𝔟 otherFamily2 : SaturatedFamily M}

theorem familyScore_add_le_join_inf (inj : Function.Injective nd) (hz : ∀ v, (z v).SupportedIn R) (h :
    𝔟.HasFiniteDegree) (h' : otherFamily2.HasFiniteDegree) :
    familyScore nd z 𝔟 + familyScore nd z otherFamily2 ≤ familyScore nd z (𝔟.join2 otherFamily2) +
        familyScore nd z (𝔟.inf2 otherFamily2) := by
  simp only [familyScore_eq_integral nd z,
    ← intervalIntegral.integral_add (intervalIntegrable_familyScore nd z _) (intervalIntegrable_familyScore nd z _)]
  refine intervalIntegral.integral_mono_on zero_le_one
    ((intervalIntegrable_familyScore nd z _).add (intervalIntegrable_familyScore nd z _))
    ((intervalIntegrable_familyScore nd z _).add (intervalIntegrable_familyScore nd z _)) fun θ hθ => ?_
  simpa only [chartData_familyScore] using
    (chartData inj _ _ fun v => shiftDiscretize_boundedBy (hz v) hθ).familyScore_add_le_join_inf h h'

theorem familyScore_le_pushforward {M' : FiniteRankModel.{0} K} (d : FiniteRankModel.DimensionPreservingMap M M')
    (inj : Function.Injective nd) (hz : ∀ v, (z v).SupportedIn R)
    (hz' : ∀ v, (d.toFiltration3 (z v)).SupportedIn R) (h : 𝔟.HasFiniteDegree) :
    familyScore nd z 𝔟 ≤ familyScore nd (fun v => d.toFiltration3 (z v)) (𝔟.pushforward2 d) := by
  rw [familyScore_eq_integral, familyScore_eq_integral nd fun v => d.toFiltration3 (z v)]
  refine intervalIntegral.integral_mono_on zero_le_one (intervalIntegrable_familyScore nd z _)
    (intervalIntegrable_familyScore nd _ _) fun θ hθ => ?_
  simpa only [chartData_familyScore] using (chartData inj _ _ fun v => shiftDiscretize_boundedBy (hz v) hθ).familyScore_le_pushforward d
    (chartData inj _ _ fun v => shiftDiscretize_boundedBy (hz' v) hθ) rfl rfl (fun _ => rfl) h

variable (Λ : FrobeniusData K)

omit [Infinite K] in
theorem Q_zero : Λ.Q 0 = 1 := by simp [FrobeniusData.Q]
omit [Infinite K] in
theorem Q_succ (f : ℕ) : Λ.Q (f + 1) = Λ.q * Λ.Q f := by simp [FrobeniusData.Q, pow_succ']
omit [Infinite K] in
theorem frobeniusRoot_injective (f : ℕ) : Function.Injective (Λ.exists_root_of_pow_eq f) := Function.LeftInverse.injective (Λ.up_down2 f)

def frobeniusFamilyScore (N : Finset (OnePoint K)) (z : OnePoint K → M.F) (f : ℕ) (𝔟 : SaturatedFamily M) : ℝ :=
  ∑ v ∈ N, 𝔟.normalizedEvalAt Λ f v (z v) - 𝔟.degree4 / Λ.Q f

variable {N : Finset (OnePoint K)} {z : OnePoint K → M.F}

omit [Infinite K] in
theorem PointEnumeration.frobeniusFamilyScore_eq_div (hN : PointEnumeration N nd) (z : OnePoint K → M.F) (f : ℕ) (𝔟 : SaturatedFamily M) :
    frobeniusFamilyScore Λ N z f 𝔟 = familyScore (Λ.exists_root_of_pow_eq f ∘ nd) (fun i => Λ.Q f • z (nd i)) 𝔟 / Λ.Q f := by
  rw [frobeniusFamilyScore, familyScore, hN.sum_eq_sum_enum, sub_div, Finset.sum_div]
  rfl

theorem frobeniusFamilyScore_supermodular (hz : ∀ v, (z v).SupportedIn R) (f : ℕ) (h : 𝔟.HasFiniteDegree) (h' :
    otherFamily2.HasFiniteDegree) :
    frobeniusFamilyScore Λ N z f 𝔟 + frobeniusFamilyScore Λ N z f otherFamily2 ≤ frobeniusFamilyScore Λ N z f
        (𝔟.join2 otherFamily2) + frobeniusFamilyScore Λ N z f (𝔟.inf2 otherFamily2) := by
  simp only [(canonical_point_enumeration N).frobeniusFamilyScore_eq_div, ← add_div]
  exact div_le_div_of_nonneg_right (familyScore_add_le_join_inf ((frobeniusRoot_injective Λ f).comp (canonical_point_enumeration N).inj)
    (fun _ => (hz _).smul _) h h') (Λ.Q f).coe_nonneg

omit [Infinite K] in
theorem toFiltration_preserves_bound {M' : FiniteRankModel.{0} K} (d : FiniteRankModel.DimensionPreservingMap M M')
    {y : M.F} (h : y.SupportedIn R) : (d.toFiltration3 y).SupportedIn R where
  low a ha := (congrArg (d.inducedMap Unit) (h.low a ha)).trans (d.split_top Unit)
  high a ha := (congrArg (d.inducedMap Unit) (h.high a ha)).trans (Filtration2.map_bot_of_val_eq _ (d.rank_split_eq Unit))

theorem frobeniusFamilyScore_le_pushforward {M' : FiniteRankModel.{0} K} (d : FiniteRankModel.DimensionPreservingMap M M')
    (hz : ∀ v, (z v).SupportedIn R) (f : ℕ) (h : 𝔟.HasFiniteDegree) :
    frobeniusFamilyScore Λ N z f 𝔟 ≤ frobeniusFamilyScore Λ N (fun v => d.toFiltration3 (z v)) f (𝔟.pushforward2 d) := by
  simp only [(canonical_point_enumeration N).frobeniusFamilyScore_eq_div,
      FiniteRankModel.DimensionPreservingMap.toFiltration3, ← Filtration2.map_smul2]
  exact div_le_div_of_nonneg_right (familyScore_le_pushforward d ((frobeniusRoot_injective Λ f).comp (canonical_point_enumeration N).inj)
    (fun _ => (hz _).smul _) (fun _ => toFiltration_preserves_bound d ((hz _).smul _)) h) (Λ.Q f).coe_nonneg

end FiltrationScoreEstimates
end LocalModels
end AuxiliaryTheory
