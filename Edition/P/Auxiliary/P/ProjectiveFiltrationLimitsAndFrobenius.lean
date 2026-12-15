/- Reading edition
Proves continuity of local pairings, establishes Cauchy and limit properties for
qualifying projective filtrations, and derives score scaling and descent under iterated
Frobenius.
-/

module

public import P.Auxiliary.P.ProjectiveFiltrationScoreStability

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace LocalModels
namespace ProjectiveFiltrationLimits
variable {K : Type} [Field K] [Infinite K] {Λ : FrobeniusData K} {M : FiniteRankModel.{0} K}

theorem localPairing_sub_le2 (s : OnePoint K) (z z' : M.F) (ξ compositeMap : ProjectiveFiltration Λ M) :
    ProjectiveFiltration.localPairing s z ξ - ProjectiveFiltration.localPairing s z' compositeMap ≤ dist z z' *
        norm2 ξ + norm2 z' * dist ξ compositeMap := by
  linarith [ProjectiveFiltration.local_pairing_sub_le_dist_mul_norm ξ s z z',
      ProjectiveFiltration.local_pairing_sub_le_norm_mul_dist ξ compositeMap s z']

theorem tendsto_localPairing {α : Type*} {l : Filter α} (s : OnePoint K) {z : α → M.F} {y : M.F} {ξ : α → ProjectiveFiltration Λ M}
    {η : ProjectiveFiltration Λ M} (hz : Tendsto z l (𝓝 y)) (hξ : Tendsto ξ l (𝓝 η)) :
    Tendsto (fun i => ProjectiveFiltration.localPairing s (z i) (ξ i)) l (𝓝 (ProjectiveFiltration.localPairing s y η)) := by
  have up : Tendsto (fun i => ProjectiveFiltration.localPairing s y η + (dist (z i) y * norm2 (ξ i) + norm2 y * dist (ξ i) η)) l
      (𝓝 (ProjectiveFiltration.localPairing s y η + (dist y y * norm2 η + norm2 y * dist η η))) := by
    unfold norm2
    exact (((hz.dist tendsto_const_nhds).mul (hξ.dist tendsto_const_nhds)).add
      ((hξ.dist tendsto_const_nhds).const_mul _)).const_add _
  have low : Tendsto (fun i => ProjectiveFiltration.localPairing s y η - (dist y (z i) * norm2 η + norm2 (z i) * dist η (ξ i))) l
      (𝓝 (ProjectiveFiltration.localPairing s y η - (dist y y * norm2 η + norm2 y * dist η η))) := by
    unfold norm2
    exact (((tendsto_const_nhds.dist hz).mul_const _).add
      ((hz.dist tendsto_const_nhds).mul (tendsto_const_nhds.dist hξ))).const_sub _
  simp only [dist_self, zero_mul, mul_zero, add_zero, sub_zero] at up low
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le low up
    (fun i => by linarith [localPairing_sub_le2 s y (z i) η (ξ i)]) fun i => by linarith [localPairing_sub_le2 s (z i) y (ξ i) η]

theorem tendsto_scaled_inner {α X : Type*} [MetricSpace X] [MetricCone X] {l : Filter α} {x y : α → X} {a b : X}
    (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 b)) : Tendsto (fun i => pairing2 (x i) (y i)) l (𝓝 (pairing2 a b)) := by
  unfold pairing2 norm2
  exact ((((hx.dist tendsto_const_nhds).pow 2).add ((hy.dist tendsto_const_nhds).pow 2)).sub
    ((hx.dist hy).pow 2)).div_const 2

variable {N : Finset (OnePoint K)} {z : ℕ → OnePoint K → M.F} {y : OnePoint K → M.F} {h : ℕ → ProjectiveFiltration Λ M}

theorem cauchySeq_of_pointwise_tendsto (H : ∀ n, ProjectiveFiltration.IsSupportingFiltration N (z n) (h n)) (hz :
    ∀ v ∈ N, Tendsto (z · v) atTop (𝓝 (y v))) :
    CauchySeq h := by
  have sum : Tendsto (fun m : ℕ × ℕ => ∑ v ∈ N, dist (z m.1 v) (z m.2 v)) atTop (𝓝 (∑ v ∈ N, dist (y v) (y v))) :=
    tendsto_finsetSum N fun v hWitness =>
      ((hz v hWitness).comp (prod_atTop_atTop_eq (α := ℕ) (β := ℕ) ▸ tendsto_fst)).dist
        ((hz v hWitness).comp (prod_atTop_atTop_eq (α := ℕ) (β := ℕ) ▸ tendsto_snd))
  simp only [dist_self, Finset.sum_const_zero] at sum
  exact cauchySeq_iff_tendsto_dist_atTop_0.2
    (squeeze_zero (fun _ => dist_nonneg) (fun m => (H m.1).dist_le2 (H m.2)) sum)

theorem filtration_condition_of_tendsto (H : ∀ n, ProjectiveFiltration.IsSupportingFiltration N (z n) (h n))
    (hz : ∀ v ∈ N, Tendsto (z · v) atTop (𝓝 (y v)))
    {g : ProjectiveFiltration Λ M} (hg : Tendsto h atTop (𝓝 g)) : ProjectiveFiltration.IsSupportingFiltration N y g := by
  have le : ∀ ξ : ProjectiveFiltration Λ M, ξ.HasFiniteDegree2 → ProjectiveFiltration.filtrationScore N y ξ ≤ pairing2 ξ g := fun ξ hξ =>
    le_of_tendsto_of_tendsto' ((tendsto_finsetSum N fun v hWitness =>
      tendsto_localPairing v (hz v hWitness) tendsto_const_nhds).sub_const ξ.degree4) (tendsto_scaled_inner tendsto_const_nhds hg)
      fun n => (H n).le ξ hξ
  have dg : Tendsto (fun n => (h n).degree4) atTop (𝓝 (∑ v ∈ N, ProjectiveFiltration.localPairing v (y v) g - pairing2 g g)) := by
    refine ((tendsto_finsetSum N fun v hWitness => tendsto_localPairing v (hz v hWitness) hg).sub
        (tendsto_scaled_inner hg hg)).congr fun n => ?_
    have := (H n).eq
    rw [ProjectiveFiltration.filtrationScore] at this
    rw [inner_self]
    linarith
  have Dg : Tendsto (fun n => (h n).extendedDegree) atTop (𝓝 (ENNReal.ofReal (∑ v ∈ N,
      ProjectiveFiltration.localPairing v (y v) g - pairing2 g g))) :=
    (ENNReal.tendsto_ofReal dg).congr fun n => ENNReal.ofReal_toReal (H n).fin
  have hLiminfBound := (g.extendedDegree_le_liminf h hg).trans_eq Dg.liminf_eq
  have fin : g.HasFiniteDegree2 := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hLiminfBound
  have hEnergyBound : g.degree4 ≤ ∑ v ∈ N, ProjectiveFiltration.localPairing v (y v) g - pairing2 g g :=
    ENNReal.toReal_le_of_le_ofReal (ge_of_tendsto' dg fun n => ENNReal.toReal_nonneg) hLiminfBound
  refine ⟨fin, le, le_antisymm ((le g fin).trans_eq (inner_self g)) ?_⟩
  rw [ProjectiveFiltration.filtrationScore, ← inner_self]
  linarith

omit [Infinite K] in
theorem up_succ (f : ℕ) (s : OnePoint K) : Λ.up (f + 1) s = Λ.up f (Λ.up 1 s) := by
  cases s <;> rfl

omit [Infinite K] in
theorem up_zero (s : OnePoint K) : Λ.up 0 s = s := by
  cases s <;> rfl

omit [Infinite K] in
theorem Q_succ (f : ℕ) : Λ.Q (f + 1) = Λ.q * Λ.Q f := by simp [FrobeniusData.Q, pow_succ']

omit [Infinite K] in
theorem frobeniusRoot_injective (f : ℕ) : Function.Injective (Λ.exists_root_of_pow_eq f) := Function.LeftInverse.injective (Λ.up_down2 f)

theorem genericFiber_iterate_frobenius (f : ℕ) (ξ : ProjectiveFiltration Λ M) (s : OnePoint K) :
    (ProjectiveFiltration.iterateFrobenius2^[f] ξ).eval2 s = ξ.eval2 (Λ.up f s) := by
  induction f generalizing s with
  | zero => rw [up_zero, Function.iterate_zero_apply]
  | succ f ih => rw [Function.iterate_succ_apply', ProjectiveFiltration.generic_fiber_iterate_frobenius, ih, up_succ f]

theorem iterate_frobenius_pairing_and_degree (f : ℕ) (ξ η : ProjectiveFiltration Λ M) (s : OnePoint K) (x : M.F) :
    pairing2 (ProjectiveFiltration.iterateFrobenius2^[f] ξ) (ProjectiveFiltration.iterateFrobenius2^[f] η) =
        pairing2 ξ η ∧ (ProjectiveFiltration.iterateFrobenius2^[f] ξ).extendedDegree = Λ.Q f * ξ.extendedDegree ∧
      ProjectiveFiltration.localPairing s (Λ.Q f • x) (ProjectiveFiltration.iterateFrobenius2^[f] ξ) =
          Λ.Q f * ProjectiveFiltration.localPairing (Λ.up f s) x ξ := by
  induction f generalizing s with
  | zero => simp [FrobeniusData.Q, up_zero]
  | succ f ih =>
    obtain ⟨h₁, h₂, h₃⟩ := ProjectiveFiltration.frobenius_pairing_formulas (ProjectiveFiltration.iterateFrobenius2^[f] ξ)
        (ProjectiveFiltration.iterateFrobenius2^[f] η) s (Λ.Q f • x)
    obtain ⟨k₁, k₂, k₃⟩ := ih (Λ.up 1 s)
    simp only [Function.iterate_succ_apply', Q_succ, mul_smul, up_succ f]
    rw [h₁, h₂, h₃, k₁, k₂, k₃]
    push_cast
    exact ⟨rfl, (mul_assoc ..).symm, (mul_assoc ..).symm⟩

variable [DecidableEq (OnePoint K)]

theorem filtrationScore_insert {s : OnePoint K} (hs : s ∉ N) {y' : OnePoint K → M.F} (e : ∀ v ∈ N, y' v =
    y v) (ξ : ProjectiveFiltration Λ M) :
    ProjectiveFiltration.filtrationScore (insert s N) y' ξ = ProjectiveFiltration.localPairing s (y' s) ξ +
        ProjectiveFiltration.filtrationScore N y ξ := by
  rw [ProjectiveFiltration.filtrationScore, ProjectiveFiltration.filtrationScore, Finset.sum_insert hs,
      Finset.sum_congr rfl fun v hWitness => congrArg (ProjectiveFiltration.localPairing v · ξ) (e v hWitness),
    add_sub_assoc]

theorem filtrationScore_iterate_frobenius (f : ℕ) (N : Finset (OnePoint K)) (y : OnePoint K → M.F) (ξ : ProjectiveFiltration Λ M) :
    ProjectiveFiltration.filtrationScore (N.image (Λ.exists_root_of_pow_eq f)) (fun v => Λ.Q f • y (Λ.up f v))
        (ProjectiveFiltration.iterateFrobenius2^[f] ξ) = Λ.Q f * ProjectiveFiltration.filtrationScore N y ξ := by
  have con := fun s x => (iterate_frobenius_pairing_and_degree f ξ ξ s x).2.2
  simp only [ProjectiveFiltration.filtrationScore, ProjectiveFiltration.degree4,
      (iterate_frobenius_pairing_and_degree f ξ ξ OnePoint.infty 0).2.1, con, ENNReal.toReal_mul,
    ENNReal.coe_toReal, Finset.sum_image (frobeniusRoot_injective f).injOn, FrobeniusData.up_down2, mul_sub, Finset.mul_sum]

theorem descend_filtration_condition (f : ℕ) {g : ProjectiveFiltration Λ M}
    (H : ProjectiveFiltration.IsSupportingFiltration (N.image (Λ.exists_root_of_pow_eq f)) (fun v =>
        Λ.Q f • y (Λ.up f v)) (Λ.Q f • ProjectiveFiltration.iterateFrobenius2^[f] g)) :
    ProjectiveFiltration.IsSupportingFiltration N y g := by
  have Q : (0 : ℝ) < Λ.Q f := Λ.qpow_pos f
  have spec := fun ξ η : ProjectiveFiltration Λ M => iterate_frobenius_pairing_and_degree f ξ η OnePoint.infty 0
  have fin : ∀ ξ : ProjectiveFiltration Λ M, (ProjectiveFiltration.iterateFrobenius2^[f] ξ).HasFiniteDegree2 ↔
      ξ.HasFiniteDegree2 := fun ξ => by
    simp [ProjectiveFiltration.HasFiniteDegree2, (spec ξ ξ).2.1, ENNReal.mul_eq_top, (Λ.qpow_pos f).ne']
  refine ⟨(fin g).1 ?_, fun ξ hξ => ?_, ?_⟩
  · simpa [← mul_smul, (Λ.qpow_pos f).ne'] using H.fin.smul (Λ.Q f)⁻¹
  · have := H.le _ ((fin ξ).2 hξ)
    rw [filtrationScore_iterate_frobenius, inner_smul_right2, (spec ξ g).1] at this
    exact le_of_mul_le_mul_left this Q
  · have := H.eq
    rw [ProjectiveFiltration.filtrationScore_smul, filtrationScore_iterate_frobenius, ← inner_self, inner_smul_smul,
        (spec g g).1, inner_self, mul_assoc] at this
    exact mul_left_cancel₀ Q.ne' (mul_left_cancel₀ Q.ne' this)

end ProjectiveFiltrationLimits
end LocalModels
end AuxiliaryTheory
