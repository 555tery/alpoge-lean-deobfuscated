/- Reading edition
Rescales truncated vectors by powers of the Frobenius scale, proves the resulting chart
interpolations form a Cauchy sequence, and defines their limit with Lipschitz and
continuity estimates.
-/

module

public import P.PrimeCoordinates.C.ChartInterpolationOfTruncatedVectors

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.FibreLimits
open MetricCone CompleteCATZeroSpace LocalModels
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {k : ℕ}

section AdmissibleFamily
variable (Λ : FrobeniusData K)

theorem frobeniusScale_ne_zero (f : ℕ) : Λ.Q f ≠ 0 := (Λ.qpow_pos f).ne'
theorem frobeniusScale_add (f e : ℕ) : Λ.Q (f + e) = Λ.Q e * Λ.Q f := by simp [FrobeniusData.Q, pow_add, mul_comm]
theorem scale_smul_inv_smul (f : ℕ) (x : TriBits M) : Λ.Q f • (Λ.Q f)⁻¹ • x = x := by
  rw [← mul_smul, mul_inv_cancel₀ (frobeniusScale_ne_zero Λ f), one_smul]
theorem inv_Q_smul_Q_smul (f : ℕ) (x : TriBits M) : (Λ.Q f)⁻¹ • Λ.Q f • x = x := by
  rw [← mul_smul, inv_mul_cancel₀ (frobeniusScale_ne_zero Λ f), one_smul]

theorem frobIter_add (f e : ℕ) (s : OnePoint K) : Λ.exists_root_of_pow_eq (f + e) s =
    Λ.exists_root_of_pow_eq f (Λ.exists_root_of_pow_eq e s) := by
  cases s with
  | infty => rfl
  | coe a => exact congrArg _ (Function.iterate_add_apply _ f e a)

theorem up_frobIter_add (f e : ℕ) (s : OnePoint K) : Λ.up e (Λ.exists_root_of_pow_eq (f + e) s) = Λ.exists_root_of_pow_eq f s := by
  rw [add_comm, frobIter_add, Λ.up_down2]

def frobIterEmbedding (f : ℕ) : OnePoint K ↪ OnePoint K := ⟨Λ.exists_root_of_pow_eq f, Function.LeftInverse.injective (Λ.up_down2 f)⟩

def component2 (f : ℕ) (x : TriBits M) : TriBits M := (Λ.Q f)⁻¹ • normalizeTrunc (f * Λ.q ^ f) (Λ.Q f • x)

def ExtendedGridPoint (f : ℕ) (w : Fin k → TriBits M) (R : ℕ) : Prop := ∀ v, IsIntegerStep (Λ.Q f • w v) R

theorem gridPoint_shiftedStep (f : ℕ) (y : Fin k → TriBits M) : ExtendedGridPoint Λ f (fun v =>
    component2 Λ f (y v)) (f * Λ.q ^ f) := fun v => by
  simp only [component2, scale_smul_inv_smul]
  exact boundedBy_rounded_truncation _ _

variable {Λ} in
theorem ExtendedGridPoint.lift {f R : ℕ} {w : Fin k → TriBits M} (h : ExtendedGridPoint Λ f w R) (e : ℕ) :
    ExtendedGridPoint Λ (f + e) w (Λ.q ^ e * R) :=
  fun v => by
    rw [frobeniusScale_add, mul_smul]
    exact (h v).smul _

theorem dist_shiftedStep_le (f : ℕ) (x : TriBits M) : dist x (component2 Λ f x) ≤ √M.mass2 / Λ.Q f + dist x (x.truncate2 f) := by
  have clip : (Λ.Q f • x).truncate2 (f * Λ.q ^ f : ℕ) = Λ.Q f • x.truncate2 f := by
    rw [← Filtration2.truncate_smul (frobeniusScale_ne_zero Λ f), Nat.cast_mul, mul_comm]
    rfl
  have round : dist (x.truncate2 f) (component2 Λ f x) ≤ √M.mass2 / Λ.Q f := by
    rw [← inv_Q_smul_Q_smul Λ f (x.truncate2 f), component2, MetricCone.dist_smul_smul, normalizeTrunc, clip,
        NNReal.coe_inv, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left ((Filtration2.dist_discretize_le one_pos _).trans_eq (one_mul _)) (by positivity)
  linarith [dist_triangle x (x.truncate2 f) (component2 Λ f x)]

variable [Infinite K]

def binaryEquiv (f : ℕ) (nd : Fin k ↪ OnePoint K) (w : Fin k → TriBits M) (R : ℕ) (s : OnePoint K) : TriBits M :=
  (Λ.Q f)⁻¹ • chartInterp (nd.trans (frobIterEmbedding Λ f)) (fun v => Λ.Q f • w v) R (Λ.exists_root_of_pow_eq f s)

def approxFibre (nd : Fin k ↪ OnePoint K) (y : Fin k → TriBits M) (s : OnePoint K) (f : ℕ) : TriBits M :=
  binaryEquiv Λ f nd y (f * Λ.q ^ f) s

theorem approxFibre_eq_shifted (nd : Fin k ↪ OnePoint K) (y : Fin k → TriBits M) (s : OnePoint K) (f : ℕ) :
    approxFibre Λ nd y s f = binaryEquiv Λ f nd (fun v => component2 Λ f (y v)) (f * Λ.q ^ f) s := by
  rw [approxFibre, binaryEquiv, binaryEquiv, chartInterp, genericFiber_eq_chartInterp _ _ _ _ _
      (chartData_ratio_vanishes _ _ _) fun v => ?_]
  rw [component2, scale_smul_inv_smul, (boundedBy_rounded_truncation _ _).normalizeTrunc]
  rfl

variable {Λ} in
theorem dist_scaledInterp_le {f R R' : ℕ} {w w' : Fin k → TriBits M} (h : ExtendedGridPoint Λ f w R) (h' : ExtendedGridPoint Λ f w' R')
    (nd : Fin k ↪ OnePoint K) (s : OnePoint K) :
    dist (binaryEquiv Λ f nd w R s) (binaryEquiv Λ f nd w' R' s) ≤ ∑ v, dist (w v) (w' v) := by
  rw [binaryEquiv, binaryEquiv, MetricCone.dist_smul_smul]
  refine (mul_le_mul_of_nonneg_left (dist_chartInterp_le ..) (by positivity)).trans_eq ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [(h v).normalizeTrunc, (h' v).normalizeTrunc, ← MetricCone.dist_smul_smul, inv_Q_smul_Q_smul, inv_Q_smul_Q_smul]
end AdmissibleFamily

variable [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
local notation "Λ" => FrobeniusData.iterateFrobenius2 K p

omit [Infinite K] in
theorem frobeniusScale_eq_pow (f : ℕ) : (Λ).Q f = (p : ℝ≥0) ^ f := Nat.cast_pow p f

omit [Infinite K] in
theorem tendsto_frobeniusScale_atTop : Tendsto (fun f => ((Λ).Q f : ℝ)) atTop atTop := by
  simpa only [frobeniusScale_eq_pow, NNReal.coe_pow, NNReal.coe_natCast] using
    tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)

omit [Infinite K] in
theorem tendsto_rescaled_truncation (x : TriBits M) : Tendsto (fun f => component2 Λ f x) atTop (𝓝 x) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
    (fun f => (dist_comm _ _).trans_le (dist_shiftedStep_le Λ f x)) ?_)
  simpa using ((tendsto_frobeniusScale_atTop (K := K) p).const_div_atTop √M.mass2).add (Filtration2.tendsto_dist_truncate x)

variable (nd : Fin k ↪ OnePoint K) (y y' : Fin k → TriBits M) (s : OnePoint K)
variable {p}

theorem scaledInterp_lift {f R : ℕ} {w : Fin k → TriBits M} (h : ExtendedGridPoint Λ f w R) (e : ℕ) :
    binaryEquiv Λ (f + e) nd w (p ^ e * R) s = binaryEquiv Λ f nd w R s := by
  rw [binaryEquiv, binaryEquiv, chartInterp_frobenius_scale (nd.trans (frobIterEmbedding Λ f)) (fun v => (Λ).Q f • w v) _ R _ _ p e
    (targetNodes := nd.trans (frobIterEmbedding Λ (f + e))) (fun v => (up_frobIter_add Λ f e _).symm) fun v => ?_, up_frobIter_add,
    ← frobeniusScale_eq_pow (K := K), frobeniusScale_add, mul_inv_rev, mul_smul, inv_Q_smul_Q_smul]
  rw [(h v).normalizeTrunc, ← frobeniusScale_eq_pow (K := K), ← mul_smul, ← frobeniusScale_add]
  exact (h.lift e v).normalizeTrunc

theorem dist_scaledInterp_le_of_levels {f f' R R' : ℕ} {w w' : Fin k → TriBits M} (h : ExtendedGridPoint Λ f w R)
    (h' : ExtendedGridPoint Λ f' w' R') :
    dist (binaryEquiv Λ f nd w R s) (binaryEquiv Λ f' nd w' R' s) ≤ ∑ v, dist (w v) (w' v) := by
  rw [← scaledInterp_lift nd s h f', ← scaledInterp_lift nd s h' f, add_comm f' f]
  exact dist_scaledInterp_le (h.lift f') (add_comm f' f ▸ h'.lift f) nd s

theorem dist_approxFibre_le (f f' : ℕ) :
    dist (approxFibre Λ nd y s f) (approxFibre Λ nd y' s f') ≤ ∑ v, dist (component2 Λ f (y v)) (component2 Λ f' (y' v)) := by
  rw [approxFibre_eq_shifted, approxFibre_eq_shifted]
  exact dist_scaledInterp_le_of_levels nd s (gridPoint_shiftedStep Λ f y) (gridPoint_shiftedStep Λ f' y')

theorem cauchySeq_approxFibre : CauchySeq (approxFibre Λ nd y s) := by
  refine cauchySeq_iff_tendsto_dist_atTop_0.2
    (squeeze_zero (fun _ => dist_nonneg) (fun n => dist_approxFibre_le nd y y s n.1 n.2) ?_)
  rw [← prod_atTop_atTop_eq]
  simpa using tendsto_finsetSum Finset.univ fun v _ =>
    ((tendsto_rescaled_truncation p (y v)).comp tendsto_fst).dist ((tendsto_rescaled_truncation p (y v)).comp tendsto_snd)

variable (p) in
def fibreLimit : TriBits M :=
  haveI : Nonempty (TriBits M) := ⟨0⟩
  limUnder atTop (approxFibre Λ nd y s)

variable (p) in
theorem tendsto_fibreLimit : Tendsto (approxFibre Λ nd y s) atTop (𝓝 (fibreLimit p nd y s)) :=
  haveI := Filtration2.importedComplete (L := UnitSubobject M)
  (cauchySeq_approxFibre nd y s).tendsto_limUnder

theorem dist_fibreLimit_scaledInterp_le {f R : ℕ} {w : Fin k → TriBits M} (h : ExtendedGridPoint Λ f w R) :
    dist (fibreLimit p nd y s) (binaryEquiv Λ f nd w R s) ≤ ∑ v, dist (y v) (w v) :=
  le_of_tendsto_of_tendsto' ((tendsto_fibreLimit p nd y s).dist tendsto_const_nhds)
    (tendsto_finsetSum _ fun v _ => (tendsto_rescaled_truncation p (y v)).dist tendsto_const_nhds) fun n => by
      rw [approxFibre_eq_shifted]
      exact dist_scaledInterp_le_of_levels nd s (gridPoint_shiftedStep Λ n y) h

theorem fibreLimit_eq_scaledInterp {f R : ℕ} {w : Fin k → TriBits M} (h : ExtendedGridPoint Λ f w R) :
    fibreLimit p nd w s = binaryEquiv Λ f nd w R s :=
  dist_le_zero.1 (by simpa using dist_fibreLimit_scaledInterp_le nd w s h)

variable (p)

theorem dist_fibreLimit_le : dist (fibreLimit p nd y s) (fibreLimit p nd y' s) ≤ ∑ v, dist (y v) (y' v) :=
  le_of_tendsto_of_tendsto' ((tendsto_fibreLimit p nd y s).dist (tendsto_fibreLimit p nd y' s))
    (tendsto_finsetSum _ fun v _ => (tendsto_rescaled_truncation p (y v)).dist (tendsto_rescaled_truncation p (y' v))) fun n =>
      dist_approxFibre_le nd y y' s n n

theorem tendsto_fibreLimit_of_tendsto {α : Type*} {l : Filter α} {w : α → Fin k → TriBits M} {y : Fin k → TriBits M}
    (h : ∀ v, Tendsto (w · v) l (𝓝 (y v))) : Tendsto (fun n => fibreLimit p nd (w n) s) l (𝓝 (fibreLimit p nd y s)) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => dist_fibreLimit_le p nd _ y s) ?_)
  simpa using tendsto_finsetSum Finset.univ fun v _ => tendsto_iff_dist_tendsto_zero.1 (h v)

end AuxiliaryTheory.PrimeCoordinates.FibreLimits
