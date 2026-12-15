/- Reading edition
Shows that support fiber limits commute with ultraproducts of uniformly bounded integer
steps and their rescalings, then constructs simultaneous approximations at finitely many
nodes.
-/

module

public import P.Auxiliary.U.UltraproductFiltrationsAndGradedData
public import P.PrimeCoordinates.S.SupportFiberSubquotientBounds

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.SupportFiberLimits
open MetricCone LocalModels
variable {K : Type} [Field K] [Infinite K]
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] (N : Finset (OnePoint K)) (s : OnePoint K)

theorem interp_inv_pow_smul_eq_frobenius [DecidableEq (OnePoint K)] {M : FiniteRankModel.{0} K} (w : OnePoint K → TriBits M) (e : ℕ) :
    supportFiberLimit p N (fun v => ((p : ℝ≥0) ^ e)⁻¹ • w v) s =
      ((p : ℝ≥0) ^ e)⁻¹ • supportFiberLimit p (N.image (exists_root_of_pow_eq p e)) (fun v =>
          w ((FrobeniusData.iterateFrobenius2 K p).up e v)) (exists_root_of_pow_eq p e s) := by
  have hQ : (p : ℝ≥0) ^ e ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have := supportFiberLimit_frobenius p N (fun v => ((p : ℝ≥0) ^ e)⁻¹ • w v) s e
  simp only [smul_smul, mul_inv_cancel₀ hQ, one_smul] at this
  rw [this, smul_smul, inv_mul_cancel₀ hQ, one_smul]

omit [Infinite K] in
theorem dist_inv_smul_normalize_trunc_le {M : FiniteRankModel.{0} K} (x : M.F) {A Q : ℝ≥0} (hQ : Q ≠ 0) {R : ℕ} (hR : Q * A ≤ R) :
    dist x (Q⁻¹ • normalizeTrunc R (Q • x.truncate2 A)) ≤ dist x (x.truncate2 A) + (Q⁻¹ : ℝ≥0) * √M.mass2 := by
  refine (dist_triangle _ (x.truncate2 A) _).trans (add_le_add le_rfl ?_)
  have hSmulBound : (Q • x.truncate2 A).SupportedIn (R : ℝ≥0) := ((Filtration2.truncate_supportedIn x A).smul Q).mono
      (by exact_mod_cast hR)
  have e : x.truncate2 A = Q⁻¹ • Q • x.truncate2 A := by rw [smul_smul, inv_mul_cancel₀ hQ, one_smul]
  rw [normalizeTrunc, hSmulBound.truncate_eq_self]
  nth_rw 1 [e]
  rw [MetricCone.dist_smul_smul]
  exact mul_le_mul_of_nonneg_left ((Filtration2.dist_discretize_le one_pos _).trans_eq (one_mul _)) (NNReal.coe_nonneg _)

omit [Infinite K] in
theorem bounded_of_integerStep {M : FiniteRankModel.{0} K} {x : M.F} {R : ℕ} (h : IsIntegerStep x R) : x.SupportedIn (R : ℝ≥0) := by
  refine ⟨fun a ha => top_unique (h.2.1.ge.trans (x.anti ha)), fun a ha => bot_unique ?_⟩
  rw [h.1 a]
  refine (x.anti ?_).trans h.2.2.le
  exact_mod_cast Int.lt_ceil.2 (show ((R : ℤ) : ℝ) < a from by exact_mod_cast ha)

variable {I : Type} {𝒰 : Ultrafilter I} {M : I → FiniteRankModel.{0} K} {M' : FiniteRankModel.{0} K} {U :
    FiniteRankModel.UltraLimit 𝒰 M M'}
  {w : OnePoint K → ∀ i, (M i).F} {y : OnePoint K → TriBits M'} {R : ℕ}

theorem ultraproduct_supportFiberLimit (hw : ∀ v ∈ N, ∀ i, IsIntegerStep (w v i) R) (hy : ∀ v ∈ N,
    isUltraproductFiltration U (w v) (y v)) :
    isUltraproductFiltration U (fun i => supportFiberLimit p N (fun v => w v i) s) (supportFiberLimit p N y s) := by
  have int : ∀ v ∈ N, IsIntegerStep (y v) R := fun v hWitness => (hy v hWitness).isIntegerStep_even_smul (hw v hWitness)
  rw [supportFiberLimit_eq_truncated p N y s int, funext fun i => supportFiberLimit_eq_truncated p N (fun v =>
      w v i) s fun v hWitness => hw v hWitness i]
  refine is_ultraproduct_of_step_eq (level_set_generic_fiber_step (D := fun i => chartSupportData N (fun v =>
      w v i) R) (fun _ => rfl) (fun _ => rfl)
    (fun v a => ?_) (pointToModel_ne_zero s))
  have hWitness := (N.equivFin.symm v).2
  simp only [chartSupportData, fun i => (hw _ hWitness i).normalizeTrunc, (int _ hWitness).normalizeTrunc]
  exact (hy _ hWitness).step_eq3 (hw _ hWitness) a

theorem ultraproduct_scaled_support_fiber (hw : ∀ v ∈ N, ∀ i, IsIntegerStep (w v i) R) (hy : ∀ v ∈ N,
    isUltraproductFiltration U (w v) (y v)) (e : ℕ) :
    isUltraproductFiltration U (fun i => supportFiberLimit p N (fun v => ((p : ℝ≥0) ^ e)⁻¹ • w v i) s)
      (supportFiberLimit p N (fun v => ((p : ℝ≥0) ^ e)⁻¹ • y v) s) := by
  classical
  have hQ : (p : ℝ≥0) ^ e ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have mem : ∀ v ∈ N.image (exists_root_of_pow_eq p e), (FrobeniusData.iterateFrobenius2 K p).up e v ∈ N := fun v hWitness => by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hWitness
    rwa [FrobeniusData.up_down2]
  simp only [interp_inv_pow_smul_eq_frobenius]
  exact (ultraproduct_supportFiberLimit p _ _ (fun v hWitness => hw _ (mem v hWitness)) fun v hWitness =>
      hy _ (mem v hWitness)).smul (inv_ne_zero hQ)

omit [Infinite K] [CharP K p] [PerfectRing K p] in
theorem exists_eventually_reindex_sequence {C : ℝ} (hC : ∀ i, (M i).mass2 ≤ C) {x : OnePoint K →
    ∀ i, (M i).F} (hx : ∀ v ∈ N, uniformlyApproximableAlong 𝒰 (x v))
    {ε : ℝ} (hε : 0 < ε) : ∃ (e R : ℕ) (w : OnePoint K → ∀ i, (M i).F), (∀ v i, IsIntegerStep (w v i) R) ∧
      ∀ᶠ i in (𝒰 : Filter I), ∀ v ∈ N, dist (x v i) (((p : ℝ≥0) ^ e)⁻¹ • w v i) ≤ ε := by
  obtain ⟨A, hA⟩ := exists_common_truncation_finset N hx (half_pos hε)
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨e, he⟩ := pow_unbounded_of_one_lt (√C / (ε / 2)) hp
  have hQ : (p : ℝ≥0) ^ e ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  refine ⟨e, ⌈(p : ℝ≥0) ^ e * A⌉₊, fun v i => normalizeTrunc _ ((p : ℝ≥0) ^ e • (x v i).truncate2 A),
    fun v i => boundedBy_rounded_truncation _ _, hA.mono fun i hi v hWitness =>
        (dist_inv_smul_normalize_trunc_le _ hQ (Nat.le_ceil _)).trans ?_⟩
  have small : ((((p : ℝ≥0) ^ e)⁻¹ : ℝ≥0) : ℝ) * √(M i).mass2 ≤ ε / 2 := by
    push_cast
    rw [inv_mul_le_iff₀ (by positivity)]
    exact (Real.sqrt_le_sqrt (hC i)).trans ((div_lt_iff₀ (half_pos hε)).1 he).le
  linarith [hi v hWitness]

end AuxiliaryTheory.PrimeCoordinates.SupportFiberLimits
