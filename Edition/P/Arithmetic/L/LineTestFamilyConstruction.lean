/- Reading edition
Constructs a constant-norm test family close to the given line data and derives a Gram
lower bound using disjoint sets of interpolation nodes.
-/

import P.Arithmetic.L.LevelInductionApproximationFramework
import P.Auxiliary.T.ThreePointNormAndFourVertexInequality
import P.PrimeCoordinates.I.IntegerIndexedFiltrationEvaluation
import P.PrimeCoordinates.S.ShiftedStepInterpolationDefect

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.PrimeLifting
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone
open AuxiliaryTheory.PrimeCoordinates.LevelStepLifting (branchSpace)

section Branching
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {k : ℕ} {c : Fin k → ℤ}

open Classical in
private def nodeSupport (K : Type) [Field K] (c : Fin k → ℤ) : Finset (OnePoint K) :=
  Finset.univ.image fun i => ((c i : K) : OnePoint K)

open Classical in
private def nodeValues (c : Fin k → ℤ) (z : Fin k → M.F) (v : OnePoint K) : M.F :=
  if h : ∃ i, ((c i : K) : OnePoint K) = v then z h.choose else 0

private theorem dependent_eq_support_fiber_limit [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] (z : Fin k → M.F)
    (s : ℤ) : hDataZ p c z s = supportFiberLimit p (nodeSupport K c) (nodeValues c z) ((s : K) : OnePoint K) := rfl

private theorem node_values_first_moment_zero {z : Fin k → M.F} (hz : ∀ i, (z i).mean2 = 0) (v : OnePoint K) :
    (nodeValues c z v).mean2 = 0 := by
  unfold nodeValues
  split_ifs
  · exact hz _
  · exact Filtration2.first_moment_eq_zero2

variable (hc : Function.Injective fun i => (c i : K))
include hc

private theorem node_values_at_node (z : Fin k → M.F) (i : Fin k) : nodeValues c z ((c i : K) : OnePoint K) = z i := by
  have h : ∃ i', ((c i' : K) : OnePoint K) = ((c i : K) : OnePoint K) := ⟨i, rfl⟩
  rw [nodeValues, dite_eq_left h, hc (OnePoint.coe_injective h.choose_spec)]

private theorem sum_node_support {A : Type} [AddCommMonoid A] (f : OnePoint K → A) :
    ∑ v ∈ nodeSupport K c, f v = ∑ i, f ((c i : K) : OnePoint K) := by
  classical
  exact Finset.sum_image fun _ _ _ _ e => hc (OnePoint.coe_injective e)

private theorem card_node_support : (nodeSupport K c).card = k := by
  classical
  rw [nodeSupport, Finset.card_image_of_injective _ fun _ _ e => hc (OnePoint.coe_injective e), Finset.card_univ,
    Fintype.card_fin]
end Branching

private theorem int_cast_ne_of_gap_lt_char {K : Type} [Ring K] {p : ℕ} [CharP K p] {a b : ℤ} (h0 : a < b) (hp : b - a < p) :
    (a : K) ≠ b := by
  intro e
  have h : ((b - a : ℤ) : K) = 0 := by rw [Int.cast_sub, e, sub_self]
  rw [CharP.intCast_eq_zero_iff K p] at h
  obtain ⟨m, hm⟩ := h
  rcases lt_trichotomy m 0 with hm0 | rfl | hm0
  · nlinarith
  · omega
  · nlinarith

private theorem node_casts_injective_and_disjoint (K : Type) [Field K] {p k h : ℕ} [CharP K p] (hp : h + 1 + k < p) :
    (Function.Injective fun i : Fin k => ((((i : ℕ) : ℤ) + 1 : ℤ) : K)) ∧
      (Function.Injective fun v : Fin (h + 2) => ((branchSpace (h + 2) v : ℤ) : K)) ∧
      ∀ (i : Fin k) (v : Fin (h + 2)), ((((i : ℕ) : ℤ) + 1 : ℤ) : K) ≠ ((branchSpace (h + 2) v : ℤ) : K) := by
  refine ⟨fun i j e => ?_, LevelStepLifting.nodeIndex_cast_injective K p (by omega), fun i v e => ?_⟩
  · rcases lt_trichotomy (i : ℕ) j with hij | hij | hij
    · exact absurd e (int_cast_ne_of_gap_lt_char (by omega) (by omega))
    · exact Fin.ext hij
    · exact absurd e.symm (int_cast_ne_of_gap_lt_char (by omega) (by omega))
  · refine int_cast_ne_of_gap_lt_char (p := p) ?_ ?_ e.symm
    · simp only [branchSpace]; omega
    · simp only [branchSpace]; omega

theorem choose_test_family : testFamilyEstimate := by
  intro p _ _ V n t η l ν q hWidthParams hν hRegularFamily
  unfold lineEstimates at hRegularFamily
  have t0 : 0 < t := by linarith [hWidthParams.hundred_le_lam]
  have t1 : 1 ≤ t := by linarith [hWidthParams.hundred_le_lam]
  have hl : l ≤ ⌈l⌉₊ := Nat.le_ceil l
  have hCeilLt : (⌈l⌉₊ : ℝ) < l + 1 := Nat.ceil_lt_add_one (by linarith [hWidthParams.par.routing_lower_bound])
  have hPowAddThreeLe : t ^ 7 + 3 ≤ l := by
    have a : t ≤ t ^ 7 := le_self_pow₀ t1 (by norm_num)
    have b : t ≤ t ^ 13 := le_self_pow₀ t1 (by norm_num)
    have : t ^ 7 * t ≤ t ^ 7 * t ^ 13 := mul_le_mul_of_nonneg_left b (by positivity)
    nlinarith [hWidthParams.pow, pow_add t 7 13, hWidthParams.hundred_le_lam]
  have hh : (ceilSeventhPower t : ℝ) < t ^ 7 + 1 := Nat.ceil_lt_add_one (by positivity)
  generalize hk : ⌈l⌉₊ = k at hRegularFamily hl hCeilLt
  generalize hH : ceilSeventhPower t = h at hh ⊢
  have hp : h + 1 + k < p := by
    have : (h : ℝ) + 1 + k < p := by linarith [hWidthParams.par.lp]
    exact_mod_cast this
  have hThreeLeK : 3 ≤ k := by
    have : (3 : ℝ) ≤ k := by linarith [pow_pos t0 7]
    exact_mod_cast this
  obtain ⟨hc', hc, hd⟩ := node_casts_injective_and_disjoint (AlgebraicClosure (ZMod p)) hp
  have hkPos : (0 : ℝ) < k := by positivity
  set c' : Fin k → ℤ := fun i => ((i : ℕ) : ℤ) + 1
  set z : Fin k → V.M.F := fun i => q (c' i)
  set g : ℤ → V.M.F := hDataZ p c' z
  have hz : ∑ i, norm2 (z i) = k * ν := by simp [z, fun σ => (hRegularFamily σ).1]
  have hNormConst : ∀ σ, norm2 (g σ) = norm2 (g 0) := fun σ => by
    simp only [g, dependent_eq_support_fiber_limit]
    exact norm_supportFiberLimit_indep p _ _ _ _
  refine ⟨fun σ => (k : ℝ≥0)⁻¹ • g σ, (k : ℝ)⁻¹ * norm2 (g 0), fun σ => ?_⟩
  obtain ⟨hq, -, hg⟩ := hRegularFamily σ
  obtain ⟨low, hUpper⟩ := hg (g σ) rfl
  have hNormInvSmul : norm2 ((k : ℝ≥0)⁻¹ • g σ) = (k : ℝ)⁻¹ * norm2 (g σ) := by rw [normOf_smul]; simp
  have hdist : dist ((k : ℝ≥0)⁻¹ • g σ) (q σ) ≤ 3 / t := by
    have e : q σ = (k : ℝ≥0)⁻¹ • ((k : ℝ≥0) • q σ) := by
      rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    rw [e, MetricCone.dist_smul_smul]
    calc ((k : ℝ≥0)⁻¹ : ℝ) * dist (g σ) ((k : ℝ≥0) • q σ) ≤ (k : ℝ)⁻¹ * (3 * l / t) := by
          push_cast; gcongr
      _ = 3 / t * (l / k) := by ring
      _ ≤ 3 / t := mul_le_of_le_one_right (by positivity) ((div_le_one hkPos).2 hl)
  refine ⟨by rw [hNormInvSmul, hNormConst], hdist, fun a ha => ?_⟩
  set G := norm2 (g σ) with hG
  have hGNonneg : 0 ≤ G := normOf_nonneg _
  rw [← hNormConst σ, ← hG]
  have key : k * ν - G ≤ scaleGapProduct η l / (ν - 1) := by
    have hKNuSubGNonneg : 0 ≤ k * ν - G := by linarith [(norm_eval_int_le_sum p hc' z σ).trans_eq hz]
    have hNuGapLe : ν - (k : ℝ)⁻¹ * G ≤ 3 / t := by
      have := LevelStepLifting.abs_norm_sub_norm_le_dist (q σ) ((k : ℝ≥0)⁻¹ • g σ)
      rw [hq, hNormInvSmul, dist_comm] at this
      exact (le_abs_self _).trans (this.trans hdist)
    have hThreeDivTLeTwo : 3 / t ≤ 2 := by rw [div_le_iff₀ t0]; linarith [hWidthParams.hundred_le_lam]
    have hGLower : k * (ν - 2) ≤ G := by
      have : k * (ν - (k : ℝ)⁻¹ * G) ≤ k * 2 := mul_le_mul_of_nonneg_left (by linarith) hkPos.le
      rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hkPos.ne', one_mul] at this
      linarith
    rw [le_div_iff₀ (by linarith)]
    have : 2 * k * ((k * ν - G) * (ν - 1)) ≤ 2 * k * scaleGapProduct η l := by
      nlinarith [mul_le_mul_of_nonneg_left (show 2 * k * (ν - 1) ≤ k * ν + G by linarith) hKNuSubGNonneg]
    exact le_of_mul_le_mul_left this (by positivity)
  have hDisjoint : Disjoint (nodeSupport (AlgebraicClosure (ZMod p)) (branchSpace (h + 2))) (nodeSupport _ c') := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [nodeSupport, Finset.mem_image, Finset.mem_univ, true_and] at hx hx'
    obtain ⟨v, rfl⟩ := hx
    obtain ⟨i, e⟩ := hx'
    exact hd i v (OnePoint.coe_injective e)
  have test := EffectiveMixedShimuraModelForm.gram_lower_bound_of_disjoint p V.mass _ _ hDisjoint
      (by rw [card_node_support hc']; exact hThreeLeK) (nodeValues (branchSpace (h + 2)) a)
    (fun _ => 0) (nodeValues c' z)
    (fun v => ⟨node_values_first_moment_zero ha v, Filtration2.first_moment_eq_zero2,
        node_values_first_moment_zero (fun i => (hRegularFamily _).2.1) v⟩) (k : ℝ≥0)
    (by rw [card_node_support hc']; simp) ((σ : AlgebraicClosure (ZMod p)) : OnePoint _)
  have hz' : ∑ v ∈ nodeSupport _ c', norm2 (nodeValues c' z v) = k * ν := by
    rw [sum_node_support hc', ← hz]
    exact Finset.sum_congr rfl fun i _ => congrArg norm2 (node_values_at_node hc' z i)
  simp only [box_zero, inner_zero_right2, Finset.sum_const_zero, add_zero, sum_node_support hc, node_values_at_node hc, hz',
    ← dependent_eq_support_fiber_limit] at test
  change ∑ v, (G ^ 2 / ((k : ℝ≥0) : ℝ) - dist (a v) ((k : ℝ≥0)⁻¹ • g (branchSpace (h + 2) v)) * G) - G * (k * ν - G) ≤
    pairing2 (hDataZ p (branchSpace (h + 2)) a σ) (g σ) at test
  change _ ≤ pairing2 (hDataZ p (branchSpace (h + 2)) a σ) ((k : ℝ≥0)⁻¹ • g σ)
  rw [inner_smul_right2]
  have e : ∑ v, (G ^ 2 / ((k : ℝ≥0) : ℝ) - dist (a v) ((k : ℝ≥0)⁻¹ • g (branchSpace (h + 2) v)) * G) =
      G * ∑ v, ((k : ℝ)⁻¹ * G - dist (a v) ((k : ℝ≥0)⁻¹ • g (branchSpace (h + 2) v))) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by push_cast; ring
  rw [e] at test
  have main : G * (∑ v, ((k : ℝ)⁻¹ * G - dist (a v) ((k : ℝ≥0)⁻¹ • g (branchSpace (h + 2) v))) - scaleGapProduct η l / (ν - 1))
      ≤ pairing2 (hDataZ p (branchSpace (h + 2)) a σ) (g σ) := by
    nlinarith [mul_le_mul_of_nonneg_left key hGNonneg]
  push_cast
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left main (by positivity)

end ArithmeticCore.E.PrimeLifting
