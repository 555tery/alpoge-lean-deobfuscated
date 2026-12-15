/- Reading edition
Transfers equality of pluricanonical residue pairings to pth powers and deduces original
vanishing from vanishing after Frobenius under genus and degree assumptions.
-/

module
public import P.Arithmetic.A.AdelicResidueSumPairing
public import P.Arithmetic.L.LocalDerivativeValuationBounds
public import P.Arithmetic.S.SeparatingParameterDerivativeKernel
public import P.AdditionalResults.C.CanonicalDifferentialDimensions

@[expose] public section

noncomputable section

open coordinateData.V FunctionFields Polynomial IntermediateField
open scoped WithZero Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [hasGraphSizeBound k F]

variable {p : ℕ} [Fact p.Prime] [CharP F p] {x : F} (hx : isSeparatingParameter k x) {n M : ℕ}
  (hM : M + p = p * n + 1) {α β : Place2 k F → F}
include hx hM

theorem residue_sum_pow_eq_of_eq (hα : α ∈ adeleSpace k F) (hβ : β ∈ adeleSpace k F)
    (h : ∀ f ∈ pluricanonicalSpace k x n, residueSum k x (f • α) = residueSum k x (f • β)) :
    ∀ f ∈ pluricanonicalSpace k x M, residueSum k x (f • α ^ p) = residueSum k x (f • β ^ p) := by
  intro f hf
  have hW : differentialDivisor k x - (1 - (n : ℤ)) • differentialDivisor k x = (n : ℤ) • differentialDivisor k x := by
    rw [sub_smul, one_smul, sub_sub_cancel]
  obtain ⟨hAtZero3, hb⟩ := exists_const_approx_of_residues_vanish hx ((1 - (n : ℤ)) • differentialDivisor k x)
    (sub_mem hα hβ) (fun g hg => by
      have hg' : g ∈ pluricanonicalSpace k x n := by
        show g ∈ combinedStageValue _
        rw [← hW]
        exact hg
      rw [smul_sub, residueSum_sub hx ((adeleSpace k F).smul_mem g hα) ((adeleSpace k F).smul_mem g hβ), h g hg',
        sub_self])
  set b := α - β - fun _ => hAtZero3 with hbDef
  have hPowBound8 : α ^ p = β ^ p + (fun _ => hAtZero3 ^ p) + b ^ p := by
    funext P
    simp only [Pi.pow_apply, Pi.add_apply, hbDef, Pi.sub_apply]
    rw [← add_pow_char, ← add_pow_char]
    congr 1
    ring
  have hM' : (M : ℤ) + (p : ℤ) * (1 - n) = 1 := by
    have := congrArg (Nat.cast (R := ℤ)) hM
    push_cast at this
    linarith
  have hDistSwap : f • b ^ p ∈ boundedAdeleSpace (differentialDivisor k x) := by
    have hb' : b ^ p ∈ boundedAdeleSpace (((p : ℤ) * (1 - n)) • differentialDivisor k x) := by
      intro P
      have h1 := hb P
      simp only [Finsupp.smul_apply, smul_eq_mul] at h1 ⊢
      simp only [Pi.pow_apply, map_pow]
      calc P.1 (b P) ^ p ≤ (WithZero.exp ((1 - (n : ℤ)) * differentialDivisor k x P)) ^ p := by gcongr
        _ = WithZero.exp ((p : ℤ) * (1 - n) * differentialDivisor k x P) := by
          rw [← WithZero.exp_nsmul, nsmul_eq_mul, mul_assoc]
    have := smul_mem_bounded_adeles_add hf hb'
    rwa [← add_smul, hM', one_smul] at this
  have e1 : f • α ^ p = f • β ^ p + ((fun _ => f * hAtZero3 ^ p) + f • b ^ p) := by
    rw [hPowBound8]
    funext P
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  rw [e1, residueSum_add hx ((adeleSpace k F).smul_mem f (adeles_pow_mem hβ p))
      (add_mem (constant_mem_adeles _) ⟨_, hDistSwap⟩), residueSum_add hx (constant_mem_adeles _) ⟨_, hDistSwap⟩, residueSum_const hx,
    residueSum_of_mem_divisorSpace hx hDistSwap, add_zero, add_zero]

theorem residue_sum_eq_zero_of_pow (hg : 2 ≤ genus2 k F) (hn : 2 ≤ n) (hα : α ∈ adeleSpace k F)
    (h : ∀ f ∈ pluricanonicalSpace k x M, residueSum k x (f • α ^ p) = 0) :
    ∀ f ∈ pluricanonicalSpace k x n, residueSum k x (f • α) = 0 := by
  intro f hf
  obtain ⟨hdeg, -⟩ := canonical_degree_and_dimension hx
  have hM' : (M : ℤ) + p = p * n + 1 := by exact_mod_cast hM
  have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hW : differentialDivisor k x - (1 - (M : ℤ)) • differentialDivisor k x = (M : ℤ) • differentialDivisor k x := by
    rw [sub_smul, one_smul, sub_sub_cancel]
  obtain ⟨hh, hHeightBound3⟩ := exists_const_approx_of_residues_vanish hx ((1 - (M : ℤ)) • differentialDivisor k x)
    (adeles_pow_mem hα p) (fun g hg => h g (by
      show g ∈ combinedStageValue _
      rw [← hW]
      exact hg))
  have hVal2 : ∀ P : Place2 k F, P.1 (α P ^ p - hh) ≤
      WithZero.exp ((p : ℤ) * ((1 - n) * differentialDivisor k x P)) := by
    intro P
    have h1 := hHeightBound3 P
    simp only [Pi.sub_apply, Pi.pow_apply, Finsupp.smul_apply, smul_eq_mul] at h1
    convert h1 using 2
    linear_combination (differentialDivisor k x P) * hM'
  have hD : derivWithRespectTo k x hh ∈ combinedStageValue (((p : ℤ) * (1 - n) + 1) • differentialDivisor k x) := by
    refine Submodule.mem_comap.2 fun P => ?_
    have h3 := valuation_deriv_le_of_p_multiple hx P p (hVal2 P)
    rw [map_sub, derivation_pow_char_eq_zero p, zero_sub, Valuation.map_neg] at h3
    simp only [LinearMap.pi_apply, LinearMap.id_apply, Finsupp.smul_apply, smul_eq_mul]
    convert h3 using 2
    ring
  have hneg : (((p : ℤ) * (1 - n) + 1) • differentialDivisor k x).degree < 0 := by
    rw [map_zsmul, hdeg, smul_eq_mul]
    have hg' : (2 : ℤ) ≤ genus2 k F := by exact_mod_cast hg
    have hn' : (2 : ℤ) ≤ n := by exact_mod_cast hn
    have hA : (p : ℤ) * (1 - n) + 1 < 0 := by nlinarith
    exact mul_neg_of_neg_of_pos hA (by omega)
  have hD0 : derivWithRespectTo k x hh = 0 := by
    rw [riemann_roch_eq_bot_of_degree_neg hneg] at hD
    exact (Submodule.mem_bot k).1 hD
  obtain ⟨c, hc⟩ := exists_pth_power_of_derivative_eq_zero p hx hD0
  have hAConditions : (α - fun _ => c) ∈ boundedAdeleSpace ((1 - (n : ℤ)) • differentialDivisor k x) := by
    intro P
    have h1 := hVal2 P
    rw [hc, ← sub_pow_char, map_pow] at h1
    simp only [Pi.sub_apply, Finsupp.smul_apply, smul_eq_mul]
    rcases eq_or_ne (α P - c) 0 with h0 | h0
    · simp [h0]
    rw [Place2.v_eq_sum_V P h0] at h1 ⊢
    rw [← WithZero.exp_nsmul, WithZero.exp_le_exp, nsmul_eq_mul] at h1
    rw [WithZero.exp_le_exp]
    have hp : (0 : ℤ) < p := by omega
    nlinarith
  have hfa2 : f • (α - fun _ => c) ∈ boundedAdeleSpace (differentialDivisor k x) := by
    have := smul_mem_bounded_adeles_add hf hAConditions
    rwa [← add_smul, add_sub_cancel, one_smul] at this
  have e : f • α = f • (α - fun _ => c) + fun _ => f * c := by
    funext P
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    ring
  rw [e, residueSum_add hx ⟨_, hfa2⟩ (constant_mem_adeles _), residueSum_of_mem_divisorSpace hx hfa2,
    residueSum_const hx, add_zero]

end ArithmeticCore.FrobeniusProjectiveFiltration
