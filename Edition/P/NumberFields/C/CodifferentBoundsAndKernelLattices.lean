/- Reading edition
Derives a house lower bound for nonzero codifferent elements, constructs an integral
kernel projection and combines lattice hypotheses to exclude short nonzero dual vectors.
-/

import P.NumberFields.A.ArithmeticPresentationAndJetLiftingInputs
import P.NumberFields.F.FractionalIdealLatticeApproximation
import Mathlib

noncomputable section
namespace ArithmeticCore.NumberFields
open NumberField Module

variable {F : Type} [Field F] [NumberField F]

private theorem house_neg3 (x : F) : house (-x) = house x := by
  simp only [house, map_neg, norm_neg]

private theorem house_sub_le (x z : F) : house (x - z) ≤ house x + house z := by
  rw [sub_eq_add_neg, ← house_neg3 z]
  exact house_add_le x (-z)

private theorem trace_integral_zero : hasIntegralTracePairings (id : 𝓞 F → 𝓞 F) (0 : F) :=
  fun _ => ⟨0, by simp⟩

private theorem integral_add2 {x z : F} (hx : hasIntegralTracePairings (id : 𝓞 F → 𝓞 F) x)
    (hz : hasIntegralTracePairings (id : 𝓞 F → 𝓞 F) z) : hasIntegralTracePairings (id : 𝓞 F → 𝓞 F) (x + z) := by
  intro i
  obtain ⟨m, hm⟩ := hx i
  obtain ⟨n, hn⟩ := hz i
  exact ⟨m + n, by rw [add_mul, map_add, hm, hn]; push_cast; ring⟩

private theorem integral_sub3 {x z : F} (hx : hasIntegralTracePairings (id : 𝓞 F → 𝓞 F) x)
    (hz : hasIntegralTracePairings (id : 𝓞 F → 𝓞 F) z) : hasIntegralTracePairings (id : 𝓞 F → 𝓞 F) (x - z) := by
  intro i
  obtain ⟨m, hm⟩ := hx i
  obtain ⟨n, hn⟩ := hz i
  exact ⟨m - n, by rw [sub_mul, map_sub, hm, hn]; push_cast; ring⟩

private theorem trace_integral_mul_integer2 {x : F} (hx : hasIntegralTracePairings (id : 𝓞 F → 𝓞 F) x) (c : 𝓞 F) :
    hasIntegralTracePairings (id : 𝓞 F → 𝓞 F) ((c : F) * x) := by
  intro i
  obtain ⟨m, hm⟩ := hx (c * i)
  refine ⟨m, ?_⟩
  rw [← hm]
  simp only [id]
  push_cast
  congr 1
  ring

private def traceMultiplierIdeal (y : F) : Ideal (𝓞 F) where
  carrier := {t | hasIntegralTracePairings (id : 𝓞 F → 𝓞 F) ((t : F) * y)}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    push_cast
    rw [add_mul]
    exact integral_add2 ha hb
  zero_mem' := by
    simp only [Set.mem_ofPred_eq]
    push_cast
    rw [zero_mul]
    exact trace_integral_zero
  smul_mem' := by
    intro c t ht
    simp only [Set.mem_ofPred_eq, smul_eq_mul] at ht ⊢
    push_cast
    rw [mul_assoc]
    exact trace_integral_mul_integer2 ht c

theorem trace_multiplier_ideal_of_house_bound : commonTraceDualApproximationReduction := by
  intro hHouseLower F _ _ g R ε hR hε hApproxCondition
  by_cases hex : ∃ s₀ : 𝓞 F, s₀ ≠ 0 ∧ house (s₀ : F) ≤ R ∧
      ∃ num3, hasIntegralTracePairings (id : 𝓞 F → 𝓞 F) num3 ∧ house ((s₀ : F) * g - num3) ≤ ε
  · obtain ⟨s₀, hs₀, hHouseSZeroLeR, num3, hWitnessCondition, hApproxWitness⟩ := hex
    have hSZeroCastNeZero : (s₀ : F) ≠ 0 := by exact_mod_cast hs₀
    refine ⟨num3 / s₀, traceMultiplierIdeal (num3 / (s₀ : F)), ?_, fun s => Iff.rfl, ?_⟩
    · intro hbot
      have hmem : s₀ ∈ traceMultiplierIdeal (num3 / (s₀ : F)) := by
        change hasIntegralTracePairings (id : 𝓞 F → 𝓞 F) ((s₀ : F) * (num3 / s₀))
        rwa [mul_div_cancel₀ _ hSZeroCastNeZero]
      rw [hbot, Ideal.mem_bot] at hmem
      exact hs₀ hmem
    · rintro s hsMem10 ⟨η, hη, hEq32⟩
      have hCrossMulEq : (s : F) * num3 = (s₀ : F) * η := by
        by_contra hNonzero
        have hd : hasIntegralTracePairings (id : 𝓞 F → 𝓞 F) ((s : F) * num3 - (s₀ : F) * η) :=
          integral_sub3 (trace_integral_mul_integer2 hWitnessCondition s) (trace_integral_mul_integer2 hη s₀)
        have hrw : (s : F) * num3 - (s₀ : F) * η =
            (s₀ : F) * ((s : F) * g - η) - (s : F) * ((s₀ : F) * g - num3) := by ring
        have hUpper : house ((s : F) * num3 - (s₀ : F) * η) ≤ 2 * R * ε := by
          rw [hrw]
          calc _ ≤ house ((s₀ : F) * ((s : F) * g - η)) +
                house ((s : F) * ((s₀ : F) * g - num3)) := house_sub_le _ _
            _ ≤ house (s₀ : F) * house ((s : F) * g - η) +
                house (s : F) * house ((s₀ : F) * g - num3) :=
                add_le_add (house_mul_le _ _) (house_mul_le _ _)
            _ ≤ R * ε + R * ε :=
                add_le_add (mul_le_mul hHouseSZeroLeR hEq32 (house_nonneg _) hR)
                  (mul_le_mul hsMem10 hApproxWitness (house_nonneg _) hR)
            _ = 2 * R * ε := by ring
        have hCrossDiffHouseLower := hHouseLower F _ hd (sub_ne_zero.mpr hNonzero)
        nlinarith [mul_nonneg hR hε]
      have hsy : (s : F) * (num3 / s₀) = η := by
        rw [mul_div_assoc', hCrossMulEq, mul_div_cancel_left₀ _ hSZeroCastNeZero]
      refine ⟨?_, ?_⟩
      · change hasIntegralTracePairings (id : 𝓞 F → 𝓞 F) ((s : F) * (num3 / s₀))
        rw [hsy]
        exact hη
      · rw [mul_sub, hsy]
        exact hEq32
  · refine ⟨0, ⊤, top_ne_bot, fun s => ?_, ?_⟩
    · simp only [Submodule.mem_top, mul_zero, true_iff]
      exact trace_integral_zero
    · rintro s hsMem10 ⟨η, hη, hEq32⟩
      have hs : s = 0 := by
        by_contra hs
        exact hex ⟨s, hs, hsMem10, η, hη, hEq32⟩
      subst hs
      refine ⟨Submodule.mem_top, ?_⟩
      simp [house, hε]

end ArithmeticCore.NumberFields

end

noncomputable section
namespace ArithmeticCore.NumberFields
open NumberField Module nonZeroDivisors

private lemma mem_dual_one_of_trace_integral {F : Type} [Field F] [NumberField F] {x : F}
    (hx : hasIntegralTracePairings (id : 𝓞 F → 𝓞 F) x) :
    x ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
  rw [FractionalIdeal.mem_dual one_ne_zero]
  intro a ha
  obtain ⟨b, rfl⟩ := FractionalIdeal.mem_one_iff _ |>.mp ha
  obtain ⟨m, hm⟩ := hx b
  exact ⟨m, by simpa [Algebra.traceForm_apply] using hm.symm⟩

private lemma one_le_abs_norm_mul_abs_discr {F : Type} [Field F] [NumberField F] {x : F}
    (hx : hasIntegralTracePairings (id : 𝓞 F → 𝓞 F) x) (hx0 : x ≠ 0) :
    1 ≤ |Algebra.norm ℚ x| * ((discr F).natAbs : ℚ) := by
  set 𝔡 := FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)
  have hDualNeZero : 𝔡 ≠ 0 := FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero
  have hD : ((differentIdeal ℤ (𝓞 F) : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) = 𝔡⁻¹ :=
    coeIdeal_differentIdeal ℤ ℚ F (𝓞 F)
  have hle : FractionalIdeal.spanSingleton (𝓞 F)⁰ x *
      ((differentIdeal ℤ (𝓞 F) : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) ≤ 1 := by
    rw [hD, ← mul_inv_cancel₀ hDualNeZero]
    gcongr
    exact FractionalIdeal.spanSingleton_le_iff_mem.mpr (mem_dual_one_of_trace_integral hx)
  obtain ⟨J, hEqCoeIdeal⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp hle
  have hJNeBot : J ≠ ⊥ := by
    rintro rfl
    rw [FractionalIdeal.coeIdeal_bot, eq_comm, mul_eq_zero,
      FractionalIdeal.spanSingleton_eq_zero_iff, FractionalIdeal.coeIdeal_eq_zero] at hEqCoeIdeal
    exact hEqCoeIdeal.elim hx0 (differentIdeal_ne_bot (A := ℤ) (B := 𝓞 F))
  have hnorm := congrArg FractionalIdeal.absNorm hEqCoeIdeal
  rw [map_mul, FractionalIdeal.absNorm_span_singleton, FractionalIdeal.coeIdeal_absNorm,
    FractionalIdeal.coeIdeal_absNorm, absNorm_differentIdeal F (𝓞 F)] at hnorm
  rw [← hnorm]
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_ne_zero_of_nonZeroDivisors
    ⟨J, mem_nonZeroDivisors_of_ne_zero hJNeBot⟩)

private lemma abs_norm_le_house_pow_finrank {F : Type} [Field F] [NumberField F] (x : F) :
    |(Algebra.norm ℚ x : ℝ)| ≤ house x ^ finrank ℚ F := by
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have h := norm_norm_le_norm_mul_house_pow x σ
  have hd : 0 < finrank ℚ F := finrank_pos
  rw [← Real.norm_eq_abs, Rat.norm_cast_real]
  calc ‖Algebra.norm ℚ x‖ ≤ ‖σ x‖ * house x ^ (finrank ℚ F - 1) := h
    _ ≤ house x * house x ^ (finrank ℚ F - 1) := by
        gcongr
        · exact pow_nonneg (house_nonneg x) _
        · exact norm_embedding_le_house x σ
    _ = house x ^ finrank ℚ F := by
        rw [← pow_succ', Nat.sub_add_cancel hd]

theorem trace_integral_house_lower_bound : traceDualHouseLowerBound := by
  intro F _ _ x hx hx0
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have hD : (0 : ℝ) < |(discr F : ℝ)| := by
    exact_mod_cast abs_pos.mpr (discr_ne_zero F)
  have h1 : (1 : ℝ) ≤ |(Algebra.norm ℚ x : ℝ)| * |(discr F : ℝ)| := by
    have := one_le_abs_norm_mul_abs_discr hx hx0
    rw [Nat.cast_natAbs] at this
    exact_mod_cast this
  have hDiscInvLe : |(discr F : ℝ)|⁻¹ ≤ house x ^ finrank ℚ F :=
    ((inv_le_iff_one_le_mul₀ hD).mpr h1).trans (abs_norm_le_house_pow_finrank x)
  have hh : 0 < house x := by
    rcases (house_nonneg x).lt_or_eq with h | h
    · exact h
    · rw [← h, zero_pow finrank_pos.ne'] at hDiscInvLe
      exact absurd hDiscInvLe (not_le.mpr (inv_pos.mpr hD))
  have hLogLe := Real.log_le_log (inv_pos.mpr hD) hDiscInvLe
  rw [Real.log_inv, Real.log_pow] at hLogLe
  rw [← Real.exp_log hh, Real.exp_le_exp, logRootDiscriminant, ← neg_div, div_le_iff₀ hd]
  linarith

end ArithmeticCore.NumberFields

end

namespace ArithmeticCore.NumberFields

open Matrix Submodule
open scoped InnerProductSpace

private lemma inner_toLp_eq_sum_mul {N : ℕ} (y : EuclideanSpace ℝ (Fin N)) (g : Fin N → ℝ) :
    ⟪y, WithLp.toLp 2 g⟫_ℝ = ∑ j, y j * g j := by
  simp [PiLp.inner_apply, mul_comm]

private lemma toLp_mem_int_span_of_mem_span {N n : ℕ} (b : Fin n → Fin N → ℤ) (k : Fin N → ℤ)
    (hk : k ∈ span ℤ (Set.range b)) :
    WithLp.toLp 2 (fun j => (k j : ℝ)) ∈
      span ℤ (Set.range fun i => WithLp.toLp 2 (fun j => (b i j : ℝ))) := by
  obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun ℤ).1 hk
  have h : WithLp.toLp 2 (fun j => (((∑ i, c i • b i) j : ℤ) : ℝ)) =
      ∑ i, c i • WithLp.toLp 2 (fun j => (b i j : ℝ)) := by
    ext j
    simp [Finset.sum_apply]
  rw [h]
  exact sum_mem fun i _ => zsmul_mem (subset_span (Set.mem_range_self i)) _

private lemma kernel_dual_eq_zero_of_norm_lt (hD : integerKernelFunctionalExtension) (hR : kernelAnnihilatorRowSpanStatement)
    {d N n : ℕ} (M : Matrix (Fin d) (Fin N) ℤ) (b : Fin n → Fin N → ℤ)
    (hKernel6 : ∀ i, M.mulVec (b i) = 0)
    (hSpanInt : ∀ k : Fin N → ℤ, M.mulVec k = 0 → k ∈ span ℤ (Set.range b))
    (hSpanReal : ∀ x : Fin N → ℝ, (∀ i, ∑ j, (M i j : ℝ) * x j = 0) →
      x ∈ span ℝ (Set.range fun i j => (b i j : ℝ)))
    (ε : ℝ)
    (H : ∀ (ξ : Fin N → ℤ) (y : Fin d → ℝ), (∀ j, |ξ j - ∑ i, y i * M i j| ≤ ε) →
      ∀ k : Fin N → ℤ, M.mulVec k = 0 → ξ ⬝ᵥ k = 0)
    (y : EuclideanSpace ℝ (Fin N))
    (hy : y ∈ span ℝ (Set.range fun i => WithLp.toLp 2 (fun j => (b i j : ℝ))))
    (hDual : isTraceFreeDualVector (span ℤ (Set.range fun i => WithLp.toLp 2 (fun j => (b i j : ℝ)))) y)
    (hUpper : ‖y‖ < ε) : y = 0 := by
  have hint : ∀ k : Fin N → ℤ, M.mulVec k = 0 → ∃ m : ℤ, ∑ j, y j * k j = m := by
    intro k hk
    obtain ⟨m, hm⟩ := hDual _ (toLp_mem_int_span_of_mem_span b k (hSpanInt k hk))
    exact ⟨m, by rw [← hm, inner_toLp_eq_sum_mul]⟩
  obtain ⟨ξ, hξ⟩ := hD d N M (fun j => y j) hint
  have hb : ∀ i, ∑ j, ((ξ j : ℝ) - y j) * (b i j : ℝ) = 0 := by
    intro i
    have h := hξ (b i) (hKernel6 i)
    simp only [sub_mul, Finset.sum_sub_distrib, h]
    push_cast
    ring
  have hKernelCondition : ∀ x : Fin N → ℝ, (∀ i, ∑ j, (M i j : ℝ) * x j = 0) →
      ∑ j, ((ξ j : ℝ) - y j) * x j = 0 := by
    intro x hx
    obtain ⟨t, rfl⟩ := (mem_span_range_iff_exists_fun ℝ).1 (hSpanReal x hx)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h := congrArg (t i * ·) (hb i)
    simp only [mul_zero, Finset.mul_sum] at h
    rw [← h]
    exact Finset.sum_congr rfl fun j _ => by ring
  obtain ⟨c, hc⟩ := hR d N M _ hKernelCondition
  have hXiAux := H ξ c fun j => by
    rw [← hc j, sub_sub_cancel]
    exact ((Real.norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le y j)).trans hUpper.le
  have hyb : ∀ i, ⟪y, WithLp.toLp 2 (fun j => (b i j : ℝ))⟫_ℝ = 0 := by
    intro i
    rw [inner_toLp_eq_sum_mul, hξ (b i) (hKernel6 i)]
    have h := hXiAux (b i) (hKernel6 i)
    simp only [dotProduct] at h
    exact_mod_cast h
  obtain ⟨s, hs⟩ := (mem_span_range_iff_exists_fun ℝ).1 hy
  have hInnerSelfZero : ⟪y, y⟫_ℝ = 0 := by
    nth_rewrite 2 [← hs]
    simp [inner_sum, inner_smul_right, hyb]
  exact inner_self_eq_zero.1 hInnerSelfZero

theorem kernel_bound_of_basis_duality_rounding : integerKernelApproximationReduction := by
  intro hB hD hR d N M ε hε H x hx
  obtain ⟨n, b, hli, hKernel6, hSpanInt, hSpanReal⟩ := hB d N M
  set euclideanRows : Fin n → EuclideanSpace ℝ (Fin N) := fun i => WithLp.toLp 2 (fun j => (b i j : ℝ))
    with hMul3
  have hRowsIndependent : LinearIndependent ℝ euclideanRows :=
    hli.map' (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).symm.toLinearMap (LinearEquiv.ker _)
  have hρ : ∀ y ∈ span ℝ (Set.range euclideanRows), y ≠ 0 →
      isTraceFreeDualVector (span ℤ (Set.range euclideanRows)) y → 1 ≤ (1 / ε) * ‖y‖ := by
    intro y hy hy0 hDual
    rw [one_div, inv_mul_eq_div, one_le_div hε]
    by_contra hlt
    exact hy0 (kernel_dual_eq_zero_of_norm_lt hD hR M b hKernel6 hSpanInt hSpanReal ε H y hy hDual (not_le.1 hlt))
  have hmem : WithLp.toLp 2 x ∈ span ℝ (Set.range euclideanRows) := by
    obtain ⟨t, ht⟩ := (mem_span_range_iff_exists_fun ℝ).1 (hSpanReal x hx)
    refine (mem_span_range_iff_exists_fun ℝ).2 ⟨t, ?_⟩
    rw [← ht]
    ext j
    simp [hMul3, Finset.sum_apply]
  obtain ⟨u, hu, hxu⟩ := lattice_approx_of_dual_bound euclideanRows hRowsIndependent (1 / ε) hρ _ hmem
  obtain ⟨c, hc⟩ := (mem_span_range_iff_exists_fun ℤ).1 hu
  have hnN : n ≤ N := by simpa using hRowsIndependent.fintype_card_le_finrank
  refine ⟨∑ i, c i • b i, ?_, fun j => ?_⟩
  · rw [mulVec_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [mulVec_smul, hKernel6 i, smul_zero]
  · have hj : x j - (((∑ i, c i • b i) j : ℤ) : ℝ) = (WithLp.toLp 2 x - u) j := by
      rw [← hc]
      simp [hMul3, Finset.sum_apply]
    have hsq : √(n : ℝ) ≤ N := by
      rw [Real.sqrt_le_iff]
      refine ⟨Nat.cast_nonneg _, ?_⟩
      exact_mod_cast Nat.pow_le_pow_left hnN 2 |>.trans' (Nat.le_self_pow two_ne_zero n)
    have hnCastLeN : (n : ℝ) ≤ N := by exact_mod_cast hnN
    rw [hj]
    calc |(WithLp.toLp 2 x - u) j| = ‖(WithLp.toLp 2 x - u) j‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖WithLp.toLp 2 x - u‖ := PiLp.norm_apply_le _ j
      _ ≤ n * √n * (1 / ε) / 2 := hxu
      _ ≤ N * N * (1 / ε) / 2 := by gcongr
      _ ≤ (N : ℝ) ^ 2 / ε := by
        have : (0 : ℝ) ≤ (N : ℝ) ^ 2 / ε := by positivity
        rw [show (N : ℝ) * N * (1 / ε) / 2 = (N : ℝ) ^ 2 / ε / 2 by ring]
        linarith

end ArithmeticCore.NumberFields

namespace ArithmeticCore.NumberFields

open Matrix

theorem exists_kernel_projection_complement {d N : ℕ} (M : Matrix (Fin d) (Fin N) ℤ) :
    ∃ (r : ℕ) (w : Fin r → Fin N → ℤ) (ρ : (Fin N → ℤ) →ₗ[ℤ] (Fin N → ℤ)),
      LinearIndependent ℝ (fun l i => ((M.mulVec (w l)) i : ℝ)) ∧
      (∀ z, M.mulVec (ρ z) = 0) ∧ (∀ k, M.mulVec k = 0 → ρ k = k) ∧
      ∀ z, ∃ a : Fin r → ℤ, z = ρ z + ∑ l, a l • w l := by
  classical
  let f : (Fin N → ℤ) →ₗ[ℤ] (Fin d → ℤ) := M.mulVecLin
  obtain ⟨r, U⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin d)) (LinearMap.range f)
  choose w hw using fun l => LinearMap.mem_range.1 (U l).2
  let ρ : (Fin N → ℤ) →ₗ[ℤ] (Fin N → ℤ) := LinearMap.id -
    Fintype.linearCombination ℤ w ∘ₗ U.equivFun.toLinearMap ∘ₗ f.rangeRestrict
  have hρ : ∀ z, ρ z = z - ∑ l, U.equivFun (f.rangeRestrict z) l • w l := by
    intro z
    simp only [ρ, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, Fintype.linearCombination_apply]
  refine ⟨r, w, ρ, ?_, fun z => ?_, fun k hk => ?_, fun z => ⟨_, (sub_add_cancel z _).symm.trans
    (congrArg (· + _) (hρ z).symm)⟩⟩
  · have hU : LinearIndependent ℤ (fun l => ((U l : LinearMap.range f) : Fin d → ℤ)) :=
      U.linearIndependent.map' (LinearMap.range f).subtype (Submodule.ker_subtype _)
    have h := linearIndependent_algebraMap_comp_iff (S := ℝ).2 hU
    convert h using 1
    funext l i
    simp [← hw l, f]
  · have h := U.sum_equivFun (f.rangeRestrict z)
    have h' := congrArg Subtype.val h
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h'
    change f (ρ z) = 0
    rw [hρ, map_sub, map_sum]
    simp only [map_zsmul, hw]
    rw [h']
    exact sub_self _
  · have h0 : f.rangeRestrict k = 0 := Subtype.ext hk
    rw [hρ, h0]
    simp

end ArithmeticCore.NumberFields

namespace ArithmeticCore.NumberFields

open Matrix

theorem exists_integral_kernel_basis : integerAndRealKernelBasisStatement := by
  classical
  intro d N M
  obtain ⟨r, w, ρ, hwi, hWSpec, -, hRhoSpec⟩ := exists_kernel_projection_complement M
  let K : Submodule ℤ (Fin N → ℤ) := LinearMap.ker M.mulVecLin
  obtain ⟨n, B⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin N)) K
  set bv : Fin n → Fin N → ℤ := fun i => (B i : Fin N → ℤ) with hbv
  have hBK : ∀ i, M.mulVec (bv i) = 0 := fun i => LinearMap.mem_ker.1 (B i).2
  have hKerSpan : ∀ k : Fin N → ℤ, M.mulVec k = 0 →
      ∃ c : Fin n → ℤ, ∑ i, c i • bv i = k := by
    intro k hk
    refine ⟨B.equivFun ⟨k, LinearMap.mem_ker.2 hk⟩, ?_⟩
    have h := congrArg Subtype.val (B.sum_equivFun ⟨k, LinearMap.mem_ker.2 hk⟩)
    simpa only [Submodule.coe_sum, Submodule.coe_smul] using h
  refine ⟨n, bv, ?_, hBK, fun k hk => ?_, fun x hx => ?_⟩
  · have hB : LinearIndependent ℤ bv :=
      B.linearIndependent.map' K.subtype (Submodule.ker_subtype _)
    have h := linearIndependent_algebraMap_comp_iff (S := ℝ).2 hB
    convert h using 1
    funext i j
    simp
  · obtain ⟨c, hc⟩ := hKerSpan k hk
    exact (Submodule.mem_span_range_iff_exists_fun ℤ).2 ⟨c, hc⟩
  · have hunit : ∀ j, ∃ (c : Fin n → ℤ) (a : Fin r → ℤ), ∀ m,
        (((Pi.single j 1 : Fin N → ℤ) m : ℤ) : ℝ) =
          ∑ i, (c i : ℝ) * (bv i m : ℝ) + ∑ l, (a l : ℝ) * (w l m : ℝ) := by
      intro j
      obtain ⟨a, ha⟩ := hRhoSpec (Pi.single j 1)
      obtain ⟨c, hc⟩ := hKerSpan _ (hWSpec (Pi.single j 1))
      refine ⟨c, a, fun m => ?_⟩
      have h := congrFun ha m
      rw [← hc] at h
      rw [h]
      simp [Finset.sum_apply]
    choose c a hca using hunit
    set α : Fin n → ℝ := fun i => ∑ j, x j * c j i with hα
    set β : Fin r → ℝ := fun l => ∑ j, x j * a j l with hBetaDef
    have hx' : ∀ m, x m = ∑ i, α i * (bv i m : ℝ) + ∑ l, β l * (w l m : ℝ) := by
      intro m
      calc x m = ∑ j, x j * (((Pi.single j 1 : Fin N → ℤ) m : ℤ) : ℝ) := by
            simp [Pi.single_apply]
        _ = ∑ j, x j * (∑ i, (c j i : ℝ) * (bv i m : ℝ) + ∑ l, (a j l : ℝ) * (w l m : ℝ)) := by
            simp_rw [hca]
        _ = ∑ i, α i * (bv i m : ℝ) + ∑ l, β l * (w l m : ℝ) := by
            simp only [hα, hBetaDef, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
            congr 1 <;> rw [Finset.sum_comm] <;>
              exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have hβ : β = 0 := by
      have h0 : ∑ l, β l • (fun p => ((M.mulVec (w l)) p : ℝ)) = 0 := by
        funext p
        have hRowZero : ∀ i, ∑ m, (M p m : ℝ) * (bv i m : ℝ) = 0 := by
          intro i
          have h := congrFun (hBK i) p
          simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h
          exact_mod_cast h
        have hxp := hx p
        simp_rw [hx', mul_add, Finset.sum_add_distrib, Finset.mul_sum] at hxp
        rw [Finset.sum_comm] at hxp
        have h1 : ∑ i, ∑ m, (M p m : ℝ) * (α i * (bv i m : ℝ)) = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [← mul_zero (α i), ← hRowZero i, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
        rw [h1, zero_add, Finset.sum_comm] at hxp
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.mulVec,
          dotProduct, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
        rw [← hxp]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      exact funext (Fintype.linearIndependent_iff.1 hwi β h0)
    refine (Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨α, ?_⟩
    funext m
    rw [hx' m, hβ]
    simp [Finset.sum_apply]

end ArithmeticCore.NumberFields
