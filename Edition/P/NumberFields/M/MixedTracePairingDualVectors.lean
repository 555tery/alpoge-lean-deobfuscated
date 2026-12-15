/- Reading edition
Develops bilinearity, symmetry and conjugation properties of the mixed trace pairing and
uses them to show every nonzero dual lattice vector of a sheared lattice is dominated by a
codifferent pair.
-/

import P.NumberFields.S.ShearedPairLatticeNorms

noncomputable section
namespace ArithmeticCore.NumberFields
open NumberField NumberField.mixedEmbedding Module
open scoped Classical nonZeroDivisors

variable {F : Type} [Field F] [NumberField F]

private def tracePairingTransform (z : mixedSpace F) : mixedSpace F :=
  (z.1, fun w => (starRingEnd ℂ) (z.2 w) / 2)

private theorem inner_eq_mixed_trace_pairing (z : euclidean.mixedSpace F) (u : mixedSpace F) :
    inner ℝ z ((euclidean.toMixed F).symm u) =
        mixedTracePairing F (tracePairingTransform (euclidean.toMixed F z)) u := by
  rw [WithLp.prod_inner_apply]
  simp only [mixedTracePairing, tracePairingTransform, PiLp.inner_apply, real_inner_eq_re_inner]
  simp [euclidean.toMixed]
  congr 1 <;> refine Finset.sum_congr rfl fun w _ => ?_ <;> ring

private theorem mixed_trace_pairing_add_left (u u' v : mixedSpace F) :
    mixedTracePairing F (u + u') v = mixedTracePairing F u v + mixedTracePairing F u' v := by
  simp only [mixedTracePairing, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Complex.add_re, mul_add,
    Finset.sum_add_distrib]
  ring

private theorem mixed_trace_pairing_add_right (u v v' : mixedSpace F) :
    mixedTracePairing F u (v + v') = mixedTracePairing F u v + mixedTracePairing F u v' := by
  simp only [mixedTracePairing, Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Complex.add_re,
    Finset.sum_add_distrib]
  ring

private theorem mixed_trace_pairing_smul_left (c : ℝ) (u v : mixedSpace F) :
    mixedTracePairing F (c • u) v = c * mixedTracePairing F u v := by
  simp only [mixedTracePairing, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Complex.real_smul,
    mul_assoc, Complex.re_ofReal_mul, Finset.mul_sum, mul_add]
  congr 1
  exact Finset.sum_congr rfl fun w _ => by ring

private theorem mixed_trace_pairing_mul_transfer (u x v : mixedSpace F) :
    mixedTracePairing F u (x * v) = mixedTracePairing F (x * u) v := by
  simp only [mixedTracePairing, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply]
  congr 1 <;> refine Finset.sum_congr rfl fun w _ => ?_ <;> ring_nf

omit [NumberField F] in
private theorem trace_pairing_transform_injective : Function.Injective (tracePairingTransform (F := F)) := by
  intro z z' h
  simp only [tracePairingTransform, Prod.mk.injEq, funext_iff] at h
  refine Prod.ext (funext h.1) (funext fun w => ?_)
  have := h.2 w
  rw [div_left_inj' two_ne_zero] at this
  exact (starRingEnd ℂ).injective this

private theorem mixed_trace_pairing_comm (u v : mixedSpace F) : mixedTracePairing F u v = mixedTracePairing F v u := by
  simp only [mixedTracePairing, mul_comm]

private theorem mixed_trace_pairing_zero_right (u : mixedSpace F) : mixedTracePairing F u 0 = 0 := by
  simp [mixedTracePairing]

private theorem mixed_norm_sq_eq_sum (z : euclidean.mixedSpace F) :
    ‖z‖ ^ 2 = ∑ w : {w : InfinitePlace F // w.IsReal}, (euclidean.toMixed F z).1 w ^ 2 +
      ∑ w : {w : InfinitePlace F // w.IsComplex}, ‖(euclidean.toMixed F z).2 w‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp [euclidean.toMixed]

private theorem trace_pairing_transform_norm_le (z : euclidean.mixedSpace F) :
    ‖(euclidean.toMixed F).symm (tracePairingTransform (euclidean.toMixed F z))‖ ≤ ‖z‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
  rw [mixed_norm_sq_eq_sum, mixed_norm_sq_eq_sum z, ContinuousLinearEquiv.apply_symm_apply]
  refine add_le_add le_rfl (Finset.sum_le_sum fun w _ => ?_)
  simp only [tracePairingTransform, norm_div, Complex.norm_conj, Complex.norm_two]
  nlinarith [sq_nonneg ‖(euclidean.toMixed F z).2 w‖]
private theorem mixed_trace_pairing_smul_right (c : ℝ) (u v : mixedSpace F) :
    mixedTracePairing F u (c • v) = c * mixedTracePairing F u v := by
  rw [mixed_trace_pairing_comm, mixed_trace_pairing_smul_left, mixed_trace_pairing_comm]

theorem exists_codifferent_pair_norm_le_dual (x : mixedSpace F) {ε : ℝ} (hε : 0 < ε)
    (y : EuclideanMixedPair F) (hy : y ≠ 0)
    (hInSpan : isTraceFreeDualVector (Submodule.span ℤ
        (Set.range fun p : 𝓞 F × 𝓞 F => shearMatrix F x ε ((p.1 : F), (p.2 : F)))) y) :
    ∃ a ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F),
      ∃ b ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F),
        (a ≠ 0 ∨ b ≠ 0) ∧ ‖shearMatrix F x ε (a, b)‖ ≤ ‖y‖ := by
  set e := euclidean.toMixed F
  set y₁ := (WithLp.ofLp y).1
  set y₂ := (WithLp.ofLp y).2
  set p := tracePairingTransform (e y₁)
  set q := tracePairingTransform (e y₂)
  have hε0 : ε ≠ 0 := hε.ne'
  have key : ∀ a b : F, inner ℝ y (shearMatrix F x ε (a, b)) =
      mixedTracePairing F (ε • p + ε⁻¹ • (x * q)) (mixedEmbedding F a) + mixedTracePairing F (ε⁻¹ • q)
          (mixedEmbedding F b) := by
    intro a b
    have hs : shearMatrix F x ε (a, b) = WithLp.toLp 2 (e.symm (ε • mixedEmbedding F a),
        e.symm (ε⁻¹ • (mixedEmbedding F b + x * mixedEmbedding F a))) := rfl
    rw [hs, WithLp.prod_inner_apply, WithLp.ofLp_toLp, inner_eq_mixed_trace_pairing, inner_eq_mixed_trace_pairing]
    change mixedTracePairing F p _ + mixedTracePairing F q _ = _
    simp only [mixed_trace_pairing_add_left, mixed_trace_pairing_add_right, mixed_trace_pairing_smul_left, mixed_trace_pairing_smul_right]
    rw [mixed_trace_pairing_mul_transfer q x]
    ring
  have hmem : ∀ a b : 𝓞 F, shearMatrix F x ε ((a : F), (b : F)) ∈
      Submodule.span ℤ (Set.range fun p : 𝓞 F × 𝓞 F => shearMatrix F x ε ((p.1 : F), (p.2 : F))) :=
    fun a b => Submodule.subset_span ⟨(a, b), rfl⟩
  obtain ⟨α, hα, hαq⟩ := exists_codifferent_of_integral_pairing (ε⁻¹ • q) fun b => by
    obtain ⟨m, hm⟩ := hInSpan _ (hmem 0 b)
    refine ⟨m, ?_⟩
    rw [key] at hm
    simpa [mixed_trace_pairing_zero_right] using hm
  obtain ⟨β, hβ, hBeta⟩ := exists_codifferent_of_integral_pairing (ε • p + ε⁻¹ • (x * q)) fun b => by
    obtain ⟨m, hm⟩ := hInSpan _ (hmem b 0)
    refine ⟨m, ?_⟩
    rw [key] at hm
    simpa [mixed_trace_pairing_zero_right] using hm
  have hq : q = ε • mixedEmbedding F α := by rw [hαq, smul_inv_smul₀ hε0]
  have hp : p = ε⁻¹ • (mixedEmbedding F β - x * mixedEmbedding F α) := by
    rw [hBeta, hq, mul_smul_comm, inv_smul_smul₀ hε0, add_sub_cancel_right, inv_smul_smul₀ hε0]
  have hEval : shearMatrix F x ε (-α, β) = WithLp.toLp 2 (e.symm (-q), e.symm p) := by
    have hs : shearMatrix F x ε (-α, β) = WithLp.toLp 2 (e.symm (ε • mixedEmbedding F (-α)),
        e.symm (ε⁻¹ • (mixedEmbedding F β + x * mixedEmbedding F (-α)))) := rfl
    rw [hs, hq, hp, map_neg, smul_neg, mul_neg, ← sub_eq_add_neg]
  refine ⟨-α, FractionalIdeal.mem_coe.mp (Submodule.neg_mem _ (FractionalIdeal.mem_coe.mpr hα)), β,
      hβ, ?_, ?_⟩
  · by_contra h
    push Not at h
    obtain ⟨h1, h2⟩ := h
    have hα0 : α = 0 := neg_eq_zero.mp h1
    have hqEq : q = tracePairingTransform (e 0) := by simp [hq, hα0, tracePairingTransform]; rfl
    have hp0 : p = tracePairingTransform (e 0) := by simp [hp, hα0, h2, tracePairingTransform]; rfl
    have hy1 : y₁ = 0 := e.injective (trace_pairing_transform_injective hp0)
    have hy2 : y₂ = 0 := e.injective (trace_pairing_transform_injective hqEq)
    apply hy
    have hyEq : y = WithLp.toLp 2 (y₁, y₂) := rfl
    rw [hyEq, hy1, hy2]
    rfl
  · refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
    rw [hEval, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2 y]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, map_neg, norm_neg]
    have h1 := trace_pairing_transform_norm_le y₁
    have h2 := trace_pairing_transform_norm_le y₂
    rw [add_comm]
    gcongr
    exacts [h1, h2]

end ArithmeticCore.NumberFields
