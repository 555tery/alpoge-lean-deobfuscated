/- Reading edition
Multiplies a modular invariant function with pole bound a by Δᵃ to obtain a modular form
of weight 12a and computes its q-expansion coefficients.
-/

module
public import P.AdditionalResults.B.BoundedPoleQExpansionPredicates

@[expose] public section

namespace ModularForm

open UpperHalfPlane Function.Periodic Filter
open scoped MatrixGroups Manifold

private lemma summable_pow_of_ne_zero_norm_lt_one {b : ℕ → ℂ}
    (hb : ∀ τ : ℍ, Summable fun n ↦ b n * qParam 1 τ ^ n) {w : ℂ} (hw : ‖w‖ < 1) (hw0 : w ≠ 0) :
    Summable fun n ↦ b n * w ^ n := by
  have hMapAux4 := im_invQParam_pos_of_norm_lt_one one_pos hw hw0
  simpa [qParam_right_inv one_ne_zero hw0] using hb ⟨invQParam 1 w, hMapAux4⟩

private lemma summable_norm_pow_of_norm_lt_one {b : ℕ → ℂ}
    (hb : ∀ τ : ℍ, Summable fun n ↦ b n * qParam 1 τ ^ n) {w : ℂ} (hw : ‖w‖ < 1) :
    Summable fun n ↦ ‖b n * w ^ n‖ := by
  set ρ : ℝ := (‖w‖ + 1) / 2 with hρ
  have hRhoPos : 0 < ρ := by positivity
  have hRhoIneq : ρ < 1 := by linarith
  have hRhoAux17 : ‖w‖ < ρ := by linarith
  have hs := summable_pow_of_ne_zero_norm_lt_one hb (w := (ρ : ℂ))
    (by simpa [abs_of_pos hRhoPos] using hRhoIneq) (by exact_mod_cast hRhoPos.ne')
  obtain ⟨M, hM⟩ := hs.tendsto_atTop_zero.norm.bddAbove_range
  have hM' : ∀ n, ‖b n * (ρ : ℂ) ^ n‖ ≤ M := fun n ↦ hM ⟨n, rfl⟩
  refine Summable.of_nonneg_of_le (fun n ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one (div_nonneg (norm_nonneg w) hRhoPos.le)
      ((div_lt_one hRhoPos).mpr hRhoAux17)).mul_left M)
  calc ‖b n * w ^ n‖ = ‖b n * (ρ : ℂ) ^ n‖ * (‖w‖ / ρ) ^ n := by
        rw [norm_mul, norm_mul, norm_pow, norm_pow, div_pow, Complex.norm_real,
          Real.norm_of_nonneg hRhoPos.le]
        field_simp
    _ ≤ M * (‖w‖ / ρ) ^ n := by gcongr; exact hM' n

private lemma mdiff_of_has_sum_q_series {φ : ℍ → ℂ} {b : ℕ → ℂ}
    (hφ : ∀ τ : ℍ, HasSum (fun n ↦ b n * qParam 1 τ ^ n) (φ τ)) : MDiff φ := by
  have hb : ∀ τ : ℍ, Summable fun n ↦ b n * qParam 1 τ ^ n := fun τ ↦ (hφ τ).summable
  have hU : HasFPowerSeriesOnBall (fun w ↦ ∑' n, b n * w ^ n)
      (FormalMultilinearSeries.ofScalars ℂ b) 0 1 := by
    constructor
    · refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
      lift r to NNReal using hr.ne_top
      apply FormalMultilinearSeries.le_radius_of_summable
      simpa [norm_mul] using summable_norm_pow_of_norm_lt_one hb (w := (r : ℂ))
        (by simpa using hr)
    · simp
    · intro y hy
      rw [← ENNReal.coe_one, Metric.eball_coe, NNReal.coe_one, mem_ball_zero_iff] at hy
      simpa [mul_comm] using ((summable_norm_pow_of_norm_lt_one hb hy).of_norm).hasSum
  have hU' : DifferentiableOn ℂ (fun w ↦ ∑' n, b n * w ^ n) (Metric.ball 0 1) := by
    have := hU.differentiableOn
    rwa [← ENNReal.coe_one, Metric.eball_coe, NNReal.coe_one] at this
  have hcomp : DifferentiableOn ℂ ((fun w ↦ ∑' n, b n * w ^ n) ∘ qParam 1) {z : ℂ | 0 < z.im} :=
    hU'.comp (differentiable_qParam (h := 1)).differentiableOn fun z hz ↦
      mem_ball_zero_iff.mpr (norm_qParam_lt_one one_pos hz)
  rw [UpperHalfPlane.mdifferentiable_iff]
  refine hcomp.congr fun z hz ↦ ?_
  simp [ofComplex_apply_of_im_pos hz, ← (hφ ⟨z, hz⟩).tsum_eq]

private lemma slash_discriminant_pow_mul_invariant {f : ℍ → ℂ} {a : ℕ}
    (hf : ∀ (γ : SL(2, ℤ)) (τ : ℍ), f (γ • τ) = f τ) (γ : SL(2, ℤ)) :
    (fun τ ↦ discriminant τ ^ a * f τ) ∣[((12 * a : ℕ) : ℤ)] γ =
      fun τ ↦ discriminant τ ^ a * f τ := by
  ext τ
  rw [slash_action_eq'_iff]
  have hΔ := (slash_action_eq'_iff 12 discriminant γ τ).mp
    (congrFun (SlashInvariantForm.slash_action_generators_SL2Z discriminant_S_invariant
      discriminant_T_invariant γ) τ)
  simp only [hΔ, hf, ← zpow_natCast]
  rw [mul_zpow]
  push_cast
  rw [zpow_mul]
  ring

theorem exists_form_discriminant_pow_mul {f : ℍ → ℂ} {a : ℕ} {c : ℕ → ℂ}
    (hf : ∀ (γ : SL(2, ℤ)) (τ : ℍ), f (γ • τ) = f τ) (hc : HasQExpansionWithPole 1 a c f) :
    ∃ g : ModularForm 𝒮ℒ ((12 * a : ℕ) : ℤ), (∀ τ, g τ = ModularForm.discriminant τ ^ a * f τ) ∧
      ∀ n, (qExpansion 1 g).coeff n = ∑ k ∈ Finset.range (n + 1),
        (qExpansion 1 fun τ ↦ ModularForm.discriminant τ ^ a).coeff (k + a) * c (n - k) := by
  have : Fact (IsCusp OnePoint.infty 𝒮ℒ) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos one_mem_strictPeriods_SL⟩
  set P : ModularForm 𝒮ℒ (a * 12) := (CuspForm.toModularFormₗ CuspForm.discriminant).pow a
    with hPEq
  have hP : (⇑P) = fun τ ↦ discriminant τ ^ a := by
    funext τ
    simp only [hPEq, ModularForm.coe_pow, Pi.pow_apply]
    rfl
  set D : PowerSeries ℂ := qExpansion 1 fun τ ↦ discriminant τ ^ a with hDDef
  have hLow4 : ∀ n < a, D.coeff n = 0 := by
    intro n hn
    rw [hDDef, ← hP, ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
    apply PowerSeries.coeff_of_lt_order
    rw [PowerSeries.order_pow]
    change (n : ℕ∞) < a • (qExpansion 1 discriminant).order
    rw [discriminant_qExpansion_order]
    simpa using hn
  have hd : ∀ τ : ℍ, HasSum (fun k ↦ D.coeff (k + a) * qParam 1 τ ^ k)
      (discriminant τ ^ a / qParam 1 τ ^ a) := by
    intro τ
    have hq : qParam 1 (τ : ℂ) ^ a ≠ 0 := pow_ne_zero _ (qParam_ne_zero _)
    have h1 := ModularForm.hasSum_qExpansion one_pos one_mem_strictPeriods_SL (f := P) τ
    rw [hP] at h1
    have h2 := (hasSum_nat_add_iff' a).mpr h1
    rw [Finset.sum_eq_zero fun i hi ↦ by rw [hLow4 i (Finset.mem_range.mp hi), zero_mul],
      sub_zero] at h2
    convert h2.div_const (qParam 1 (τ : ℂ) ^ a) using 1
    funext k
    rw [pow_add, ← mul_assoc, mul_div_cancel_right₀ _ hq]
  have hTauSpec14 : ∀ τ : ℍ, HasSum (fun n ↦ c n * qParam 1 τ ^ n) (qParam 1 τ ^ a * f τ) := by
    intro τ
    simpa using hc τ
  have hg : ∀ τ : ℍ, HasSum (fun n ↦ (∑ k ∈ Finset.range (n + 1), D.coeff (k + a) * c (n - k)) *
      qParam 1 τ ^ n) (discriminant τ ^ a * f τ) := by
    intro τ
    have hq : qParam 1 (τ : ℂ) ≠ 0 := qParam_ne_zero _
    have hnorm := norm_qParam_lt_one one_pos τ.im_pos
    have hA := summable_norm_pow_of_norm_lt_one (fun τ ↦ (hd τ).summable) hnorm
    have hB := summable_norm_pow_of_norm_lt_one (fun τ ↦ (hTauSpec14 τ).summable) hnorm
    have h := (summable_norm_sum_mul_range_of_summable_norm hA hB).of_norm.hasSum
    rw [← tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hA hB, (hd τ).tsum_eq,
      (hTauSpec14 τ).tsum_eq] at h
    convert h using 1
    · funext n
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hUpper13 : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have e : qParam 1 (τ : ℂ) ^ n = qParam 1 (τ : ℂ) ^ k * qParam 1 (τ : ℂ) ^ (n - k) := by
        rw [← pow_add, Nat.add_sub_cancel' hUpper13]
      rw [e]
      ring
    · field_simp
  let g : ModularForm 𝒮ℒ ((12 * a : ℕ) : ℤ) :=
    { toFun := fun τ ↦ discriminant τ ^ a * f τ
      slash_action_eq' := fun _ ⟨γ, hγ⟩ ↦ hγ ▸ slash_discriminant_pow_mul_invariant hf γ
      holo' := mdiff_of_has_sum_q_series hg
      bdd_at_cusps' := fun hcusp ↦ (OnePoint.isBoundedAt_iff_forall_SL2Z hcusp).mpr fun γ _ ↦
        (slash_discriminant_pow_mul_invariant hf γ).symm ▸
          isBoundedAtImInfty_of_hasSum_qExpansion one_pos fun τ ↦ by
            simp only [smul_eq_mul]; exact hg τ }
  refine ⟨g, fun τ ↦ rfl, fun n ↦ ?_⟩
  exact (ModularFormClass.qExpansion_coeff_unique one_pos one_mem_strictPeriods_SL
    (f := g) (fun τ ↦ by simp only [smul_eq_mul]; exact hg τ) n).symm

end ModularForm
