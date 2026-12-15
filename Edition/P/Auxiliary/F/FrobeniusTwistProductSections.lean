/- Reading edition
Expresses product sections as infima of transformed families and shows Frobenius power
maps rescale product sections, step indices and support-filtration generic fibers by the
power q.
-/

module

public import P.Auxiliary.S.SupportFiltrationTransformations
public import P.Auxiliary.P.PolynomialResidueDecompositionAndPull
import P.Auxiliary.F.FiltrationBoxSumAndFirstMoments

@[expose] public section

open Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone
namespace LocalModels
namespace PolynomialAction
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {k q : ℕ}

theorem productSections_eq_iInf (D : Data2 M k) (e : ℕ) :
    D.product_le_sections e = ⨅ v, transformedFamily (D.g v) (fun j => (D.z v).step (D.R v - j)) e := rfl

theorem isFrobeniusPower_of_data (Λ : FrobeniusData K) : IsFrobeniusExponent K Λ.q := by
  refine ⟨Λ.q_pos, fun α β => ?_⟩
  simp only [map_add, map_mul, expand_C, expand_X]
  rcases eq_or_ne α 0 with rfl | h
  · simp [Λ.q_pos.ne']
  · have : C α * X + C β = C α * (X - C (-β / α)) := by
      rw [mul_sub, ← C_mul, mul_div_cancel₀ _ h, C_neg, sub_neg_eq_add]
    rw [this, mul_pow, Λ.poly, ← C_pow, mul_sub, ← C_mul, ← Λ.action_eq_iff_eventually, ← Λ.action_eq_iff_eventually,
        ← map_mul, mul_div_cancel₀ _ h, map_neg,
      C_neg, sub_neg_eq_add]

theorem isFrobeniusPower_prime_pow (P i : ℕ) [Fact P.Prime] [CharP K P] : IsFrobeniusExponent K (P ^ i) := by
  refine ⟨pow_pos (Fact.out : P.Prime).pos i, fun α β => ?_⟩
  simp only [map_add, map_mul, expand_C, expand_X, add_pow_char_pow, mul_pow, ← C_pow]

theorem step_nsmul_sub (hq : 0 < q) {z : M.F} {R : ℕ} (hz : IsIntegerStep z R) (j : ℕ) :
    ((q : ℝ≥0) • z).step ((q * R : ℕ) - j) = z.step (R - (j / q : ℕ)) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hj : (j : ℝ) = q * (j / q : ℕ) + (j % q : ℕ) := by exact_mod_cast (Nat.div_add_mod j q).symm
  have hr : ((j % q : ℕ) : ℝ) < q := by exact_mod_cast Nat.mod_lt j hq
  have hr' : (0 : ℝ) ≤ (j % q : ℕ) := Nat.cast_nonneg _
  rw [Filtration2.smul_step_of_ne_zero (by exact_mod_cast hq.ne'), hz.1]
  have : ⌈(((q * R : ℕ) : ℝ) - j) / ((q : ℝ≥0) : ℝ)⌉ = (R : ℤ) - (j / q : ℕ) := by
    rw [Int.ceil_eq_iff, NNReal.coe_natCast, lt_div_iff₀ hq', div_le_iff₀ hq', Int.cast_sub, Int.cast_natCast,
      Int.cast_natCast, Nat.cast_mul]
    constructor <;> linarith
  rw [this, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]

theorem productSections_frobenius (hq : IsFrobeniusExponent K q) (D D' : Data2 M k) (hg : ∀ v a, D.g v 0 a = D'.g v 0 a ^ q)
    (hz : ∀ v, D'.z v = (q : ℝ≥0) • D.z v) (hR : ∀ v, D'.R v = q * D.R v) (e : ℕ) :
    D'.product_le_sections e = StructuralData.pull q D.product_le_sections e := by
  have node : ∀ v, transformedFamily (D'.g v) (fun j => (D'.z v).step (D'.R v - j)) e =
      StructuralData.pull q (transformedFamily (D.g v) fun j => (D.z v).step (D.R v - j)) e := fun v => by
    rw [← transformedFamily_eq_pull hq.1 (D.det v) (D'.det v) (by rw [linearForm, linearForm, hg, hg, hq.2])
      fun i j h => (D.z v).anti (sub_le_sub_left (Nat.cast_le.2 h) _)]
    simp only [hz, hR, step_nsmul_sub hq.1 (D.int v)]
  have comap : ∀ (n : ℕ) (t : Matrix (Fin n) (Fin e) K) (B : Fin k → M.Sub (Fin n)),
      (⨅ v, B v).comap2 t = ⨅ v, (B v).comap2 t := fun n t B =>
    GaloisConnection.u_iInf (l := SubmoduleModel.Sub.map t) (u := SubmoduleModel.Sub.comap2 t) fun _ _ =>
        SubmoduleModel.Sub.map_le_iff_le_comap2
  simp only [productSections_eq_iInf, node, StructuralData.pull, comap]
  exact iInf_comm

theorem stepIndex_le_mul (hq : 0 < q) (D D' : Data2 M k) (hR : D'.degree2 = q * D.degree2) (a : ℝ) :
    D'.stepIndex a ≤ q * D.stepIndex (a / q) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h₁ : (q : ℤ) * (⌈a / q⌉ - 1) < ⌈a⌉ := by
    have := Int.ceil_lt_add_one (a / q)
    rw [Int.lt_ceil]
    push_cast
    rw [← lt_div_iff₀' hq']
    linarith
  have h₂ : (q : ℤ) * ((D.degree2 : ℤ) - ⌈a / q⌉ + 1) ≤ q * D.stepIndex (a / q) :=
    mul_le_mul_of_nonneg_left (Int.self_le_toNat _) (Nat.cast_nonneg q)
  rw [Data2.stepIndex, Int.toNat_le, hR]
  push_cast
  linarith

variable [Infinite K]
theorem genericFiber_frobenius (hq : IsFrobeniusExponent K q) (D D' : Data2 M k) (hg : ∀ v a, D.g v 0 a = D'.g v 0 a ^ q)
    (hz : ∀ v, D'.z v = (q : ℝ≥0) • D.z v) (hR : ∀ v, D'.R v = q * D.R v) {p : K × K} (hp : p ≠ 0) :
    D'.supportFiltration.eval2 p = (q : ℝ≥0) • D.supportFiltration.eval2 (p.1 ^ q, p.2 ^ q) := by
  have hp' : (p.1 ^ q, p.2 ^ q) ≠ 0 := fun h0 => hp (by
    rw [Prod.ext_iff] at h0 ⊢
    exact ⟨pow_eq_zero_iff hq.1.ne' |>.1 h0.1, pow_eq_zero_iff hq.1.ne' |>.1 h0.2⟩)
  refine Filtration2.eq_of_step_le_of_firstMoment_ge (fun a => ?_) ?_
  · rw [Filtration2.smul_step_of_ne_zero (by exact_mod_cast hq.1.ne'), Data2.supportFiltration_eval_step,
      Data2.supportFiltration_eval_step, NNReal.coe_natCast]
    have idx := stepIndex_le_mul hq.1 D D' (by simp only [Data2.degree2, hR, Finset.mul_sum]) a
    let 𝔟 : SaturatedFamily M := ⟨StructuralData.pull q (D.product_le_saturatedFamily (D.stepIndex (a / q))),
        is_saturated_pull hq (D.saturatedFamily_isSaturated _) (D.saturatedFamily_isSaturated _).mul⟩
    have le : D'.generatedFamily (D'.stepIndex a) ≤ 𝔟 := by
      refine D'.generatedFamily_le_of_sections_le ((productSections_frobenius hq D D' hg hz hR _).trans_le
          (pull_mono_at_degree fun r hr => D.sections_le_saturatedFamily ?_))
      exact Nat.le_of_lt_succ (Nat.lt_of_not_le fun h => by have := (lt_residue_count_iff2 hr _ _).1 h; omega)
    exact (SaturatedFamily.eval_mono le p).trans (iSup_le fun e => map_evalRow_pull_le hq.1 p e fun n =>
      le_iSup (fun n => ((D.generatedFamily (D.stepIndex (a / q))).b n).map (evalRow (p.1 ^ q, p.2 ^ q) n)) n)
  · simp only [Filtration2.degree_smul, D.supportFiltration_degree_eq_sum hp', D'.supportFiltration_degree_eq_sum hp,
      hz, Finset.mul_sum, le_refl]

theorem genericFiber_frobenius_noRadius (hq : IsFrobeniusExponent K q) (D D' : Data2 M k) (hg : ∀ v a, D.g v 0 a = D'.g v 0 a ^ q)
    (hz : ∀ v, D'.z v = (q : ℝ≥0) • D.z v) {p : K × K} (hp : p ≠ 0) :
    D'.supportFiltration.eval2 p = (q : ℝ≥0) • D.supportFiltration.eval2 (p.1 ^ q, p.2 ^ q) := by
  let E : Data2 M k := ⟨D'.g, D'.det, D'.pairwise_first_rows_independent, D'.z, fun v => q * D.R v, fun v => hz v ▸ (D.int v).smul q⟩
  have := support_genericFiber_reindex_translate E D' (Function.Embedding.refl _) 0 (fun v =>
      ⟨1, (one_smul _ _).symm⟩) (fun v => by simp [E])
    (fun w hw => absurd ⟨w, rfl⟩ hw) p 1 one_ne_zero
  rw [← genericFiber_frobenius hq D E hg hz (fun _ => rfl) hp]
  simpa using this

end PolynomialAction
end LocalModels
end AuxiliaryTheory
