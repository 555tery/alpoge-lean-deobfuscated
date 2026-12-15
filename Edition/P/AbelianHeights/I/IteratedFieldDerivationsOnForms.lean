/- Reading edition
Develops iterated derivation lemmas, additivity, constant factors, stability and p-th
powers, then defines a linear correction map on forms subtracting iterated field
derivations, used in an assembly result.
-/

module

public import P.AbelianHeights.P.PDerivationChartStatements

@[expose] public section

namespace ArithmeticCore.AbelianHeights2.SlotRelation

open Finset

section Iterate

variable {R K : Type*} [CommRing R] [CommRing K] [Algebra R K] (D : Derivation R K K)

private theorem iterate_eq_pow_apply (m : ℕ) (z : K) :
    D^[m] z = ((D : K →ₗ[R] K) ^ m) z := by
  rw [Module.End.pow_apply, Derivation.coeFn_coe]

private theorem iterate_mul_of_const {w : K} (hw : D w = 0) (m : ℕ) (z : K) :
    D^[m] (w * z) = w * D^[m] z := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, Derivation.leibniz, hw, smul_zero, add_zero,
      smul_eq_mul, Function.iterate_succ_apply']

private theorem iterate_mem_of_stable {A : Subalgebra R K} (hD : ∀ z ∈ A, D z ∈ A) (m : ℕ)
    {z : K} (hz : z ∈ A) : D^[m] z ∈ A := by
  induction m with
  | zero => exact hz
  | succ m ih => rw [Function.iterate_succ_apply']; exact hD _ ih

private theorem iterate_add4 (m : ℕ) (x y : K) :
    D^[m] (x + y) = D^[m] x + D^[m] y := by
  simp only [iterate_eq_pow_apply, map_add]

private theorem derivation_pow_char_eq_zero2 (p : ℕ) [CharP K p] (x : K) : D (x ^ p) = 0 := by
  simp [Derivation.leibniz_pow]

private theorem iterate_pred_deriv {p : ℕ} [Fact p.Prime] (z : K) :
    D^[p - 1] (D z) = D^[p] z := by
  rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one,
    Nat.sub_add_cancel (Fact.out : p.Prime).one_le]

end Iterate

namespace DifferentialReductionData

variable {g n n' : ℕ} {ι B S R K : Type} [CommRing B] [CommRing S] [CommRing R] [CommRing K]
  [Algebra B S] [Algebra R K] (𝒟 : DifferentialReductionData g n n' ι B S R K)

private theorem forms_coord_mem_origin (ω : 𝒟.forms2) (c : Fin g) :
    (ω : Fin g → K) c ∈ 𝒟.chart2 𝒟.origin := by
  have := ω.2 c trivial 𝒟.origin
  rwa [𝒟.origin_eq, one_pow, one_mul] at this

private def frobeniusCorrectionMap (p : ℕ) (l : Fin g → K) (hl : ∀ c, l c ∈ 𝒟.chart2 𝒟.origin) (b : Fin g) :
    𝒟.forms2 →ₗ[R] 𝒟.chart2 𝒟.origin where
  toFun ω := ⟨∑ c, l c * (ω : Fin g → K) c -
      ((𝒟.field b : K →ₗ[R] K) ^ (p - 1)) ((ω : Fin g → K) b),
    sub_mem (sum_mem fun c _ => mul_mem (hl c) (𝒟.forms_coord_mem_origin ω c)) (by
      rw [← iterate_eq_pow_apply]
      exact iterate_mem_of_stable _ (𝒟.field_mem_chart b _) _ (𝒟.forms_coord_mem_origin ω b))⟩
  map_add' ω ω' := by
    ext
    simp only [Submodule.coe_add, Pi.add_apply, map_add, mul_add, sum_add_distrib,
      Subalgebra.coe_add]
    ring
  map_smul' r ω := by
    ext
    simp only [Submodule.coe_smul, Pi.smul_apply, map_smul, RingHom.id_apply,
      Subalgebra.coe_smul, smul_sub, smul_sum, mul_smul_comm]

private theorem frobeniusCorrectionMap_apply (p : ℕ) (l : Fin g → K) (hl : ∀ c, l c ∈ 𝒟.chart2 𝒟.origin)
    (b : Fin g) (ω : 𝒟.forms2) : (𝒟.frobeniusCorrectionMap p l hl b ω : K) =
      ∑ c, l c * (ω : Fin g → K) c - (𝒟.field b)^[p - 1] ((ω : Fin g → K) b) := by
  rw [iterate_eq_pow_apply]; rfl

end DifferentialReductionData

theorem kernel_correction_assembly : ProjectionFunctionalReduction := by
  intro hMain hPow hLift p _ g n n' ι B S R K _ _ _ _ _ _ _ 𝒟
  have hl : ∀ b, ∃ l : Fin g → K, (∀ c, l c ∈ 𝒟.chart2 𝒟.origin) ∧
      ∀ z, (𝒟.field b)^[p] z = ∑ c, l c * 𝒟.field c z := by
    intro b
    obtain ⟨E, hE⟩ := hMain p R K (𝒟.field b)
    obtain ⟨l, hlm, hLProp⟩ := hLift g n n' ι B S R K 𝒟 E 𝒟.origin fun z hz => by
      rw [hE]; exact iterate_mem_of_stable _ (𝒟.field_mem_chart b _) _ hz
    exact ⟨l, hlm, fun z => (hE z).symm.trans (hLProp z)⟩
  choose l hlm hLProp using hl
  refine ⟨fun b => 𝒟.frobeniusCorrectionMap p (l b) (hlm b) b, fun b z => ?_, fun ε δ ϖ h a b => ?_⟩
  · ext
    rw [𝒟.frobeniusCorrectionMap_apply]
    change ∑ c, l b c * 𝒟.field c z - (𝒟.field b)^[p - 1] (𝒟.field b z) = 0
    rw [← hLProp, iterate_pred_deriv, sub_self]
  · obtain ⟨δ', -, hDeltaProp⟩ := h
    obtain ⟨m, u, v, -, huv⟩ := 𝒟.dual 𝒟.origin a
    have hDualSum : ∀ a', ∑ i, 𝒟.red (u i) * 𝒟.field a' (𝒟.red (v i)) =
        if a = a' then 1 else 0 := by
      intro a'
      simpa [← 𝒟.field_red, apply_ite] using congrArg 𝒟.red (huv a')
    have hϖ : ∀ c, (ϖ a : Fin g → K) c = ∑ i, 𝒟.red (u i) ^ p *
        (algebraMap R K ε * 𝒟.red (v i) ^ (p - 1) * 𝒟.field c (𝒟.red (v i)) +
          𝒟.field c (δ' (v i))) := by
      intro c
      simp_rw [hDeltaProp, mul_sum, ← mul_assoc, ← mul_pow]
      rw [sum_comm]
      simp_rw [← sum_mul, ← sum_pow_char p, hDualSum, ite_pow, one_pow,
        zero_pow (Fact.out : p.Prime).ne_zero, ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq]
    have h1 : ∑ c, l b c * (ϖ a : Fin g → K) c = ∑ i, 𝒟.red (u i) ^ p *
        (algebraMap R K ε * 𝒟.red (v i) ^ (p - 1) * (𝒟.field b)^[p] (𝒟.red (v i)) +
          (𝒟.field b)^[p] (δ' (v i))) := by
      simp only [hϖ, hLProp, mul_sum, ← sum_add_distrib]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun c _ => by ring
    have h2 : (𝒟.field b)^[p - 1] ((ϖ a : Fin g → K) b) = ∑ i, 𝒟.red (u i) ^ p *
        (algebraMap R K ε * (𝒟.red (v i) ^ (p - 1) * (𝒟.field b)^[p] (𝒟.red (v i)) -
          𝒟.field b (𝒟.red (v i)) ^ p) + (𝒟.field b)^[p] (δ' (v i))) := by
      rw [hϖ, iterate_eq_pow_apply, map_sum]
      refine sum_congr rfl fun i _ => ?_
      have hU : 𝒟.field b (𝒟.red (u i) ^ p) = 0 := derivation_pow_char_eq_zero2 _ p _
      have hFieldZero2 : 𝒟.field b (𝒟.red (u i) ^ p * algebraMap R K ε) = 0 := by
        rw [Derivation.leibniz, hU, Derivation.map_algebraMap, smul_zero, smul_zero, add_zero]
      rw [← iterate_eq_pow_apply, show ∀ x y : K, 𝒟.red (u i) ^ p *
          (algebraMap R K ε * 𝒟.red (v i) ^ (p - 1) * x + y) =
          𝒟.red (u i) ^ p * algebraMap R K ε * (𝒟.red (v i) ^ (p - 1) * x) +
            𝒟.red (u i) ^ p * y from fun x y => by ring,
        iterate_add4, iterate_mul_of_const _ hFieldZero2,
        iterate_mul_of_const _ hU, hPow p R K (𝒟.field b) (𝒟.red (v i)),
        iterate_pred_deriv]
      ring
    ext
    rw [𝒟.frobeniusCorrectionMap_apply, h1, h2, ← sum_sub_distrib, Subalgebra.coe_algebraMap]
    calc _ = algebraMap R K ε * ∑ i, (𝒟.red (u i) * 𝒟.field b (𝒟.red (v i))) ^ p := by
          rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
      _ = _ := by
          rw [← sum_pow_char p, hDualSum b]
          split_ifs <;> simp [(Fact.out : p.Prime).ne_zero]

end ArithmeticCore.AbelianHeights2.SlotRelation
