/- Reading edition
Combines preservation of spanning under positive integer scaling with monotonicity and
explicit height estimates to assemble bounded integral tangent generators.
-/

import P.Vojta.S.ScaledTangentGeneratorsAndPlaceBounds

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly
open NumberField Module ArithmeticCore.V.FourPointHypotheses
open StatementData (ht)
open Fintype (card)

namespace IntegralTangentGeneratorAssembly

theorem spanning_natCast_mul {γ σ E : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field E] [CharZero E]
    {s r r' : ℕ} (𝒮 : ScaledEmbedding γ s (σ ⊕ Fin r)) {c : γ → E} {t : Fin s → E} {ϑ : E} {z : Fin r' → γ → E} {D : ℕ}
    (hD : 0 < D) (h : 𝒮.TangentDirectionsSpan c t ϑ z) : 𝒮.TangentDirectionsSpan c t ϑ fun b k => (D : E) * z b k := by
  intro v
  obtain ⟨y, y', hWitness⟩ := h v
  have hD' : (D : E) ≠ 0 := by exact_mod_cast hD.ne'
  refine ⟨y, fun b => y' b / D, fun i => ?_⟩
  have hsum : (∑ b, (y' b / D) • fun k => (D : E) * z b k) = ∑ b, y' b • z b := by
    refine Finset.sum_congr rfl fun b _ => ?_
    funext k
    show y' b / D * (D * z b k) = y' b * z b k
    field_simp
  rw [hsum]
  exact hWitness i

theorem integral_with_house_bound_zero {E : Type} [Field E] (b : ℝ) : IsIntegralWithHouseBound2 b (0 : E) :=
  ⟨isIntegral_zero, fun τ => by simpa using (Real.exp_pos b).le⟩

theorem bounded_scaled_tangent_mono {F γ σ : Type} [Field F] [NumberField F] [Fintype γ] [Fintype σ] [DecidableEq σ]
    {s r : ℕ} {𝒮 : ScaledEmbedding γ s (σ ⊕ Fin r)} {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ} {c : γ → F} {t : Fin s → F}
    {ϑ : F} {z : γ → F} {Λ Λ' : ℝ} (h : IsBoundedScaledTangentDirection 𝒮 ρ c t ϑ z Λ) (hΛ : Λ ≤ Λ') :
    IsBoundedScaledTangentDirection 𝒮 ρ c t ϑ z Λ' :=
  ⟨h.1, fun I v hI hWitness l => ⟨(h.2 I v hI hWitness l).1,
    fun w hw => ((h.2 I v hI hWitness l).2 w hw).trans (Real.exp_le_exp.2 hΛ)⟩⟩

theorem two_mul_add_one_height_le (N : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    (2 * (N : ℝ) + 1) * ((N + 2) ^ 4 * h) ≤ 3 * (N + 2) ^ 5 * h := by
  have hb : 0 ≤ ((N : ℝ) + 2) ^ 4 * h := by positivity
  have hN : (2 * (N : ℝ) + 1) ≤ 3 * (N + 2) := by linarith [(N.cast_nonneg : (0 : ℝ) ≤ N)]
  calc (2 * (N : ℝ) + 1) * ((N + 2) ^ 4 * h) ≤ 3 * (N + 2) * ((N + 2) ^ 4 * h) :=
        mul_le_mul_of_nonneg_right hN hb
    _ = 3 * (N + 2) ^ 5 * h := by ring

theorem three_mul_add_three_height_le (N : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    (3 * (N : ℝ) + 3) * ((N + 2) ^ 4 * h) ≤ 3 * (N + 2) ^ 5 * h := by
  have hb : 0 ≤ ((N : ℝ) + 2) ^ 4 * h := by positivity
  have hN : (3 * (N : ℝ) + 3) ≤ 3 * (N + 2) := by linarith
  calc (3 * (N : ℝ) + 3) * ((N + 2) ^ 4 * h) ≤ 3 * (N + 2) * ((N + 2) ^ 4 * h) :=
        mul_le_mul_of_nonneg_right hN hb
    _ = 3 * (N + 2) ^ 5 * h := by ring

theorem one_le_add_two_pow_four_mul (N : ℕ) {h : ℝ} (hh : 1 ≤ h) : 1 ≤ ((N : ℝ) + 2) ^ 4 * h := by
  have h2 : (1 : ℝ) ≤ (N : ℝ) + 2 := by linarith [(N.cast_nonneg : (0 : ℝ) ≤ N)]
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ h2) hh

end IntegralTangentGeneratorAssembly

open IntegralTangentGeneratorAssembly in
theorem assemble_integral_tangent_generators : IntegralTangentGeneratorAssembly := by
  intro hIndep9 hDegree13 hGaloisCompat γ σ _ _ _ s r N 𝒮 ρ c h hh hRealization3
  obtain ⟨E, _, _, n, y, z, q, t₀, theta2, hW, hE, hy, hn, hyh, hzy, hq⟩ := hRealization3
  obtain ⟨D, hD, hLogNonneg5, hD2⟩ := hIndep9 E N h y hE hy hh hyh
  have hb := one_le_add_two_pow_four_mul N hh
  have hhNonneg2 : (0 : ℝ) ≤ h := by linarith
  obtain ⟨ω, i, z', hz', hSpan⟩ := hDegree13 γ σ E s r N 𝒮 (algebraMap ℚ E ∘ c) (fun i k => (D : E) * z i k) t₀ theta2
    _ hb hE (fun i k => hD2 _ (hzy i k)) (spanning_natCast_mul 𝒮 hD hW.2.2.1)
  refine ⟨z', fun p k => ((hz' p).2 k).2.trans (two_mul_add_one_height_le N hhNonneg2), ⟨E, inferInstance, inferInstance, t₀, theta2,
    hW.2.1, hSpan⟩, fun F _ _ t ϑ hreg p => ?_⟩
  have hcoeff : ∀ I l k α, IsIntegralWithHouseBound2 (((N : ℝ) + 2) ^ 4 * h) ((D : E) * (q (i p) I l k).coeff α) := by
    intro I l k α
    rcases Set.mem_insert_iff.1 (hq (i p) I l k α) with h0 | hmem
    · rw [h0, mul_zero]
      exact integral_with_house_bound_zero _
    · exact hD2 _ hmem
  exact bounded_scaled_tangent_mono (hGaloisCompat F γ σ E s r n N D 𝒮 ρ c z q t₀ theta2 _ (ω p) (i p)
      (z' p) t ϑ hW hE hn hb hD hLogNonneg5
    hcoeff (hz' p).1 (fun k => ((hz' p).2 k).1) hreg) (three_mul_add_three_height_le N hhNonneg2)

end ArithmeticCore.V.AtlasAssembly
