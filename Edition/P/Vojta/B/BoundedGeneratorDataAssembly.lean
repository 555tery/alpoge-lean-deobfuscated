/- Reading edition
Combines preservation of rational heights and standard embeddings under scalar extension
with certificate size estimates to obtain bounded generator data.
-/

import P.Vojta.S.ScaledTangentGeneratorsAndPlaceBounds
import P.Arithmetic.F.ForwardGrowthAndExceptionalBounds
import P.Consequences.H.HeightInvarianceAndRootBound

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly
open MvPolynomial NumberField Module ArithmeticCore.V.Vojta ArithmeticCore.V.FourPointHypotheses
open StatementData (ht)
open ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.AuxiliaryOrTangentAlternative (add_two_le_growth le_growth_iterate certificate_bound_le_two_pow_forward_growth exceptional_bound_le_two_pow_forward exceptional_mono
  size_mono25 ht_nonneg)
open Fintype (card)

namespace BoundedGeneratorDataAssembly

theorem height_algebraMap_rat_eq (F : Type) [Field F] [NumberField F] (q : ℚ) : ht (algebraMap ℚ F q) = ht q := by
  rw [ArithmeticResults.height_algebraMap_eq]

theorem standard_embedding_map_rat {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ}
    (𝒮 : ScaledEmbedding γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → ℚ) (e : Fin s ↪ σ)
    (K : Type) [Field K] [Algebra ℚ K] (h : 𝒮.IsStandard ρ c e) : 𝒮.IsStandard ρ (algebraMap ℚ K ∘ c) e := by
  intro S' _ _ t ϑ hreg
  letI : Algebra ℚ S' := ((algebraMap K S').comp (algebraMap ℚ K)).toAlgebra
  exact h S' t ϑ hreg


theorem forward_step_certificate_bounds {a : ℕ} {G G' : ℕ → ℕ} (h : ForwardStep a G G') (g m r s : ℕ) (hs : s ≤ m)
    (ha : (m + r + 1) ^ (m + 1) ≤ a) :
    g * HeightGrowth.certificateBound (G (G (G g))) (G (G (G g))) ^ G (G (G g)) ≤ 2 ^ G' g ∧
      G (G (G g)) ≤ 2 ^ G' g ∧ (G g + 1) ^ ((m + r) ^ s + 1) ≤ 2 ^ G' g ∧
      HeightGrowth.certificateBound (G (G (G g))) (G (G (G g))) ^ 3 ≤ 2 ^ G' g := by
  have hK := certificate_bound_le_two_pow_forward_growth h g m r s hs ha
  have hGLeGG : G g ≤ G (G g) := le_growth_iterate h.1 1 (G g)
  have hLeG : g ≤ G g := le_growth_iterate h.1 1 g
  have hOneLeG : 1 ≤ G g := by have := add_two_le_growth h.1 g; omega
  set M := G (G (G g))
  set bigBound := HeightGrowth.certificateBound M M
  set N := bigBound ^ M + M + (G (G g) + 1) ^ ((m + r) ^ s + 1)
  set K := (N + 2) ^ 6 * bigBound ^ 3 * (1 + G g ^ 2)
  have he1 : 1 ≤ bigBound := Nat.one_le_pow _ _ (by omega)
  have hNLePow : N ≤ (N + 2) ^ 6 := le_trans (Nat.le_add_right N 2) (Nat.le_self_pow (by norm_num) _)
  have hp1 : 1 ≤ bigBound ^ 3 * (1 + G g ^ 2) := Nat.mul_pos (Nat.pow_pos he1) (by omega)
  have hNLeK : N ≤ K := by
    have : (N + 2) ^ 6 ≤ (N + 2) ^ 6 * (bigBound ^ 3 * (1 + G g ^ 2)) := Nat.le_mul_of_pos_right _ hp1
    have e : K = (N + 2) ^ 6 * (bigBound ^ 3 * (1 + G g ^ 2)) := by simp only [K]; ring
    omega
  have hPowLeK : bigBound ^ 3 ≤ K := by
    have hOneLePow : 1 ≤ (N + 2) ^ 6 := Nat.one_le_pow _ _ (by omega)
    calc bigBound ^ 3 ≤ (N + 2) ^ 6 * bigBound ^ 3 := Nat.le_mul_of_pos_left _ hOneLePow
      _ ≤ (N + 2) ^ 6 * bigBound ^ 3 * (1 + G g ^ 2) := Nat.le_mul_of_pos_right _ (by omega)
  have hKG : G g * K ≤ 2 ^ G' g := le_trans (Nat.mul_le_mul_left _ (Nat.le_add_left K 1)) hK
  have hK2 : K ≤ 2 ^ G' g := le_trans (Nat.le_mul_of_pos_left K hOneLeG) hKG
  have hMN : M ≤ N := by simp only [N]; omega
  have hPowLeN : (G g + 1) ^ ((m + r) ^ s + 1) ≤ N := by
    have := Nat.pow_le_pow_left (show G g + 1 ≤ G (G g) + 1 by omega) ((m + r) ^ s + 1)
    simp only [N]; omega
  refine ⟨?_, by omega, by omega, by omega⟩
  calc g * bigBound ^ M ≤ G g * K := Nat.mul_le_mul hLeG (by simp only [N] at hNLeK; omega)
    _ ≤ 2 ^ G' g := hKG

end BoundedGeneratorDataAssembly

open BoundedGeneratorDataAssembly

theorem assemble_bounded_generator_data : BoundedGeneratorDataAssembly := by
  intro _ hT hS a G G' hOcticSplit hGinW hScale hSumAux F γ σ _ _ _ _ _ s r g e 𝒮 ρ c x ϑ hF ha hSizeAux signBit hreg hSelection
  have hG : ∀ b, b + 2 ≤ G b := add_two_le_growth hOcticSplit.1
  have ha' : card σ + r ≤ a := by
    have h1 : card σ + r + 1 ≤ (card σ + r + 1) ^ (card σ + 1) := Nat.le_self_pow (Nat.succ_ne_zero _) _
    omega
  have hs : s ≤ card σ := by simpa using Fintype.card_le_of_embedding e
  set m := G (G (G g)) with hm
  have h1 : g ≤ G g := (Nat.le_add_right _ 2).trans (hG _)
  have h2 : G g ≤ G (G g) := (Nat.le_add_right _ 2).trans (hG _)
  have h3 : G (G g) ≤ m := (Nat.le_add_right _ 2).trans (hG _)
  have hGood : 𝒮.Size2 ρ (G g) := size_mono25 𝒮 ρ h1 hSizeAux
  obtain ⟨κ, _, V', hVSpec, hV'⟩ := hSumAux γ σ s r g 𝒮 ρ e ha' hSizeAux
  obtain ⟨ι, κ₂, _, _, Y, hι, hYSpec, hY⟩ := hScale γ σ s r (G g) (G g) 𝒮 ρ hs ha le_rfl hGood
  let Y' : κ₂ → MvPolynomial ((γ ⊕ Bool) ⊕ ι) ℤ := fun i => rename (Sum.map Sum.inl id) (Y i)
  have hCardLe : card (γ ⊕ Bool) ≤ m := by
    have := hSizeAux.1
    simp only [Fintype.card_sum, Fintype.card_bool]
    have := hG g
    omega
  have hT' := hT σ (γ ⊕ Bool) ι κ₂ κ m m V' Y' hCardLe (hι.trans h3)
    (fun i => PolynomialBoundProperties.polynomial_bound_mono (h2.trans h3) (hVSpec i))
    (fun i => PolynomialBoundProperties.bounded_rename25 (PolynomialBoundProperties.polynomial_bound_mono h3 (hYSpec i)) _) (by
      intro Ω _ _ _ t' c' hind hV
      have hc' : (Sum.elim (c' ∘ Sum.inl) fun b => cond b (c' (.inr true)) (c' (.inr false))) = c' := by
        funext k
        rcases k with k | b
        · rfl
        · cases b <;> rfl
      obtain ⟨hvalid, hSat, hSpecRight⟩ := (hV' Ω t' (c' ∘ Sum.inl) (c' (.inr true))).1
        ⟨c' (.inr false), by rw [hc']; exact hV⟩
      obtain ⟨z, q, t₀, hRatePos, hw⟩ := hGinW γ σ Ω s r g 𝒮 ρ e (c' ∘ Sum.inl) (t' ∘ e) (c' (.inr true))
        ha' hSizeAux hvalid hSat (by rw [hSpecRight]; exact hind)
      obtain ⟨y, hy⟩ := (hY Ω (c' ∘ Sum.inl)).1 z q t₀ hRatePos hw
      refine ⟨y, fun i => ?_⟩
      simp only [Y', aeval_rename, Sum.elim_comp_map, Function.comp_id]
      exact hy i)
  set c' : γ → F := algebraMap ℚ F ∘ c with hcPrimeEq
  obtain ⟨y₀, hy₀⟩ := (hV' F x c' ϑ).2 ⟨standard_embedding_map_rat 𝒮 ρ c e F signBit, hreg, hSelection⟩
  set Ω := AlgebraicClosure F
  rcases hT' Ω (algebraMap F Ω ∘ x) (algebraMap F Ω ∘ Sum.elim c' fun b => cond b ϑ y₀) (by
      intro i
      rw [← Sum.comp_elim, aeval_algebraMap_apply, hy₀ i, map_zero]) with hRel18 | ⟨hWitness14, hEval38⟩
  · left
    refine exceptional_mono (exceptional_bound_le_two_pow_forward hOcticSplit g) ?_
    obtain ⟨H, hH, hb, hz⟩ := hRel18
    refine ⟨H, hH, hb, (algebraMap F Ω).injective ?_⟩
    rw [map_zero, ← aeval_algebraMap_apply]
    exact hz
  have hYHolds : HeightGrowth.HasCommonZeroAt Y (algebraMap F (AlgebraicClosure F) ∘ c') := by
    refine ⟨hWitness14, fun i => ?_⟩
    have := hEval38 i
    simp only [Y', aeval_rename, Sum.elim_comp_map, Function.comp_id] at this
    exact this
  obtain ⟨E, _, _, _, hReindex, hHomog, hESize, hP⟩ := hS γ ι κ₂ F m m Y c' (hι.trans h3)
    (fun i => PolynomialBoundProperties.polynomial_bound_mono h3 (hYSpec i)) hYHolds
  have hMapEq : algebraMap F E ∘ c' = algebraMap ℚ E ∘ c := by
    funext k
    simp [c']
  obtain ⟨z, q, t₀, hRatePos, hw, hzy, hzSpec⟩ := (hY E (algebraMap ℚ E ∘ c)).2 hReindex (by rw [← hMapEq]; exact hP)
  obtain ⟨hb1, hb2, hRatioBound, hTailBound⟩ := forward_step_certificate_bounds hOcticSplit g (card σ) r s hs ha
  classical
  right
  refine ⟨E, inferInstance, inferInstance, G g, Finset.univ.image hReindex, z, q, t₀, hRatePos, hw, ?_, ?_, hRatioBound, ?_,
    fun b k => by simpa using hzy b k, fun b I l k α => by simpa using hzSpec b I l k α⟩
  · rw [← Module.finrank_mul_finrank ℚ F E]
    exact le_trans (Nat.mul_le_mul hF hHomog) hb1
  · exact (Finset.card_image_le).trans (by simpa using (hι.trans h3).trans hb2)
  · intro w hw'
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hw'
    have hsum : ∑ j, ht (c' j) = ∑ j, ht (c j) := by
      simp only [c', Function.comp_apply, height_algebraMap_rat_eq]
    have h0 : 0 ≤ 1 + ∑ j, ht (c j) := by
      have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => ht_nonneg (c j)
      linarith
    have hFourBound6 : ((HeightGrowth.certificateBound m m : ℕ) : ℝ) ^ 3 ≤ ((2 ^ G' g : ℕ) : ℝ) := by exact_mod_cast hTailBound
    calc ht (hReindex l) ≤ (HeightGrowth.certificateBound m m : ℝ) ^ 3 * (1 + ∑ j, ht (c' j)) := by exact_mod_cast hESize l
      _ ≤ ((2 ^ G' g : ℕ) : ℝ) * (1 + ∑ j, ht (c j)) := by rw [hsum]; exact mul_le_mul_of_nonneg_right hFourBound6 h0
      _ = 2 ^ G' g * (1 + ∑ k, ht (c k)) := by push_cast; rfl

end ArithmeticCore.V.AtlasAssembly
