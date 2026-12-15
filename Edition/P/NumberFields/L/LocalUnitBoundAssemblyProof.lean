/- Reading edition
Proves the assembly step extending height algebraicity from degree-one cases to all
degrees, using monotonicity of the algebraicity property in its height scale parameter.
-/

import P.NumberFields.A.AuxiliaryRelationReductionInterfaces
import P.Vojta.L.LocalUnitBoundAssemblyPart2

noncomputable section
namespace ArithmeticCore.NumberFields.Constants2.ExplicitInequalities2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials NumberField StatementData ArithmeticCore.V ArithmeticCore.V.PeriodRepresentation ArithmeticCore.V.Vojta.TransferCertificate.AllDegreesTransferOfDegreeOne
open Fintype (card)

namespace AllDegreesTransferOfDegreeOne

theorem period_small_aux_polynomial_bound_mono (additionLawsExistIff : heightScaleProperties) {γ σ ν ζ φ : Type} {𝒜 : PeriodRepresentation γ (σ ⊕ ν) ζ φ}
    {I : Ideal (MvPolynomial γ ℤ)} {e B B' : ℕ} {δ C r ρ : ℝ} (hB : B ≤ B') (h : PeriodSmallAuxPolynomialBound 𝒜 I e B δ C r ρ) :
    PeriodSmallAuxPolynomialBound 𝒜 I e B' δ C r ρ :=
  fun F _ _ J c t ϑ a b hs => h F J c t ϑ a b ((((additionLawsExistIff F).2 B).2.2 B' hB).trans hs)

end AllDegreesTransferOfDegreeOne

open AllDegreesTransferOfDegreeOne in
theorem all_degrees_transfer_of_degree_one : AllDegreesTransferOfDegreeOne := by
  intro additionLawsExistIff lift G G' hL sum base form h γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e g δ C r _ hn intervalProjection2 forms2 hsum hcs hδ hC hr
  have hG := hL.1
  have hN : 𝒜.W.natDegree ≤ g := hcs.2.1.1
  have hM : ∀ f, (𝒜.β f).natDegree ≤ g ∧ ∀ i, (𝒜.z f i).natDegree ≤ g :=
    fun f => ⟨(hcs.2.2.2 f).1, fun i => (hcs.2.2.1 f i).1⟩
  obtain ⟨E, k', hExpPow2, hE, hk, form⟩ := form 𝒜.W.natDegree g n k hn
  obtain ⟨τ, hRatioLe, hτ⟩ := sum 𝒜.W.natDegree E
  have hτ₁ : Vojta.Bounded2 (g + g + G (𝒜.W.natDegree + E + k')) τ :=
    bounded_mono101 hRatioLe ((hG.1 (by omega : 𝒜.W.natDegree + E ≤ 𝒜.W.natDegree + E + k')).trans (by omega))
  obtain ⟨ℬ, hℬs, hℬ⟩ := base γ σ ν ζ φ 𝒜 g (g + g + G (𝒜.W.natDegree + E + k')) τ (by omega)
    (periodRepresentationBound_mono4 hcs (by omega)) hτ₁
  set g₁ := g + g + G (𝒜.W.natDegree + E + k') with hg₁
  have et' : ℬ.Unramified2 I := fun S _ c x Θ _ _ _ => by simp [hℬ.trivial, evalCoeffPoly]
  have hApprox27 : ℬ.HasBoundedCoordDualDecomposition I n k' e := fun p _ hp c hc => by
    obtain ⟨m, Q, A, R, hPolyBound4, h₀, he, hg, hR⟩ := forms2 p (hk.trans_lt hp) c hc
    choose R' h₁ h₂ using fun i f => form γ σ ν ζ φ 𝒜 I τ ℬ rfl hM intervalProjection2 hτ hℬ p c f (Q i) hc
      fun S _ _ _ x hD => ⟨R i f, ((hR i).2 f).1, fun Θ β Z => ((hR i).2 f).2 S x Θ β Z hD⟩
    exact ⟨m, Q, A, R', hPolyBound4, h₀, he, hg, fun i =>
      ⟨mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 (hR i).1 a ha).trans (Nat.cast_le.2 hk), fun f => ⟨h₁ i f, h₂ i f⟩⟩⟩
  have hk₁ : k' ≤ G (𝒜.W.natDegree + E + k') := (hG.lowerTail _).le.trans' (by omega)
  have hsq := succ_succ_sq_le_growth hG g₁
  have hζ : (card ζ + 1) * (g + 1) ≤ (g + 1) * (g + 1) := Nat.mul_le_mul_right _ (by omega)
  have hcard : n + k' + e + card γ + card σ + card (Option ν) + card (Base 𝒜.W.natDegree g ζ) + card φ ≤
      G g₁ := by
    simp only [Base, Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Fintype.card_unit]
    refine le_trans ?_ hsq
    nlinarith [hg₁]
  have hgg : g ≤ G g₁ := le_trans (by omega) (hG.lowerTail g₁).le
  obtain ⟨ρ, hρ, hConcavity⟩ := h γ σ (Option ν) (Base 𝒜.W.natDegree g ζ) φ ℬ I n k' e (G g₁) δ C r
    (by simp [hℬ.trivial]) hn et' hApprox27 hcard hℬs (one_le_mul_of_le_left hgg hδ)
    (hC.trans (Nat.cast_le.2 hgg)) (one_le_mul_of_le_left hgg hr)
  have h₄ : 𝒜.W.natDegree + E + k' ≤ G^[4] g := by
    have h₀ : g ≤ G^[0] g := le_rfl
    have h₂ : 𝒜.W.natDegree + g + n + k ≤ G^[2] g :=
      (hG.val_add_le (hG.val_add_le h₀ h₀) (hG.val_add_le h₀ h₀)).trans' (by omega)
    have h₃ : E + k' ≤ G^[3] g := hExpPow2.trans (hG.growth_le_step h₂)
    exact (hG.val_add_le (hG.up h₀ (by omega : 0 ≤ 3)) h₃).trans' (by omega)
  have h₆ : g₁ ≤ G^[6] g := by
    have h₀ : g ≤ G^[0] g := le_rfl
    exact hG.val_add_le (hG.up (hG.val_add_le h₀ h₀) (by omega)) (hG.growth_le_step h₄)
  have h₈ : G (G g₁) ≤ G' g := hL.le (hG.growth_le_step (hG.growth_le_step h₆)) (by omega)
  exact ⟨ρ, one_le_mul_of_le_left h₈ hρ,
    lift γ σ ν ζ φ 𝒜 I g E τ ℬ e (G' g) δ C r ρ hE intervalProjection2 hτ hℬ (period_small_aux_polynomial_bound_mono additionLawsExistIff h₈ hConcavity)⟩

end ArithmeticCore.NumberFields.Constants2.ExplicitInequalities2
