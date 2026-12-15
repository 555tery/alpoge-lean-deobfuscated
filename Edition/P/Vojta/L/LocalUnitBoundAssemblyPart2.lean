/- Reading edition
Supplies monotonicity of polynomial and representation bounds plus simple real and growth
inequalities, then assembles them into a local unit bound statement.
-/

module
public import P.Vojta.T.TransferCertificateStepStatements
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.TransferCertificate
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials NumberField StatementData ArithmeticCore.V.PeriodRepresentation
open Fintype (card)

namespace AllDegreesTransferOfDegreeOne

theorem bounded_mono101 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 g P) (hg : g ≤ g') :
    Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

theorem univariateCoefficientBound_mono10 {σ : Type} {g g' : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : UnivariateCoefficientBound g q)
    (hg : g ≤ g') : UnivariateCoefficientBound g' q :=
  ⟨h.1.trans hg, fun k => bounded_mono101 (h.2 k) hg⟩

theorem periodRepresentationBound_mono4 {γ ι ζ φ : Type} {g g' : ℕ} {𝒜 : PeriodRepresentation γ ι ζ φ} (h :
    periodRepresentationBound g 𝒜) (hg : g ≤ g') :
    periodRepresentationBound g' 𝒜 :=
  ⟨bounded_mono101 h.1 hg, univariateCoefficientBound_mono10 h.2.1 hg, fun f i => univariateCoefficientBound_mono10 (h.2.2.1 f i) hg,
    fun f => univariateCoefficientBound_mono10 (h.2.2.2 f) hg⟩

theorem one_le_mul_of_le_left {a b : ℕ} {x : ℝ} (hab : a ≤ b) (h : 1 ≤ (a : ℝ) * x) : 1 ≤ (b : ℝ) * x := by
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hab' : (a : ℝ) ≤ b := Nat.cast_le.2 hab
  have hx : 0 ≤ x := by
    by_contra hx
    nlinarith
  nlinarith

theorem succ_succ_sq_le_growth {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : (b + 2) ^ 2 ≤ G b :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)

end AllDegreesTransferOfDegreeOne

open AllDegreesTransferOfDegreeOne in
theorem all_degrees_transfer_of_degree_one : AllDegreesTransferOfDegreeOne := by
  intro lift G G' hL sum base form h γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e d g δ C r _ hn intervalProjection2 forms2 hsum hcs hδ hC hr
  have hG := hL.1
  have hN : 𝒜.W.natDegree ≤ g := hcs.2.1.1
  have hM : ∀ f, (𝒜.β f).natDegree ≤ g ∧ ∀ i, (𝒜.z f i).natDegree ≤ g :=
    fun f => ⟨(hcs.2.2.2 f).1, fun i => (hcs.2.2.1 f i).1⟩
  obtain ⟨E, k', hExpPow2, hE, hk, form⟩ := form 𝒜.W.natDegree g n k hn
  obtain ⟨τ, hRatioLe, hτ⟩ := sum 𝒜.W.natDegree E
  have hτ₁ : Bounded2 (g + g + G (𝒜.W.natDegree + E + k')) τ :=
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
  have hcard : n + k' + e + d + card γ + card σ + card (Option ν) + card (Base 𝒜.W.natDegree g ζ) + card φ ≤
      G g₁ := by
    simp only [Base, Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Fintype.card_unit]
    refine le_trans ?_ hsq
    nlinarith [hg₁]
  have hgg : g ≤ G g₁ := le_trans (by omega) (hG.lowerTail g₁).le
  obtain ⟨ρ, hρ, hConcavity⟩ := h γ σ (Option ν) (Base 𝒜.W.natDegree g ζ) φ ℬ I n k' e d (G g₁) δ C r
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
  exact ⟨ρ, one_le_mul_of_le_left h₈ hρ, lift γ σ ν ζ φ 𝒜 I g E τ ℬ d e δ C r ρ hE intervalProjection2 hτ hℬ hConcavity⟩

end ArithmeticCore.V.Vojta.TransferCertificate
