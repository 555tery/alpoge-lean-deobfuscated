/- Reading edition
Combines auxiliary height transfer, power sum constructions, descent and the degree-one
case to obtain the unrestricted cover estimate at the next growth level.
-/

import P.ExplicitBounds.O.OrderedProjectiveEstimateStages

section

noncomputable section
namespace ArithBounds.ProjectiveEstimates.OrderedLevels
open ArithmeticCore ArithmeticCore.V AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials NumberField
    Module ArithmeticCore.V.Vojta MonicEquationData
open Fintype (card)

private lemma add_two_sq_le_growth {a : ℕ} {G : ℕ → ℕ} (hG : AdmissibleGrowth a G) (b : ℕ) : (b + 2) ^ 2 ≤ G b := by
  calc (b + 2) ^ 2 ≤ (a + b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega)
      ((by norm_num : 2 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2))
    _ ≤ G b := hG.2 b

private lemma bounded_mono11 {σ : Type} {P : MvPolynomial σ ℤ} {g g' : ℕ} (h : Bounded2 g P)
    (hg : g ≤ g') : Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private lemma univariate_coefficient_bound_mono {σ : Type} {q : Polynomial (MvPolynomial σ ℤ)} {g g' : ℕ}
    (h : UnivariateCoefficientBound g q) (hg : g ≤ g') : UnivariateCoefficientBound g' q :=
  ⟨h.1.trans hg, fun k => bounded_mono11 (h.2 k) hg⟩

private lemma presentation_bound_mono {γ ι ζ φ : Type} {𝒜 : MonicEquationData γ ι ζ φ} {g g' : ℕ} (h :
    EffectiveChain.complexityBounded g 𝒜)
    (hg : g ≤ g') : EffectiveChain.complexityBounded g' 𝒜 :=
  ⟨bounded_mono11 h.1 hg, univariate_coefficient_bound_mono h.2.1 hg, fun f i => univariate_coefficient_bound_mono (h.2.2.1 f i) hg,
    fun f => univariate_coefficient_bound_mono (h.2.2.2 f) hg⟩

private lemma nested_growth_le_ninth_iterate {a : ℕ} {G : ℕ → ℕ} (hG : AdmissibleGrowth a G) (g : ℕ) :
    G (G (2 * g + G (g + G (3 * g))) + G (3 * g) + (g + 2) ^ 2) ≤ G^[9] g := by
  have sq := add_two_sq_le_growth hG
  have mono := hG.1
  have up : ∀ x, x ≤ G x := fun x => by nlinarith [sq x]
  have two : ∀ x, 2 * x ≤ G x := fun x => by nlinarith [sq x]
  have three : ∀ x, 3 * x ≤ G x := fun x => by nlinarith [sq x]
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  have hGLeApply : g ≤ G g := up g
  have y2 : G g ≤ G (G g) := up _
  have hSecondLeThird : G (G g) ≤ G (G (G g)) := up _
  have h1 : G (3 * g) ≤ G (G g) := mono (three g)
  have h2 : g + G (3 * g) ≤ G (G (G g)) := (two _).trans' (by omega)
  have h3 : G (g + G (3 * g)) ≤ G (G (G (G g))) := mono h2
  have hThirdLeFourth : G (G (G g)) ≤ G (G (G (G g))) := up _
  have h4 : 2 * g + G (g + G (3 * g)) ≤ G (G (G (G (G g)))) := (three _).trans' (by omega)
  have h5 : G (2 * g + G (g + G (3 * g))) ≤ G (G (G (G (G (G g))))) := mono h4
  have hFourthLeFifth : G (G (G (G g))) ≤ G (G (G (G (G g)))) := up _
  have hFifthLeSixth : G (G (G (G (G g)))) ≤ G (G (G (G (G (G g))))) := up _
  have hIterateSumBound : G (2 * g + G (g + G (3 * g))) + G (3 * g) + (g + 2) ^ 2 ≤
      G (G (G (G (G (G (G g)))))) := (three _).trans' (by have := sq g; omega)
  exact (mono hIterateSumBound).trans (up _)

theorem cover_of_degree_one_and_descent : degreeOneToGeneralHeight := by
  intro lift a G G' hGrowth hsum hbase hdesc hProductDegree γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e d g Q δ C r _ hn
    hna intervalProjection2 himp hkLeG2 hsize hδ hC hr
  rcases isEmpty_or_nonempty φ with hφ | hφ
  · have hQ : (1 : ℝ) ≤ Q + 2 := by linarith [(Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)]
    refine ⟨1, by simpa using one_le_pow₀ hQ, ?_⟩
    intro F _ _ _ J c t ϑ a' b'
    obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
    exact (IsEmpty.false (a' w)).elim
  have hN : 𝒜.W.natDegree ≤ g := hsize.2.1.1
  have hM : ∀ f, (𝒜.β f).natDegree ≤ g ∧ ∀ i, (𝒜.z f i).natDegree ≤ g :=
    fun f => ⟨(hsize.2.2.2 f).1, fun i => (hsize.2.2.1 f i).1⟩
  obtain ⟨E, k', hDescAux, hE, hk, desc⟩ := hdesc 𝒜.W.natDegree g n k (by omega) hn
  have hb₁ : E + k' ≤ G (3 * g) := hDescAux.trans (hGrowth.1.1 (by omega))
  obtain ⟨τ, hSumBound, hτ⟩ := hsum 𝒜.W.natDegree E
  obtain ⟨ℬ, hℬs, hℬ⟩ := hbase γ σ ν ζ φ 𝒜 g (2 * g + G (g + G (3 * g))) τ (by omega)
    (presentation_bound_mono hsize (by omega)) (bounded_mono11 hSumBound (by
      have := hGrowth.1.1 (show 𝒜.W.natDegree + E ≤ g + G (3 * g) by omega); omega))
  have et' : ℬ.hasSimpleRootsOffDenominator I := fun S _ c x Θ _ _ _ => by simp [hℬ.trivial, evalAtRoot]
  have imp' : ∀ (p : ℕ) [Fact p.Prime], k' < p → ∀ c, vanishesOnIdeal I c → HasHomogeneousWittIdentity ℬ p n k' e
      c :=
    fun p _ hp c hc =>
      desc γ σ ν ζ φ 𝒜 I τ ℬ rfl hM intervalProjection2 hτ hℬ p c e hc (himp p (hk.trans_lt hp) c hc)
  set g₂ := G (2 * g + G (g + G (3 * g))) + G (3 * g) + (g + 2) ^ 2 with hg₂
  have hcard : k' + e + card γ + card (Option ν) + card (WittChartReduction.ReducedChartIndex 𝒜.W.natDegree g ζ) +
      card φ ≤ g₂ := by
    simp only [WittChartReduction.ReducedChartIndex, Fintype.card_sum, Fintype.card_option, Fintype.card_prod,
        Fintype.card_fin,
      Fintype.card_unit]
    nlinarith
  have hg : g ≤ g₂ := by nlinarith
  have hδ₀ : 0 < δ := by
    by_contra h
    replace h := not_lt.mp h
    nlinarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  obtain ⟨ρ, hρ, hProductSpec⟩ := hProductDegree γ σ (Option ν) (WittChartReduction.ReducedChartIndex 𝒜.W.natDegree g ζ) φ ℬ I n
      k' e d g₂ Q δ C r
    (by simp [hℬ.trivial]) hn hna et' imp' hcard (presentation_bound_mono hℬs (by omega))
    (hδ.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hg) hδ₀.le))
    (hC.trans (by exact_mod_cast hg)) hr
  refine ⟨ρ, ?_, lift γ σ ν ζ φ 𝒜 I g E τ ℬ d e δ C r ρ hE intervalProjection2 hτ hℬ hProductSpec⟩
  have hRhoPos : 0 < ρ := by
    by_contra h
    replace h := not_lt.mp h
    nlinarith [pow_pos (by positivity : (0 : ℝ) < Q + 2) (G g₂)]
  have hG : G g₂ ≤ G' g := (nested_growth_le_ninth_iterate hGrowth.1 g).trans (hGrowth.2 g)
  calc (1 : ℝ) ≤ (Q + 2) ^ G g₂ * ρ := hρ
    _ ≤ (Q + 2) ^ G' g * ρ :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)]) hG) hRhoPos.le

end ArithBounds.ProjectiveEstimates.OrderedLevels
