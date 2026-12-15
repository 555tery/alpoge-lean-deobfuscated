/- Reading edition
Proves size bounds for monomials, products and quotients of algebraic elements of bounded
size, plus an iterated growth bound. Then establishes the frame matrix estimate relating
log-Jacobians of atlas charts.
-/

import P.Arithmetic.L.LocalJacobianHeightTransferBounds
import P.Arithmetic.S.ShiftChainIterationAndJacobianBounds
import P.Arithmetic.I.IteratedGrowthTowerBound
import P.Vojta.E.EndpointWeightAndGermBasicsPart2
import P.Arithmetic.A.AtlasToPairConstruction
import P.Arithmetic.B.BigSectionValuationFacts

noncomputable section
namespace ArithmeticCore.ExplicitTowerBounds
open StatementData MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.SchemeSetting2 ArithmeticCore.V.AtlasAssembly ArithmeticCore.Complete2
open ArithmeticCore.Complete2.AtlasInequalityTransfer ArithmeticCore.EffectiveTranscendence

namespace FrameMatrixEstimate

theorem bounded_X_pow_mul_X_pow {σ : Type} {g a b : ℕ} (i j : σ) (h : a + b ≤ g) :
    Bounded2 g (MvPolynomial.X i ^ a * MvPolynomial.X j ^ b : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_mul _ _).trans (by rw [totalDegree_X_pow, totalDegree_X_pow]; exact h), ?_⟩
  classical
  rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
  simp only [support_monomial, one_ne_zero, ↓reduceIte, Finset.sum_singleton, coeff_monomial, Int.natAbs_one]
  exact Nat.one_le_two_pow

theorem bounded_one {σ : Type} (g : ℕ) : Bounded2 g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [support_one]
  simpa using Nat.one_le_two_pow

theorem le_add_two_sq {m : ℕ} (a : ℕ) (h : m ≤ 4) : m ≤ (a + 2) ^ 2 :=
  h.trans (by simpa using Nat.pow_le_pow_left (show 2 ≤ a + 2 by omega) 2)

variable {a : ℕ} {G : ℕ → ℕ} {K : Type} [Field K] [CharZero K] {n : ℕ} {z : Fin n → K}

theorem algOfSize_pow_mul_pow (hF : AlgSizeClosureProperties a G z) {g d m : ℕ} (hdm : d + m ≤ g) {κ φ h j : K}
    (hκ : AlgOfSize2 g z κ) (hφ : AlgOfSize2 g z φ) (hh : AlgOfSize2 g z h) (hj : AlgOfSize2 g z j) (hPhiNonneg : φ ≠ 0)
    (hj0 : j ≠ 0) : AlgOfSize2 (G (2 * g + 1)) z ((κ / (φ * j)) ^ d * h ^ m) := by
  have h2 : g ≤ 2 * g + 1 := by omega
  refine hF.quot (2 * g + 1) (Fin 4) ![κ, φ, h, j] _ (le_add_two_sq a (by simp)) (fun l => ?_) ?_
  · fin_cases l
    exacts [EffectiveHeights.LiftedPairHeightBounds.alg_of_size_mono2 h2 hκ, EffectiveHeights.LiftedPairHeightBounds.alg_of_size_mono2 h2 hφ,
      EffectiveHeights.LiftedPairHeightBounds.alg_of_size_mono2 h2 hh, EffectiveHeights.LiftedPairHeightBounds.alg_of_size_mono2 h2 hj]
  · refine ⟨MvPolynomial.X 0 ^ d * MvPolynomial.X 2 ^ m, MvPolynomial.X 1 ^ d * MvPolynomial.X 3 ^ d,
      bounded_X_pow_mul_X_pow _ _ (by omega),
      bounded_X_pow_mul_X_pow _ _ (by omega), ?_, ?_⟩
    · simp [hPhiNonneg, hj0]
    · simp only [map_mul, map_pow, aeval_X]
      simp only [Matrix.cons_val, div_pow, mul_pow]
      field_simp

theorem algOfSize_mul_pow (hF : AlgSizeClosureProperties a G z) {g d : ℕ} (hd : 1 + d ≤ g) {x y : K} (hx : AlgOfSize2 g z x)
    (hy : AlgOfSize2 g z y) : AlgOfSize2 (G g) z (x * y ^ d) := by
  refine hF.quot g (Fin 2) ![x, y] _ (le_add_two_sq a (by simp)) (fun l => ?_)
    ⟨MvPolynomial.X 0 ^ 1 * MvPolynomial.X 1 ^ d, 1, bounded_X_pow_mul_X_pow _ _ hd, bounded_one g, by simp, by simp⟩
  fin_cases l
  exacts [hx, hy]

theorem iterate_growth_le_size (g : ℕ) :
    (card_weightLevel_sqrt_growth (g + 1))^[99 ^ 2 * (2 * (g + 1) + 1) + 9] (2 * g + 1) ≤ size (importedProjectiveLevelBound g) := by
  have h := IterateTowerBound.iterate_growth_le_tower (f := card_weightLevel_sqrt_growth (g + 1)) (s := 10 ^ 5 * (g + 1 + 1) + 1)
    (fun b L hb => IterateTowerBound.growth_add_two_le_size_add hb) (99 ^ 2 * (2 * (g + 1) + 1) + 9) (IterateTowerBound.add_two_le_size_self (2 * g + 1))
  refine le_trans (by omega) (h.trans (size_mono10 ?_))
  unfold importedProjectiveLevelBound
  nlinarith [Nat.zero_le g]

theorem logJacobian_eq {k : Type} [Field k] [NumberField k] {V : Variety2 k} {q s : ℕ} (𝒜 : V.Atlas2 q s)
    (shiftDerivation : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K)) (u : Fin V.dim → V.K) :
    logJacobianDet shiftDerivation u = (atlasPair 𝒜 shiftDerivation).logJacobian2 u := by
  unfold logJacobianDet
  rw [← Matrix.det_transpose]
  rfl

end FrameMatrixEstimate

open FrameMatrixEstimate in
theorem frame_matrix_estimate : FrameMatrixEstimate := by
  intro hTrans hSizeAux5 hG4 hLAuxiliary2 g k _ _ V q s 𝒜 shiftDerivation K φ κ i Y W c h j h𝒜 hU hDerivative hK hφ hκ hYW hc hY hW hCoeffSucc
  classical
  have hbound := iterate_growth_le_size g
  have t1 : ShiftChainCondition (g + 1) (card_weightLevel_sqrt_growth (g + 1)) := by
    have := hG4 (g + 1) 1 one_pos
    rwa [Function.iterate_one] at this
  have hNAux16 := hLAuxiliary2 g
  generalize 99 ^ 2 * (2 * (g + 1) + 1) = N at hbound hNAux16
  have hqs := h𝒜.1
  have hinj : Function.Injective 𝒜.base := 𝒜.independent.injective.of_comp
  have hds : V.dim ≤ s := by simpa using Fintype.card_le_of_injective _ hinj
  have htBound5 : IsTranscendenceBasis ℚ 𝒜.τ :=
    (hSizeAux5 V.K V.dim 𝒜.τ).1 g ⟨𝒜.independent, by omega, s, by omega, 𝒜.t 0, fun l => h𝒜.2 0 l, 𝒜.adjoinTop⟩
  have hFewOpt : IsBoundedCoordinateBasis (g + 1) (atlasPair 𝒜 shiftDerivation) (atlasCoordinateIndex 𝒜) :=
    ⟨htBound5, show V.dim ≤ g + 1 by omega, show s + 1 ≤ g + 1 by omega⟩
  have hOneLeF : AlgSizeClosureProperties (g + 1) (card_weightLevel_sqrt_growth (g + 1)) 𝒜.τ := t1.field V.K V.dim 𝒜.τ htBound5 (by omega)
  have hPhiNonneg : φ ≠ 0 := fun h0 => hK.1 (by rw [h0, zero_smul])
  have hKappaPos : κ ≠ 0 := ne_zero_of_isEquationOn hU hκ.1
  obtain ⟨⟨i₀, hi₀⟩, ⟨l₀, hl₀⟩, hO⟩ := hTrans k V (𝒜.U i) s g (𝒜.t i) 𝒜.τ shiftDerivation K φ κ Y W c h j hU
    (𝒜.embedCoordVars i) hDerivative hK hκ.1 hYW hY hW
  refine ⟨⟨l₀, hl₀⟩, fun l hjl O hTMem8 => ?_⟩
  set x₀ := 2 * g + 1 with hx₀
  have hGOne := t1.val_add_le x₀
  let b : Fin g → V.K := fun i' => (κ / (φ * j l)) ^ c.den * h i' ^ c.num
  have hbs : ∀ i', AlgOfSize2 (card_weightLevel_sqrt_growth (g + 1) x₀) 𝒜.τ (b i') := fun i' =>
    algOfSize_pow_mul_pow hOneLeF (by omega) hκ.2 hφ (hCoeffSucc i').1 (hCoeffSucc l).2 hPhiNonneg hjl
  have hNonneg6 : b i₀ ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (div_ne_zero hKappaPos (mul_ne_zero hPhiNonneg hjl))) (pow_ne_zero _ hi₀)
  have hLog : DivisorialJacobianSetup (card_weightLevel_sqrt_growth (g + 1) x₀) (atlasPair 𝒜 shiftDerivation) (atlasCoordinateIndex 𝒜) c.den (𝒜.t i) b :=
    ⟨atlas_pair_bounded h𝒜 (by omega) shiftDerivation, atlas_pair_admissible 𝒜 shiftDerivation hDerivative, by omega,
      fun l' => EffectiveHeights.LiftedPairHeightBounds.alg_of_size_mono2 (by omega) (h𝒜.2 i l'), hbs, ⟨i₀, hNonneg6⟩,
      fun O' hOAux hAdapted10 => hO l hjl O' hOAux hAdapted10⟩
  obtain ⟨u, i', ⟨hu, -⟩, hWitness⟩ := hNAux16 _ _ _ _ _ _ _ _ hFewOpt hLog O hTMem8
  refine ⟨u, i', ?_⟩
  have hu' : ∀ a, AlgOfSize2 ((card_weightLevel_sqrt_growth (g + 1))^[N + 1] x₀) 𝒜.τ (u a) := fun a => by
    have := hu a
    rwa [← Function.iterate_succ_apply] at this
  have hIndexJ : AlgOfSize2 ((card_weightLevel_sqrt_growth (g + 1))^[N + 5] x₀) 𝒜.τ ((atlasPair 𝒜 shiftDerivation).logJacobian2 u) := by
    have := t1.alg_of_size_log_jacobian5 hFewOpt (atlas_pair_admissible 𝒜 shiftDerivation hDerivative) hu'
    rw [← Function.iterate_add_apply] at this
    exact EffectiveHeights.LiftedPairHeightBounds.alg_of_size_mono2 (t1.iterate_mono_in_count (by omega) le_rfl) this
  have hstart := t1.add_le_iterate (N + 5) x₀
  have hbIntegrable : AlgOfSize2 ((card_weightLevel_sqrt_growth (g + 1))^[N + 5] x₀) 𝒜.τ (b i') :=
    EffectiveHeights.LiftedPairHeightBounds.alg_of_size_mono2
      (by simpa using t1.iterate_mono_in_count (i := 1) (j := N + 5) (by omega) (le_refl x₀)) (hbs i')
  have hProdBound := algOfSize_mul_pow hOneLeF (d := c.den) (by omega) hbIntegrable hIndexJ
  have hΦ : ∀ {m : ℕ} {f : V.K}, m ≤ N + 9 → AlgOfSize2 ((card_weightLevel_sqrt_growth (g + 1))^[m] x₀) 𝒜.τ f →
      AlgOfSize2 (size (importedProjectiveLevelBound g)) 𝒜.τ f := fun hm hf =>
    EffectiveHeights.LiftedPairHeightBounds.alg_of_size_mono2 ((t1.iterate_mono_in_count hm le_rfl).trans hbound) hf
  rw [← logJacobian_eq 𝒜 shiftDerivation u] at hIndexJ hProdBound hWitness
  have h6 : AlgOfSize2 ((card_weightLevel_sqrt_growth (g + 1))^[N + 6] x₀) 𝒜.τ (b i' * logJacobianDet shiftDerivation u ^ c.den) :=
    EffectiveHeights.LiftedPairHeightBounds.alg_of_size_mono2 (t1.growth_le_step le_rfl) hProdBound
  exact ⟨fun a => hΦ (m := N + 1) (by omega) (hu' a), hΦ (m := N + 5) (by omega) hIndexJ,
    hΦ (m := N + 6) (by omega) h6, hWitness⟩

end ArithmeticCore.ExplicitTowerBounds
