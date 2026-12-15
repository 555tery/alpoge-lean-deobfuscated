/- Reading edition
Collects closure properties of bounded integer polynomials under monotonicity, renaming,
products and finite products, shows constants and the variable are effective, and combines
an arithmetic parameter estimate into an assembly bound.
-/

import P.Arithmetic.B.BihomogenizationCoeffSumLemmas
import P.Arithmetic.B.BasisQuotientHeightBounds
import P.Arithmetic.E.ExplicitLevelTowerBoundCopy
import P.Arithmetic.N.NumberFieldChainObstructionCopy

noncomputable section
namespace ArithmeticCore.FixedDegree2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField Module ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.UniformSelection.WittPolynomialInputs HeightElimination
open ArithmeticCore.NumberFields ArithmeticCore.NumberFields.Constants2
open ArithmeticCore.V.QuotientAndDeterminantSizeBounds (specialize QuotientRepresentation GridBoundary ExceptionalFamily)
open ArithmeticCore.V.Vojta (Bounded2 QuotientHeightBound)
open StatementData (ht)
open Fintype (card)

private theorem bounded_closure_properties (additionLawsExistIff : Vojta.PolynomialBoundProperties) {σ τ : Type} :
    (∀ {g g' : ℕ} {P : MvPolynomial σ ℤ}, g ≤ g' → Bounded2 g P → Bounded2 g' P) ∧
      (∀ g, Bounded2 g (0 : MvPolynomial σ ℤ)) ∧ (∀ g, Bounded2 g (1 : MvPolynomial σ ℤ)) ∧
      (∀ {g : ℕ} {P : MvPolynomial σ ℤ} (f : σ → τ), Bounded2 g P → Bounded2 g (rename f P)) ∧
      (∀ {g g' : ℕ} {P Q : MvPolynomial σ ℤ}, Bounded2 g P → Bounded2 g' Q → Bounded2 (g + g') (P * Q)) ∧
      ∀ {g : ℕ} (s : Finset τ) (f : τ → MvPolynomial σ ℤ), (∀ i ∈ s, Bounded2 g (f i)) →
        Bounded2 (s.card * g) (∏ i ∈ s, f i) := by
  refine ⟨fun {g g' P} h hP => (additionLawsExistIff σ τ g g' P P).1 h hP, fun g => (additionLawsExistIff σ τ g g 0 0).2.1, fun g => ?_,
    fun {g P} f hP => (additionLawsExistIff σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f,
    fun {g g' P Q} hP hQ => (additionLawsExistIff σ τ g g' P Q).2.2.2.2.2.2.1 hP hQ,
    fun {g} s f hf => ((additionLawsExistIff σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf).2⟩
  have h := (additionLawsExistIff σ τ g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  simpa using h

private theorem effective_C (additionLawsExistIff : Vojta.PolynomialBoundProperties) {σ : Type} {g : ℕ} {q : MvPolynomial σ ℤ}
    (hq : Bounded2 g q) : Vojta.UnivariateCoefficientBound g (Polynomial.C q) := by
  refine ⟨by simp, fun k => ?_⟩
  rw [Polynomial.coeff_C]
  split_ifs
  · exact hq
  · exact (bounded_closure_properties (τ := σ) additionLawsExistIff).2.1 g

private theorem effective_X (additionLawsExistIff : Vojta.PolynomialBoundProperties) {σ : Type} {g : ℕ} (hg : 1 ≤ g) :
    Vojta.UnivariateCoefficientBound g (Polynomial.X : Polynomial (MvPolynomial σ ℤ)) := by
  refine ⟨by simpa using hg, fun k => ?_⟩
  rw [Polynomial.coeff_X]
  split_ifs
  · exact (bounded_closure_properties (τ := σ) additionLawsExistIff).2.2.1 g
  · exact (bounded_closure_properties (τ := σ) additionLawsExistIff).2.1 g

private theorem parameter_sum_bound {n len i k m f z y : ℕ} (h : n + len + i + k + m * (f + 1) * (z + 1) ≤ y) :
    n + len + (i + 1 + m * (f * 4 + 2)) + m * (f * (2 * z) + 1) + k ≤ 5 * y + 1 := by
  nlinarith [Nat.zero_le (m * z), Nat.zero_le (m * f), Nat.zero_le (m * f * z)]

theorem effective_assembly_bound : StageChainLocalLogBoundReduction := by
  intro transferCost baseGrowth denominator additionLawsExistIff merge sys quot input formula γ ι ζ φ μ κ _ _ _ _ _ _ _ 𝒜 n len y g weightedColumnBlocks hn hy
    hyg hγ hsize hchain F _ _ J c t a b hIndexJ hct hD hβ hρ hza hzb
  classical
  have hμ1 : 0 < card μ := Fintype.card_pos
  have hExp : card μ * (card φ + 1) * (card ζ + 1) =
      card μ * card φ * card ζ + card μ * card φ + card μ * card ζ + card μ := by ring
  have hPhiMu : card φ ≤ card μ * card φ := Nat.le_mul_of_pos_left _ hμ1
  have hCardZetaLeMul : card ζ ≤ card μ * card ζ := Nat.le_mul_of_pos_left _ hμ1
  have hny : n ≤ y := by omega
  have hg1 : 1 ≤ g := by omega
  have hι : card ι ≤ g := by omega
  have hμg : card μ ≤ g := by omega
  have hφg : card φ ≤ g := by omega
  have hCardZetaLeG : card ζ ≤ g := by omega
  obtain ⟨mono, -, -, -, mul, prod⟩ := bounded_closure_properties (σ := Option γ ⊕ Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2))
    (τ := μ) additionLawsExistIff
  obtain ⟨hSizeMono3, -, -, -, -, -⟩ := bounded_closure_properties (σ := γ ⊕ ι) (τ := μ) additionLawsExistIff
  obtain ⟨mono₁, -, -, hDenFactor, -, -⟩ := bounded_closure_properties (σ := Option γ ⊕ GridBoundary ι φ)
    (τ := Option γ ⊕ Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) additionLawsExistIff
  have hComponents : shiftedInputSize n g = (n + 3) * g := rfl
  have hng : n * g + card ζ + card φ ≤ shiftedInputSize n g := by rw [hComponents]; nlinarith
  have hFix : g ≤ shiftedInputSize n g := by rw [hComponents]; nlinarith
  have hgAux3 : importedProjectiveLevelBound 0 1 (shiftedInputSize n g) + 4 * g = importedInputBound n g := rfl
  have hcover : ∀ j, Vojta.TransferCertificate.periodRepresentationBound (shiftedInputSize n g) (𝒜.embedInterval j) := fun j =>
    ⟨hSizeMono3 hFix hsize.1, effective_X additionLawsExistIff (by omega), fun f i => effective_C additionLawsExistIff (hSizeMono3 hFix (hsize.2.1 j f i)),
      fun f => effective_C additionLawsExistIff (hSizeMono3 hFix (hsize.2.2.1 j f))⟩
  choose den cof num hden hCof hnum hpres using fun j =>
    sys γ ι ζ φ (𝒜.embedInterval j) (n * g) 0 (shiftedInputSize n g) Polynomial.natDegree_X (by omega) (hcover j)
  obtain ⟨ρ', hRhoPrime2, hRhoBound2⟩ := exists_bounded_bihomogenization (ω := μ × (φ × Fin 4 ⊕ Fin 2)) 𝒜.ρ (importedInputBound n g)
    fun i => hSizeMono3 (by omega) (hsize.2.2.2 i)
  have hL := explicit_level_tower_bound baseGrowth hn hny hyg
  have hsL : totalChainBound n y g = (importedInputBound n g + 2) ^ 20 + 4 * importedProjectiveLevelBound 0 1 (combinedInputSize n g) + 4 + linearLevel y +
      g * importedProjectiveLevelBound 0 1 (shiftedInputSize n g) + 2 * importedInputBound n g + g * g + 2 * g + 2 := rfl
  have hLePowTwenty : importedInputBound n g ≤ (importedInputBound n g + 2) ^ 20 :=
    (Nat.le_add_right _ 2).trans (Nat.le_self_pow (by norm_num) _)
  have hMuAux9 : card μ * importedProjectiveLevelBound 0 1 (shiftedInputSize n g) ≤ g * importedProjectiveLevelBound 0 1 (shiftedInputSize n g) := Nat.mul_le_mul_right _ hμg
  have hCardLe39 : card ι * g ≤ g * g := Nat.mul_le_mul_right _ hι
  refine not_all_local_log_sums_large transferCost denominator additionLawsExistIff (ParameterInputIndex := fun g => (g + 2) ^ 20) (IsSpecializationGraph := fun y => (y + 2) ^ (2 * 10 ^ 19))
    input formula merge 𝒜 n g len (importedInputBound n g) (combinedInputSize n g) (totalChainBound n y g) (linearLevel y)
    ((linearLevel y + 2) ^ (2 * 10 ^ 19)) ((y + 2) ^ 10 ^ 20) (heightIndex g) (((g : ℝ) + 2) ^ ((y + 2) ^ 10 ^ 20))
    weightedColumnBlocks den cof num ρ' hn hchain hpres hRhoBound2 (by omega)
    ?_ (fun j => ⟨mono₁ (by omega) (hden j), mono₁ (by omega) (hCof j), fun l => mono₁ (by omega) (hnum j l)⟩)
    (by rw [hsL]; omega) ?_ (by rw [hsL, linearLevel]; omega) ?_ ?_ (fun i => mono (by rw [hsL]; omega) (hRhoPrime2 i)) rfl
    (Nat.one_le_pow _ _ (by omega)) ?_ (by rw [combinedInputSize]; omega) (by rw [hsL]; omega) (by rw [hsL]; omega)
    (by rw [hsL]; omega) (by rw [hsL]; omega) hL.1 hL.2
    (fun F _ _ J c t hJ1 hc hct hD => basis_quotient_height_bounds 𝒜 quot hsize hγ hι F J c t hJ1 hc hct hD)
    F J c t a b hIndexJ hct hD hβ hρ hza hzb
  · have h : g ≤ importedInputBound n g := by omega
    exact ⟨hSizeMono3 h hsize.1, fun j f i => hSizeMono3 h (hsize.2.1 j f i), fun j f => hSizeMono3 h (hsize.2.2.1 j f),
      fun i => hSizeMono3 h (hsize.2.2.2 i)⟩
  · simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
      linearLevel]
    exact parameter_sum_bound hy
  · refine mono ?_ (prod Finset.univ _ fun j _ => hDenFactor (boundaryIndexEmbed j) (hden j))
    rw [Finset.card_univ, hsL]
    omega
  · intro l
    have hCardLePrime : (Finset.univ.erase l.1).card * importedProjectiveLevelBound 0 1 (shiftedInputSize n g) ≤ g * importedProjectiveLevelBound 0 1 (shiftedInputSize n g) :=
      Nat.mul_le_mul_right _ ((Finset.card_erase_le).trans (by simpa using hμg))
    refine mono ?_ (mul (hDenFactor _ (hnum l.1 l.2)) (prod _ _ fun j _ => hDenFactor (boundaryIndexEmbed j) (hden j)))
    rw [hsL]
    omega
  · rw [combinedInputSize]
    omega

end ArithmeticCore.FixedDegree2
