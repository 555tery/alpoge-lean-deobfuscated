/- Reading edition
Defines a common homogeneous evaluation condition, derives weighted copy families from
degree one quotient representations, and bounds heights of evaluated polynomial ratios.
-/

import P.Arithmetic.Q.QuantitativeWittRelationDependenciesPart2
import P.Arithmetic.W.WittGridBoundaryReductions
import P.Vojta.W.WeightedSectionsFromQuotientCharts
import P.Vojta.H.HeightBoundsAndDenominatorClearing
import P.Vojta.L.LogHouseAndIdealElementBounds
import P.Vojta.A.ArithmeticConsequencesOfHouseBounds
import P.Vojta.W.WeightedMatrixDescentGrowth
import P.Vojta.W.WeightedChartProductsAndLifts
import P.Vojta.L.LinearPeriodQuotientConstruction
import P.Vojta.W.WittInputsAndLatticeCore

noncomputable section
namespace ArithmeticCore.GridBoundary.Height5
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField Module StatementData ArithmeticCore.UniformSelection.SplitGadget Height
open V V.QuotientClosure
open V.QuotientClosure.periodWeightedCopyConstruction V.QuotientClosure.HeightEstimates2
open V.Vojta V.Vojta.TransferCertificate
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)
open ArithmeticCore.HeightElimination (logHouse onePlusLogAbsDiscriminant)
open Fintype (card)


def CommonFrobeniusEvaluation {p : ℕ} [Fact p.Prime] {n m : ℕ} {γ σ ν ζ φ : Type}
    (𝒜 : PeriodRepresentation γ (σ ⊕ ν) ζ φ) (c : γ → WittVector p (PrimeFieldClosure p)) (A : Fin m → CoordPolynomial (PrimeFieldClosure p) fun _ : σ => n)
    (R : Fin m → φ → CoordPolynomial (PrimeFieldClosure p) fun _ : ζ => n) (h : MvPolynomial σ (PrimeFieldClosure p)) : Prop :=
  ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (PrimeFieldClosure p) S] (x : CoordinateFamily p (σ ⊕ ν) S)
    (Θ : WittVector p S) (β : φ → WittVector p S) (Z : φ → CoordinateFamily p ζ S),
    let c' := fun g => WittVector.map (algebraMap (PrimeFieldClosure p) S) (c g)
    (evaluationHom2 c' x 𝒜.D).coeff 0 ≠ 0 → evalCoeffPoly c' x Θ 𝒜.W = 0 →
    (∀ f i, evaluationHom2 c' x 𝒜.D * Z f i = evalCoeffPoly c' x Θ (𝒜.z f i)) →
    (∀ f, evaluationHom2 c' x 𝒜.D * β f = evalCoeffPoly c' x Θ (𝒜.β f)) →
    ∃ q : Fin m → S, (∀ i f, q i = normalizedWittEval (β f) (R i f) (Z f)) ∧
      ev (PrimeFieldClosure p) _ (fun l => x (.inl l)) (wittFrobeniusSubstitution p (fun _ : σ => n) _ h) =
        ∑ i, ev (PrimeFieldClosure p) _ (fun l => x (.inl l)) (A i) * q i

section Input

open Classical in
theorem weighted_copies_of_degree_one_quotient (jump_iterate_property : QuantitativeInputs) {γ σ ν ζ φ : Type}
    [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (𝒜 : PeriodRepresentation γ (σ ⊕ ν) ζ φ) (n k e : ℕ)
    (den cof : MvPolynomial (Option γ ⊕ QuotientClosure.GridBoundary (σ ⊕ ν) φ) ℤ)
    (num : HasTranscendenceBound ζ φ → MvPolynomial (Option γ ⊕ QuotientClosure.GridBoundary (σ ⊕ ν) φ) ℤ) (hn : 0 < n)
    (hW : 𝒜.W.natDegree = 1) (hP : QuotientRepresentation 𝒜 (n * k) e den cof num) (degBound2 : ℕ)
    (hBoundApply : ∀ (R : Type) [CommRing R] (c : Option γ → R), (specialize c cof).totalDegree ≤ degBound2) :
    ∀ (p : ℕ) [Fact p.Prime] (c' : Option γ → WittVector p (PrimeFieldClosure p))
      (c : γ → WittVector p (PrimeFieldClosure p)),
      (∀ g, c' (some g) = c' none * c g) → ∀ (m : ℕ) (A : Fin m → CoordPolynomial (PrimeFieldClosure p) fun _ : σ => n)
      (R : Fin m → φ → CoordPolynomial (PrimeFieldClosure p) fun _ : ζ => n) (h : MvPolynomial σ (PrimeFieldClosure p)), h ≠ 0 →
      h.totalDegree ≤ e →
      (∀ i, A i ∈ weightAtMost p _ _ 1 k ∧ ∀ f, R i f ∈ weightAtMost p _ _ 1 k) → CommonFrobeniusEvaluation 𝒜 c A R h →
      ∀ (τ : QuotientClosure.GridBoundary (σ ⊕ ν) φ ⊕ HasTranscendenceBound ζ φ → ℝ) (s s' : ℝ), 0 ≤ s →
      (∀ f, τ (.inl (QuotientClosure.GridBoundary.exists_shift_large_norm_denominator f true)) ≤ s ∧ τ (.inl (.inr (.inl (f, 2)))) ≤ s' ∧
        ∀ i, τ (.inr (some (f, true, i))) ≤ s) →
      ∀ k'' ≥ n * k + 2 + degBound2, WeightedCopyFamily p _ n (specialize c' den) (fun l => specialize c' (num l))
        QuotientClosure.GridBoundary.coordinate8 (.inr (.inr 0)) τ (τ (.inl (.inr (.inr 1))) + s' + (n * k : ℕ) * s) e k'' := by
  intro p _ c' c hc m A R h h0 he hA4 hVal2 τ s s' hs hτ k'' hk''
  obtain ⟨-, -, -, hResidueCondition, hResidueBound⟩ := jump_iterate_property p (PrimeCoordinates.PrimeFieldClosure p) n
  choose R' hR' using fun i f => hResidueBound k (R i f) hn ((hA4 i).2 f)
  choose A' hA' using fun i => hResidueBound k (A i) hn (hA4 i).1
  have hk : ((n * k + 2 + degBound2 : ℕ) : ℝ) ≤ k'' := by exact_mod_cast hk''
  simp only [Nat.cast_add, Nat.cast_ofNat] at hk
  have hDegBoundNonneg : (0 : ℝ) ≤ degBound2 := Nat.cast_nonneg _
  have hnk : (0 : ℝ) ≤ ((n * k : ℕ) : ℝ) := Nat.cast_nonneg _
  have hPullMem : ∀ i f b, pull p _ n (gridBlockIndex (ι := σ ⊕ ν) b f) (R' i f) ∈
      weightAtMost p (fun _ => n) (PrimeCoordinates.PrimeFieldClosure p) 1 ((n * k : ℕ) : ℝ) := fun i f b =>
    (hResidueCondition _ (grid_block_index_injective b f)).1 1 _ _ (by
      rw [Pi.one_comp]; exact WeightBounds.exactWeight_implies_upper_bound (hR' i f).1)
  have hComponentMem : ∀ i j b, gridWeightedSum p (PrimeCoordinates.PrimeFieldClosure p) n (ι := σ ⊕ ν) j b (R' i) ∈
      weightAtMost p (fun _ => n) (PrimeCoordinates.PrimeFieldClosure p) 1 (1 + ((n * k : ℕ) : ℝ)) := fun i j b =>
    Submodule.sum_mem _ fun f _ => mul_mem_weightAtMost (coord_var_mem_weight_at_most_one2 hn _) (hPullMem i f b)
  have hTruePullMem : ∀ i f, pull p _ n (gridBlockIndex (ι := σ ⊕ ν) true f) (R' i f) ∈
      weightAtMost p (fun _ => n) (PrimeCoordinates.PrimeFieldClosure p) τ (s * ((n * k : ℕ) : ℝ)) := fun i f =>
    (hResidueCondition _ (grid_block_index_injective true f)).1 τ _ _ (mem_weight_at_most_of_exact_weight3 (fun o => by
      cases o with
      | none => exact (hτ f).1
      | some j => exact (hτ f).2.2 j) (hR' i f).1)
  have key : ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (PrimeCoordinates.PrimeFieldClosure p) S]
      (x : CoordinateFamily p (GridBoundary (σ ⊕ ν) φ ⊕ HasTranscendenceBound ζ φ) S),
      (evalWittPolynomial p _ (x ∘ Sum.inl) (specialize c' den)).coeff 0 ≠ 0 →
      (∀ l, evalWittPolynomial p _ (x ∘ Sum.inl) (specialize c' den) * x (.inr l) =
        evalWittPolynomial p _ (x ∘ Sum.inl) (specialize c' (num l))) →
      (∀ i, ev (PrimeCoordinates.PrimeFieldClosure p) _ x (scaledGridSum p _ n (R' i) -
        coordVar p _ n (.inl (.inr (.inr 0))) * gridSumCombination p _ n (R' i)) = 0) ∧
      ev (PrimeCoordinates.PrimeFieldClosure p) _ x (denominatorFrobeniusPower p _ n (β := HasTranscendenceBound ζ φ) (specialize c' den) *
          wittFrobeniusSubstitution p _ _ (rename (fun s => Sum.inl (GridBoundary.coordinate8 s)) (homogenizeToDegree8 e h)) -
        ∑ i, pull p _ n Sum.inl (cofactorFrobeniusMulPull p _ n c' cof (A' i)) * scaledGridSum p _ n (R' i)) = 0 := by
    intro S _ _ _ x h0 hrel
    have : CharP S p := charP_of_injective_algebraMap (algebraMap (PrimeCoordinates.PrimeFieldClosure p) S).injective p
    simp only [eval_witt_polynomial_specialize] at h0 hrel
    set cS : Option γ → WittVector p S := fun g => WittVector.map (algebraMap (PrimeCoordinates.PrimeFieldClosure p) S) (c' g) with hSRel
    set cc : γ → WittVector p S := fun g => WittVector.map (algebraMap (PrimeCoordinates.PrimeFieldClosure p) S) (c g) with hcc
    have hden : IsUnit (evaluationHom2 cS (x ∘ Sum.inl) den) := WittVector.isUnit_of_coeff_zero_ne_zero _ h0
    obtain ⟨-, hN⟩ := (hP (WittVector p S) cS (x ∘ Sum.inl)).1 hden
    obtain ⟨targetValue, hInverse⟩ := hN.exists_left_inv
    have hTargetMulEqOne : targetValue * x (.inl (.inl none)) = 1 := hInverse
    set t : σ ⊕ ν → WittVector p S := fun l => targetValue * x (.inl (.inl (some l))) with htDef
    have hCoeffFactor : ∀ g, cS (some g) = cS none * cc g := fun g => by simp only [cS, cc, hc g, map_mul]
    have ht' : ∀ l, x (.inl (.inl (some l))) = x (.inl (.inl none)) * t l := fun l => by
      simp only [t]; linear_combination -(x (.inl (.inl (some l)))) * hTargetMulEqOne
    have ht : ∀ l, (x ∘ Sum.inl) (.inl (some l)) = (x ∘ Sum.inl) (.inl none) * t l := ht'
    set Θ : WittVector p S := -evaluationHom2 cc t (𝒜.W.coeff 0) with hThetaDef2
    have hΘ : evalCoeffPoly cc t Θ 𝒜.W = 0 := by
      rw [evalCoeffPoly, 𝒜.monic.eq_X_add_C hW]
      simp [hThetaDef2]
    obtain ⟨hunit, hAuxBlockCompatibility, hComponents⟩ := (hP (WittVector p S) cS (x ∘ Sum.inl)).2 cc t Θ hCoeffFactor ht hΘ
    obtain ⟨-, -, hD, hB, hUnitAux, -, -⟩ := hunit.1 hden
    obtain ⟨hz, hComponentEq⟩ := (hComponents hden (x ∘ Sum.inr)).1 hrel
    simp only [Function.comp_apply] at hz hComponentEq hAuxBlockCompatibility hUnitAux
    obtain ⟨dInv, hTSq⟩ := hD.exists_left_inv
    obtain ⟨q, hqv, hSumLeHalf⟩ := hVal2 S t Θ (fun f => dInv * evalCoeffPoly cc t Θ (𝒜.β f))
      (fun f j => dInv * evalCoeffPoly cc t Θ (𝒜.z f j)) (coeff_zero_ne_zero_of_is_unit hD) hΘ
      (fun f j => mul_mul_cancel_of_mul_eq_one hTSq _) (fun f => mul_mul_cancel_of_mul_eq_one hTSq _)
    have hQ : ∀ i f, q i = frobeniusMap p n S (dInv * evalCoeffPoly cc t Θ (𝒜.β f)) *
        ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun j => dInv * evalCoeffPoly cc t Θ (𝒜.z f j)) (R i f) := fun i f => hqv i f
    have hRightCoordEq : ∀ f b j, x (.inr (some (f, b, j))) =
        x (.inl (GridBoundary.exists_shift_large_norm_denominator f b)) * (dInv * evalCoeffPoly cc t Θ (𝒜.z f j)) := fun f b j => by
      linear_combination dInv * hz f b j - x (.inr (some (f, b, j))) * hTSq
    have hEvalPullEq : ∀ i f b, ev (PrimeCoordinates.PrimeFieldClosure p) _ x (pull p _ n (gridBlockIndex b f) (R' i f)) =
        frobeniusMap p n S (x (.inl (GridBoundary.exists_shift_large_norm_denominator f b))) ^ (n * k) *
          ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun j => dInv * evalCoeffPoly cc t Θ (𝒜.z f j)) (R i f) := fun i f b => by
      rw [(hResidueCondition _ (grid_block_index_injective b f)).2.2.1 S x]
      exact (hR' i f).2.2 S (x ∘ gridBlockIndex b f) _ (coeff_zero_ne_zero_of_is_unit (hUnitAux f b)) (fun j => hRightCoordEq f b j)
    have hd : frobeniusMap p n S dInv * frobeniusMap p n S (evaluationHom2 cc t 𝒜.D) = 1 := by
      rw [← map_mul, hTSq, map_one]
    have hEvalPullMul : ∀ i f b, ev (PrimeCoordinates.PrimeFieldClosure p) _ x (pull p _ n (gridBlockIndex b f) (R' i f)) *
        frobeniusMap p n S (evalCoeffPoly cc t Θ (𝒜.β f)) = frobeniusMap p n S (x (.inl (GridBoundary.exists_shift_large_norm_denominator f b))) ^ (n * k) *
          frobeniusMap p n S (evaluationHom2 cc t 𝒜.D) * q i := fun i f b => by
      rw [hEvalPullEq, hQ i f, map_mul]
      linear_combination -(frobeniusMap p n S (x (.inl (GridBoundary.exists_shift_large_norm_denominator f b))) ^ (n * k) *
        frobeniusMap p n S (evalCoeffPoly cc t Θ (𝒜.β f)) *
        ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun j => dInv * evalCoeffPoly cc t Θ (𝒜.z f j)) (R i f)) * hd
    have hL : ∀ i (j : Fin 4) b, (∑ f, frobeniusMap p n S (x (.inl (.inr (.inl (f, j))))) *
        ev (PrimeCoordinates.PrimeFieldClosure p) _ x (pull p _ n (gridBlockIndex b f) (R' i f))) *
          ∏ f, frobeniusMap p n S (evalCoeffPoly cc t Θ (𝒜.β f)) =
        frobeniusMap p n S (gridCofactorSum (n * k) (x ∘ Sum.inl) (evaluationHom2 cc t 𝒜.D) (fun f => evalCoeffPoly cc t Θ (𝒜.β f)) j b) *
          q i := fun i j b => by
      simp only [gridCofactorSum, map_sum, map_mul, map_pow, map_prod, Finset.sum_mul, Function.comp_apply]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ f)]
      linear_combination (frobeniusMap p n S (x (.inl (.inr (.inl (f, j))))) *
        ∏ f' ∈ Finset.univ.erase f, frobeniusMap p n S (evalCoeffPoly cc t Θ (𝒜.β f'))) * hEvalPullMul i f b
    have hProductNeZero : ∏ f, frobeniusMap p n S (evalCoeffPoly cc t Θ (𝒜.β f)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun f _ => ((hB f).map (frobeniusMap p n S)).ne_zero
    have hMappedComponentEq := congrArg (frobeniusMap p n S) hComponentEq
    have hMappedBlockEq := congrArg (frobeniusMap p n S) hAuxBlockCompatibility
    simp only [map_mul, map_add, map_pow, map_prod] at hMappedComponentEq hMappedBlockEq
    have hComponentEval : ∀ i (j : Fin 4) b, ev (PrimeCoordinates.PrimeFieldClosure p) _ x (gridWeightedSum p _ n (ι := σ ⊕ ν) j b (R' i)) =
        ∑ f, frobeniusMap p n S (x (.inl (.inr (.inl (f, j))))) *
          ev (PrimeCoordinates.PrimeFieldClosure p) _ x (pull p _ n (gridBlockIndex b f) (R' i f)) := fun i j b => by
      simp only [gridWeightedSum, map_sum, map_mul, ev_coord_var_eq_frobenius_map hn]
    refine ⟨fun i => ?_, ?_⟩
    · rw [map_sub, map_mul, scaledGridSum, gridSumCombination, map_mul, map_add, map_mul, hComponentEval, hComponentEval, ev_coord_var_eq_frobenius_map hn,
        ev_coord_var_eq_frobenius_map hn, ev_coord_var_eq_frobenius_map hn]
      refine (mul_left_inj' hProductNeZero).1 ?_
      rw [zero_mul]
      linear_combination frobeniusMap p n S (x (.inl (.inr (.inr 1)))) * hL i 2 true -
        frobeniusMap p n S (x (.inl (.inr (.inr 0)))) * hL i 3 false -
        frobeniusMap p n S (x (.inl (.inr (.inr 0)))) * frobeniusMap p n S (x (.inr none)) * hL i 2 true +
        q i * hMappedComponentEq
    ·
      have hEvalDenEq : ev (PrimeCoordinates.PrimeFieldClosure p) _ x (denominatorFrobeniusPower p _ n (β := HasTranscendenceBound ζ φ) (specialize c' den)) =
          frobeniusMap p n S (evaluationHom2 cS (x ∘ Sum.inl) den) := by
        rw [denominatorFrobeniusPower, map_pow, ev_eval_witt_polynomial_coeff_zero hn Sum.inl, eval_witt_polynomial_specialize]
        rfl
      have hEvalAtT := ev_frobenius_lift2 (K := PrimeCoordinates.PrimeFieldClosure p) hn (fun l => t (.inl l)) h
      have hEvalSpecialization : ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : GridBoundary (σ ⊕ ν) φ ⊕ HasTranscendenceBound ζ φ => n) x
          (wittFrobeniusSubstitution p _ _ (rename (fun s => Sum.inl (GridBoundary.coordinate8 s)) (homogenizeToDegree8 e h))) =
          frobeniusMap p n S (x (.inl (.inl none))) ^ e * ∑ i, ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun l => t (.inl l)) (A i) *
            q i := by
        rw [ev_frobenius_lift2 hn, aeval_rename, aeval_homogenize_to_degree2 he _ (fun l => frobeniusMap p n S (t (.inl l))) (fun l => by
          change frobeniusMap p n S (x (.inl (.inl (some (.inl l))))) =
            frobeniusMap p n S (x (.inl (.inl none))) * frobeniusMap p n S (t (.inl l))
          rw [ht', map_mul])]
        rw [← hEvalAtT, hSumLeHalf]
        rfl
      have hAv : ∀ i, ev (PrimeCoordinates.PrimeFieldClosure p) _ x (pull p _ n Sum.inl (cofactorFrobeniusMulPull p _ n c' cof (A' i))) =
          frobeniusMap p n S (evaluationHom2 cS (x ∘ Sum.inl) cof) * (frobeniusMap p n S (x (.inl (.inl none))) ^ (n * k) *
            ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun l => t (.inl l)) (A i)) := fun i => by
        rw [(hResidueCondition _ Sum.inl_injective).2.2.1, cofactorFrobeniusMulPull, map_mul, map_pow,
          ev_eval_witt_polynomial_coeff_zero hn (fun a => a), (hResidueCondition _ grid_boundary_coord_index_injective).2.2.1, eval_witt_polynomial_specialize,
          (hA' i).2.2 S ((x ∘ Sum.inl) ∘ GridBoundary.coordinate8) (fun l => t (.inl l)) (coeff_zero_ne_zero_of_is_unit hN)
            (fun l => ht' (.inl l))]
        rfl
      rw [map_sub, map_mul, hEvalDenEq, hEvalSpecialization, map_sum]
      simp only [map_mul, hAv, scaledGridSum, ev_coord_var_eq_frobenius_map hn, hComponentEval]
      refine (mul_left_inj' hProductNeZero).1 ?_
      rw [zero_mul]
      have hs : (∑ i, frobeniusMap p n S (evaluationHom2 cS (x ∘ Sum.inl) cof) * (frobeniusMap p n S (x (.inl (.inl none))) ^ (n * k) *
            ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun l => t (.inl l)) (A i)) * (frobeniusMap p n S (x (.inl (.inr (.inr 1)))) *
            ∑ f, frobeniusMap p n S (x (.inl (.inr (.inl (f, 2))))) *
              ev (PrimeCoordinates.PrimeFieldClosure p) _ x (pull p _ n (gridBlockIndex true f) (R' i f)))) *
            ∏ f, frobeniusMap p n S (evalCoeffPoly cc t Θ (𝒜.β f)) =
          frobeniusMap p n S (evaluationHom2 cS (x ∘ Sum.inl) cof) * frobeniusMap p n S (x (.inl (.inl none))) ^ (n * k) *
            frobeniusMap p n S (x (.inl (.inr (.inr 1)))) * frobeniusMap p n S (gridCofactorSum (n * k) (x ∘ Sum.inl)
              (evaluationHom2 cc t 𝒜.D) (fun f => evalCoeffPoly cc t Θ (𝒜.β f)) 2 true) *
            ∑ i, ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun l => t (.inl l)) (A i) * q i := by
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        linear_combination (frobeniusMap p n S (evaluationHom2 cS (x ∘ Sum.inl) cof) * frobeniusMap p n S (x (.inl (.inl none))) ^ (n * k) *
          ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun l => t (.inl l)) (A i) * frobeniusMap p n S (x (.inl (.inr (.inr 1))))) * hL i 2 true
      linear_combination (∑ i, ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun l => t (.inl l)) (A i) *
        q i) * hMappedBlockEq - hs
  refine ⟨m, fun i => scaledGridSum p _ n (R' i), fun i => gridSumCombination p _ n (R' i),
    fun i => cofactorFrobeniusMulPull p _ n c' cof (A' i), homogenizeToDegree8 e h, fun i => ⟨?_, ?_, ?_, ?_, ?_⟩,
    homogenize_to_degree_ne_zero he h0, homogenize_to_degree_is_homogeneous2 he,
    jet_relation_of_vanishes_on_graph fun S _ _ _ x h0 hrel => (key S x h0 hrel).2⟩
  ·
    refine mem_weight_at_most_of_le15 (mul_mem_weightAtMost (coord_var_mem_weight_at_most hn τ _) (Submodule.sum_mem _ fun f _ =>
      mul_mem_weightAtMost (mem_weight_at_most_of_le15 (coord_var_mem_weight_at_most hn τ _) (hτ f).2.1) (hTruePullMem i f))) (le_of_eq ?_)
    ring
  · exact mem_weight_at_most_of_le15 (mul_mem_weightAtMost (coord_var_mem_weight_at_most_one2 hn _) (hComponentMem i 2 true)) (by linarith)
  · exact add_mem (mem_weight_at_most_of_le15 (hComponentMem i 3 false) (by linarith))
      (mem_weight_at_most_of_le15 (mul_mem_weightAtMost (coord_var_mem_weight_at_most_one2 hn _) (hComponentMem i 2 true)) (by linarith))
  · refine mem_weight_at_most_of_le15 (mul_mem_weightAtMost (eval_witt_coeff_zero_pow_mem_weight_at_most hn _)
      ((hResidueCondition _ grid_boundary_coord_index_injective).1 1 _ _ (by rw [Pi.one_comp]; exact WeightBounds.exactWeight_implies_upper_bound (hA' i).1))) ?_
    have := hBoundApply (WittVector p (PrimeCoordinates.PrimeFieldClosure p)) c'
    have : ((specialize c' cof).totalDegree : ℝ) ≤ degBound2 := by exact_mod_cast this
    linarith
  · exact jet_relation_of_vanishes_on_graph fun S _ _ _ x h0 hrel => (key S x h0 hrel).1 i

end Input

section EffectiveMixedShimuraModelForm
variable {F : Type} [Field F] [NumberField F] {G : ℕ → ℕ}

private theorem ht_nonneg3 (x : F) : 0 ≤ ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem ht_pow_le2 (x : F) (m : ℕ) : ht (x ^ m) ≤ m * ht x := by
  induction m with
  | zero => simp [ht_one]
  | succ m ih =>
    rw [pow_succ]
    have := ht_mul_le (x ^ m) x
    push_cast
    linarith

private theorem ht_sum_le4 {ι : Type} (s : Finset ι) (y : ι → F) :
    ht (∑ i ∈ s, y i) ≤ ∑ i ∈ s, (Real.log 2 + ht (y i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ht_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have := ht_add_le (y a) (∑ i ∈ s, y i)
    linarith

private theorem ht_evalParamsVars_le (hQ : QuotientHeightBound G) {γ ι : Type} [Fintype γ] [Fintype ι] {g : ℕ}
    {P : MvPolynomial (γ ⊕ ι) ℤ} (hP : Bounded2 g P) (c : γ → F) (x : ι → F) :
    ht (evaluationHom2 c x P) ≤ G g * (1 + (∑ j, ht (c j) + ∑ l, ht (x l))) := by
  have h1 : Bounded2 g (1 : MvPolynomial (γ ⊕ ι) ℤ) := ⟨by simp, by simp [Nat.one_le_two_pow]⟩
  have h := hQ g F (γ ⊕ ι) (Sum.elim c x) (evaluationHom2 c x P) ⟨P, 1, hP, h1, by simp, by
    rw [map_one, one_mul]; rfl⟩
  simpa [Fintype.sum_sum_type] using h

private theorem ht_evalCoeffPoly_le (hQ : QuotientHeightBound G) {γ ι : Type} [Fintype γ] [Fintype ι] {g : ℕ}
    {P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (hP : UnivariateCoefficientBound g P) (c : γ → F) (x : ι → F)
    (ϑ : F) : ht (evalCoeffPoly c x ϑ P) ≤
      (g + 1) * (Real.log 2 + G g * (1 + (∑ j, ht (c j) + ∑ l, ht (x l))) + g * ht ϑ) := by
  unfold evalCoeffPoly
  rw [Polynomial.eval₂_eq_sum_range]
  refine (ht_sum_le4 _ _).trans ?_
  have hTheta13 := ht_nonneg3 ϑ
  have hS : 0 ≤ ∑ j, ht (c j) + ∑ l, ht (x l) :=
    add_nonneg (Finset.sum_nonneg fun j _ => ht_nonneg3 _) (Finset.sum_nonneg fun l _ => ht_nonneg3 _)
  have hLogBound28 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hX : 0 ≤ Real.log 2 + G g * (1 + (∑ j, ht (c j) + ∑ l, ht (x l))) + g * ht ϑ := by positivity
  calc ∑ i ∈ Finset.range (P.natDegree + 1), (Real.log 2 + ht (evaluationHom2 c x (P.coeff i) * ϑ ^ i))
      ≤ ∑ _i ∈ Finset.range (P.natDegree + 1),
          (Real.log 2 + G g * (1 + (∑ j, ht (c j) + ∑ l, ht (x l))) + g * ht ϑ) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have h1 := ht_mul_le (evaluationHom2 c x (P.coeff i)) (ϑ ^ i)
        have h2 := ht_evalParamsVars_le hQ (hP.2 i) c x
        have h3 := ht_pow_le2 ϑ i
        have hi' : (i : ℝ) ≤ g := by
          have := Finset.mem_range.1 hi
          have := hP.1
          exact_mod_cast (by omega : i ≤ g)
        have h4 : (i : ℝ) * ht ϑ ≤ g * ht ϑ := mul_le_mul_of_nonneg_right hi' hTheta13
        linarith
    _ = (P.natDegree + 1 : ℕ) * (Real.log 2 + G g * (1 + (∑ j, ht (c j) + ∑ l, ht (x l))) + g * ht ϑ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ hX
        have := hP.1
        push_cast
        exact_mod_cast (by omega : P.natDegree + 1 ≤ g + 1)

end EffectiveMixedShimuraModelForm

def quotientHeightConstant (G : ℕ → ℕ) (g : ℕ) : ℕ :=
  (g + 1) * (1 + G g * (1 + g + g * g) + g * g) + G g * (1 + g + g * g)

theorem ht_div_evalParamsVars_le {F : Type} [Field F] [NumberField F] {G : ℕ → ℕ} (hQ : QuotientHeightBound G)
    {γ ι : Type} [Fintype γ] [Fintype ι] {g : ℕ} {D : MvPolynomial (γ ⊕ ι) ℤ}
    {P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (hD : Bounded2 g D) (hP : UnivariateCoefficientBound g P)
    (hγ : card γ ≤ g) (hι : card ι ≤ g) (c : γ → F) (x : ι → F) (ϑ : F) (J : ℝ) (hIndexJ : 1 ≤ J)
    (hc : ∀ j, ht (c j) ≤ J) (hx : ∀ l, ht (x l) ≤ g * J) (hTheta13 : ht ϑ ≤ g * J) :
    ht (evalCoeffPoly c x ϑ P / evaluationHom2 c x D) ≤ quotientHeightConstant G g * J := by
  have hJNonneg : 0 ≤ J := by linarith
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hγ' : (card γ : ℝ) ≤ g := by exact_mod_cast hγ
  have hι' : (card ι : ℝ) ≤ g := by exact_mod_cast hι
  have hSc : ∑ j, ht (c j) ≤ g * J := by
    calc ∑ j, ht (c j) ≤ ∑ _j : γ, J := Finset.sum_le_sum fun j _ => hc j
      _ = card γ * J := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ g * J := mul_le_mul_of_nonneg_right hγ' hJNonneg
  have hSumHt : ∑ l, ht (x l) ≤ g * (g * J) := by
    calc ∑ l, ht (x l) ≤ ∑ _l : ι, (g : ℝ) * J := Finset.sum_le_sum fun l _ => hx l
      _ = card ι * (g * J) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ g * (g * J) := mul_le_mul_of_nonneg_right hι' (by positivity)
  have hA : 1 + (∑ j, ht (c j) + ∑ l, ht (x l)) ≤ (1 + g + g * g) * J := by nlinarith
  have hGNonneg : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  have hMulLe := mul_le_mul_of_nonneg_left hA hGNonneg
  have hD' := ht_evalParamsVars_le hQ hD c x
  have hR := ht_evalCoeffPoly_le hQ hP c x ϑ
  have hLogBound28 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hGHtLe : (g : ℝ) * ht ϑ ≤ g * (g * J) := mul_le_mul_of_nonneg_left hTheta13 hg0
  have hTotalLe : Real.log 2 + G g * (1 + (∑ j, ht (c j) + ∑ l, ht (x l))) + g * ht ϑ ≤
      (1 + G g * (1 + g + g * g) + g * g) * J := by nlinarith
  have hR' : ht (evalCoeffPoly c x ϑ P) ≤ (g + 1) * ((1 + G g * (1 + g + g * g) + g * g) * J) :=
    hR.trans (mul_le_mul_of_nonneg_left hTotalLe (by positivity))
  calc ht (evalCoeffPoly c x ϑ P / evaluationHom2 c x D) ≤ ht (evalCoeffPoly c x ϑ P) + ht (evaluationHom2 c x D) :=
        ht_div_le _ _
    _ ≤ (g + 1) * ((1 + G g * (1 + g + g * g) + g * g) * J) + G g * ((1 + g + g * g) * J) :=
        add_le_add hR' (hD'.trans hMulLe)
    _ = quotientHeightConstant G g * J := by unfold quotientHeightConstant; push_cast; ring

end ArithmeticCore.GridBoundary.Height5
