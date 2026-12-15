/- Reading edition
Combines a regularity hypothesis with polynomial specialization bounds, using the lifted
growth function to bound n times k plus g plus two.
-/

module
public import P.Vojta.E.EffectiveHeightTransferStatements
public import P.Vojta.G.GrowthIterationAndJumpClosure
public import P.Vojta.W.WeightedSectionsFromQuotientChartsPart2

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.TransferCertificate
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.UniformSelection.SplitGadget ArithmeticCore.V ArithmeticCore.V.QuotientClosure ArithmeticCore.V.QuotientClosure.periodWeightedCopyConstruction

private theorem mul_add_le_lift {G G' : ℕ → ℕ} (hL : Lift G G') {n k g : ℕ} (hn : n ≤ g) (hk : k ≤ g) :
    n * k + 2 + g ≤ G' g := by
  have hG := hL.1
  have hnBase : n ≤ G^[0] g := hn
  have hkBase : k ≤ G^[0] g := hk
  have h1 : n * k ≤ G^[1] g := hG.val_prod_le_add hnBase hkBase
  have h2 : 2 ≤ G^[1] g := by
    have := hG.add_two_le_growth g
    simp only [Function.iterate_one]
    omega
  have h3 : g ≤ G^[1] g := hG.le_growth_iterate 1 g
  exact hL.le (hG.val_add_le (hG.val_add_le h1 h2) (hG.up h3 (by norm_num))) (by norm_num)

open Classical in
theorem specialization_step_holds : specializationToDegreeOneMembership := by
  intro jump_iterate_property G G' hL bound γ σ ν ζ φ _ _ _ _ 𝒜 n k e g den cof num hn hW hP hg _ _ hKappaBound _ p _ c' c hc m Q A R h
    h0 he hFrob hA4 τ s s' hs hτ k'' hk''
  have hg := (bound (Option γ) (GridBoundary (σ ⊕ ν) φ) cof g hKappaBound).1
  replace hk'' : n * k + 2 + g ≤ k'' := (mul_add_le_lift hL (by omega) (by omega)).trans hk''
  obtain ⟨-, -, -, hResidueCondition, hResidueBound⟩ := jump_iterate_property p (PrimeCoordinates.PrimeFieldClosure p) n
  choose R' hR' using fun i f => hResidueBound k (R i f) hn ((hA4 i).2 f).1
  choose A' hA' using fun i => hResidueBound k (A i) hn (hA4 i).1
  have hk : ((n * k + 2 + g : ℕ) : ℝ) ≤ k'' := by exact_mod_cast hk''
  simp only [Nat.cast_add, Nat.cast_ofNat] at hk
  have hGNonneg : (0 : ℝ) ≤ g := Nat.cast_nonneg _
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
    obtain ⟨denInv, hDenInv⟩ := hD.exists_left_inv
    have hQ : ∀ i f, ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun l => t (.inl l)) (Q i) =
        frobeniusMap p n S (denInv * evalCoeffPoly cc t Θ (𝒜.β f)) *
          ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun j => denInv * evalCoeffPoly cc t Θ (𝒜.z f j)) (R i f) := fun i f =>
      ((hA4 i).2 f).2 S t Θ _ _ (coeff_zero_ne_zero_of_is_unit hD) hΘ
        (fun j => mul_mul_cancel_of_mul_eq_one hDenInv _) (mul_mul_cancel_of_mul_eq_one hDenInv _)
    have hRightCoordEq : ∀ f b j, x (.inr (some (f, b, j))) =
        x (.inl (GridBoundary.exists_shift_large_norm_denominator f b)) * (denInv * evalCoeffPoly cc t Θ (𝒜.z f j)) := fun f b j => by
      linear_combination denInv * hz f b j - x (.inr (some (f, b, j))) * hDenInv
    have hEvalPullEq : ∀ i f b, ev (PrimeCoordinates.PrimeFieldClosure p) _ x (pull p _ n (gridBlockIndex b f) (R' i f)) =
        frobeniusMap p n S (x (.inl (GridBoundary.exists_shift_large_norm_denominator f b))) ^ (n * k) *
          ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun j => denInv * evalCoeffPoly cc t Θ (𝒜.z f j)) (R i f) := fun i f b => by
      rw [(hResidueCondition _ (grid_block_index_injective b f)).2.2.1 S x]
      exact (hR' i f).2.2 S (x ∘ gridBlockIndex b f) _ (coeff_zero_ne_zero_of_is_unit (hUnitAux f b)) (fun j => hRightCoordEq f b j)
    have hd : frobeniusMap p n S denInv * frobeniusMap p n S (evaluationHom2 cc t 𝒜.D) = 1 := by
      rw [← map_mul, hDenInv, map_one]
    have hEvalPullMul : ∀ i f b, ev (PrimeCoordinates.PrimeFieldClosure p) _ x (pull p _ n (gridBlockIndex b f) (R' i f)) *
        frobeniusMap p n S (evalCoeffPoly cc t Θ (𝒜.β f)) = frobeniusMap p n S (x (.inl (GridBoundary.exists_shift_large_norm_denominator f b))) ^ (n * k) *
          frobeniusMap p n S (evaluationHom2 cc t 𝒜.D) * ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun l => t (.inl l)) (Q i) := fun i f b => by
      rw [hEvalPullEq, hQ i f, map_mul]
      linear_combination -(frobeniusMap p n S (x (.inl (GridBoundary.exists_shift_large_norm_denominator f b))) ^ (n * k) *
        frobeniusMap p n S (evalCoeffPoly cc t Θ (𝒜.β f)) *
        ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun j => denInv * evalCoeffPoly cc t Θ (𝒜.z f j)) (R i f)) * hd
    have hL : ∀ i (j : Fin 4) b, (∑ f, frobeniusMap p n S (x (.inl (.inr (.inl (f, j))))) *
        ev (PrimeCoordinates.PrimeFieldClosure p) _ x (pull p _ n (gridBlockIndex b f) (R' i f))) *
          ∏ f, frobeniusMap p n S (evalCoeffPoly cc t Θ (𝒜.β f)) =
        frobeniusMap p n S (gridCofactorSum (n * k) (x ∘ Sum.inl) (evaluationHom2 cc t 𝒜.D) (fun f => evalCoeffPoly cc t Θ (𝒜.β f)) j b) *
          ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun l => t (.inl l)) (Q i) := fun i j b => by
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
        ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun l => t (.inl l)) (Q i) * hMappedComponentEq
    ·
      have hEvalDenEq : ev (PrimeCoordinates.PrimeFieldClosure p) _ x (denominatorFrobeniusPower p _ n (β := HasTranscendenceBound ζ φ) (specialize c' den)) =
          frobeniusMap p n S (evaluationHom2 cS (x ∘ Sum.inl) den) := by
        rw [denominatorFrobeniusPower, map_pow, ev_eval_witt_polynomial_coeff_zero hn Sum.inl, eval_witt_polynomial_specialize]
        rfl
      have hEvalAtT := ev_frobenius_lift2 (K := PrimeCoordinates.PrimeFieldClosure p) hn (fun l => t (.inl l)) h
      have hEvalSpecialization : ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : GridBoundary (σ ⊕ ν) φ ⊕ HasTranscendenceBound ζ φ => n) x
          (wittFrobeniusSubstitution p _ _ (rename (fun s => Sum.inl (GridBoundary.coordinate8 s)) (homogenizeToDegree8 e h))) =
          frobeniusMap p n S (x (.inl (.inl none))) ^ e * ∑ i, ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun l => t (.inl l)) (A i) *
            ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun l => t (.inl l)) (Q i) := by
        rw [ev_frobenius_lift2 hn, aeval_rename, aeval_homogenize_to_degree2 he _ (fun l => frobeniusMap p n S (t (.inl l))) (fun l => by
          show frobeniusMap p n S (x (.inl (.inl (some (.inl l))))) =
            frobeniusMap p n S (x (.inl (.inl none))) * frobeniusMap p n S (t (.inl l))
          rw [ht', map_mul])]
        rw [← hEvalAtT, hFrob, map_sum]
        simp only [map_mul]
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
            ∑ i, ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun l => t (.inl l)) (A i) * ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun l => t (.inl l)) (Q i) := by
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        linear_combination (frobeniusMap p n S (evaluationHom2 cS (x ∘ Sum.inl) cof) * frobeniusMap p n S (x (.inl (.inl none))) ^ (n * k) *
          ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun l => t (.inl l)) (A i) * frobeniusMap p n S (x (.inl (.inr (.inr 1))))) * hL i 2 true
      linear_combination (∑ i, ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun l => t (.inl l)) (A i) *
        ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun l => t (.inl l)) (Q i)) * hMappedBlockEq - hs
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
    have := hg (WittVector p (PrimeCoordinates.PrimeFieldClosure p)) c'
    have : ((specialize c' cof).totalDegree : ℝ) ≤ g := by exact_mod_cast this
    linarith
  · exact jet_relation_of_vanishes_on_graph fun S _ _ _ x h0 hrel => (key S x h0 hrel).1 i

end ArithmeticCore.V.Vojta.TransferCertificate
