/- Reading edition
Proves a specialization step under quantitative inputs, using quotient representations of
degree-one auxiliary structures and the bound n·k+2+g ≤ G'(g) for lifted growth functions.
-/

module
public import P.Vojta.E.EffectiveHeightTransferStatements
public import P.Vojta.W.WeightedSectionsFromQuotientCharts

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.TransferCertificate
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.UniformSelection.SplitGadget ArithmeticCore.V ArithmeticCore.V.QuotientClosure
open ArithmeticCore.V.QuotientClosure.periodWeightedCopyConstruction
open PrimeCoordinates (PrimeFieldClosure)

variable {p : ℕ} [Fact p.Prime]

open Classical in
private theorem periodRepresentation_evaluated_relations {γ σ ν ζ φ : Type} [Finite σ] [Finite ν] [Finite ζ] [Fintype φ]
    {𝒜 : PeriodRepresentation γ (σ ⊕ ν) ζ φ} {n k e : ℕ} {den cof : MvPolynomial (Option γ ⊕ GridBoundary (σ ⊕ ν) φ) ℤ}
    {num : HasTranscendenceBound ζ φ → MvPolynomial (Option γ ⊕ GridBoundary (σ ⊕ ν) φ) ℤ} (hn : 0 < n)
    (hW : 𝒜.W.natDegree = 1)
    (hP : QuotientRepresentation 𝒜 (n * k) e den cof num) {c' : Option γ → WittVector p (PrimeFieldClosure p)}
    {c : γ → WittVector p (PrimeFieldClosure p)} (hc : ∀ g, c' (some g) = c' none * c g) {m : ℕ}
    {Q A : Fin m → JetCoeffIndex (PrimeFieldClosure p) n σ} {R : Fin m → φ → JetCoeffIndex (PrimeFieldClosure p) n ζ}
    {h : MvPolynomial σ (PrimeFieldClosure p)} (he : h.totalDegree ≤ e) (hFrob : wittFrobeniusSubstitution p _ _ h = ∑ i, A i * Q i)
    (formHeight2 : ∀ i f, 𝒜.CoordDual p n c f (Q i) (R i f)) (hWeightPreserved : HasInjectivePullbackProperties p (PrimeFieldClosure p) n)
    {R' : Fin m → φ → JetCoeffIndex (PrimeFieldClosure p) n (Option ζ)} {A' : Fin m → JetCoeffIndex (PrimeFieldClosure p) n (Option σ)}
    (hR' : ∀ i f, ∀ (S : Type) [Field S] [Algebra (PrimeFieldClosure p) S] (x : CoordinateFamily p (Option ζ) S) (y : CoordinateFamily p ζ S),
      (x none).coeff 0 ≠ 0 → (∀ w, x (some w) = x none * y w) →
      ev (PrimeFieldClosure p) _ x (R' i f) = ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev (PrimeFieldClosure p) _ y (R i f))
    (hA' : ∀ i, ∀ (S : Type) [Field S] [Algebra (PrimeFieldClosure p) S] (x : CoordinateFamily p (Option σ) S) (y : CoordinateFamily p σ S),
      (x none).coeff 0 ≠ 0 → (∀ w, x (some w) = x none * y w) →
      ev (PrimeFieldClosure p) _ x (A' i) = ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev (PrimeFieldClosure p) _ y (A i))
    (S : Type) [Field S] [IsAlgClosed S] [Algebra (PrimeFieldClosure p) S]
    (x : CoordinateFamily p (GridBoundary (σ ⊕ ν) φ ⊕ HasTranscendenceBound ζ φ) S)
    (h0 : (evalWittPolynomial p _ (x ∘ Sum.inl) (specialize c' den)).coeff 0 ≠ 0)
    (hrel : ∀ l, evalWittPolynomial p _ (x ∘ Sum.inl) (specialize c' den) * x (.inr l) =
      evalWittPolynomial p _ (x ∘ Sum.inl) (specialize c' (num l))) :
    (∀ i, ev (PrimeFieldClosure p) _ x (scaledGridSum p _ n (R' i) -
      coordVar p _ n (.inl (.inr (.inr 0))) * gridSumCombination p _ n (R' i)) = 0) ∧
    ev (PrimeFieldClosure p) _ x (denominatorFrobeniusPower p _ n (β := HasTranscendenceBound ζ φ) (specialize c' den) *
        wittFrobeniusSubstitution p _ _ (rename (fun s => Sum.inl (GridBoundary.coordinate8 s)) (homogenizeToDegree8 e h)) -
      ∑ i, pull p _ n Sum.inl (cofactorFrobeniusMulPull p _ n c' cof (A' i)) * scaledGridSum p _ n (R' i)) =
        0 := by
  have := Fintype.ofFinite σ
  have := Fintype.ofFinite ν
  have := Fintype.ofFinite ζ
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (PrimeFieldClosure p) S).injective p
  simp only [eval_witt_polynomial_specialize] at h0 hrel
  set cS : Option γ → WittVector p S := fun g => WittVector.map (algebraMap (PrimeFieldClosure p) S) (c' g)
    with hSRel
  set cc : γ → WittVector p S := fun g => WittVector.map (algebraMap (PrimeFieldClosure p) S) (c g) with hcc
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
  obtain ⟨hunit, auxiliaryBlockCompatibility, hComponents⟩ := (hP (WittVector p S) cS (x ∘ Sum.inl)).2 cc t Θ hCoeffFactor ht hΘ
  obtain ⟨-, -, hD, hB, hUnitAux, -, -⟩ := hunit.1 hden
  obtain ⟨hz, hComponentEq⟩ := (hComponents hden (x ∘ Sum.inr)).1 hrel
  simp only [Function.comp_apply] at hz hComponentEq auxiliaryBlockCompatibility hUnitAux
  obtain ⟨dInv, hTSq⟩ := hD.exists_left_inv
  have hQ : ∀ i f, ev (PrimeFieldClosure p) _ (fun l => t (.inl l)) (Q i) =
      frobeniusMap p n S (dInv * evalCoeffPoly cc t Θ (𝒜.β f)) *
        ev (PrimeFieldClosure p) _ (fun j => dInv * evalCoeffPoly cc t Θ (𝒜.z f j)) (R i f) := fun i f =>
    formHeight2 i f S t Θ _ _ (coeff_zero_ne_zero_of_is_unit hD) hΘ
      (fun j => mul_mul_cancel_of_mul_eq_one hTSq _) (mul_mul_cancel_of_mul_eq_one hTSq _)
  have hRightCoordEq : ∀ f b j, x (.inr (some (f, b, j))) =
      x (.inl (GridBoundary.exists_shift_large_norm_denominator f b)) * (dInv * evalCoeffPoly cc t Θ (𝒜.z f j)) := fun f b j => by
    linear_combination dInv * hz f b j - x (.inr (some (f, b, j))) * hTSq
  have hPullEval : ∀ i f b, ev (PrimeFieldClosure p) _ x (pull p _ n (gridBlockIndex b f) (R' i f)) =
      frobeniusMap p n S (x (.inl (GridBoundary.exists_shift_large_norm_denominator f b))) ^ (n * k) *
        ev (PrimeFieldClosure p) _ (fun j => dInv * evalCoeffPoly cc t Θ (𝒜.z f j)) (R i f) := fun i f b => by
    rw [(hWeightPreserved _ (grid_block_index_injective b f)).2.2.1 S x]
    exact hR' i f S (x ∘ gridBlockIndex b f) _ (coeff_zero_ne_zero_of_is_unit (hUnitAux f b)) (fun j => hRightCoordEq f b j)
  have hd : frobeniusMap p n S dInv * frobeniusMap p n S (evaluationHom2 cc t 𝒜.D) = 1 := by
    rw [← map_mul, hTSq, map_one]
  have hPullEvalMul : ∀ i f b, ev (PrimeFieldClosure p) _ x (pull p _ n (gridBlockIndex b f) (R' i f)) *
      frobeniusMap p n S (evalCoeffPoly cc t Θ (𝒜.β f)) =
        frobeniusMap p n S (x (.inl (GridBoundary.exists_shift_large_norm_denominator f b))) ^ (n * k) *
          frobeniusMap p n S (evaluationHom2 cc t 𝒜.D) * ev (PrimeFieldClosure p) _ (fun l => t (.inl l)) (Q i) :=
      fun i f b => by
    rw [hPullEval, hQ i f, map_mul]
    linear_combination -(frobeniusMap p n S (x (.inl (GridBoundary.exists_shift_large_norm_denominator f b))) ^ (n * k) *
      frobeniusMap p n S (evalCoeffPoly cc t Θ (𝒜.β f)) *
      ev (PrimeFieldClosure p) _ (fun j => dInv * evalCoeffPoly cc t Θ (𝒜.z f j)) (R i f)) * hd
  have hL : ∀ i (j : Fin 4) b, (∑ f, frobeniusMap p n S (x (.inl (.inr (.inl (f, j))))) *
      ev (PrimeFieldClosure p) _ x (pull p _ n (gridBlockIndex b f) (R' i f))) *
        ∏ f, frobeniusMap p n S (evalCoeffPoly cc t Θ (𝒜.β f)) =
      frobeniusMap p n S (gridCofactorSum (n * k) (x ∘ Sum.inl) (evaluationHom2 cc t 𝒜.D)
          (fun f => evalCoeffPoly cc t Θ (𝒜.β f)) j b) *
        ev (PrimeFieldClosure p) _ (fun l => t (.inl l)) (Q i) := fun i j b => by
    simp only [gridCofactorSum, map_sum, map_mul, map_pow, map_prod, Finset.sum_mul,
      Function.comp_apply]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ f)]
    linear_combination (frobeniusMap p n S (x (.inl (.inr (.inl (f, j))))) *
      ∏ f' ∈ Finset.univ.erase f, frobeniusMap p n S (evalCoeffPoly cc t Θ (𝒜.β f'))) * hPullEvalMul i f b
  have hProductNeZero : ∏ f, frobeniusMap p n S (evalCoeffPoly cc t Θ (𝒜.β f)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun f _ => ((hB f).map (frobeniusMap p n S)).ne_zero
  have hMappedComponentEq := congrArg (frobeniusMap p n S) hComponentEq
  have hMappedBlockEq := congrArg (frobeniusMap p n S) auxiliaryBlockCompatibility
  simp only [map_mul, map_add, map_pow, map_prod] at hMappedComponentEq hMappedBlockEq
  have hSectionEval : ∀ i (j : Fin 4) b, ev (PrimeFieldClosure p) _ x (gridWeightedSum p _ n (ι := σ ⊕ ν) j b (R' i)) =
      ∑ f, frobeniusMap p n S (x (.inl (.inr (.inl (f, j))))) *
        ev (PrimeFieldClosure p) _ x (pull p _ n (gridBlockIndex b f) (R' i f)) := fun i j b => by
    simp only [gridWeightedSum, map_sum, map_mul, ev_coord_var_eq_frobenius_map hn]
  refine ⟨fun i => ?_, ?_⟩
  · rw [map_sub, map_mul, scaledGridSum, gridSumCombination, map_mul, map_add, map_mul, hSectionEval, hSectionEval,
      ev_coord_var_eq_frobenius_map hn, ev_coord_var_eq_frobenius_map hn, ev_coord_var_eq_frobenius_map hn]
    refine (mul_left_inj' hProductNeZero).1 ?_
    rw [zero_mul]
    linear_combination frobeniusMap p n S (x (.inl (.inr (.inr 1)))) * hL i 2 true -
      frobeniusMap p n S (x (.inl (.inr (.inr 0)))) * hL i 3 false -
      frobeniusMap p n S (x (.inl (.inr (.inr 0)))) * frobeniusMap p n S (x (.inr none)) * hL i 2 true +
      ev (PrimeFieldClosure p) _ (fun l => t (.inl l)) (Q i) * hMappedComponentEq
  ·
    have hSpecializeEval : ev (PrimeFieldClosure p) _ x (denominatorFrobeniusPower p _ n (β := HasTranscendenceBound ζ φ) (specialize c' den)) =
        frobeniusMap p n S (evaluationHom2 cS (x ∘ Sum.inl) den) := by
      rw [denominatorFrobeniusPower, map_pow, ev_eval_witt_polynomial_coeff_zero hn Sum.inl, eval_witt_polynomial_specialize]
      rfl
    have hAux := ev_frobenius_lift2 (K := PrimeFieldClosure p) hn (fun l => t (.inl l)) h
    have hEvalEq : ev (PrimeFieldClosure p) (fun _ : GridBoundary (σ ⊕ ν) φ ⊕ HasTranscendenceBound ζ φ => n) x
        (wittFrobeniusSubstitution p _ _ (rename (fun s => Sum.inl (GridBoundary.coordinate8 s)) (homogenizeToDegree8 e h))) =
        frobeniusMap p n S (x (.inl (.inl none))) ^ e * ∑ i, ev (PrimeFieldClosure p) _ (fun l => t (.inl l)) (A i) *
          ev (PrimeFieldClosure p) _ (fun l => t (.inl l)) (Q i) := by
      rw [ev_frobenius_lift2 hn, aeval_rename,
        aeval_homogenize_to_degree2 he _ (fun l => frobeniusMap p n S (t (.inl l))) (fun l => by
        change frobeniusMap p n S (x (.inl (.inl (some (.inl l))))) =
          frobeniusMap p n S (x (.inl (.inl none))) * frobeniusMap p n S (t (.inl l))
        rw [ht', map_mul])]
      rw [← hAux, hFrob, map_sum]
      simp only [map_mul]
      rfl
    have hAv : ∀ i, ev (PrimeFieldClosure p) _ x (pull p _ n Sum.inl (cofactorFrobeniusMulPull p _ n c' cof (A' i))) =
        frobeniusMap p n S (evaluationHom2 cS (x ∘ Sum.inl) cof) *
          (frobeniusMap p n S (x (.inl (.inl none))) ^ (n * k) *
            ev (PrimeFieldClosure p) _ (fun l => t (.inl l)) (A i)) := fun i => by
      rw [(hWeightPreserved _ Sum.inl_injective).2.2.1, cofactorFrobeniusMulPull, map_mul, map_pow,
        ev_eval_witt_polynomial_coeff_zero hn (fun a => a), (hWeightPreserved _ grid_boundary_coord_index_injective).2.2.1,
        eval_witt_polynomial_specialize,
        hA' i S ((x ∘ Sum.inl) ∘ GridBoundary.coordinate8) (fun l => t (.inl l)) (coeff_zero_ne_zero_of_is_unit hN)
          (fun l => ht' (.inl l))]
      rfl
    rw [map_sub, map_mul, hSpecializeEval, hEvalEq, map_sum]
    simp only [map_mul, hAv, scaledGridSum, ev_coord_var_eq_frobenius_map hn, hSectionEval]
    refine (mul_left_inj' hProductNeZero).1 ?_
    rw [zero_mul]
    have hs : (∑ i, frobeniusMap p n S (evaluationHom2 cS (x ∘ Sum.inl) cof) *
          (frobeniusMap p n S (x (.inl (.inl none))) ^ (n * k) *
          ev (PrimeFieldClosure p) _ (fun l => t (.inl l)) (A i)) * (frobeniusMap p n S (x (.inl (.inr (.inr 1)))) *
          ∑ f, frobeniusMap p n S (x (.inl (.inr (.inl (f, 2))))) *
            ev (PrimeFieldClosure p) _ x (pull p _ n (gridBlockIndex true f) (R' i f)))) *
          ∏ f, frobeniusMap p n S (evalCoeffPoly cc t Θ (𝒜.β f)) =
        frobeniusMap p n S (evaluationHom2 cS (x ∘ Sum.inl) cof) * frobeniusMap p n S (x (.inl (.inl none))) ^ (n * k) *
          frobeniusMap p n S (x (.inl (.inr (.inr 1)))) * frobeniusMap p n S (gridCofactorSum (n * k) (x ∘ Sum.inl)
            (evaluationHom2 cc t 𝒜.D) (fun f => evalCoeffPoly cc t Θ (𝒜.β f)) 2 true) *
          ∑ i, ev (PrimeFieldClosure p) _ (fun l => t (.inl l)) (A i) *
            ev (PrimeFieldClosure p) _ (fun l => t (.inl l)) (Q i) := by
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      linear_combination (frobeniusMap p n S (evaluationHom2 cS (x ∘ Sum.inl) cof) *
        frobeniusMap p n S (x (.inl (.inl none))) ^ (n * k) * ev (PrimeFieldClosure p) _ (fun l => t (.inl l)) (A i) *
        frobeniusMap p n S (x (.inl (.inr (.inr 1))))) * hL i 2 true
    linear_combination (∑ i, ev (PrimeFieldClosure p) _ (fun l => t (.inl l)) (A i) *
      ev (PrimeFieldClosure p) _ (fun l => t (.inl l)) (Q i)) * hMappedBlockEq - hs

private theorem lift_bound_mul_add {G G' : ℕ → ℕ} (hG : Lift G G') {n k g : ℕ} (hn : n ≤ g)
    (hk : k ≤ g) : n * k + 2 + g ≤ G' g := by
  have auxiliaryBlockCompatibility : id ≤ G := fun b => calc
    b ≤ 2 ^ b := Nat.lt_two_pow_self.le
    _ ≤ (b + 2) ^ (b + 2) := (Nat.pow_le_pow_left (by omega) b).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
    _ ≤ G b := hG.1.2 b
  calc n * k + 2 + g ≤ (g + 2) ^ 2 := by nlinarith [Nat.mul_le_mul hn hk]
    _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G g := hG.1.2 g
    _ ≤ G^[98] (G g) := Function.id_le_iterate_of_id_le auxiliaryBlockCompatibility 98 (G g)
    _ ≤ G' g := by rw [← Function.iterate_succ_apply]; exact hG.2 g

open Classical in
theorem specialization_step_holds : specializationToDegreeOneMembership := by
  intro jump_iterate_property G G' hG bound γ σ ν ζ φ _ _ _ _ 𝒜 n k e g den cof num hn hW hP hg _ _ hKappaBound _
    p _ c' c hc m Q A R h h0 he hFrob hA4 τ s s' hs hτ k'' hk''
  have hBoundApply := (bound (Option γ) (GridBoundary (σ ⊕ ν) φ) cof g hKappaBound).1
  have hk : ((n * k + 2 + g : ℕ) : ℝ) ≤ k'' := by
    exact_mod_cast (lift_bound_mul_add hG (by omega) (by omega)).trans hk''
  obtain ⟨-, -, -, hWeightPreserved, hEvalFamily⟩ := jump_iterate_property p (PrimeFieldClosure p) n
  choose R' hR' using fun i f => hEvalFamily k (R i f) hn ((hA4 i).2 f).1
  choose A' hA' using fun i => hEvalFamily k (A i) hn (hA4 i).1
  have key := periodRepresentation_evaluated_relations hn hW hP hc he hFrob (fun i f => ((hA4 i).2 f).2) hWeightPreserved
    (fun i f => (hR' i f).2.2) (fun i => (hA' i).2.2)
  simp only [Nat.cast_add, Nat.cast_ofNat] at hk
  have hGNonneg : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have hnk : (0 : ℝ) ≤ ((n * k : ℕ) : ℝ) := Nat.cast_nonneg _
  have hPullMem : ∀ i f b, pull p _ n (gridBlockIndex (ι := σ ⊕ ν) b f) (R' i f) ∈
      weightAtMost p (fun _ => n) (PrimeFieldClosure p) 1 ((n * k : ℕ) : ℝ) := fun i f b =>
    (hWeightPreserved _ (grid_block_index_injective b f)).1 1 _ _ (by
      rw [Pi.one_comp]; exact WeightBounds.exactWeight_implies_upper_bound (hR' i f).1)
  have hSectionMem : ∀ i j b, gridWeightedSum p (PrimeFieldClosure p) n (ι := σ ⊕ ν) j b (R' i) ∈
      weightAtMost p (fun _ => n) (PrimeFieldClosure p) 1 (1 + ((n * k : ℕ) : ℝ)) := fun i j b =>
    Submodule.sum_mem _ fun f _ => mul_mem_weightAtMost (coord_var_mem_weight_at_most_one2 hn _) (hPullMem i f b)
  have hTruePullMem : ∀ i f, pull p _ n (gridBlockIndex (ι := σ ⊕ ν) true f) (R' i f) ∈
      weightAtMost p (fun _ => n) (PrimeFieldClosure p) τ (s * ((n * k : ℕ) : ℝ)) := fun i f =>
    (hWeightPreserved _ (grid_block_index_injective true f)).1 τ _ _ (mem_weight_at_most_of_exact_weight3 (fun o => by
      cases o with
      | none => exact (hτ f).1
      | some j => exact (hτ f).2.2 j) (hR' i f).1)
  refine ⟨m, fun i => scaledGridSum p _ n (R' i), fun i => gridSumCombination p _ n (R' i),
    fun i => cofactorFrobeniusMulPull p _ n c' cof (A' i), homogenizeToDegree8 e h, fun i => ⟨?_, ?_, ?_, ?_, ?_⟩,
    homogenize_to_degree_ne_zero he h0, homogenize_to_degree_is_homogeneous2 he,
    jet_relation_of_vanishes_on_graph fun S _ _ _ x h0 hrel => (key S x h0 hrel).2⟩
  ·
    refine mem_weight_at_most_of_le15 (mul_mem_weightAtMost (coord_var_mem_weight_at_most hn τ _) (Submodule.sum_mem _ fun f _ =>
      mul_mem_weightAtMost (mem_weight_at_most_of_le15 (coord_var_mem_weight_at_most hn τ _) (hτ f).2.1) (hTruePullMem i f))) (le_of_eq ?_)
    ring
  · exact mem_weight_at_most_of_le15 (mul_mem_weightAtMost (coord_var_mem_weight_at_most_one2 hn _) (hSectionMem i 2 true)) (by linarith)
  · exact add_mem (mem_weight_at_most_of_le15 (hSectionMem i 3 false) (by linarith))
      (mem_weight_at_most_of_le15 (mul_mem_weightAtMost (coord_var_mem_weight_at_most_one2 hn _) (hSectionMem i 2 true)) (by linarith))
  · refine mem_weight_at_most_of_le15 (mul_mem_weightAtMost (eval_witt_coeff_zero_pow_mem_weight_at_most hn _)
      ((hWeightPreserved _ grid_boundary_coord_index_injective).1 1 _ _ (by
        rw [Pi.one_comp]; exact WeightBounds.exactWeight_implies_upper_bound (hA' i).1))) ?_
    have : ((specialize c' cof).totalDegree : ℝ) ≤ g := by
      exact_mod_cast hBoundApply (WittVector p (PrimeFieldClosure p)) c'
    linarith
  · exact jet_relation_of_vanishes_on_graph fun S _ _ _ x h0 hrel => (key S x h0 hrel).1 i

end ArithmeticCore.V.Vojta.TransferCertificate
