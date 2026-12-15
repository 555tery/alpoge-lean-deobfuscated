/- Reading edition
Classifies the cones of nonconstant solutions to ∑ aᵢᴺ = 0 over curves of genus at most
one, using permutation invariance and excluding solutions with a vanishing coordinate.
-/

import P.Arithmetic.E.ExceptionalQuadrupleFiniteness
import P.Arithmetic.P.PlaneOcticReductionStatements

noncomputable section

namespace ArithmeticCore.PlaneOctic2

open NumberField IsDedekindDomain Height Module ArithmeticCore.DiophantineExamples
    ArithmeticCore.DiophantineExamples.Field ArithmeticCore.PadicCubicGrowth ArithmeticCore.GaussNorm

namespace cone_classification

section Basic
variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem fin4_forall {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i, P i := by
  intro i; fin_cases i <;> assumption

theorem isAlgebraic_of_pow_eq {t : L} {N : ℕ} (hN : 0 < N) (c : k) (h : t ^ N = algebraMap k L c) :
    IsAlgebraic k t :=
  IsAlgebraic.of_pow hN (h ▸ isAlgebraic_algebraMap c)

theorem isAlgebraic_mul_const (c : k) {x : L} (h : IsAlgebraic k x) :
    IsAlgebraic k (algebraMap k L c * x) :=
  isAlgebraic_iff_isIntegral.mpr (isIntegral_algebraMap.mul (isAlgebraic_iff_isIntegral.mp h))

theorem not_nonconstant_of_pow_ratio {a : Fin 4 → L} {N : ℕ} (hN : 0 < N) (w : L)
    (h : ∀ i, ∃ c : k, a i ^ N = algebraMap k L c * w) : ¬ HasTranscendentalRatio k a := by
  rintro ⟨i, j, hij⟩
  apply hij
  by_cases hj : a j = 0
  · rw [hj, div_zero]; exact isAlgebraic_zero
  obtain ⟨ci, hi⟩ := h i
  obtain ⟨powAct, hcj⟩ := h j
  have hNonzero : algebraMap k L powAct * w ≠ 0 := hcj ▸ pow_ne_zero N hj
  have hw : w ≠ 0 := right_ne_zero_of_mul hNonzero
  refine isAlgebraic_of_pow_eq hN (ci / powAct) ?_
  rw [div_pow, hi, hcj, map_div₀, mul_div_mul_right _ _ hw]

theorem nonconstant_of_scaled_perm {a b : Fin 4 → L}
    (h : ∀ i, ∃ (i' : Fin 4) (κ : k), a i = algebraMap k L κ * b i') (ha : HasTranscendentalRatio k a) :
    HasTranscendentalRatio k b := by
  obtain ⟨i, j, hij⟩ := ha
  obtain ⟨i', hInj12, hi⟩ := h i
  obtain ⟨j', hjMem6, hj⟩ := h j
  refine ⟨i', j', fun hb => hij ?_⟩
  rw [hi, hj, mul_div_mul_comm, ← map_div₀]
  exact isAlgebraic_mul_const _ hb

theorem nonconstant_comp_perm {a : Fin 4 → L} (σ : Equiv.Perm (Fin 4)) (ha : HasTranscendentalRatio k a) :
    HasTranscendentalRatio k (a ∘ σ) := by
  obtain ⟨i, j, hij⟩ := ha
  exact ⟨σ.symm i, σ.symm j, by simpa using hij⟩

theorem cone_comp_perm (a : Fin 4 → L) (σ : Equiv.Perm (Fin 4)) (x : Fin 4 → k) :
    x ∈ homogeneousVanishingLocus k a ↔ x ∘ σ ∈ homogeneousVanishingLocus k (a ∘ σ) := by
  unfold homogeneousVanishingLocus
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hx n G hG hAux7
    have h1 := hx n (MvPolynomial.rename σ G) hG.rename_isHomogeneous
      (by rw [MvPolynomial.aeval_rename]; exact hAux7)
    rwa [MvPolynomial.eval_rename] at h1
  · intro hx n G hG hAux7
    have hFactorEq2 : (a ∘ σ) ∘ σ.symm = a := by funext i; simp
    have ex : (x ∘ σ) ∘ σ.symm = x := by funext i; simp
    have h1 := hx n (MvPolynomial.rename σ.symm G) hG.rename_isHomogeneous (by
      rw [MvPolynomial.aeval_rename, hFactorEq2]; exact hAux7)
    rwa [MvPolynomial.eval_rename, ex] at h1

theorem quartic_form_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (u : Fin 4 → R) :
    planeOcticForm (f ∘ u) = f (planeOcticForm u) := by
  simp only [planeOcticForm, octicAuxiliaryPolynomial, Function.comp_apply, map_sub, map_mul, map_add, map_pow, map_ofNat]

end Basic

theorem no_solution_with_zero_coord (hP : LowGenusPowerOctic) (hMulLe33 : OcticExponentAndRatioRigidity) {k L :
    Type} [Field k] [CharZero k]
    [IsAlgClosed k] [Field L] [Algebra k L] {N : ℕ} (hN : 7 ≤ N) (a : Fin 4 → L)
    (hc : IsCurveFunctionField k L) (hg : genus2 k L ≤ 1) (hm : HasTranscendentalRatio k a) (hs : ∑ i, a i ^ N = 0)
    (h0 : a 0 = 0) : False := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  have hNBound : 0 < N := by omega
  have hz : (0 : L) ^ N = 0 := zero_pow hNBound.ne'
  rw [Fin.sum_univ_four, h0, hz, zero_add] at hs
  have K : ∀ (w : L) (c1 c2 finiteness_branch_of_auxiliary_results : k), a 1 ^ N = algebraMap k L c1 * w →
      a 2 ^ N = algebraMap k L c2 * w → a 3 ^ N = algebraMap k L finiteness_branch_of_auxiliary_results * w → False :=
    fun w c1 c2 finiteness_branch_of_auxiliary_results e1 e2 e3 => not_nonconstant_of_pow_ratio hNBound w
      (fin4_forall ⟨0, by simp [h0, hz]⟩ ⟨c1, e1⟩ ⟨c2, e2⟩ ⟨finiteness_branch_of_auxiliary_results, e3⟩) hm
  by_cases h1 : a 1 = 0
  · exact K (a 2 ^ N) 0 1 (-1) (by simp [h1, hz]) (by simp)
      (by simp only [map_neg, map_one]; rw [h1, hz] at hs; linear_combination hs)
  by_cases h2 : a 2 = 0
  · exact K (a 1 ^ N) 1 0 (-1) (by simp) (by simp [h2, hz])
      (by simp only [map_neg, map_one]; rw [h2, hz] at hs; linear_combination hs)
  by_cases h3 : a 3 = 0
  · exact K (a 1 ^ N) 1 (-1) 0 (by simp)
      (by simp only [map_neg, map_one]; rw [h3, hz] at hs; linear_combination hs)
      (by simp [h3, hz])
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (2 : k) hNBound
  obtain ⟨σ, hσ⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : k) hNBound
  have hRhoPos : ρ ≠ 0 := by rintro rfl; simp [zero_pow hNBound.ne'] at hρ
  obtain ⟨b, hb⟩ : ∃ b : Fin 4 → L,
      b = ![algebraMap k L ρ * a 1, algebraMap k L σ * a 1, a 2, a 3] := ⟨_, rfl⟩
  have prodB : b 0 = algebraMap k L ρ * a 1 := by simp [hb]
  have b1 : b 1 = algebraMap k L σ * a 1 := by simp [hb]
  have b2 : b 2 = a 2 := by simp [hb]
  have first_index_card_le_two_pow_T : b 3 = a 3 := by simp [hb]
  have e0 : b 0 ^ N = 2 * a 1 ^ N := by rw [prodB, mul_pow, ← map_pow, hρ, map_ofNat]
  have e1 : b 1 ^ N = -a 1 ^ N := by rw [b1, mul_pow, ← map_pow, hσ, map_neg, map_one]; ring
  have p1 : a 1 ^ N ≠ 0 := pow_ne_zero _ h1
  have K' : ∀ c2 finiteness_branch_of_auxiliary_results : k, a 2 ^ N = algebraMap k L c2 * a 1 ^ N →
      a 3 ^ N = algebraMap k L finiteness_branch_of_auxiliary_results * a 1 ^ N → False :=
    fun c2 finiteness_branch_of_auxiliary_results e2 e3 => K (a 1 ^ N) 1 c2 finiteness_branch_of_auxiliary_results (by simp) e2 e3
  have hmb : HasTranscendentalRatio k b := by
    refine nonconstant_of_scaled_perm (a := a) (fin4_forall ⟨0, 0, by simp [h0]⟩ ⟨0, ρ⁻¹, ?_⟩
      ⟨2, 1, by simp [b2]⟩ ⟨3, 1, by simp [first_index_card_le_two_pow_T]⟩) hm
    rw [prodB, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hRhoPos, map_one, one_mul]
  have lt : ∀ i j : Fin 4, i < j → b i ^ N + b j ^ N ≠ 0 := by
    intro i j hij hc
    fin_cases i <;> fin_cases j <;> simp at hij <;> simp only [Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, e0, e1, b2, first_index_card_le_two_pow_T] at hc
    · exact p1 (by linear_combination hc)
    · exact K' (-2) 1 (by simp only [map_neg, map_ofNat]; linear_combination hc)
        (by simp only [map_one]; linear_combination hs - hc)
    · exact K' 1 (-2) (by simp only [map_one]; linear_combination hs - hc)
        (by simp only [map_neg, map_ofNat]; linear_combination hc)
    · exact K' 1 (-2) (by simp only [map_one]; linear_combination hc)
        (by simp only [map_neg, map_ofNat]; linear_combination hs - hc)
    · exact K' (-2) 1 (by simp only [map_neg, map_ofNat]; linear_combination hs - hc)
        (by simp only [map_one]; linear_combination hc)
    · exact p1 (by linear_combination hs - hc)
  have hpr : NondegenerateZeroSum fun i => b i ^ N := by
    refine ⟨?_, fun i => pow_ne_zero _ ?_, fun i j hij => ?_⟩
    · simp only [Fin.sum_univ_four, e0, e1, b2, first_index_card_le_two_pow_T]; linear_combination hs
    · refine fin4_forall (P := fun i => b i ≠ 0) ?_ ?_ ?_ ?_ i
      · rw [prodB]; exact mul_ne_zero ((algebraMap k L).injective.ne hRhoPos |>.trans_eq (map_zero _))
          h1
      · rw [b1]; refine mul_ne_zero ?_ h1
        rw [ne_eq, map_eq_zero]; rintro rfl; simp [zero_pow hNBound.ne'] at hσ
      · rwa [b2]
      · rwa [first_index_card_le_two_pow_T]
    · rcases lt_or_gt_of_ne hij with h | h
      · exact lt i j h
      · rw [add_comm]; exact lt j i h
  have hPEq11 := hP k L N b hN hc hg hmb hpr
  have hStepError := (hMulLe33 k L N b hN hc hg hmb hpr.1 hPEq11).2 0 1 (by decide)
  apply hStepError
  rw [prodB, b1, mul_div_mul_right _ _ h1, ← map_div₀]
  exact isAlgebraic_algebraMap _


theorem exists_smul_of_pow_add_pow_eq_zero {k L : Type} [Field k] [Field L] [Algebra k L] (hc : IsCurveFunctionField k L) {N : ℕ}
    (hN : 0 < N) {u v : L} (hWitness : v ≠ 0) (h : u ^ N + v ^ N = 0) :
    ∃ ζ : k, ζ ^ N = -1 ∧ u = ζ • v := by
  have ht : (u / v) ^ N = algebraMap k L (-1) := by
    rw [div_pow, map_neg, map_one, div_eq_iff (pow_ne_zero _ hWitness)]; linear_combination h
  obtain ⟨ζ, hζ⟩ := hc.2 _ (isAlgebraic_of_pow_eq hN (-1) ht)
  refine ⟨ζ, (algebraMap k L).injective ?_, ?_⟩
  · rw [map_pow, hζ, ht]
  · rw [Algebra.smul_def, hζ, div_mul_cancel₀ _ hWitness]

theorem perm_table_values : (∀ j, swapOneSucc j 0 = 0) ∧ swapOneSucc 0 1 = 1 ∧ swapOneSucc 1 1 = 2 ∧
    swapOneSucc 2 1 = 3 := by
  decide

theorem sub2 (hP : LowGenusPowerOctic) (hMulLe33 : OcticExponentAndRatioRigidity) (hBoundAux12 :
    OcticImpliesEighthPowerWitness) (hGSize : OcticQuadricsAfterPermutation)
    (hL4 : LineConeEquality) (hQCAux : QuadricConeEquality) {k L : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Field L] [Algebra k L] {N : ℕ} (hN : 7 ≤ N) (a : Fin 4 → L) (hc : IsCurveFunctionField k L)
    (hg : genus2 k L ≤ 1) (hm : HasTranscendentalRatio k a) (hs : ∑ i, a i ^ N = 0) :
    homogeneousVanishingLocus k a ∈ (if N = 8 then pairedPowerCones k N ∪ octicQuadricCones k else pairedPowerCones k N) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  have hNBound : 0 < N := by omega
  have hnz : ∀ i, a i ≠ 0 := by
    intro m hm0
    exact no_solution_with_zero_coord hP hMulLe33 hN (a ∘ Equiv.swap 0 m) hc hg (nonconstant_comp_perm _ hm)
      ((Equiv.sum_comp (Equiv.swap 0 m) (fun i => a i ^ N)).trans hs) (by simp [hm0])
  have line : ∀ j : Fin 3, (a ∘ swapOneSucc j) 0 ^ N + (a ∘ swapOneSucc j) 1 ^ N = 0 →
      homogeneousVanishingLocus k a ∈ pairedPowerCones k N := by
    intro j hPair2
    have hsj : ∑ i, (a ∘ swapOneSucc j) i ^ N = 0 :=
      (Equiv.sum_comp (swapOneSucc j) (fun i => a i ^ N)).trans hs
    rw [Fin.sum_univ_four] at hsj
    obtain ⟨ζ, hζ, e0⟩ := exists_smul_of_pow_add_pow_eq_zero hc hNBound (hnz _) hPair2
    have h23 : (a ∘ swapOneSucc j) 2 ^ N + (a ∘ swapOneSucc j) 3 ^ N = 0 := by
      linear_combination hsj - hPair2
    obtain ⟨η, hη, e2⟩ := exists_smul_of_pow_add_pow_eq_zero hc hNBound (hnz _) h23
    have hcone := hL4 k L ζ η (a ∘ swapOneSucc j) (nonconstant_comp_perm _ hm) ⟨e0, e2⟩
    exact ⟨j, ζ, η, hζ, hη, Set.ext fun x =>
      (cone_comp_perm a (swapOneSucc j) x).trans (Set.ext_iff.mp hcone (x ∘ swapOneSucc j))⟩
  by_cases hpr : NondegenerateZeroSum fun i => a i ^ N
  · have hPEq11 := hP k L N a hN hc hg hm hpr
    obtain ⟨rfl, -⟩ := hMulLe33 k L N a hN hc hg hm hs hPEq11
    have hY := hBoundAux12 (AlgebraicClosure L) (fun i => algebraMap L (AlgebraicClosure L) (a i ^ 8))
      (by have := congrArg (algebraMap L (AlgebraicClosure L)) hs; rwa [map_sum, map_zero] at this)
      (by
        obtain ⟨j, hj⟩ := hPEq11
        exact ⟨j, (quartic_form_map (algebraMap L (AlgebraicClosure L))
          ((fun i => a i ^ 8) ∘ swapOneSucc j)).trans (by rw [hj, map_zero])⟩)
    obtain ⟨j, δ, β, γ, hδ, hβ, hγ, hq⟩ := hGSize k L a hY
    have hcone := hQCAux k L δ β γ (a ∘ swapOneSucc j) hδ hβ hγ (nonconstant_comp_perm _ hm) hq
    simp only [↓reduceIte]
    exact Or.inr ⟨j, δ, β, γ, hδ, hβ, hγ, Set.ext fun x =>
      (cone_comp_perm a (swapOneSucc j) x).trans (Set.ext_iff.mp hcone (x ∘ swapOneSucc j))⟩
  · have key : ∃ j : Fin 3, (a ∘ swapOneSucc j) 0 ^ N + (a ∘ swapOneSucc j) 1 ^ N = 0 := by
      by_contra hNonzero
      rw [not_exists] at hNonzero
      obtain ⟨q0, hFirstProduct, hSecondProduct, hDeltaLe4⟩ := perm_table_values
      have hAtZero3 : a 0 ^ N + a 1 ^ N ≠ 0 := by simpa [q0, hFirstProduct] using hNonzero 0
      have f1 : a 0 ^ N + a 2 ^ N ≠ 0 := by simpa [q0, hSecondProduct] using hNonzero 1
      have f2 : a 0 ^ N + a 3 ^ N ≠ 0 := by simpa [q0, hDeltaLe4] using hNonzero 2
      have hsAux := hs
      rw [Fin.sum_univ_four] at hsAux
      refine hpr ⟨hs, fun i => pow_ne_zero _ (hnz i), fun i j hij hc => ?_⟩
      fin_cases i <;> fin_cases j <;> simp at hij <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hc <;>
        first
        | exact hAtZero3 (by linear_combination hc)
        | exact hAtZero3 (by linear_combination hsAux - hc)
        | exact f1 (by linear_combination hc)
        | exact f1 (by linear_combination hsAux - hc)
        | exact f2 (by linear_combination hc)
        | exact f2 (by linear_combination hsAux - hc)
    obtain ⟨j, hj⟩ := key
    split_ifs
    · exact Or.inl (line j hj)
    · exact line j hj

theorem permuted_cone_mem {k L : Type} [Field k] [Field L] [Algebra k L] {N : ℕ}
    (σ : Equiv.Perm (Fin 4)) (b : Fin 4 → L) (hc : IsCurveFunctionField k L) (hg : genus2 k L ≤ 1)
    (hm : HasTranscendentalRatio k b) (hs : ∑ i, b i ^ N = 0) (S : Set (Fin 4 → k)) (hS : homogeneousVanishingLocus k b = S) :
    {x | x ∘ σ ∈ S} ∈ lowGenusFermatCones k N := by
  have e : (b ∘ σ.symm) ∘ σ = b := by funext i; simp
  refine ⟨L, inferInstance, inferInstance, b ∘ σ.symm, hc, hg, nonconstant_comp_perm _ hm,
    (Equiv.sum_comp σ.symm (fun i => b i ^ N)).trans hs, ?_⟩
  ext x
  show x ∘ σ ∈ S ↔ x ∈ homogeneousVanishingLocus k (b ∘ σ.symm)
  rw [cone_comp_perm (b ∘ σ.symm) σ x, e, hS]

theorem lines_mem_family (hL4 : LineConeEquality) (hQCAux : QuadricConeEquality) (hQP : GenusOneQuadricRealization) {k : Type} [Field k]
    [CharZero k] [IsAlgClosed k] {N : ℕ} {C : Set (Fin 4 → k)}
    (hC : C ∈ (if N = 8 then pairedPowerCones k N ∪ octicQuadricCones k else pairedPowerCones k N)) : C ∈ lowGenusFermatCones k N := by
  obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq (-2 : k) (by norm_num : 0 < 2)
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq (4 : k) (by norm_num : 0 < 8)
  obtain ⟨L, _, _, b, hc, hg, hm, -, -⟩ := hQP k δ β β hδ hβ hβ
  have hSAux : C ∈ pairedPowerCones k N → C ∈ lowGenusFermatCones k N := by
    rintro ⟨j, ζ, η, hζ, hη, rfl⟩
    obtain ⟨i, i', ht⟩ := hm
    obtain ⟨y, hy⟩ : ∃ y : Fin 4 → L,
        y = ![ζ • (b i / b i'), b i / b i', η • (1 : L), 1] := ⟨_, rfl⟩
    have hMeanBound : HasTranscendentalRatio k y := ⟨1, 3, by simpa [hy] using ht⟩
    have hsy : ∑ i, y i ^ N = 0 := by
      simp [hy, Fin.sum_univ_four, smul_pow, hζ, hη]
    have hcone := hL4 k L ζ η y hMeanBound (by simp [HasPairedRatios, hy])
    exact permuted_cone_mem (swapOneSucc j) y hc hg.le hMeanBound hsy _ hcone
  split_ifs at hC with hMulLe33
  · subst hMulLe33
    rcases hC with hC | ⟨j, δ', β', γ', hDeltaPos, hβ', hγ', rfl⟩
    · exact hSAux hC
    · obtain ⟨L', _, _, b', hc', hg', hm', hq', hs'⟩ := hQP k δ' β' γ' hDeltaPos hβ' hγ'
      exact permuted_cone_mem (swapOneSucc j) b' hc' hg'.le hm' hs' _
        (hQCAux k L' δ' β' γ' b' hDeltaPos hβ' hγ' hm' hq')
  · exact hSAux hC

end cone_classification

theorem cone_classification : FermatClassificationReduction := by
  intro hP hMulLe33 hBoundAux12 hGSize hL4 hQCAux hQP k _ _ _ N hN
  ext C
  constructor
  · rintro ⟨L, _, _, a, hc, hg, hm, hs, rfl⟩
    exact cone_classification.sub2 hP hMulLe33 hBoundAux12 hGSize hL4 hQCAux hN a hc hg hm hs
  · exact cone_classification.lines_mem_family hL4 hQCAux hQP

end ArithmeticCore.PlaneOctic2
