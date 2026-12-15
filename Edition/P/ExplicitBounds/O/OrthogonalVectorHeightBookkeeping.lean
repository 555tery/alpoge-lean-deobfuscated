/- Reading edition
Bounds the height of a vector orthogonal to independent columns through a matrix house
bound, together with sum identities for updated exponent vectors used in an inductive
height argument.
-/

import P.ExplicitBounds.I.IntegerPlaceBoundsAndInversion
section

noncomputable section
namespace ArithBounds.SubspaceTheorem2
open ArithmeticCore ArithmeticCore.Roth2 ArithmeticCore.Roth2.Subspace2
open _root_.NumberField

variable {F : Type} [Field F] [NumberField F]

private theorem relativeLogHeight_eq_mulHeight {n : ℕ} (x : Fin n → F) (hx : x ≠ 0) :
    relativeMultiplicativeHeight x = Height.mulHeight x := by
  rw [NumberField.mulHeight_eq hx]
  rfl

theorem orthogonal_vector_height_le_log_bound {q N : ℕ} (hN : 2 ≤ N) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F))
    (hB : ∀ f, (B f).det ≠ 0) (y : Fin (N - 1) → Fin N → 𝓞 F)
    (hy : LinearIndependent F (fun b i => ((y b i : 𝓞 F) : F))) (f : Fin q) (i : Fin N)
    (hfi : ∀ b, blockMatrixRow B f i (fun j => ((y b j : 𝓞 F) : F)) = 0) (ξ : Fin N → F) (hξ : ξ ≠ 0)
    (hOrth8 : ∀ b, ξ ⬝ᵥ (fun i => ((y b i : 𝓞 F) : F)) = 0) : absoluteLogProjectiveHeight ξ ≤ Real.log (matrixFamilyHouse B) := by
  classical
  haveI : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hNormOne3 := one_le_matrixHouseBound B
  let r : Fin N → F := fun j => ((B f i j : 𝓞 F) : F)
  have hr0 : r ≠ 0 := by
    intro h
    apply hB f
    refine Matrix.det_eq_zero_of_row_eq_zero i fun j => ?_
    have h' := congrFun h j
    simpa [r] using h'
  let Y : Matrix (Fin (N - 1)) (Fin N) F := Matrix.of fun b j => ((y b j : 𝓞 F) : F)
  have hSpanFinrankEq : Module.finrank F (Submodule.span F (Set.range fun b i => ((y b i : 𝓞 F) : F))) =
      N - 1 := by
    rw [finrank_span_eq_card hy, Fintype.card_fin]
  have hrank : Module.finrank F (LinearMap.range Y.mulVecLin) = N - 1 := by
    show Y.rank = N - 1
    rw [Matrix.rank_eq_finrank_span_row]
    exact hSpanFinrankEq
  have hKerFinrankOne : Module.finrank F (LinearMap.ker Y.mulVecLin) = 1 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker Y.mulVecLin
    rw [hrank, Module.finrank_fin_fun] at h1
    omega
  have hmem : ∀ z : Fin N → F, (∀ b, z ⬝ᵥ (fun i => ((y b i : 𝓞 F) : F)) = 0) →
      z ∈ LinearMap.ker Y.mulVecLin := by
    intro z hz
    rw [LinearMap.mem_ker]
    funext b
    show (fun j => Y b j) ⬝ᵥ z = 0
    rw [dotProduct_comm]
    exact hz b
  have hrmem : r ∈ LinearMap.ker Y.mulVecLin := hmem r fun b => hfi b
  obtain ⟨s, hs⟩ := (finrank_eq_one_iff_of_nonzero' (⟨r, hrmem⟩ : LinearMap.ker Y.mulVecLin)
    (fun h => hr0 (by simpa using congrArg Subtype.val h))).1 hKerFinrankOne ⟨ξ, hmem ξ hOrth8⟩
  have hXiEqSmul : ξ = s • r := by simpa using (congrArg Subtype.val hs).symm
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact hξ (by simpa using hXiEqSmul)
  have hFinrankCastPos : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hInfiniteNormLe : ∀ w : InfinitePlace F, infiniteNorm2 w r ≤ matrixFamilyHouse B := fun w =>
    ciSup_le fun j => (infinite_place_le_house3 w _).trans (house_entry_le_matrixHouseBound B f i j)
  have hInfiniteNormNonneg : ∀ w : InfinitePlace F, 0 ≤ infiniteNorm2 w r := fun w =>
    le_ciSup_of_le (Set.finite_range _).bddAbove ⟨0, by omega⟩ (AbsoluteValue.nonneg w.1 _)
  have hFiniteNormLeOne : ∀ v : FinitePlace F, finiteNorm2 v r ≤ 1 := fun v =>
    ciSup_le fun j => finite_place_integer_le_one v (B f i j)
  have hFiniteNormNonneg : ∀ v : FinitePlace F, 0 ≤ finiteNorm2 v r := fun v =>
    le_ciSup_of_le (Set.finite_range _).bddAbove ⟨0, by omega⟩ (apply_nonneg _ _)
  have hinf : ∏ w : InfinitePlace F, infiniteNorm2 w r ^ w.mult ≤ matrixFamilyHouse B ^ Module.finrank ℚ F := by
    calc ∏ w : InfinitePlace F, infiniteNorm2 w r ^ w.mult ≤ ∏ w : InfinitePlace F, matrixFamilyHouse B ^ w.mult :=
          Finset.prod_le_prod₀ (fun w _ => pow_nonneg (hInfiniteNormNonneg w) _)
            (fun w _ => pow_le_pow_left₀ (hInfiniteNormNonneg w) (hInfiniteNormLe w) _)
      _ = matrixFamilyHouse B ^ Module.finrank ℚ F := by
          rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  have hrel : relativeMultiplicativeHeight r ≤ matrixFamilyHouse B ^ Module.finrank ℚ F := by
    unfold relativeMultiplicativeHeight
    calc (∏ w : InfinitePlace F, infiniteNorm2 w r ^ w.mult) * ∏ᶠ v : FinitePlace F, finiteNorm2 v r
        ≤ matrixFamilyHouse B ^ Module.finrank ℚ F * 1 :=
          mul_le_mul hinf (finprod_le_one_of_nonneg hFiniteNormNonneg hFiniteNormLeOne)
            (finprod_nonneg fun v => hFiniteNormNonneg v) (pow_nonneg (by linarith) _)
      _ = matrixFamilyHouse B ^ Module.finrank ℚ F := mul_one _
  have hpos : 0 < relativeMultiplicativeHeight r := by
    rw [relativeLogHeight_eq_mulHeight r hr0]
    exact Height.mulHeight_pos r
  rw [hXiEqSmul]
  unfold absoluteLogProjectiveHeight
  rw [relativeLogHeight_eq_mulHeight _ (smul_ne_zero hs0 hr0), Height.mulHeight_smul_eq_mulHeight _
      hs0,
    ← relativeLogHeight_eq_mulHeight r hr0, div_le_iff₀ hFinrankCastPos]
  calc Real.log (relativeMultiplicativeHeight r) ≤ Real.log (matrixFamilyHouse B ^ Module.finrank ℚ F) := Real.log_le_log hpos hrel
    _ = Real.log (matrixFamilyHouse B) * Module.finrank ℚ F := by rw [Real.log_pow]; ring

theorem sum_update_exponent_swap {ι κ M : Type*} [DecidableEq ι] [Fintype κ] [AddCommMonoid M]
    (s : Finset ι) (G : ι → ℕ → M) (a : ι → κ → ℕ) {v : ι} (hWitness : v ∈ s) (r : κ → ℕ) :
    ∑ x ∈ s, G x (∑ j, Function.update a v r x j) + G v (∑ j, a v j) =
      ∑ x ∈ s, G x (∑ j, a x j) + G v (∑ j, r j) := by
  have h1 := Finset.add_sum_erase s (fun x => G x (∑ j, Function.update a v r x j)) hWitness
  have h2 := Finset.add_sum_erase s (fun x => G x (∑ j, a x j)) hWitness
  have h3 : ∑ x ∈ s.erase v, G x (∑ j, Function.update a v r x j) =
      ∑ x ∈ s.erase v, G x (∑ j, a x j) :=
    Finset.sum_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  simp only [Function.update_self] at h1
  rw [← h1, h3, ← h2]
  abel

theorem sum_update_pred_add_one {κ : Type*} [DecidableEq κ] [Fintype κ] (e : κ → ℕ) {i : κ}
    (hi : e i ≠ 0) : ∑ j, Function.update e i (e i - 1) j + 1 = ∑ j, e j := by
  have h1 := Finset.add_sum_erase Finset.univ (Function.update e i (e i - 1)) (Finset.mem_univ i)
  have h2 := Finset.add_sum_erase Finset.univ e (Finset.mem_univ i)
  have h3 : ∑ x ∈ Finset.univ.erase i, Function.update e i (e i - 1) x =
      ∑ x ∈ Finset.univ.erase i, e x :=
    Finset.sum_congr rfl fun x hx => Function.update_of_ne (Finset.ne_of_mem_erase hx) _ _
  rw [Function.update_self] at h1
  omega

theorem subspace_height_step : NormalHeightFromBoundedWeights := by
  classical
  intro rankBound hR N q d t u hN K _ _ hd B hB T infiniteForms finiteForms y hy c a J hc1 hw hWitness hvol hBound ξ hξ hOrth8
  have hOneLeD2 : 1 ≤ d := by rw [← hd]; exact Module.finrank_pos
  have hOneLeDCast : (1 : ℝ) ≤ d := by exact_mod_cast hOneLeD2
  have hTwoLeNCast : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNormOne3 := one_le_matrixHouseBound B
  have hℓ : 0 ≤ Real.log (matrixFamilyHouse B) := Real.log_nonneg hNormOne3
  have hdisc : 0 ≤ Real.log |(discr K : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero K))
  have hOneAddLogLe : 1 + Real.log (matrixFamilyHouse B) ≤ matrixDiscriminantHeight B := by unfold matrixDiscriminantHeight; linarith
  have hCombinedBound : ((rankBound N q d t u : ℝ) + ((u : ℝ) + 1) + 6 * (d : ℝ) ^ 2 * (N : ℝ) ^
      2) * matrixDiscriminantHeight B ≤ J := by
    have h := hBound
    simp only [importedKappa30] at h
    push_cast at h
    linarith
  have hRankBoundNonneg : (0 : ℝ) ≤ rankBound N q d t u := Nat.cast_nonneg _
  have hHeightFactorNonneg : 0 ≤ matrixDiscriminantHeight B := by linarith
  have hUFactorLeJ : ((u : ℝ) + 1) * matrixDiscriminantHeight B ≤ J := by
    nlinarith [mul_nonneg hRankBoundNonneg hHeightFactorNonneg, mul_nonneg (by
        positivity : (0 : ℝ) ≤ 6 * (d : ℝ) ^ 2 * (N : ℝ) ^ 2) hHeightFactorNonneg]
  have hDegreeFactorLeJ : 6 * (d : ℝ) ^ 2 * (N : ℝ) ^ 2 * matrixDiscriminantHeight B ≤ J := by
    nlinarith [mul_nonneg hRankBoundNonneg hHeightFactorNonneg, mul_nonneg (by positivity : (0 : ℝ) ≤ (u : ℝ) + 1) hHeightFactorNonneg]
  have hRankFactorLeJ : (rankBound N q d t u : ℝ) * matrixDiscriminantHeight B ≤ J := by
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 6 * (d : ℝ) ^ 2 * (N : ℝ) ^ 2) hHeightFactorNonneg,
      mul_nonneg (by positivity : (0 : ℝ) ≤ (u : ℝ) + 1) hHeightFactorNonneg]
  have hu1 : (1 : ℝ) ≤ (u : ℝ) + 1 := by linarith [(Nat.cast_nonneg u : (0 : ℝ) ≤ u)]
  have hJPos : 0 < J := by
    nlinarith [mul_le_mul hu1 (by linarith : (1 : ℝ) ≤ matrixDiscriminantHeight B) zero_le_one (by linarith)]
  by_cases hExists9 : ∃ f i, ∀ b, blockMatrixRow B f i (fun j => ((y b j : 𝓞 K) : K)) = 0
  · obtain ⟨f, i, hfi⟩ := hExists9
    have key := orthogonal_vector_height_le_log_bound hN B hB y hy f i hfi ξ hξ hOrth8
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right key (by positivity : (0 : ℝ) ≤ (u : ℝ) + 1),
      mul_le_mul_of_nonneg_right (by linarith : Real.log (matrixFamilyHouse B) ≤ matrixDiscriminantHeight B)
        (by positivity : (0 : ℝ) ≤ (u : ℝ) + 1)]
  push_neg at hExists9
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = inverseGrowthConstant N d (matrixFamilyHouse B) := ⟨_, rfl⟩
  have hOneLeQ : 1 ≤ Q := hQ ▸ one_le_inverseGrowthConstant (by omega) d hNormOne3
  have hQPowLeExp : Q ^ d ≤ Real.exp J := by
    rw [hQ]
    refine (inverseGrowthConstant_pow_le_exp hN hOneLeD2 hNormOne3).trans (Real.exp_le_exp.2 ?_)
    linarith [mul_le_mul_of_nonneg_left hOneAddLogLe (by
        positivity : (0 : ℝ) ≤ 6 * (d : ℝ) ^ 2 * (N : ℝ) ^ 2)]
  have hconj : ∀ (w : InfinitePlace K) (g : Fin q) (i : Fin N) (b : Fin (N - 1)),
      w (blockMatrixRow B g i (fun j => ((y b j : 𝓞 K) : K))) ≤ Q * Real.exp J := by
    intro w g i b
    rw [hQ]
    exact place_row_le_of_row_bound B (infiniteForms w) (hB (infiniteForms w)) hd w _ (Real.exp_pos J).le
      (fun i' => (hw w i' b).trans (Real.exp_le_exp.2 (mul_le_of_le_one_left hJPos.le (hc1 w i'))))
      g i
  have hR1 : 1 ≤ Q * Real.exp J := one_le_mul_of_one_le_of_one_le hOneLeQ (Real.one_le_exp hJPos.le)
  have hProductPowLeExp : (Q * Real.exp J) ^ d ≤ Real.exp (((d : ℝ) + 1) * J) := by
    rw [mul_pow, ← Real.exp_nat_mul]
    calc Q ^ d * Real.exp (d * J) ≤ Real.exp J * Real.exp (d * J) :=
          mul_le_mul_of_nonneg_right hQPowLeExp (Real.exp_pos _).le
      _ = Real.exp (((d : ℝ) + 1) * J) := by rw [← Real.exp_add]; congr 1; ring
  have hCoeffLowerBound : ∀ w i, -(2 * (d : ℝ) * N) ≤ c w i := by
    intro w i
    by_contra hlt
    push_neg at hlt
    obtain ⟨b, hb⟩ := hExists9 (infiniteForms w) i
    obtain ⟨coord6, hxo⟩ := exists_integer_row_value B (infiniteForms w) i (y b)
    have hCoordNe3 : coord6 ≠ 0 := by
      rintro rfl
      exact hb (by rw [← hxo]; simp)
    have hc0 : c w i ≤ 0 := by
      have : (0 : ℝ) ≤ 2 * d * N := by positivity
      linarith
    have hcJNonpos : c w i * J ≤ 0 := by nlinarith
    have hwx : w (coord6 : K) ≤ Real.exp (c w i * J) := by rw [hxo]; exact hw w i b
    have hNormLeOne : w (coord6 : K) ≤ 1 := hwx.trans (Real.exp_le_one_iff.2 hcJNonpos)
    have h1 := one_le_place_mul_pow coord6 hCoordNe3 hd hR1 (fun w' => by
        rw [hxo]; exact hconj w' (infiniteForms w) i b)
      w hNormLeOne
    have h2 : (1 : ℝ) ≤ Real.exp (c w i * J + ((d : ℝ) + 1) * J) := by
      rw [Real.exp_add]
      exact h1.trans (mul_le_mul hwx hProductPowLeExp (pow_nonneg (by linarith) _) (Real.exp_pos _).le)
    have h3 : 0 ≤ c w i * J + ((d : ℝ) + 1) * J := Real.one_le_exp_iff.1 h2
    have hDAddOneLeTwoDN : (d : ℝ) + 1 ≤ 2 * d * N := by
      nlinarith [mul_le_mul_of_nonneg_left hTwoLeNCast (by linarith : (0 : ℝ) ≤ d)]
    nlinarith [mul_pos (by linarith : (0 : ℝ) < -(2 * (d : ℝ) * N) - c w i) hJPos,
      mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * (d : ℝ) * N - ((d : ℝ) + 1)) hJPos.le]
  have hex : ∃ n, ∃ a' : FinitePlace K → Fin N → ℕ, (∀ v i, a' v i ≤ a v i) ∧
      (∑ w : InfinitePlace K, ∑ i : Fin N, (w.mult : ℝ) * c w i) * J - finiteExponentExcessSum T a' ≤
        -((d : ℝ) * J / ((t : ℝ) + 1)) ∧ ∑ v ∈ T, ∑ i, a' v i = n :=
    ⟨_, a, fun _ _ => le_rfl, hvol, rfl⟩
  obtain ⟨a', haLe, hVolumeEq, hDegree⟩ := Nat.find_spec hex
  have hMinimality : ∀ a'' : FinitePlace K → Fin N → ℕ, (∀ v i, a'' v i ≤ a v i) →
      (∑ w : InfinitePlace K, ∑ i : Fin N, (w.mult : ℝ) * c w i) * J - finiteExponentExcessSum T a'' ≤
        -((d : ℝ) * J / ((t : ℝ) + 1)) → ∑ v ∈ T, ∑ i, a' v i ≤ ∑ v ∈ T, ∑ i, a'' v i := by
    intro a'' h1 h2
    rw [hDegree]
    exact Nat.find_min' hex ⟨a'', h1, h2, rfl⟩
  have hVolumeStrict : ∀ v ∈ T, 2 ≤ ∑ i, a' v i → finiteExponentExcessSum T a' <
      (∑ w : InfinitePlace K, ∑ i : Fin N, (w.mult : ℝ) * c w i) * J + (d : ℝ) * J / ((t : ℝ) + 1) +
        Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := by
    intro v hvMem2 h2
    obtain ⟨i, hi⟩ : ∃ i, a' v i ≠ 0 := by
      by_contra h
      push_neg at h
      simp [h] at h2
    obtain ⟨r, hr⟩ : ∃ r : Fin N → ℕ, r = Function.update (a' v) i (a' v i - 1) := ⟨_, rfl⟩
    obtain ⟨a'', ha''⟩ : ∃ a'' : FinitePlace K → Fin N → ℕ, a'' = Function.update a' v r :=
      ⟨_, rfl⟩
    have hRowSumAddOne : ∑ j, r j + 1 = ∑ j, a' v j := by rw [hr]; exact sum_update_pred_add_one _ hi
    have hReducedLe : ∀ x j, a'' x j ≤ a x j := by
      intro x j
      rw [ha'']
      by_cases hx : x = v
      · subst hx
        rw [Function.update_self, hr]
        by_cases hj : j = i
        · subst hj
          rw [Function.update_self]
          exact (Nat.sub_le _ _).trans (haLe _ _)
        · rw [Function.update_of_ne hj]
          exact haLe _ _
      · rw [Function.update_of_ne hx]
        exact haLe x j
    have hTotalSumAddOne : ∑ x ∈ T, ∑ j, a'' x j + 1 = ∑ x ∈ T, ∑ j, a' x j := by
      have h := sum_update_exponent_swap T (fun _ n => n) a' hvMem2 r
      rw [← ha''] at h
      omega
    have hVolumeAddLogNorm : finiteExponentExcessSum T a'' + Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) =
        finiteExponentExcessSum T a'
        := by
      have h := sum_update_exponent_swap T
        (fun x n => (((n - 1 : ℕ) : ℝ)) * Real.log (Ideal.absNorm x.maximalIdeal.asIdeal)) a' hvMem2 r
      rw [← ha''] at h
      have hc : (∑ j, a' v j) - 1 = ((∑ j, r j) - 1) + 1 := by omega
      rw [hc] at h
      push_cast at h
      unfold finiteExponentExcessSum
      linear_combination h
    have hnot : ¬ ((∑ w : InfinitePlace K, ∑ i : Fin N, (w.mult : ℝ) * c w i) * J - finiteExponentExcessSum T
        a'' ≤
        -((d : ℝ) * J / ((t : ℝ) + 1))) := by
      intro hV
      have := hMinimality a'' hReducedLe hV
      omega
    push_neg at hnot
    linarith
  obtain ⟨T', hT'⟩ : ∃ T' : Finset (FinitePlace K), T' = T.filter (fun v => 2 ≤ ∑ i, a' v i) :=
    ⟨_, rfl⟩
  have hMemFiltered : ∀ v, v ∈ T' ↔ v ∈ T ∧ 2 ≤ ∑ i, a' v i := fun v => by rw [hT', Finset.mem_filter]
  have hFilteredVolumeEq : finiteExponentExcessSum T' a' = finiteExponentExcessSum T a' := by
    rw [hT']
    unfold finiteExponentExcessSum
    refine Finset.sum_filter_of_ne fun v _ hWitness => ?_
    by_contra h
    push_neg at h
    apply hWitness
    have h0 : (∑ i, a' v i) - 1 = 0 := by omega
    simp [h0]
  have hOneLeAbsNorm : ∀ v : FinitePlace K, (1 : ℝ) ≤ Ideal.absNorm v.maximalIdeal.asIdeal := fun v => by
    exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le
  have hLogAbsNormLe : ∀ v ∈ T', Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤ ((d : ℝ) + 1) * J := by
    intro v hvm
    obtain ⟨hvMem2, h2⟩ := (hMemFiltered v).1 hvm
    obtain ⟨i, hi⟩ : ∃ i, a' v i ≠ 0 := by
      by_contra h
      push_neg at h
      simp [h] at h2
    obtain ⟨b, hb⟩ := hExists9 (finiteForms v) i
    obtain ⟨coord6, hxo⟩ := exists_integer_row_value B (finiteForms v) i (y b)
    have hCoordNe3 : coord6 ≠ 0 := by
      rintro rfl
      exact hb (by rw [← hxo]; simp)
    have hAbsNormPos : (0 : ℝ) < Ideal.absNorm v.maximalIdeal.asIdeal := by linarith [hOneLeAbsNorm v]
    have hai : a v i ≠ 0 := by have := haLe v i; omega
    have hvx : v (coord6 : K) ≤ (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)⁻¹ := by
      rw [hxo]
      exact (hWitness v hvMem2 i b).trans (inv_anti₀ hAbsNormPos (le_self_pow₀ (hOneLeAbsNorm v) hai))
    have h1 := one_le_pow_mul_finite_place coord6 hCoordNe3 hd (by linarith : (0 : ℝ) ≤ Q * Real.exp J)
      (fun w' => by rw [hxo]; exact hconj w' (finiteForms v) i b) v
    have h3 : 1 ≤ Real.exp (((d : ℝ) + 1) * J) * (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)⁻¹ :=
      h1.trans (mul_le_mul hProductPowLeExp hvx (apply_nonneg _ _) (Real.exp_pos _).le)
    have h4 : (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ≤ Real.exp (((d : ℝ) + 1) * J) := by
      have h5 := mul_le_mul_of_nonneg_right h3 hAbsNormPos.le
      rwa [one_mul, mul_assoc, inv_mul_cancel₀ hAbsNormPos.ne', mul_one] at h5
    exact (Real.log_le_iff_le_exp hAbsNormPos).2 h4
  have hWeightedCoeffSumLe : (∑ w : InfinitePlace K, ∑ i : Fin N, (w.mult : ℝ) * c w i) ≤ d * N := by
    calc (∑ w : InfinitePlace K, ∑ i : Fin N, (w.mult : ℝ) * c w i)
        ≤ ∑ w : InfinitePlace K, ∑ _i : Fin N, (w.mult : ℝ) * 1 :=
          Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (hc1 w i) (Nat.cast_nonneg _)
      _ = ∑ w : InfinitePlace K, (N : ℝ) * (w.mult : ℝ) := Finset.sum_congr rfl fun w _ => by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      _ = d * N := by
          rw [← Finset.mul_sum, ← Nat.cast_sum, InfinitePlace.sum_mult_eq, hd]
          ring
  have horder : finiteExponentSum T' a' ≤ 6 * (d : ℝ) * N * J := by
    have hWeightLeTwiceVolume : finiteExponentSum T' a' ≤ 2 * finiteExponentExcessSum T' a' := by
      unfold finiteExponentSum finiteExponentExcessSum
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun v hWitness => ?_
      have h2 := ((hMemFiltered v).1 hWitness).2
      have hL := Real.log_natCast_nonneg (Ideal.absNorm v.maximalIdeal.asIdeal)
      obtain ⟨s, hs⟩ : ∃ s, s = ∑ i, a' v i := ⟨_, rfl⟩
      rw [← hs] at h2 ⊢
      have hTwoLeSCast : (2 : ℝ) ≤ s := by exact_mod_cast h2
      rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]
      calc (s : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) =
          2 * (((s : ℝ) - 1) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)) -
            ((s : ℝ) - 2) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := by ring
        _ ≤ 2 * (((s : ℝ) - 1) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)) :=
          sub_le_self _ (mul_nonneg (by linarith) hL)
    by_cases hNonempty8 : T'.Nonempty
    · obtain ⟨v, hWitness⟩ := hNonempty8
      obtain ⟨hvMem2, h2⟩ := (hMemFiltered v).1 hWitness
      have hk := hVolumeStrict v hvMem2 h2
      have hPlaceEstimate := hLogAbsNormLe v hWitness
      have hdt : (d : ℝ) * J / ((t : ℝ) + 1) ≤ d * J :=
        div_le_self (mul_nonneg (Nat.cast_nonneg _) hJPos.le)
          (by linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)])
      have hcJNonpos := mul_le_mul_of_nonneg_right hWeightedCoeffSumLe hJPos.le
      have e1 : 2 * (d : ℝ) * J ≤ d * N * J := by
        calc 2 * (d : ℝ) * J = (d * J) * 2 := by ring
          _ ≤ (d * J) * N := mul_le_mul_of_nonneg_left hTwoLeNCast (mul_nonneg (Nat.cast_nonneg _)
              hJPos.le)
          _ = d * N * J := by ring
      have e2 : J ≤ (d : ℝ) * J := by
        calc J = 1 * J := by ring
          _ ≤ d * J := mul_le_mul_of_nonneg_right hOneLeDCast hJPos.le
      have hDNJNonneg : 0 ≤ (d : ℝ) * N * J := mul_nonneg (by positivity) hJPos.le
      rw [hFilteredVolumeEq] at hWeightLeTwiceVolume
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hNonempty8
      rw [hNonempty8]
      simp only [finiteExponentSum, Finset.sum_empty]
      exact mul_nonneg (by positivity) hJPos.le
  have hv' : ∀ v ∈ T', ∀ i b, v (blockMatrixRow B (finiteForms v) i fun j => ((y b j : 𝓞 K) : K)) ≤
      ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ a' v i)⁻¹ := by
    intro v hvm i b
    have hvMem2 := ((hMemFiltered v).1 hvm).1
    exact (hWitness v hvMem2 i b).trans
      (inv_anti₀ (pow_pos (by linarith [hOneLeAbsNorm v]) _) (pow_le_pow_right₀ (hOneLeAbsNorm v) (haLe v i)))
  have hVolumeDifferenceLe : (∑ w : InfinitePlace K, ∑ i : Fin N, (w.mult : ℝ) * c w i) * J - finiteExponentExcessSum T' a' ≤
      -((d : ℝ) * J / ((t : ℝ) + 1)) := by rw [hFilteredVolumeEq]; exact hVolumeEq
  exact hR N q d t u hN K hd B hB T' infiniteForms finiteForms y hy c a' J hc1 hCoeffLowerBound hExists9
    (fun v hWitness => ((hMemFiltered v).1 hWitness).2) hLogAbsNormLe horder hw hv' hVolumeDifferenceLe hRankFactorLeJ ξ hξ hOrth8

end ArithBounds.SubspaceTheorem2
