/- Reading edition
Combines local norm estimates to establish height invariance under scaling, bounds for
coordinate restrictions and integral vectors, and positivity properties for frames.
-/

import P.ExplicitBounds.H.HeightBasicFactsBundle
section

noncomputable section
namespace ArithBounds.SubspaceTheorem2
open ArithmeticCore ArithmeticCore.Roth2.Subspace2
open _root_.NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

omit [NumberField K] in
private theorem infinite_norm_nonneg2 (w : InfinitePlace K) (x : Fin n → K) : 0 ≤ infiniteNorm2 w x :=
  Real.iSup_nonneg fun i => apply_nonneg w (x i)

private theorem finite_norm_nonneg2 (v : FinitePlace K) (x : Fin n → K) : 0 ≤ finiteNorm2 v x :=
  Real.iSup_nonneg fun i => apply_nonneg v (x i)

omit [NumberField K] in
private theorem infinite_place_coord_le_norm (w : InfinitePlace K) (x : Fin n → K) (i : Fin n) :
    w (x i) ≤ infiniteNorm2 w x :=
  le_ciSup (Finite.bddAbove_range fun i => w (x i)) i

private theorem finite_place_coord_le_norm2 (v : FinitePlace K) (x : Fin n → K) (i : Fin n) : v (x i) ≤ finiteNorm2 v x :=
  le_ciSup (Finite.bddAbove_range fun i => v (x i)) i

omit [NumberField K] in
private theorem infinite_norm_smul (w : InfinitePlace K) (x : Fin n → K) (μ : K) :
    infiniteNorm2 w (μ • x) = w μ * infiniteNorm2 w x := by
  unfold infiniteNorm2
  rw [Real.mul_iSup_of_nonneg (apply_nonneg w μ)]
  simp only [Pi.smul_apply, smul_eq_mul, map_mul]

private theorem finite_norm_smul (v : FinitePlace K) (x : Fin n → K) (μ : K) :
    finiteNorm2 v (μ • x) = v μ * finiteNorm2 v x := by
  unfold finiteNorm2
  rw [Real.mul_iSup_of_nonneg (apply_nonneg v μ)]
  simp only [Pi.smul_apply, smul_eq_mul, map_mul]

omit [NumberField K] in
private theorem infinite_norm_pos4 (w : InfinitePlace K) {x : Fin n → K} (hx : x ≠ 0) :
    0 < infiniteNorm2 w x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  exact lt_of_lt_of_le (InfinitePlace.pos_iff.mpr hi) (infinite_place_coord_le_norm w x i)

private theorem finite_norm_pos3 (v : FinitePlace K) {x : Fin n → K} (hx : x ≠ 0) : 0 < finiteNorm2 v x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  exact lt_of_lt_of_le (FinitePlace.pos_iff.mpr hi) (finite_place_coord_le_norm2 v x i)

private theorem finite_norm_has_finite_mul_support {x : Fin n → K} (hx : x ≠ 0) :
    (fun v : FinitePlace K => finiteNorm2 v x).HasFiniteMulSupport := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have hS : (⋃ i ∈ {i : Fin n | x i ≠ 0},
      Function.mulSupport fun v : FinitePlace K => v (x i)).Finite :=
    Set.Finite.biUnion (Set.toFinite _) fun i hi => FinitePlace.hasFiniteMulSupport hi
  refine hS.subset ?_
  intro v hV
  by_contra h
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Function.mem_mulSupport, not_exists,
    not_not] at h
  apply hV
  refine le_antisymm (Real.iSup_le (fun i => ?_) zero_le_one) ((h i₀ hi₀).symm.le.trans
    (finite_place_coord_le_norm2 v x i₀))
  by_cases hi : x i = 0
  · simp [hi]
  · exact (h i hi).le

private theorem relative_height_pos {x : Fin n → K} (hx : x ≠ 0) : 0 < relativeMultiplicativeHeight x := by
  unfold relativeMultiplicativeHeight
  refine mul_pos (Finset.prod_pos fun w _ => pow_pos (infinite_norm_pos4 w hx) _) ?_
  exact finprod_induction (fun t : ℝ => 0 < t) zero_lt_one (fun _ _ => mul_pos)
    fun v => finite_norm_pos3 v hx

private theorem relative_height_smul {x : Fin n → K} {μ : K} (hμ : μ ≠ 0) (hx : x ≠ 0) :
    relativeMultiplicativeHeight (μ • x) = relativeMultiplicativeHeight x := by
  have hI : ∀ w : InfinitePlace K, infiniteNorm2 w (μ • x) = w μ * infiniteNorm2 w x :=
    fun w => infinite_norm_smul w x μ
  have hF : ∀ v : FinitePlace K, finiteNorm2 v (μ • x) = v μ * finiteNorm2 v x := fun v => finite_norm_smul v x μ
  unfold relativeMultiplicativeHeight
  simp_rw [hI, hF, mul_pow, Finset.prod_mul_distrib]
  rw [finprod_mul_distrib (FinitePlace.hasFiniteMulSupport hμ) (finite_norm_has_finite_mul_support hx)]
  have hP := prod_abs_eq_one hμ
  calc _ = ((∏ w : InfinitePlace K, w μ ^ w.mult) * ∏ᶠ v : FinitePlace K, v μ) *
        ((∏ w : InfinitePlace K, infiniteNorm2 w x ^ w.mult) * ∏ᶠ v : FinitePlace K, finiteNorm2 v x) := by
          ring
    _ = _ := by rw [hP, one_mul]

private theorem affine_height_smul (x : Fin n → K) {μ : K} (hμ : μ ≠ 0) : absoluteLogProjectiveHeight (μ • x) =
    absoluteLogProjectiveHeight x := by
  by_cases hx : x = 0
  · rw [hx, smul_zero]
  · unfold absoluteLogProjectiveHeight
    rw [relative_height_smul hμ hx]

private theorem one_le_relative_height_of_coord_one (x : Fin n → K) (i₀ : Fin n) (h1 : x i₀ =
    1) : 1 ≤ relativeMultiplicativeHeight x := by
  unfold relativeMultiplicativeHeight
  have hI : ∀ w : InfinitePlace K, 1 ≤ infiniteNorm2 w x := fun w => by
    simpa [h1] using infinite_place_coord_le_norm w x i₀
  have hF : ∀ v : FinitePlace K, 1 ≤ finiteNorm2 v x := fun v => by
    simpa [h1] using finite_place_coord_le_norm2 v x i₀
  exact one_le_mul_of_one_le_of_one_le
    (Finset.one_le_prod₀ fun w _ => one_le_pow₀ (hI w)) (one_le_finprod hF)

private theorem affine_height_nonneg {x : Fin n → K} (hx : x ≠ 0) : 0 ≤ absoluteLogProjectiveHeight x := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  rw [← affine_height_smul x (inv_ne_zero hi₀)]
  unfold absoluteLogProjectiveHeight
  refine div_nonneg (Real.log_nonneg (one_le_relative_height_of_coord_one _ i₀ ?_)) (Nat.cast_nonneg _)
  exact inv_mul_cancel₀ hi₀

private theorem affine_height_restrict_le {m : ℕ} (x : Fin n → K) (e : Fin m ↪ Fin n)
    (hy : (fun i => x (e i)) ≠ 0) : absoluteLogProjectiveHeight (fun i => x (e i)) ≤ absoluteLogProjectiveHeight x := by
  have hx : x ≠ 0 := by
    rintro rfl
    exact hy rfl
  have hI : ∀ w : InfinitePlace K, infiniteNorm2 w (fun i => x (e i)) ≤ infiniteNorm2 w x := fun w =>
    Real.iSup_le (fun i => infinite_place_coord_le_norm w x (e i)) (infinite_norm_nonneg2 w x)
  have hF : ∀ v : FinitePlace K, finiteNorm2 v (fun i => x (e i)) ≤ finiteNorm2 v x := fun v =>
    Real.iSup_le (fun i => finite_place_coord_le_norm2 v x (e i)) (finite_norm_nonneg2 v x)
  have hR : relativeMultiplicativeHeight (fun i => x (e i)) ≤ relativeMultiplicativeHeight x := by
    unfold relativeMultiplicativeHeight
    refine mul_le_mul (Finset.prod_le_prod₀ (fun w _ => pow_nonneg (infinite_norm_nonneg2 w _) _)
      fun w _ => pow_le_pow_left₀ (infinite_norm_nonneg2 w _) (hI w) _) ?_
      (finprod_nonneg fun v => finite_norm_nonneg2 v _)
      (Finset.prod_nonneg fun w _ => pow_nonneg (infinite_norm_nonneg2 w x) _)
    exact finprod_le_finprod₀ (finite_norm_has_finite_mul_support hy) (fun v => finite_norm_nonneg2 v _)
      (finite_norm_has_finite_mul_support hx) hF
  unfold absoluteLogProjectiveHeight
  exact div_le_div_of_nonneg_right (Real.log_le_log (relative_height_pos hy) hR) (Nat.cast_nonneg _)

private theorem affine_height_le_of_integral_house {x : Fin n → K} {h : ℝ} (hx : x ≠ 0)
    (hint : ∀ j, IsIntegral ℤ (x j)) (hh : ∀ j, house (x j) ≤ Real.exp h) :
    absoluteLogProjectiveHeight x ≤ h := by
  have hI : ∀ w : InfinitePlace K, infiniteNorm2 w x ≤ Real.exp h := fun w =>
    Real.iSup_le (fun i => ((InfinitePlace.norm_embedding_eq w (x i)).symm.le.trans
      (norm_embedding_le_house (x i) w.embedding)).trans (hh i)) (Real.exp_pos h).le
  have hF : ∀ v : FinitePlace K, finiteNorm2 v x ≤ 1 := fun v => by
    refine Real.iSup_le (fun i => ?_) zero_le_one
    let a : 𝓞 K := ⟨x i, hint i⟩
    have ha : v (a : K) ≤ 1 := by
      rw [← FinitePlace.norm_embedding_eq]
      exact FinitePlace.norm_le_one K v.maximalIdeal a
    exact ha
  have hd : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hR : relativeMultiplicativeHeight x ≤ Real.exp ((Module.finrank ℚ K : ℝ) * h) := by
    unfold relativeMultiplicativeHeight
    have h1 : ∏ᶠ v : FinitePlace K, finiteNorm2 v x ≤ 1 :=
      (finprod_induction (fun t : ℝ => 0 ≤ t ∧ t ≤ 1) ⟨zero_le_one, le_rfl⟩
        (fun _ _ ha hb => ⟨mul_nonneg ha.1 hb.1, (mul_le_of_le_one_left hb.1 ha.2).trans hb.2⟩)
        fun v => ⟨finite_norm_nonneg2 v x, hF v⟩).2
    have h2 : ∏ w : InfinitePlace K, infiniteNorm2 w x ^ w.mult ≤
        ∏ w : InfinitePlace K, Real.exp h ^ w.mult :=
      Finset.prod_le_prod₀ (fun w _ => pow_nonneg (infinite_norm_nonneg2 w x) _)
        fun w _ => pow_le_pow_left₀ (infinite_norm_nonneg2 w x) (hI w) _
    have h3 : ∏ w : InfinitePlace K, Real.exp h ^ w.mult =
        Real.exp ((Module.finrank ℚ K : ℝ) * h) := by
      rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, Real.exp_nat_mul]
    calc _ ≤ (∏ w : InfinitePlace K, Real.exp h ^ w.mult) * 1 :=
          mul_le_mul h2 h1 (finprod_nonneg fun v => finite_norm_nonneg2 v x)
            (Finset.prod_nonneg fun w _ => pow_nonneg (Real.exp_pos h).le _)
      _ = _ := by rw [mul_one, h3]
  unfold absoluteLogProjectiveHeight
  rw [div_le_iff₀ hd]
  have := (Real.log_le_iff_le_exp (relative_height_pos hx)).mpr hR
  linarith

private theorem log_abs_discr_nonneg : 0 ≤ Real.log |(discr K : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |discr K| := Int.one_le_abs (discr_ne_zero (K := K))
  rw [← Int.cast_abs]
  exact_mod_cast h

private theorem one_le_places_product (T : Finset (FinitePlace K)) : 1 ≤ placesNormProduct T := by
  unfold placesNormProduct
  refine Finset.prod_induction _ (fun t : ℝ => 1 ≤ t)
    (fun _ _ ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl ?_
  intro v _
  have h : Ideal.absNorm v.maximalIdeal.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact v.maximalIdeal.ne_bot
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr h

private theorem form_height_nonneg2 (l : Fin n → K) : 0 ≤ formHeight2 l := by
  unfold formHeight2
  refine affine_height_nonneg fun h => ?_
  have h0 := congr_fun h 0
  simp at h0

private theorem weighted_sup_pos_of_frames {R : ℕ} {L : Fin R → Fin n → K} {T : Finset (FinitePlace K)}
    {matrixIndex2 : InfinitePlace K → Fin n → Fin R} {hSmulFixed5 : FinitePlace K → Fin n → Fin R}
    (hF : PlacewiseLinearIndependent L T matrixIndex2 hSmulFixed5) (b : InfinitePlace K → Fin n → ℝ) {z : Fin n → K} (hz : z ≠ 0) :
    0 < weightedInfiniteNorm (LocalFormMatrices.ofLinearForms L T matrixIndex2 hSmulFixed5) b z := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  have hu : IsUnit (Matrix.of fun i j => L (matrixIndex2 w i) j) :=
    Matrix.linearIndependent_rows_iff_isUnit.mp (hF.1 w)
  have hM : (Matrix.of fun i j => L (matrixIndex2 w i) j) *ᵥ z ≠ 0 := fun h =>
    hz (Matrix.mulVec_injective_iff_isUnit.mpr hu (h.trans (Matrix.mulVec_zero _).symm))
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hM
  have hpos : 0 < Real.exp (-b w i) * w (((Matrix.of fun i j => L (matrixIndex2 w i) j) *ᵥ z) i) :=
    mul_pos (Real.exp_pos _) (InfinitePlace.pos_iff.mpr hi)
  unfold weightedInfiniteNorm
  refine lt_of_lt_of_le hpos ?_
  refine le_ciSup_of_le (Finite.bddAbove_range _) w ?_
  exact le_ciSup (Finite.bddAbove_range fun i =>
    Real.exp (-b w i) * w (((LocalFormMatrices.ofLinearForms L T matrixIndex2 hSmulFixed5).inf w *ᵥ z) i)) i

theorem height_and_frame_norm_properties : HeightBasicFacts := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K _ _ n x μ hμ
    exact affine_height_smul x hμ
  · intro K _ _ n R L T matrixIndex2 hSmulFixed5 x μ hμ
    have hI : ∀ (w : InfinitePlace K) (i : Fin n),
        w (L (matrixIndex2 w i) ⬝ᵥ (μ • x)) / infiniteNorm2 w (μ • x) = w (L (matrixIndex2 w i) ⬝ᵥ x) / infiniteNorm2 w x := by
      intro w i
      rw [infinite_norm_smul, dotProduct_smul, smul_eq_mul, map_mul]
      exact mul_div_mul_left _ _ (InfinitePlace.pos_iff.mpr hμ).ne'
    have hF : ∀ (v : FinitePlace K) (i : Fin n),
        v (L (hSmulFixed5 v i) ⬝ᵥ (μ • x)) / finiteNorm2 v (μ • x) = v (L (hSmulFixed5 v i) ⬝ᵥ x) / finiteNorm2 v x := by
      intro v i
      rw [finite_norm_smul, dotProduct_smul, smul_eq_mul, map_mul]
      exact mul_div_mul_left _ _ (FinitePlace.pos_iff.mpr hμ).ne'
    unfold lhs
    simp_rw [hI, hF]
  · intro K _ _ n x hx
    exact ⟨relative_height_pos hx, affine_height_nonneg hx⟩
  · intro K _ _ m n x e hy
    exact affine_height_restrict_le x e hy
  · intro K _ _ n x h hx hint hh
    exact affine_height_le_of_integral_house hx hint hh
  · intro K _ _ n R L r hr
    refine ⟨?_, le_ciSup (Finite.bddAbove_range fun r => formHeight2 (L r)) r⟩
    have hc : (fun i => (Fin.cons 1 (L r) : Fin (n + 1) → K) (Fin.succEmb n i)) = L r := by
      funext i
      simp
    have := affine_height_restrict_le (Fin.cons 1 (L r) : Fin (n + 1) → K) (Fin.succEmb n)
      (by rw [hc]; exact hr)
    rw [hc] at this
    exact this
  · intro K _ _ n R L T
    have h1 : 0 ≤ Real.log |(discr K : ℝ)| := log_abs_discr_nonneg
    have h2 : 0 ≤ Real.log (placesNormProduct T) := Real.log_nonneg (one_le_places_product T)
    have h3 : 0 ≤ listHeight2 L := Real.iSup_nonneg fun r => form_height_nonneg2 (L r)
    refine ⟨h1, h2, h3, ?_⟩
    unfold subspaceHeightParameter
    linarith
  · intro K _ _ n R L T matrixIndex2 hSmulFixed5 hF a b x lam hS
    obtain ⟨hli, hSCondition⟩ := hS
    refine ⟨fun k => ?_, fun k k' hk => ?_⟩
    · rw [(hSCondition k).2.1]
      exact weighted_sup_pos_of_frames hF b (hli.ne_zero k)
    · rw [(hSCondition k').2.1]
      refine (hSCondition k).2.2 (x k') (hSCondition k').1 ?_
      exact hli.notMem_span_image (s := {j : Fin n | j.val < k.val}) (Nat.not_lt.mpr hk)

end ArithBounds.SubspaceTheorem2
