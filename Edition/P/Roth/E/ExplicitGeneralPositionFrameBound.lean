/- Reading edition
Establishes the frame selection inequality for forms in general position by bounding its
accumulated error with an explicit factorial and power expression.
-/

module
public import P.Roth.P.ProductFormulaAndDeterminantHeightBounds
public import P.Roth.H.HeightsAfterPrependingOne

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField

def frameInequalityConstant (n q : ℕ) : ℕ := 2 * (n + 1).factorial * q ^ (n + 2)

private theorem frame_error_le_constant_mul {n q : ℕ} (hn : 1 ≤ n) (hnq : n ≤ q) {h : ℝ} (hh : 0 ≤ h) :
    ((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * (q * h) +
      ((q - n : ℕ) : ℝ) * Real.log ((n : ℝ) * n.factorial) +
      ((q - n : ℕ) : ℝ) * ((q : ℝ) ^ n * (Real.log n.factorial + n * (q * h))) ≤
    (frameInequalityConstant n q : ℝ) * (1 + h) := by
  have hm : ((q - n : ℕ) : ℝ) = q - n := Nat.cast_sub hnq
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hOneLeQ : (1 : ℝ) ≤ q := by exact_mod_cast hn.trans hnq
  have hnLeQ : (n : ℝ) ≤ q := by exact_mod_cast hnq
  have hOneLePow : (1 : ℝ) ≤ (q : ℝ) ^ n := one_le_pow₀ hOneLeQ
  have hOneLeFact : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hF : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * n.factorial := by
    rw [Nat.factorial_succ]; push_cast; ring
  set F : ℝ := ((n + 1).factorial : ℝ) with hFDef
  set Q : ℝ := (q : ℝ) ^ n with hQDef
  have hC : (frameInequalityConstant n q : ℝ) = 2 * F * (Q * (q : ℝ) ^ 2) := by
    simp only [frameInequalityConstant, hFDef, hQDef]
    push_cast
    ring
  have hnSuccLeF : (n : ℝ) + 1 ≤ F := by rw [hF]; nlinarith
  have hnLeF : (n : ℝ) ≤ F := by linarith
  have hFactLeF : (n.factorial : ℝ) ≤ F := by rw [hF]; nlinarith
  have hMulFactLeF : (n : ℝ) * n.factorial ≤ F := by rw [hF]; nlinarith
  have hF0 : 0 ≤ F := by linarith
  have hLogMulLe : Real.log ((n : ℝ) * n.factorial) ≤ F := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (n : ℝ) * n.factorial)
    linarith
  have hLogProdQ : 0 ≤ Real.log ((n : ℝ) * n.factorial) := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hn1 hOneLeFact)
  have hLogFactLe : Real.log n.factorial ≤ F := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < n.factorial)
    linarith
  have hLogFactNonneg : 0 ≤ Real.log n.factorial := Real.log_nonneg hOneLeFact
  have hm0 : 0 ≤ ((q - n : ℕ) : ℝ) := Nat.cast_nonneg _
  have hSubLeQ : ((q - n : ℕ) : ℝ) ≤ q := by rw [hm]; linarith
  have hqLeSq : (q : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
  have hqhNonneg : 0 ≤ (q : ℝ) * h := mul_nonneg (by linarith) hh
  have hQq : (q : ℝ) ≤ Q * (q : ℝ) ^ 2 := by nlinarith
  have hT1 : ((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * (q * h) ≤ F * (Q * (q : ℝ) ^ 2) * h := by
    have ha : (n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1) ≤ q * ((n : ℝ) + 1) := by rw [hm]; nlinarith
    have hnSuccLeFQ : (n : ℝ) + 1 ≤ F * Q := by nlinarith
    calc _ ≤ (q * ((n : ℝ) + 1)) * (q * h) := mul_le_mul_of_nonneg_right ha hqhNonneg
      _ = ((n : ℝ) + 1) * ((q : ℝ) ^ 2 * h) := by ring
      _ ≤ (F * Q) * ((q : ℝ) ^ 2 * h) := mul_le_mul_of_nonneg_right hnSuccLeFQ (mul_nonneg (sq_nonneg _) hh)
      _ = F * (Q * (q : ℝ) ^ 2) * h := by ring
  have hLogTermLe : ((q - n : ℕ) : ℝ) * Real.log ((n : ℝ) * n.factorial) ≤ F * (Q * (q : ℝ) ^ 2) := by
    calc _ ≤ (q : ℝ) * F := mul_le_mul hSubLeQ hLogMulLe hLogProdQ (by linarith)
      _ = F * q := by ring
      _ ≤ F * (Q * (q : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hQq hF0
  have hPowTermLe : ((q - n : ℕ) : ℝ) * ((q : ℝ) ^ n * (Real.log n.factorial + n * (q * h))) ≤
      F * (Q * (q : ℝ) ^ 2) + F * (Q * (q : ℝ) ^ 2) * h := by
    have hLogAddLe : Real.log n.factorial + n * (q * h) ≤ F + F * (q * h) :=
      add_le_add hLogFactLe (mul_le_mul_of_nonneg_right hnLeF hqhNonneg)
    have hSumNonneg : 0 ≤ Real.log n.factorial + n * (q * h) := add_nonneg hLogFactNonneg (mul_nonneg (by linarith) hqhNonneg)
    calc _ ≤ (q : ℝ) * (Q * (F + F * (q * h))) :=
          mul_le_mul hSubLeQ (mul_le_mul_of_nonneg_left hLogAddLe (by linarith)) (mul_nonneg (by linarith) hSumNonneg) (by linarith)
      _ = F * (Q * q) + F * (Q * q ^ 2) * h := by ring
      _ ≤ F * (Q * (q : ℝ) ^ 2) + F * (Q * (q : ℝ) ^ 2) * h := by
          have : Q * q ≤ Q * (q : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hqLeSq (by linarith)
          nlinarith
  rw [hC]
  nlinarith

theorem general_position_frame_inequality : GeneralPositionFrameInequality frameInequalityConstant := by
  classical
  intro K _ _ n q L hn hnq hgen x hx hxNe
  have hFinrankPos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by exact_mod_cast Module.finrank_pos
  have hnLeQ2 : n ≤ q := le_of_lt hnq
  have hLNe : ∀ j, L j ≠ 0 := fun j h => hxNe j (by rw [h, zero_dotProduct])
  have hSumMultEqFinrank : ∑ w : InfinitePlace K, (w.mult : ℝ) = (Module.finrank ℚ K : ℝ) := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hDetAux4 : ∀ s : Fin n → Fin q, Function.Injective s → (Matrix.of fun i j => L (s i) j).det ≠ 0 := by
    intro s hs
    have h : IsUnit (Matrix.of fun i j => L (s i) j) :=
      Matrix.linearIndependent_rows_iff_isUnit.mp (hgen s hs)
    exact ((Matrix.isUnit_iff_isUnit_det _).mp h).ne_zero
  set E : Finset K := Finset.univ.image x ∪ Finset.univ.image (fun p : Fin q × Fin n => L p.1 p.2) ∪
    Finset.univ.image (fun j => L j ⬝ᵥ x) ∪
    Finset.univ.image (fun (s : Fin n → Fin q) => (Matrix.of fun i j => L (s i) j).det) with hE
  have hUnionEq : (⋃ z ∈ ((E.filter (· ≠ 0) : Finset K) : Set K),
      Function.mulSupport fun v : FinitePlace K => v z).Finite :=
    Set.Finite.biUnion (Finset.finite_toSet _) fun z hz =>
      FinitePlace.hasFiniteMulSupport (Finset.mem_filter.mp (Finset.mem_coe.mp hz)).2
  set U : Finset (FinitePlace K) := hUnionEq.toFinset with hU
  have hValOne : ∀ z ∈ E, z ≠ 0 → ∀ v, v ∉ U → v z = 1 := by
    intro z hz hzNe v hWitness
    by_contra h
    exact hWitness (hUnionEq.mem_toFinset.mpr
      (Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hz, hzNe⟩)) h))
  have hUx : ∀ i, x i ≠ 0 → ∀ v, v ∉ U → v (x i) = 1 := fun i =>
    hValOne _ (by rw [hE]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem x (Finset.mem_univ i)))))
  have hEntryVal : ∀ j i, L j i ≠ 0 → ∀ v, v ∉ U → v (L j i) = 1 := fun j i =>
    hValOne _ (by rw [hE]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem (fun p : Fin q × Fin n => L p.1 p.2) (Finset.mem_univ (j, i))))))
  have hDotVal : ∀ j, ∀ v, v ∉ U → v (L j ⬝ᵥ x) = 1 := fun j =>
    hValOne _ (by rw [hE]; exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem (fun j => L j ⬝ᵥ x) (Finset.mem_univ j)))) (hxNe j)
  have hDetVal : ∀ s : Fin n → Fin q, (Matrix.of fun i j => L (s i) j).det ≠ 0 → ∀ v, v ∉ U →
      v (Matrix.of fun i j => L (s i) j).det = 1 := fun s =>
    hValOne _ (by
      rw [hE]
      exact Finset.mem_union_right _
        (Finset.mem_image_of_mem (fun (s : Fin n → Fin q) => (Matrix.of fun i j => L (s i) j).det)
          (Finset.mem_univ s)))
  have hInfNormPos : ∀ {m : ℕ} (y : Fin m → K), y ≠ 0 → ∀ w : InfinitePlace K, 0 < infiniteNorm2 w y := by
    intro m y hy w
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    exact (InfinitePlace.pos_iff.mpr hi).trans_le (le_ciSup (Finite.bddAbove_range (fun i => w (y i))) i)
  have hFinNormPos : ∀ {m : ℕ} (y : Fin m → K), y ≠ 0 → ∀ v : FinitePlace K, 0 < finiteNorm2 v y := by
    intro m y hy v
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    exact (FinitePlace.pos_iff.mpr hi).trans_le (le_ciSup (Finite.bddAbove_range (fun i => v (y i))) i)
  have hxU : ∀ v, v ∉ U → finiteNorm2 v x = 1 := fun v hWitness =>
    finite_norm_eq_one_of_nonzero_coords_unit hx v fun i h => hUx i h v hWitness
  have hLU : ∀ v, v ∉ U → ∀ j, finiteNorm2 v (L j) = 1 := fun v hWitness j =>
    finite_norm_eq_one_of_nonzero_coords_unit (hLNe j) v fun i h => hEntryVal j i h v hWitness
  have hLogNonneg : ∀ v : FinitePlace K,
      0 ≤ (n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := fun v =>
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr v.maximalIdeal.ne_bot)))
  have hLogSumZero : ∀ v, v ∉ U →
      ∑ j : Fin q, Real.log (finiteNorm2 v x * finiteNorm2 v (L j) / v (L j ⬝ᵥ x)) = 0 := by
    intro v hWitness
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [hxU v hWitness, hLU v hWitness j, hDotVal j v hWitness]
    norm_num
  set T : Finset (FinitePlace K) := U.filter fun v =>
    (n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) <
      ∑ j : Fin q, Real.log (finiteNorm2 v x * finiteNorm2 v (L j) / v (L j ⬝ᵥ x)) with hT
  have hHeightEq : truncatedCountingSum L x * (Module.finrank ℚ K : ℝ) =
      ∑ v ∈ U, min ((n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))
        (∑ j : Fin q, Real.log (finiteNorm2 v x * finiteNorm2 v (L j) / v (L j ⬝ᵥ x))) := by
    unfold truncatedCountingSum
    rw [div_mul_cancel₀ _ hFinrankPos.ne']
    refine finsum_eq_sum_of_support_subset _ fun v hWitness => ?_
    by_contra h
    apply hWitness
    show min _ _ = 0
    rw [hLogSumZero v fun h' => h (Finset.mem_coe.mpr h'), min_eq_right (hLogNonneg v)]
  have hLogTLe : Real.log (placesNormProduct T) = ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
    unfold placesNormProduct
    exact Real.log_prod fun v _ => Nat.cast_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr v.maximalIdeal.ne_bot)
  have hSumEq : ∑ v ∈ U, ∑ j : Fin q, Real.log (finiteNorm2 v x * finiteNorm2 v (L j) / v (L j ⬝ᵥ x)) =
      ∑ v ∈ T, ∑ j : Fin q, Real.log (finiteNorm2 v x * finiteNorm2 v (L j) / v (L j ⬝ᵥ x)) +
        (truncatedCountingSum L x * (Module.finrank ℚ K : ℝ) - (n.choose 2 : ℝ) * Real.log (placesNormProduct T)) := by
    rw [hHeightEq, hLogTLe, Finset.mul_sum]
    have h1 := Finset.sum_filter_add_sum_filter_not U (fun v =>
      (n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) <
        ∑ j : Fin q, Real.log (finiteNorm2 v x * finiteNorm2 v (L j) / v (L j ⬝ᵥ x)))
      (fun v => ∑ j : Fin q, Real.log (finiteNorm2 v x * finiteNorm2 v (L j) / v (L j ⬝ᵥ x)))
    have h2 := Finset.sum_filter_add_sum_filter_not U (fun v =>
      (n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) <
        ∑ j : Fin q, Real.log (finiteNorm2 v x * finiteNorm2 v (L j) / v (L j ⬝ᵥ x)))
      (fun v => min ((n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))
        (∑ j : Fin q, Real.log (finiteNorm2 v x * finiteNorm2 v (L j) / v (L j ⬝ᵥ x))))
    rw [← hT] at h1 h2
    have h3 : ∑ v ∈ T, min ((n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))
        (∑ j : Fin q, Real.log (finiteNorm2 v x * finiteNorm2 v (L j) / v (L j ⬝ᵥ x))) =
        ∑ v ∈ T, (n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
      Finset.sum_congr rfl fun v hWitness => by
        rw [hT] at hWitness
        exact min_eq_left (le_of_lt (Finset.mem_filter.mp hWitness).2)
    have h4 : ∑ v ∈ U.filter (fun v => ¬ ((n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) <
        ∑ j : Fin q, Real.log (finiteNorm2 v x * finiteNorm2 v (L j) / v (L j ⬝ᵥ x)))),
        min ((n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))
          (∑ j : Fin q, Real.log (finiteNorm2 v x * finiteNorm2 v (L j) / v (L j ⬝ᵥ x))) =
        ∑ v ∈ U.filter (fun v => ¬ ((n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) <
        ∑ j : Fin q, Real.log (finiteNorm2 v x * finiteNorm2 v (L j) / v (L j ⬝ᵥ x)))),
          ∑ j : Fin q, Real.log (finiteNorm2 v x * finiteNorm2 v (L j) / v (L j ⬝ᵥ x)) :=
      Finset.sum_congr rfl fun v hWitness => min_eq_right (not_lt.mp (Finset.mem_filter.mp hWitness).2)
    linarith
  have hInfChoice : ∀ w : InfinitePlace K, ∃ fr : Fin n → Fin q, Function.Injective fr ∧
      ∀ j, j ∉ Set.range fr → ∀ i, w (L (fr i) ⬝ᵥ x) ≤ w (L j ⬝ᵥ x) := fun w =>
    exists_injective_min_selection hnLeQ2 (fun j => w (L j ⬝ᵥ x))
  have hFinChoice : ∀ v : FinitePlace K, ∃ fr : Fin n → Fin q, Function.Injective fr ∧
      ∀ j, j ∉ Set.range fr → ∀ i, v (L (fr i) ⬝ᵥ x) ≤ v (L j ⬝ᵥ x) := fun v =>
    exists_injective_min_selection hnLeQ2 (fun j => v (L j ⬝ᵥ x))
  choose archIndex hInfiniteMem hInfiniteSpec using hInfChoice
  choose finiteIndex3 hFiniteMem hFiniteSpec using hFinChoice
  refine ⟨T, archIndex, finiteIndex3, ⟨fun w => hgen _ (hInfiniteMem w), fun v _ => hgen _ (hFiniteMem v)⟩, ?_⟩
  have hInfSumLe : ∀ w : InfinitePlace K,
      ∑ j, Real.log (infiniteNorm2 w x * infiniteNorm2 w (L j) / w (L j ⬝ᵥ x)) ≤
        ∑ i, Real.log (infiniteNorm2 w x / w (L (archIndex w i) ⬝ᵥ x)) +
          ((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, infiniteNorm2 w (L j))) +
          ((q - n : ℕ) : ℝ) * (Real.log ((n : ℝ) * n.factorial) -
            Real.log (w (Matrix.of fun i j => L (archIndex w i) j).det)) := fun w =>
    abv_sum_le2 w.1 (fun m => (m : ℝ)) (fun m => Nat.cast_nonneg m)
      (fun t f B hB h => infinite_place_sum_le_card_mul w t f B hB h) hn L x hx hxNe (archIndex w) (hInfiniteMem w) (hInfiniteSpec w)
      (InfinitePlace.pos_iff.mpr (hDetAux4 _ (hInfiniteMem w)))
      (mul_pos (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr (Nat.factorial_pos n)))
  have hFinSumLe : ∀ v : FinitePlace K,
      ∑ j, Real.log (finiteNorm2 v x * finiteNorm2 v (L j) / v (L j ⬝ᵥ x)) ≤
        ∑ i, Real.log (finiteNorm2 v x / v (L (finiteIndex3 v i) ⬝ᵥ x)) +
          ((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, finiteNorm2 v (L j))) +
          ((q - n : ℕ) : ℝ) * (Real.log ((1 : ℝ) * 1) -
            Real.log (v (Matrix.of fun i j => L (finiteIndex3 v i) j).det)) := fun v =>
    abv_sum_le2 v.1 (fun _ => (1 : ℝ)) (fun _ => zero_le_one)
      (fun t f B hB h => finite_place_sum_le_one_mul v t f B hB h) hn L x hx hxNe (finiteIndex3 v) (hFiniteMem v) (hFiniteSpec v)
      (FinitePlace.pos_iff.mpr (hDetAux4 _ (hFiniteMem v))) (mul_pos one_pos one_pos)
  have hLogHeightEq : Real.log (relativeMultiplicativeHeight x) = ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm2 w x) +
      ∑ v ∈ U, Real.log (finiteNorm2 v x) := log_relative_height_eq_sum_log_norms x U (hInfNormPos x hx) (hFinNormPos x hx) hxU
  have hG : ∀ j, Real.log (relativeMultiplicativeHeight x) ≤
      ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm2 w x * infiniteNorm2 w (L j) / w (L j ⬝ᵥ x)) +
        ∑ v ∈ U, Real.log (finiteNorm2 v x * finiteNorm2 v (L j) / v (L j ⬝ᵥ x)) := by
    intro j
    have hpf := sum_log_places_eq_zero4 (hxNe j) U (hDotVal j)
    have hnn := sum_log_norms_nonneg (hLNe j) U (fun i h v hWitness => hEntryVal j i h v hWitness)
    have hInfLogEq : ∀ w : InfinitePlace K, Real.log (infiniteNorm2 w x * infiniteNorm2 w (L j) / w (L j ⬝ᵥ x)) =
        Real.log (infiniteNorm2 w x) + Real.log (infiniteNorm2 w (L j)) - Real.log (w (L j ⬝ᵥ x)) := fun w => by
      rw [Real.log_div (mul_pos (hInfNormPos x hx w) (hInfNormPos (L j) (hLNe j) w)).ne'
        (InfinitePlace.pos_iff.mpr (hxNe j)).ne', Real.log_mul (hInfNormPos x hx w).ne' (hInfNormPos (L j) (hLNe j) w).ne']
    have hFinLogEq : ∀ v : FinitePlace K, Real.log (finiteNorm2 v x * finiteNorm2 v (L j) / v (L j ⬝ᵥ x)) =
        Real.log (finiteNorm2 v x) + Real.log (finiteNorm2 v (L j)) - Real.log (v (L j ⬝ᵥ x)) := fun v => by
      rw [Real.log_div (mul_pos (hFinNormPos x hx v) (hFinNormPos (L j) (hLNe j) v)).ne'
        (FinitePlace.pos_iff.mpr (hxNe j)).ne', Real.log_mul (hFinNormPos x hx v).ne' (hFinNormPos (L j) (hLNe j) v).ne']
    rw [hLogHeightEq]
    simp only [hInfLogEq, hFinLogEq, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    linarith
  have hA : (q : ℝ) * Real.log (relativeMultiplicativeHeight x) ≤
      ∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ j, Real.log (infiniteNorm2 w x * infiniteNorm2 w (L j) / w (L j ⬝ᵥ x)) +
        ∑ v ∈ U, ∑ j : Fin q, Real.log (finiteNorm2 v x * finiteNorm2 v (L j) / v (L j ⬝ᵥ x)) := by
    calc (q : ℝ) * Real.log (relativeMultiplicativeHeight x) = ∑ _j : Fin q, Real.log (relativeMultiplicativeHeight x) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ j : Fin q, (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm2 w x * infiniteNorm2 w (L j) / w (L j ⬝ᵥ x)) +
          ∑ v ∈ U, Real.log (finiteNorm2 v x * finiteNorm2 v (L j) / v (L j ⬝ᵥ x))) := Finset.sum_le_sum fun j _ => hG j
      _ = _ := by
          rw [Finset.sum_add_distrib]
          simp only [Finset.mul_sum]
          congr 1 <;> exact Finset.sum_comm
  have hI2 : ∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ j, Real.log (infiniteNorm2 w x * infiniteNorm2 w (L j) / w (L j ⬝ᵥ x)) ≤
      ∑ w : InfinitePlace K, ∑ i, (w.mult : ℝ) * Real.log (infiniteNorm2 w x / w (L (archIndex w i) ⬝ᵥ x)) +
        ∑ w : InfinitePlace K, (w.mult : ℝ) *
          (((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, infiniteNorm2 w (L j))) +
            ((q - n : ℕ) : ℝ) * (Real.log ((n : ℝ) * n.factorial) -
              Real.log (w (Matrix.of fun i j => L (archIndex w i) j).det))) := by
    calc _ ≤ ∑ w : InfinitePlace K, (w.mult : ℝ) * (∑ i, Real.log (infiniteNorm2 w x / w (L (archIndex w i) ⬝ᵥ x)) +
          (((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, infiniteNorm2 w (L j))) +
            ((q - n : ℕ) : ℝ) * (Real.log ((n : ℝ) * n.factorial) -
              Real.log (w (Matrix.of fun i j => L (archIndex w i) j).det)))) :=
          Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (by linarith [hInfSumLe w]) (Nat.cast_nonneg _)
      _ = _ := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [mul_add, Finset.mul_sum]
  have hTSumLe : ∑ v ∈ T, ∑ j : Fin q, Real.log (finiteNorm2 v x * finiteNorm2 v (L j) / v (L j ⬝ᵥ x)) ≤
      ∑ v ∈ T, ∑ i, Real.log (finiteNorm2 v x / v (L (finiteIndex3 v i) ⬝ᵥ x)) +
        ∑ v ∈ T, (((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, finiteNorm2 v (L j))) +
          ((q - n : ℕ) : ℝ) * (Real.log ((1 : ℝ) * 1) - Real.log (v (Matrix.of fun i j => L (finiteIndex3 v i) j).det))) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun v _ => by linarith [hFinSumLe v]
  have ha0 : 0 ≤ (n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1) := by positivity
  have hSubNonneg : 0 ≤ ((q - n : ℕ) : ℝ) := Nat.cast_nonneg _
  have hDetLogLe : ∀ w : InfinitePlace K, -Real.log (w (Matrix.of fun i j => L (archIndex w i) j).det) ≤
      ∑ s : Fin n → Fin q, Real.posLog (w (Matrix.of fun i j => L (s i) j).det)⁻¹ := by
    intro w
    have h0 := Real.posLog_sub_posLog_inv (x := w (Matrix.of fun i j => L (archIndex w i) j).det)
    have h1 := Real.posLog_nonneg (x := w (Matrix.of fun i j => L (archIndex w i) j).det)
    have h2 : Real.posLog (w (Matrix.of fun i j => L (archIndex w i) j).det)⁻¹ ≤
        ∑ s : Fin n → Fin q, Real.posLog (w (Matrix.of fun i j => L (s i) j).det)⁻¹ :=
      Finset.single_le_sum (f := fun (s : Fin n → Fin q) => Real.posLog (w (Matrix.of fun i j => L (s i) j).det)⁻¹)
        (fun s _ => Real.posLog_nonneg) (Finset.mem_univ (archIndex w))
    linarith
  have hDF : ∀ v : FinitePlace K, -Real.log (v (Matrix.of fun i j => L (finiteIndex3 v i) j).det) ≤
      ∑ s : Fin n → Fin q, Real.posLog (v (Matrix.of fun i j => L (s i) j).det)⁻¹ := by
    intro v
    have h0 := Real.posLog_sub_posLog_inv (x := v (Matrix.of fun i j => L (finiteIndex3 v i) j).det)
    have h1 := Real.posLog_nonneg (x := v (Matrix.of fun i j => L (finiteIndex3 v i) j).det)
    have h2 : Real.posLog (v (Matrix.of fun i j => L (finiteIndex3 v i) j).det)⁻¹ ≤
        ∑ s : Fin n → Fin q, Real.posLog (v (Matrix.of fun i j => L (s i) j).det)⁻¹ :=
      Finset.single_le_sum (f := fun (s : Fin n → Fin q) => Real.posLog (v (Matrix.of fun i j => L (s i) j).det)⁻¹)
        (fun s _ => Real.posLog_nonneg) (Finset.mem_univ (finiteIndex3 v))
    linarith
  have hInfBound : ∑ w : InfinitePlace K, (w.mult : ℝ) *
        (((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, infiniteNorm2 w (L j))) +
          ((q - n : ℕ) : ℝ) * (Real.log ((n : ℝ) * n.factorial) -
            Real.log (w (Matrix.of fun i j => L (archIndex w i) j).det))) ≤
      ((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) *
          ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (max 1 (⨆ j, infiniteNorm2 w (L j))) +
        ((q - n : ℕ) : ℝ) * ((Module.finrank ℚ K : ℝ) * Real.log ((n : ℝ) * n.factorial)) +
        ((q - n : ℕ) : ℝ) * ∑ w : InfinitePlace K, (w.mult : ℝ) *
          ∑ s : Fin n → Fin q, Real.posLog (w (Matrix.of fun i j => L (s i) j).det)⁻¹ := by
    calc _ ≤ ∑ w : InfinitePlace K, (w.mult : ℝ) *
          (((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, infiniteNorm2 w (L j))) +
            ((q - n : ℕ) : ℝ) * (Real.log ((n : ℝ) * n.factorial) +
              ∑ s : Fin n → Fin q, Real.posLog (w (Matrix.of fun i j => L (s i) j).det)⁻¹)) :=
          Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
            (by linarith [mul_le_mul_of_nonneg_left (hDetLogLe w) hSubNonneg]) (Nat.cast_nonneg _)
      _ = _ := by
          have e : ∀ w : InfinitePlace K, (w.mult : ℝ) *
              (((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, infiniteNorm2 w (L j))) +
                ((q - n : ℕ) : ℝ) * (Real.log ((n : ℝ) * n.factorial) +
                  ∑ s : Fin n → Fin q, Real.posLog (w (Matrix.of fun i j => L (s i) j).det)⁻¹)) =
              ((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * ((w.mult : ℝ) * Real.log (max 1 (⨆ j, infiniteNorm2 w (L j)))) +
                ((q - n : ℕ) : ℝ) * Real.log ((n : ℝ) * n.factorial) * (w.mult : ℝ) +
                ((q - n : ℕ) : ℝ) * ((w.mult : ℝ) *
                  ∑ s : Fin n → Fin q, Real.posLog (w (Matrix.of fun i j => L (s i) j).det)⁻¹) := fun w => by ring
          rw [Finset.sum_congr rfl fun w _ => e w, Finset.sum_add_distrib, Finset.sum_add_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hSumMultEqFinrank]
          ring
  have hSumLog : ∑ v ∈ T, (((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, finiteNorm2 v (L j))) +
          ((q - n : ℕ) : ℝ) * (Real.log ((1 : ℝ) * 1) - Real.log (v (Matrix.of fun i j => L (finiteIndex3 v i) j).det))) ≤
      ((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * ∑ v ∈ U, Real.log (max 1 (⨆ j, finiteNorm2 v (L j))) +
        ((q - n : ℕ) : ℝ) * ∑ v ∈ U, ∑ s : Fin n → Fin q, Real.posLog (v (Matrix.of fun i j => L (s i) j).det)⁻¹ := by
    have hLogOneMulOne : Real.log ((1 : ℝ) * 1) = 0 := by norm_num
    calc _ ≤ ∑ v ∈ T, (((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, finiteNorm2 v (L j))) +
          ((q - n : ℕ) : ℝ) * ∑ s : Fin n → Fin q, Real.posLog (v (Matrix.of fun i j => L (s i) j).det)⁻¹) :=
          Finset.sum_le_sum fun v _ => by
            rw [hLogOneMulOne]; linarith [mul_le_mul_of_nonneg_left (hDF v) hSubNonneg]
      _ ≤ ∑ v ∈ U, (((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, finiteNorm2 v (L j))) +
          ((q - n : ℕ) : ℝ) * ∑ s : Fin n → Fin q, Real.posLog (v (Matrix.of fun i j => L (s i) j).det)⁻¹) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (by rw [hT]; exact Finset.filter_subset _ _) fun v _ _ => ?_
          exact add_nonneg (mul_nonneg ha0 (Real.log_nonneg (le_max_left _ _)))
            (mul_nonneg hSubNonneg (Finset.sum_nonneg fun s _ => Real.posLog_nonneg))
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hSM := sum_log_max_norms_le_list_height_mul hn L U hEntryVal
  have hP : ∑ w : InfinitePlace K, (w.mult : ℝ) *
        ∑ s : Fin n → Fin q, Real.posLog (w (Matrix.of fun i j => L (s i) j).det)⁻¹ +
      ∑ v ∈ U, ∑ s : Fin n → Fin q, Real.posLog (v (Matrix.of fun i j => L (s i) j).det)⁻¹ ≤
      (q : ℝ) ^ n * ((Module.finrank ℚ K : ℝ) * Real.log n.factorial +
        n * (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (max 1 (⨆ j, infiniteNorm2 w (L j))) +
          ∑ v ∈ U, Real.log (max 1 (⨆ j, finiteNorm2 v (L j))))) := by
    have hDetSumBound : ∑ w : InfinitePlace K, (w.mult : ℝ) *
          ∑ s : Fin n → Fin q, Real.posLog (w (Matrix.of fun i j => L (s i) j).det)⁻¹ +
        ∑ v ∈ U, ∑ s : Fin n → Fin q, Real.posLog (v (Matrix.of fun i j => L (s i) j).det)⁻¹ =
        ∑ s : Fin n → Fin q, (∑ w : InfinitePlace K, (w.mult : ℝ) *
          Real.posLog (w (Matrix.of fun i j => L (s i) j).det)⁻¹ +
          ∑ v ∈ U, Real.posLog (v (Matrix.of fun i j => L (s i) j).det)⁻¹) := by
      rw [Finset.sum_add_distrib]
      simp only [Finset.mul_sum]
      congr 1 <;> exact Finset.sum_comm
    rw [hDetSumBound]
    calc _ ≤ ∑ _s : Fin n → Fin q, ((Module.finrank ℚ K : ℝ) * Real.log n.factorial +
          n * (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (max 1 (⨆ j, infiniteNorm2 w (L j))) +
            ∑ v ∈ U, Real.log (max 1 (⨆ j, finiteNorm2 v (L j))))) :=
          Finset.sum_le_sum fun s _ => sum_pos_log_det_le_of_selected_forms L s U (hDetVal s)
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_pow]
  obtain ⟨hNonvanish, hD0, -, -⟩ := list_height_and_log_bounds K n q L ∅
  have hBound := frame_error_le_constant_mul hn hnLeQ2 hNonvanish
  have hHeightLe : 1 + listHeight2 L ≤ hhNonneg2 L := by unfold hhNonneg2; linarith
  have hCastNonneg2 : (0 : ℝ) ≤ frameInequalityConstant n q := Nat.cast_nonneg _
  set infSum := ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (max 1 (⨆ j, infiniteNorm2 w (L j))) with hSI
  set finSum := ∑ v ∈ U, Real.log (max 1 (⨆ j, finiteNorm2 v (L j))) with hSAux5
  have hSumNonneg2 : 0 ≤ infSum + finSum := by
    rw [hSI, hSAux5]
    exact add_nonneg (Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (le_max_left _ _)))
      (Finset.sum_nonneg fun v _ => Real.log_nonneg (le_max_left _ _))
  have hnNonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hPowNonneg : (0 : ℝ) ≤ (q : ℝ) ^ n := by positivity
  have h1 : ((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * (infSum + finSum) ≤
      ((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * (q * ((Module.finrank ℚ K : ℝ) * listHeight2 L)) :=
    mul_le_mul_of_nonneg_left hSM ha0
  have h3 : ((q - n : ℕ) : ℝ) * ((q : ℝ) ^ n * ((Module.finrank ℚ K : ℝ) * Real.log n.factorial + n * (infSum + finSum))) ≤
      ((q - n : ℕ) : ℝ) * ((q : ℝ) ^ n * ((Module.finrank ℚ K : ℝ) * Real.log n.factorial +
        n * (q * ((Module.finrank ℚ K : ℝ) * listHeight2 L)))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hSM hnNonneg)) hPowNonneg) hSubNonneg
  have h2 := mul_le_mul_of_nonneg_left hP hSubNonneg
  have h4 := mul_le_mul_of_nonneg_left (hBound.trans (mul_le_mul_of_nonneg_left hHeightLe hCastNonneg2)) hFinrankPos.le
  have hLogHeightLe : (q : ℝ) * Real.log (relativeMultiplicativeHeight x) ≤
      ((∑ w : InfinitePlace K, ∑ i, (w.mult : ℝ) * Real.log (infiniteNorm2 w x / w (L (archIndex w i) ⬝ᵥ x))) +
        ∑ v ∈ T, ∑ i, Real.log (finiteNorm2 v x / v (L (finiteIndex3 v i) ⬝ᵥ x))) +
      truncatedCountingSum L x * (Module.finrank ℚ K : ℝ) - (n.choose 2 : ℝ) * Real.log (placesNormProduct T) +
      (frameInequalityConstant n q : ℝ) * hhNonneg2 L * (Module.finrank ℚ K : ℝ) := by
    linarith [hA, hSumEq, hI2, hTSumLe, hInfBound, hSumLog, h1, h2, h3, h4]
  have hFinrankMul : (Module.finrank ℚ K : ℝ) * (Module.finrank ℚ K : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hFinrankPos.ne'
  show (q : ℝ) * (Real.log (relativeMultiplicativeHeight x) / (Module.finrank ℚ K : ℝ)) ≤
    ((∑ w : InfinitePlace K, ∑ i, (w.mult : ℝ) * Real.log (infiniteNorm2 w x / w (L (archIndex w i) ⬝ᵥ x))) +
        ∑ v ∈ T, ∑ i, Real.log (finiteNorm2 v x / v (L (finiteIndex3 v i) ⬝ᵥ x))) / (Module.finrank ℚ K : ℝ) +
      truncatedCountingSum L x - (n.choose 2 : ℝ) * (Real.log (placesNormProduct T) / (Module.finrank ℚ K : ℝ)) +
      (frameInequalityConstant n q : ℝ) * hhNonneg2 L
  calc (q : ℝ) * (Real.log (relativeMultiplicativeHeight x) / (Module.finrank ℚ K : ℝ)) =
        (q : ℝ) * Real.log (relativeMultiplicativeHeight x) * (Module.finrank ℚ K : ℝ)⁻¹ := by ring
    _ ≤ (((∑ w : InfinitePlace K, ∑ i, (w.mult : ℝ) * Real.log (infiniteNorm2 w x / w (L (archIndex w i) ⬝ᵥ x))) +
        ∑ v ∈ T, ∑ i, Real.log (finiteNorm2 v x / v (L (finiteIndex3 v i) ⬝ᵥ x))) +
      truncatedCountingSum L x * (Module.finrank ℚ K : ℝ) - (n.choose 2 : ℝ) * Real.log (placesNormProduct T) +
      (frameInequalityConstant n q : ℝ) * hhNonneg2 L * (Module.finrank ℚ K : ℝ)) * (Module.finrank ℚ K : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_right hLogHeightLe (inv_nonneg.mpr hFinrankPos.le)
    _ = _ := by
        rw [show ∀ a b c e : ℝ, (a + b * (Module.finrank ℚ K : ℝ) - c + e * (Module.finrank ℚ K : ℝ)) *
            (Module.finrank ℚ K : ℝ)⁻¹ = a * (Module.finrank ℚ K : ℝ)⁻¹ +
              b * ((Module.finrank ℚ K : ℝ) * (Module.finrank ℚ K : ℝ)⁻¹) - c * (Module.finrank ℚ K : ℝ)⁻¹ +
              e * ((Module.finrank ℚ K : ℝ) * (Module.finrank ℚ K : ℝ)⁻¹) from fun a b c e => by ring, hFinrankMul]
        ring

end ArithmeticCore.Roth2.Subspace2
