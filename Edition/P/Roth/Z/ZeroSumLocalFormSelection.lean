/- Reading edition
Proves a logarithmic ratio inequality, independence of coordinate forms omitting one index
and a tail evaluation identity, then selects local linear forms at each place for
nondegenerate zero sums.
-/

module
public import P.Roth.Z.ZeroSumProximityAndBoundDefinitions

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField

variable {K : Type} [Field K] [NumberField K]

private theorem log_sum_le_sum_log_div {n : ℕ} (f : Fin (n + 1) → ℝ) (hf : ∀ r, 0 < f r)
    (k : Fin (n + 1)) {a c : ℝ} (hc : 0 < c) (ha : f k ≤ c * a) :
    ((n : ℝ) + 1) * Real.log (f k) - ∑ r, Real.log (f r) - n * Real.log c ≤
      ∑ i : Fin n, Real.log (a / f (k.succAbove i)) := by
  have ha0 : 0 < a := pos_of_mul_pos_right ((hf k).trans_le ha) hc.le
  have hLogFkLe : Real.log (f k) ≤ Real.log c + Real.log a := by
    rw [← Real.log_mul hc.ne' ha0.ne']
    exact Real.log_le_log (hf k) ha
  have hsplit : ∑ r, Real.log (f r) = Real.log (f k) + ∑ i : Fin n, Real.log (f (k.succAbove i)) :=
    Fin.sum_univ_succAbove _ k
  have hSumLogRatio : ∑ i : Fin n, Real.log (a / f (k.succAbove i)) =
      n * Real.log a - ∑ i : Fin n, Real.log (f (k.succAbove i)) := by
    rw [Finset.sum_congr rfl fun i _ => Real.log_div ha0.ne' (hf (k.succAbove i)).ne',
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [hSumLogRatio, hsplit]
  nlinarith [mul_le_mul_of_nonneg_left hLogFkLe hn]

private theorem linearIndependent_sumAndCoordinateForms (n : ℕ) (k : Fin (n + 1)) :
    LinearIndependent K fun i => sumAndCoordinateForms (K := K) n (k.succAbove i) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  obtain ⟨G, hGAtK, hGSuccAbove⟩ : ∃ G : Fin (n + 1) → K, G k = 0 ∧ ∀ i, G (k.succAbove i) = g i :=
    ⟨Fin.insertNth k 0 g, Fin.insertNth_apply_same _ _ _, Fin.insertNth_apply_succAbove _ _ _⟩
  have hsum : ∑ r, G r • sumAndCoordinateForms (K := K) n r = 0 := by
    rw [Fin.sum_univ_succAbove _ k, hGAtK, zero_smul, zero_add]
    simpa only [hGSuccAbove] using hg
  have hGAddSucc : ∀ j : Fin n, G 0 + G j.succ = 0 := by
    intro j
    have h := congrFun hsum j
    simpa [Finset.sum_apply, sumAndCoordinateForms, Fin.sum_univ_succ, Fin.succ_ne_zero, Fin.succ_inj] using h
  have h0 : G 0 = 0 := by
    by_cases hk : k = 0
    · exact hk ▸ hGAtK
    · obtain ⟨s, rfl⟩ := Fin.exists_succ_eq.mpr hk
      have := hGAddSucc s
      rw [hGAtK, add_zero] at this
      exact this
  have hG : ∀ r, G r = 0 := by
    intro r
    refine Fin.cases h0 (fun j => ?_) r
    have := hGAddSucc j
    rw [h0, zero_add] at this
    exact this
  intro i
  rw [← hGSuccAbove i]
  exact hG _

private theorem sumAndCoordinateForms_dotProduct {n : ℕ} (x : Fin (n + 1) → K) (hx : ∑ i, x i = 0)
    (r : Fin (n + 1)) :
    sumAndCoordinateForms n r ⬝ᵥ (fun j : Fin n => x j.succ) = if r = 0 then -x 0 else x r := by
  rw [Fin.sum_univ_succ] at hx
  refine Fin.cases ?_ (fun s => ?_) r
  · simp [dotProduct, sumAndCoordinateForms]
    linear_combination hx
  · simp [dotProduct, sumAndCoordinateForms, Fin.succ_ne_zero, Fin.succ_inj]

theorem zero_sum_frame_proximity_bound : zeroSumFrameProximityBound := by
  classical
  intro K _ _ n hn x hsum hCoordCondition
  have hx0 : ∀ r, x r ≠ 0 := by
    intro r
    have h := hCoordCondition {r} (Finset.singleton_nonempty r) (by
      intro h
      have := congrArg Finset.card h
      rw [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at this
      omega)
    simpa using h
  have hDotProduct := sumAndCoordinateForms_dotProduct x hsum
  have hInfiniteDotEq : ∀ (w : InfinitePlace K) r,
      w (sumAndCoordinateForms n r ⬝ᵥ (fun j : Fin n => x j.succ)) = w (x r) := by
    intro w r
    rw [hDotProduct r]
    split_ifs with h
    · rw [h, InfinitePlace.coe_apply, InfinitePlace.coe_apply, AbsoluteValue.map_neg]
    · rfl
  have hFiniteDotEq : ∀ (v : FinitePlace K) r,
      v (sumAndCoordinateForms n r ⬝ᵥ (fun j : Fin n => x j.succ)) = v (x r) := by
    intro v r
    rw [hDotProduct r]
    split_ifs with h
    · rw [h, FinitePlace.coe_apply, FinitePlace.coe_apply, AbsoluteValue.map_neg]
    · rfl
  have hZeroEqNegSum : x 0 = -∑ j : Fin n, x j.succ := by
    rw [Fin.sum_univ_succ] at hsum
    linear_combination hsum
  have hCastNPos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hInfiniteNormAttained : ∀ w : InfinitePlace K, ∃ k, w (x k) = infiniteNorm2 w x := fun w => exists_eq_ciSup_of_finite
  have hFiniteNormAttained : ∀ v : FinitePlace K, ∃ k, v (x k) = finiteNorm2 v x := fun v => exists_eq_ciSup_of_finite
  choose infChoice hInfiniteNormAttained using hInfiniteNormAttained
  choose finChoice hFiniteNormAttained using hFiniteNormAttained
  have hInfiniteNormPos : ∀ w : InfinitePlace K, 0 < infiniteNorm2 w x := fun w => by
    rw [← hInfiniteNormAttained w]; exact InfinitePlace.pos_iff.mpr (hx0 _)
  have hFiniteNormPos : ∀ v : FinitePlace K, 0 < finiteNorm2 v x := fun v => by
    rw [← hFiniteNormAttained v]; exact FinitePlace.pos_iff.mpr (hx0 _)
  have hInfiniteNormLeTail : ∀ w : InfinitePlace K, infiniteNorm2 w x ≤ n * infiniteNorm2 w (fun j : Fin n => x j.succ) := by
    intro w
    have hy : ∀ j : Fin n, w (x j.succ) ≤ infiniteNorm2 w (fun j : Fin n => x j.succ) := fun j =>
      le_ciSup (Finite.bddAbove_range (fun j : Fin n => w (x j.succ))) j
    have hy0 : 0 ≤ infiniteNorm2 w (fun j : Fin n => x j.succ) :=
      (apply_nonneg w _).trans (hy ⟨0, by omega⟩)
    show (⨆ i, w (x i)) ≤ _
    refine ciSup_le fun r => ?_
    refine Fin.cases ?_ (fun s => ?_) r
    · show w (x 0) ≤ _
      rw [hZeroEqNegSum, InfinitePlace.coe_apply, AbsoluteValue.map_neg]
      refine (AbsoluteValue.sum_le _ _ _).trans ?_
      refine (Finset.sum_le_sum fun j _ => hy j).trans ?_
      simp
    · exact (hy s).trans (le_mul_of_one_le_left hy0 hn1)
  have hFiniteNormLeTail : ∀ v : FinitePlace K, finiteNorm2 v x ≤ 1 * finiteNorm2 v (fun j : Fin n => x j.succ) := by
    intro v
    rw [one_mul]
    have hy : ∀ j : Fin n, v (x j.succ) ≤ finiteNorm2 v (fun j : Fin n => x j.succ) := fun j =>
      le_ciSup (Finite.bddAbove_range (fun j : Fin n => v (x j.succ))) j
    have hy0 : 0 ≤ finiteNorm2 v (fun j : Fin n => x j.succ) :=
      (apply_nonneg v _).trans (hy ⟨0, by omega⟩)
    show (⨆ i, v (x i)) ≤ _
    refine ciSup_le fun r => ?_
    refine Fin.cases ?_ (fun s => hy s) r
    show v (x 0) ≤ _
    rw [hZeroEqNegSum, FinitePlace.coe_apply, AbsoluteValue.map_neg, ← FinitePlace.coe_apply]
    exact Finset.sum_induction _ (fun z => v z ≤ finiteNorm2 v (fun j : Fin n => x j.succ))
      (fun a b ha hb => (FinitePlace.add_le v a b).trans (max_le ha hb)) (by simpa using hy0)
      (fun j _ => hy j)
  have hU : (⋃ r, Function.mulSupport fun v : FinitePlace K => v (x r)).Finite :=
    Set.finite_iUnion fun r => FinitePlace.hasFiniteMulSupport (hx0 r)
  set U := hU.toFinset
  have hSupportSub : ∀ r, Function.mulSupport (fun v : FinitePlace K => v (x r)) ⊆ (U : Set (FinitePlace K)) :=
    fun r v hWitness => Finset.mem_coe.mpr (hU.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨r, hWitness⟩))
  have hCoordEqOneOffU : ∀ v, v ∉ U → ∀ r, v (x r) = 1 := by
    intro v hWitness r
    by_contra h
    exact hWitness (Finset.mem_coe.mp (hSupportSub r (Function.mem_mulSupport.mpr h)))
  set P : FinitePlace K → Prop := fun v => ∃ i j, v (x i) ≠ v (x j) with hPEq
  have hFiniteNormEqCoord : ∀ v, ¬ P v → ∀ r, finiteNorm2 v x = v (x r) := by
    intro v hWitness r
    simp only [hPEq, not_exists, not_not] at hWitness
    unfold finiteNorm2
    rw [show (fun i => v (x i)) = fun _ => v (x r) from funext fun i => hWitness i r]
    exact ciSup_const
  have hPMemU : ∀ v, P v → v ∈ U := by
    intro v hWitness
    by_contra h
    obtain ⟨i, j, hij⟩ := hWitness
    exact hij (by rw [hCoordEqOneOffU v h i, hCoordEqOneOffU v h j])
  set T := U.filter P with hTDef
  refine ⟨T, fun w => (infChoice w).succAbove, fun v => (finChoice v).succAbove,
    And.intro (fun w => linearIndependent_sumAndCoordinateForms n _)
      (fun v _ => linearIndependent_sumAndCoordinateForms n _), ?_, ?_⟩
  ·
    unfold placesNormProduct logRadical2
    congr 1
    rw [Real.log_prod fun v _ => Nat.cast_ne_zero.mpr
      (Ideal.absNorm_eq_zero_iff.not.mpr v.maximalIdeal.ne_bot)]
    rw [finsum_eq_sum_of_support_subset (s := U), hTDef, Finset.sum_filter]
    intro v hWitness
    rw [Function.mem_support] at hWitness
    refine Finset.mem_coe.mpr (hPMemU v ?_)
    by_contra h
    exact hWitness (if_neg h)
  ·
    set d : ℝ := (Module.finrank ℚ K : ℝ) with hd
    have hdPos : 0 < d := by rw [hd]; exact_mod_cast Module.finrank_pos
    have hSumMultEqD : ∑ w : InfinitePlace K, (w.mult : ℝ) = d := by
      rw [hd]; exact_mod_cast InfinitePlace.sum_mult_eq
    have hProdSupportSub : Function.mulSupport (fun v : FinitePlace K => finiteNorm2 v x) ⊆ (U : Set (FinitePlace K)) := by
      intro v hWitness
      by_contra h
      apply Function.mem_mulSupport.mp hWitness
      have hP : ¬ P v := fun hp => h (Finset.mem_coe.mpr (hPMemU v hp))
      rw [hFiniteNormEqCoord v hP 0, hCoordEqOneOffU v (fun h' => h (Finset.mem_coe.mpr h')) 0]
    have hLogHeightEq : Real.log (relativeMultiplicativeHeight x) = ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm2 w x) +
        ∑ v ∈ U, Real.log (finiteNorm2 v x) := by
      unfold relativeMultiplicativeHeight
      rw [finprod_eq_prod_of_mulSupport_subset _ hProdSupportSub]
      rw [Real.log_mul (Finset.prod_ne_zero_iff.mpr fun w _ => (pow_pos (hInfiniteNormPos w) _).ne')
        (Finset.prod_ne_zero_iff.mpr fun v _ => (hFiniteNormPos v).ne'),
        Real.log_prod fun w _ => (pow_pos (hInfiniteNormPos w) _).ne', Real.log_prod fun v _ => (hFiniteNormPos v).ne']
      simp only [Real.log_pow]
    have hpf : ∀ r, ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w (x r)) +
        ∑ v ∈ U, Real.log (v (x r)) = 0 := by
      intro r
      have h := prod_abs_eq_one (hx0 r)
      rw [finprod_eq_prod_of_mulSupport_subset _ (hSupportSub r)] at h
      have h' := congrArg Real.log h
      rw [Real.log_one, Real.log_mul (Finset.prod_ne_zero_iff.mpr fun w _ =>
          (pow_pos (InfinitePlace.pos_iff.mpr (hx0 r)) _).ne')
        (Finset.prod_ne_zero_iff.mpr fun v _ => (FinitePlace.pos_iff.mpr (hx0 r)).ne'),
        Real.log_prod fun w _ => (pow_pos (InfinitePlace.pos_iff.mpr (hx0 r)) _).ne',
        Real.log_prod fun v _ => (FinitePlace.pos_iff.mpr (hx0 r)).ne'] at h'
      simpa only [Real.log_pow] using h'
    set e : ℝ := ∑ v ∈ U.filter (fun v => ¬ P v), Real.log (finiteNorm2 v x) with he
    have hSumLogNormU : ∑ v ∈ U, Real.log (finiteNorm2 v x) = ∑ v ∈ T, Real.log (finiteNorm2 v x) + e := by
      rw [he, hTDef, Finset.sum_filter_add_sum_filter_not]
    have hSumLogCoordU : ∀ r, ∑ v ∈ U, Real.log (v (x r)) = ∑ v ∈ T, Real.log (v (x r)) + e := by
      intro r
      rw [← Finset.sum_filter_add_sum_filter_not U P, he, ← hTDef]
      congr 1
      exact Finset.sum_congr rfl fun v hWitness => by rw [hFiniteNormEqCoord v (Finset.mem_filter.mp hWitness).2 r]
    have hA : ∀ w : InfinitePlace K, ((n : ℝ) + 1) * Real.log (infiniteNorm2 w x) -
        ∑ r, Real.log (w (x r)) - n * Real.log n ≤
        ∑ i : Fin n, Real.log (infiniteNorm2 w (fun j : Fin n => x j.succ) /
          w (sumAndCoordinateForms n ((infChoice w).succAbove i) ⬝ᵥ (fun j : Fin n => x j.succ))) := by
      intro w
      simp only [hInfiniteDotEq]
      rw [← hInfiniteNormAttained w]
      exact log_sum_le_sum_log_div (fun r => w (x r)) (fun r => InfinitePlace.pos_iff.mpr (hx0 r))
        (infChoice w) hCastNPos (by show w (x (infChoice w)) ≤ _; rw [hInfiniteNormAttained w]; exact hInfiniteNormLeTail w)
    have hB : ∀ v : FinitePlace K, ((n : ℝ) + 1) * Real.log (finiteNorm2 v x) - ∑ r, Real.log (v (x r)) ≤
        ∑ i : Fin n, Real.log (finiteNorm2 v (fun j : Fin n => x j.succ) /
          v (sumAndCoordinateForms n ((finChoice v).succAbove i) ⬝ᵥ (fun j : Fin n => x j.succ))) := by
      intro v
      simp only [hFiniteDotEq]
      rw [← hFiniteNormAttained v]
      have := log_sum_le_sum_log_div (fun r => v (x r)) (fun r => FinitePlace.pos_iff.mpr (hx0 r))
        (finChoice v) one_pos (by show v (x (finChoice v)) ≤ _; rw [hFiniteNormAttained v]; exact hFiniteNormLeTail v)
      simpa only [Real.log_one, mul_zero, sub_zero] using this
    have hInfiniteLogDiff : ((n : ℝ) + 1) * ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm2 w x) -
        ∑ r, ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w (x r)) - d * (n * Real.log n) ≤
        ∑ w : InfinitePlace K, ∑ i : Fin n, (w.mult : ℝ) *
          Real.log (infiniteNorm2 w (fun j : Fin n => x j.succ) /
            w (sumAndCoordinateForms n ((infChoice w).succAbove i) ⬝ᵥ (fun j : Fin n => x j.succ))) := by
      have hle := Finset.sum_le_sum fun (w : InfinitePlace K) (_ : w ∈ Finset.univ) =>
        mul_le_mul_of_nonneg_left (hA w) (Nat.cast_nonneg (w.mult))
      refine le_of_eq_of_le ?_ (hle.trans_eq (Finset.sum_congr rfl fun w _ => by rw [Finset.mul_sum]))
      rw [← hSumMultEqD, Finset.mul_sum, Finset.sum_comm, Finset.sum_mul, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← Finset.mul_sum]
      ring
    have hFiniteLogDiffLe : ((n : ℝ) + 1) * ∑ v ∈ T, Real.log (finiteNorm2 v x) - ∑ r, ∑ v ∈ T, Real.log (v (x r)) ≤
        ∑ v ∈ T, ∑ i : Fin n, Real.log (finiteNorm2 v (fun j : Fin n => x j.succ) /
          v (sumAndCoordinateForms n ((finChoice v).succAbove i) ⬝ᵥ (fun j : Fin n => x j.succ))) := by
      refine le_of_eq_of_le ?_ (Finset.sum_le_sum fun v (_ : v ∈ T) => hB v)
      rw [Finset.mul_sum, Finset.sum_comm, ← Finset.sum_sub_distrib]
    have hSumCoordLogs : ∑ r, ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w (x r)) +
        ∑ r, ∑ v ∈ T, Real.log (v (x r)) = -(((n : ℝ) + 1) * e) := by
      rw [← Finset.sum_add_distrib]
      have : ∀ r, ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w (x r)) +
          ∑ v ∈ T, Real.log (v (x r)) = -e := fun r => by linarith [hpf r, hSumLogCoordU r]
      simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    unfold frameProximitySum absoluteLogProjectiveHeight
    beta_reduce
    rw [← hd, le_div_iff₀ hdPos]
    have hgoal : (((n : ℝ) + 1) * (Real.log (relativeMultiplicativeHeight x) / d) - n * Real.log n) * d =
        ((n : ℝ) + 1) * Real.log (relativeMultiplicativeHeight x) - d * (n * Real.log n) := by
      first | (field_simp; ring) | field_simp
    rw [hgoal, hLogHeightEq, hSumLogNormU]
    linarith [hInfiniteLogDiff, hFiniteLogDiffLe, hSumCoordLogs]

end ArithmeticCore.Roth2.Subspace2
