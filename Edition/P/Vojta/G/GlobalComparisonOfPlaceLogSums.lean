/- Reading edition
Combines local absolute value comparisons with the product formula and a finite sum
expression for height to bound the difference between two place sums.
-/

module
public import P.Vojta.P.PolynomialRelationsAndTowerHeights
public import Mathlib

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.SmallHeight
open NumberField Height Module StatementData

variable {F : Type} [Field F] [NumberField F]

def localLogHeight {η : Type} [Fintype η] (y : η → F) (w : AbsoluteValue F ℝ) : ℝ :=
  ∑ k, Real.log (max (w (y k)) 1)

theorem logHeight_one_eq_place_sum (x : F) (S : Finset (FinitePlace F))
    (hS : ∀ w : FinitePlace F, w ∉ S → max (w x) 1 = 1) :
    logHeight₁ x = ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (max (v x) 1) +
      ∑ w ∈ S, Real.log (max (w x) 1) := by
  have hpos : ∀ t : ℝ, 0 < max t 1 := fun t => lt_of_lt_of_le one_pos (le_max_right _ _)
  have hfin : ∏ᶠ w : FinitePlace F, max (w x) 1 = ∏ w ∈ S, max (w x) 1 := by
    apply finprod_eq_prod_of_mulSupport_subset
    intro w hw
    by_contra h
    exact hw (hS w h)
  have h1 : Real.log (∏ v : InfinitePlace F, max (v x) 1 ^ v.mult) =
      ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (max (v x) 1) := by
    rw [Real.log_prod]
    · simp only [Real.log_pow]
    · intro v _
      exact (pow_pos (hpos _) _).ne'
  have h2 : Real.log (∏ w ∈ S, max (w x) 1) = ∑ w ∈ S, Real.log (max (w x) 1) := by
    rw [Real.log_prod]
    intro w _
    exact (hpos _).ne'
  show Real.log (mulHeight₁ x) = _
  rw [NumberField.mulHeight₁_eq, hfin,
    Real.log_mul (Finset.prod_pos fun v _ => pow_pos (hpos _) _).ne' (Finset.prod_pos fun w _ => hpos _).ne', h1, h2]

theorem log_product_formula_finset (ψ : F) (hψ : ψ ≠ 0) (S : Finset (FinitePlace F))
    (hS : ∀ w : FinitePlace F, w ∉ S → w ψ = 1) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v ψ) + ∑ w ∈ S, Real.log (w ψ) = 0 := by
  have hPsiInfinitePos : ∀ v : InfinitePlace F, 0 < v ψ := fun v => v.1.pos hψ
  have hw : ∀ w : FinitePlace F, 0 < w ψ := fun w => w.1.pos hψ
  have hfin : ∏ᶠ w : FinitePlace F, w ψ = ∏ w ∈ S, w ψ := by
    apply finprod_eq_prod_of_mulSupport_subset
    intro w hw'
    by_contra h
    exact hw' (hS w h)
  have hProductFormula := NumberField.prod_abs_eq_one hψ
  rw [hfin] at hProductFormula
  have h := congrArg Real.log hProductFormula
  rw [Real.log_one, Real.log_mul (Finset.prod_pos fun v _ => pow_pos (hPsiInfinitePos v) _).ne'
    (Finset.prod_pos fun w _ => hw w).ne', Real.log_prod, Real.log_prod] at h
  · simpa only [Real.log_pow] using h
  · intro w _
    exact (hw w).ne'
  · intro v _
    exact (pow_pos (hPsiInfinitePos v) _).ne'

theorem place_log_sum_comparison : numberFieldTransferStatement := by
  intro F B B' τ τ' η _ _ _ _ _ _ j u j' u' y ψ N hψ hj hu H a b
  classical
  have hLogSizeNonneg : ∀ w : AbsoluteValue F ℝ, 0 ≤ localLogHeight y w :=
    fun w => Finset.sum_nonneg fun k _ => Real.log_nonneg (le_max_right _ _)
  have hμ1 : ∀ w : AbsoluteValue F ℝ, 1 ≤ Real.exp (localLogHeight y w) := fun w => Real.one_le_exp (hLogSizeNonneg w)
  have hYLeExpLogSize : ∀ (w : AbsoluteValue F ℝ) k, w (y k) ≤ Real.exp (localLogHeight y w) := by
    intro w k
    have hpos : 0 < max (w (y k)) 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    calc w (y k) ≤ max (w (y k)) 1 := le_max_left _ _
      _ = Real.exp (Real.log (max (w (y k)) 1)) := (Real.exp_log hpos).symm
      _ ≤ Real.exp (localLogHeight y w) := Real.exp_le_exp.mpr
          (Finset.single_le_sum (f := fun k => Real.log (max (w (y k)) 1))
            (fun k _ => Real.log_nonneg (le_max_right _ _)) (Finset.mem_univ k))
  have H' := fun w : AbsoluteValue F ℝ => H w (Real.exp (localLogHeight y w)) (hμ1 w) (hYLeExpLogSize w)
  choose c hc using H'
  have hPsiJPos : ∀ (w : AbsoluteValue F ℝ) β, 0 < w (ψ * j β) := fun w β => w.pos (mul_ne_zero hψ (hj β))
  have hbound : ∀ (w : AbsoluteValue F ℝ) β, 0 < (N : ℝ) * Real.exp (localLogHeight y w) * w (j' (c w β)) :=
    fun w β => lt_of_lt_of_le (hPsiJPos w β) (hc w β).2.1
  have hj' : ∀ (w : AbsoluteValue F ℝ) β, 0 < w (j' (c w β)) := by
    intro w β
    rcases (w.nonneg (j' (c w β))).lt_or_eq with h | h
    · exact h
    · have := hbound w β
      rw [← h, mul_zero] at this
      exact absurd this (lt_irrefl 0)
  have hj'0 : ∀ (w : AbsoluteValue F ℝ) β, j' (c w β) ≠ 0 := fun w β h => by
    have := hj' w β
    rw [h, map_zero] at this
    exact lt_irrefl 0 this
  have hN : (0 : ℝ) < N := by
    rcases (Nat.cast_nonneg N : (0 : ℝ) ≤ N).lt_or_eq with h | h
    · exact h
    · have := hbound (InfinitePlace.mk (Classical.arbitrary _)).1 (a (InfinitePlace.mk (Classical.arbitrary _)))
      rw [← h, zero_mul, zero_mul] at this
      exact absurd this (lt_irrefl 0)
  have hLogJLe : ∀ (w : AbsoluteValue F ℝ) β, Real.log (w (j β)) ≤
      Real.log N + localLogHeight y w + Real.log (w (j' (c w β))) - Real.log (w ψ) := by
    intro w β
    have h1 : Real.log (w (ψ * j β)) ≤ Real.log ((N : ℝ) * Real.exp (localLogHeight y w) * w (j' (c w β))) :=
      Real.log_le_log (hPsiJPos w β) (hc w β).2.1
    rw [map_mul, Real.log_mul (w.pos hψ).ne' (w.pos (hj β)).ne',
      Real.log_mul (mul_pos hN (Real.exp_pos _)).ne' (hj' w β).ne', Real.log_mul hN.ne' (Real.exp_pos _).ne',
      Real.log_exp] at h1
    linarith
  have hNonarchLogBound : ∀ w : AbsoluteValue F ℝ, IsNonarchimedean w → ∀ β, Real.log (w (j β)) ≤
      localLogHeight y w + Real.log (w (j' (c w β))) - Real.log (w ψ) := by
    intro w hw β
    have h1 : Real.log (w (ψ * j β)) ≤ Real.log (Real.exp (localLogHeight y w) * w (j' (c w β))) :=
      Real.log_le_log (hPsiJPos w β) ((hc w β).2.2 hw)
    rw [map_mul, Real.log_mul (w.pos hψ).ne' (w.pos (hj β)).ne',
      Real.log_mul (Real.exp_pos _).ne' (hj' w β).ne', Real.log_exp] at h1
    linarith
  set Z : Set F := ({ψ} ∪ Set.range j ∪ Set.range (fun p : B × τ => u p.1 p.2) ∪ Set.range j' ∪ Set.range y) ∩
    {x | x ≠ 0} with hDataZ
  have hZFinite : Z.Finite :=
    ((((Set.finite_singleton ψ).union (Set.finite_range j)).union (Set.finite_range _)).union
      (Set.finite_range j')).union (Set.finite_range y) |>.inter_of_left _
  have hSupportUnionFinite : (⋃ x ∈ Z, Function.mulSupport fun w : FinitePlace F => w x).Finite :=
    hZFinite.biUnion fun x hx => FinitePlace.hasFiniteMulSupport hx.2
  set S := hSupportUnionFinite.toFinset with hS
  have hout : ∀ w : FinitePlace F, w ∉ S → ∀ x ∈ Z, w x = 1 := by
    intro w hw x hx
    by_contra h
    apply hw
    rw [Set.Finite.mem_toFinset]
    exact Set.mem_biUnion hx h
  have hPsiMem8 : ψ ∈ Z := ⟨Or.inl (Or.inl (Or.inl (Or.inl rfl))), hψ⟩
  have hJMemZ : ∀ β, j β ∈ Z := fun β => ⟨Or.inl (Or.inl (Or.inl (Or.inr ⟨β, rfl⟩))), hj β⟩
  have hUMemZ : ∀ β i, u β i ∈ Z := fun β i => ⟨Or.inl (Or.inl (Or.inr ⟨(β, i), rfl⟩)), hu β i⟩
  have hSelectedJMemZ : ∀ (w : AbsoluteValue F ℝ) β, j' (c w β) ∈ Z :=
    fun w β => ⟨Or.inl (Or.inr ⟨c w β, rfl⟩), hj'0 w β⟩
  have hMaxEqOneOutside : ∀ k, ∀ w : FinitePlace F, w ∉ S → max (w (y k)) 1 = 1 := by
    intro k w hw
    by_cases hk : y k = 0
    · rw [hk, map_zero]
      exact max_eq_right zero_le_one
    · rw [hout w hw _ ⟨Or.inr ⟨k, rfl⟩, hk⟩]
      exact max_self 1
  have hLogSizeZeroOutside : ∀ w : FinitePlace F, w ∉ S → localLogHeight y w.1 = 0 := by
    intro w hw
    refine Finset.sum_eq_zero fun k _ => ?_
    have := hMaxEqOneOutside k w hw
    rw [show w.1 (y k) = w (y k) from rfl, this, Real.log_one]
  have hH : ∑ v : InfinitePlace F, (v.mult : ℝ) * localLogHeight y v.1 + ∑ w ∈ S, localLogHeight y w.1 =
      ∑ k, logHeight₁ (y k) := by
    rw [Finset.sum_congr rfl fun k _ => logHeight_one_eq_place_sum (y k) S (hMaxEqOneOutside k), Finset.sum_add_distrib]
    congr 1
    · simp only [localLogHeight, Finset.mul_sum]
      exact Finset.sum_comm
    · simp only [localLogHeight]
      exact Finset.sum_comm
  have hP := log_product_formula_finset ψ hψ S fun w hw => hout w hw ψ hPsiMem8
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr Module.finrank_pos
  have hDegreeMulHeightSum : (finrank ℚ F : ℝ) * ∑ k, ht (y k) = ∑ k, logHeight₁ (y k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ht, mul_div_cancel₀ _ hd.ne']
  have hSumMultLogN : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log N = finrank ℚ F * Real.log N := by
    rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  have hLogNLeN : Real.log N ≤ N := Real.log_le_self (Nat.cast_nonneg N)
  refine ⟨fun v => c v.1 (a v), fun w => c w.1 (b w), ?_⟩
  simp only [placeLogSum]
  rw [finsum_eq_sum_of_support_subset (s := S), finsum_eq_sum_of_support_subset (s := S)]
  ·
    have hI : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (j (a v))) ≤
        ∑ v : InfinitePlace F, (v.mult : ℝ) *
          (Real.log N + localLogHeight y v.1 + Real.log (v (j' (c v.1 (a v)))) - Real.log (v ψ)) :=
      Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hLogJLe v.1 (a v)) (Nat.cast_nonneg _)
    have hIe : ∑ v : InfinitePlace F, (v.mult : ℝ) *
          (Real.log N + localLogHeight y v.1 + Real.log (v (j' (c v.1 (a v)))) - Real.log (v ψ)) =
        ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log N + ∑ v : InfinitePlace F, (v.mult : ℝ) * localLogHeight y v.1 +
          ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (j' (c v.1 (a v)))) -
          ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v ψ) := by
      simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hF : ∀ w ∈ S, (Real.log (w (j (b w))) -
          if ∃ i, w (u (b w) i) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
        (Real.log (w (j' (c w.1 (b w)))) -
          if ∃ i, w (u' (c w.1 (b w)) i) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) +
        localLogHeight y w.1 - Real.log (w ψ) := by
      intro w _
      have h1 := hNonarchLogBound w.1 (fun x x' => FinitePlace.add_le w x x') (b w)
      have h2 : (if ∃ i, w (u' (c w.1 (b w)) i) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
          if ∃ i, w (u (b w) i) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0 := by
        by_cases h' : ∃ i, w (u' (c w.1 (b w)) i) ≠ 1
        · obtain ⟨i', hi'⟩ := h'
          obtain ⟨i, hi⟩ := (hc w.1 (b w)).1 i'
          have h : ∃ i, w (u (b w) i) ≠ 1 := ⟨i, hi ▸ hi'⟩
          rw [ite_eq_left ⟨i', hi'⟩, ite_eq_left h]
        · rw [ite_eq_right h']
          split_ifs
          · exact Real.log_natCast_nonneg _
          · exact le_refl 0
      have h3 : Real.log (w (j (b w))) ≤ localLogHeight y w.1 + Real.log (w (j' (c w.1 (b w)))) - Real.log (w ψ) := h1
      linarith
    have hFs := Finset.sum_le_sum hF
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hFs ⊢
    have hDegreeMulAdd : (finrank ℚ F : ℝ) * (N + ∑ k, ht (y k)) = finrank ℚ F * N + finrank ℚ F * ∑ k, ht (y k) := by
      ring
    have hDegreeLogNLe : (finrank ℚ F : ℝ) * Real.log N ≤ finrank ℚ F * N := mul_le_mul_of_nonneg_left hLogNLeN hd.le
    linarith
  ·
    intro w hw
    by_contra hwAux4
    have hGenerated10 : w ∉ S := hwAux4
    simp only [Function.mem_support, ne_eq] at hw
    apply hw
    rw [ite_eq_right, hout w hGenerated10 _ (hSelectedJMemZ w.1 (b w)), Real.log_one, sub_zero]
    push Not
    intro i'
    obtain ⟨i, hi⟩ := (hc w.1 (b w)).1 i'
    rw [hi]
    exact hout w hGenerated10 _ (hUMemZ _ i)
  ·
    intro w hw
    by_contra hwAux4
    have hGenerated10 : w ∉ S := hwAux4
    simp only [Function.mem_support, ne_eq] at hw
    apply hw
    rw [ite_eq_right, hout w hGenerated10 _ (hJMemZ (b w)), Real.log_one, sub_zero]
    push Not
    intro i
    exact hout w hGenerated10 _ (hUMemZ _ i)

end ArithmeticCore.V.SmallHeight
