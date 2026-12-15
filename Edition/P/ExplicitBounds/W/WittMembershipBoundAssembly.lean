/- Reading edition
Derives the Witt membership bound for forward step growth functions, combining imported
Witt coordinate results with the estimate (A+x+2)⁹ ≤ G′(x) and an explicit polynomial
inequality below S⁹.
-/

import P.ExplicitBounds.O.OrderedProjectiveEstimateStages
import P.ExplicitBounds.W.WeightedWittRelationsAndProducts
import P.ExplicitBounds.W.WittChartHomogenizationAndSections
import P.ExplicitBounds.W.WittPolynomialMapRegularity

noncomputable section
namespace ArithBounds.ProjectiveEstimates.OrderedLevels
open ArithmeticCore AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

private theorem iter_regular : Construction6.wittToolkit := WittRegularity.jump_iterate_property

private theorem membership_bound_core (jump_iterate_property : Construction6.wittToolkit) {n : ℕ} (N : ℕ) (hn : 0 < n) (k κ a b
    : ℕ)
    (hb : b = a * (N + κ + 2 * k + 1) + 1) (p : ℕ) [Fact p.Prime] (K α β σ : Type) [Field K]
    [CharP K p] [Finite α] [Finite β] (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K))
    (e : σ → α) (u : α) (τ : α ⊕ β → ℝ) (γ t₀ : ℝ) (hden : den.totalDegree ≤ N)
    (hnum : ∀ l, (num l).totalDegree ≤ N) (hDenNeZero5 : Construction6.denominatorPower p K n (β := β) den ≠ 0)
    (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) (hPeriodBounds : PeriodBounds.QuotientAndDeterminantSizeBounds.CoordinateDualityTransfer
        p K n den num e u τ γ κ k) :
    PeriodBounds.QuotientAndDeterminantSizeBounds.BoundedFrobeniusLiftReduction p K n den num e u τ (a * γ +
        t₀ * (((n * N + N + 1) * 1 : ℕ) : ℝ)) a a κ
      (n * (b - 1) + n + a) (b + n * N * b + (a + n) * N + a * k + (n * N + N + 1) * 1) := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  have hb1 : 1 ≤ b := by omega
  have hab : ∀ x : ℕ, x ≤ N + κ + 2 * k + 1 → a * x ≤ b := fun x hx =>
    hb ▸ (Nat.mul_le_mul_left a hx).trans (Nat.le_succ _)
  classical
  obtain ⟨m, P, R, A, h, hPR, hARel, hhom, hY⟩ := hPeriodBounds
  obtain ⟨hRegular, -, -, hIterRegular, -⟩ := jump_iterate_property p K n
  obtain ⟨T, hTAdd, hFirst, hHomogeneous, hTSpec⟩ := hRegular α β den num N 1 hn one_pos hden hnum hDenNeZero5
  set k' : ℕ := b + n * N * b + (a + n) * N + a * k + (n * N + N + 1) * 1 with hk'
  set D := Construction6.denominatorPower p K n (β := β) den with hDDef
  set H : Construction6.TruncWittPoly K n (α ⊕ β) := wittFrobeniusSubstitution p _ K (rename
      (fun s => Sum.inl (e s)) h) with hHDef
  set stageCost : Construction6.TruncWittPoly K n (α ⊕ β) := Construction6.coordinatePower p K n (β := β) u with
      hxb
  have ht₀ : 0 ≤ t₀ := (hτ (.inl u)).1.trans (hτ (.inl u)).2
  have hUnitBounds : ∀ l : α ⊕ β, 0 ≤ (1 : α ⊕ β → ℝ) l ∧ (1 : α ⊕ β → ℝ) l ≤ 1 :=
      fun _ => ⟨zero_le_one, le_rfl⟩
  have hD : D ∈ weightAtMost p (fun _ : α ⊕ β => n) K 1 N :=
      PeriodBounds.QuotientAndDeterminantSizeBounds.denominator_lift_mem_weightAtMost hn hden
  have hH : H ∈ weightAtMost p (fun _ : α ⊕ β => n) K 1 κ := by
    have h1 := homogeneous_lift_exactWeight (p := p) (K := K) (dep := fun _ : α ⊕ β => n) (fun _ => hn)
      (hhom.rename_isHomogeneous (f := fun s => (Sum.inl (e s) : α ⊕ β)))
    exact mem_weightAtMost_iff.2 fun c hc => le_of_eq (mem_exactWeight_iff.1 h1 c hc)
  have hStageWeight : stageCost ∈ weightAtMost p
      (fun _ : α ⊕ β => n) K 1 1 := PeriodBounds.QuotientAndDeterminantSizeBounds.frobenius_coord_mem_weight_one hn (Sum.inl u : α ⊕ β)
  have hWeightMono : ∀ x : Construction6.TruncWittPoly K n α, x ∈ weightAtMost p _ K 1 (a * k) →
      Construction6.renameWittVariables p K n Sum.inl x ∈ weightAtMost p (fun _ : α ⊕ β => n) K 1 (a * k) :=
    fun x hx => (hIterRegular Sum.inl Sum.inl_injective).1 1 _ x hx
  have hTWeight : ∀ x : Construction6.TruncWittPoly K n (α ⊕ β), x ∈ weightAtMost p _ K 1 (a * k) → T x ∈ weightAtMost p _ K 1
      k' := fun x hx =>
    PeriodBounds.QuotientAndDeterminantSizeBounds.mem_weight_at_most_of_le (hHomogeneous 1 1 _ x zero_le_one hUnitBounds hx) (by
      have h1 : a * k + (n * N + N + 1) * 1 ≤ k' := by rw [hk']; omega
      have h2 := (Nat.cast_le (α := ℝ)).2 h1
      push_cast at h2 ⊢
      linarith)
  let 𝒳 : Submodule K (Construction6.TruncWittPoly K n (α ⊕ β)) :=
      Submodule.span K (Set.range fun f : Fin a → Fin m => T (∏ j, P (f j)))
  have hgen : ∀ f : Fin a → Fin m, T (∏ j, P (f j)) ∈ 𝒳 := fun f => Submodule.subset_span ⟨f, rfl⟩
  have hLevelEq : ∀ c : ℕ, Construction6.relationSubmodule p K n ((1 : ℕ) : ℝ) c (Construction6.clearedFractionVector p K n
      den num) =
      relationSpace p K n c (Construction6.clearedFractionVector p K n den num) :=
    fun c => by simp only [Construction6.relationSubmodule, relationSpace, Nat.cast_one]
  refine ⟨𝒳, ?_, ?_, ?_, h, hARel, hhom, ?_⟩
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨f, rfl⟩
    exact hTWeight _ (PeriodBounds.QuotientAndDeterminantSizeBounds.prod_mem_weightAtMost2 _ fun j => (hPR (f j)).2.1)
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨f, rfl⟩
    exact hHomogeneous τ t₀ _ _ ht₀ hτ (PeriodBounds.QuotientAndDeterminantSizeBounds.prod_mem_weightAtMost2 _ fun j => (hPR (f j)).1)
  · have gen : ∀ f : Fin a → Fin m, ∃ B ∈ weightAtMost p (fun _ : α ⊕ β => n) K 1 k',
        D ^ (n * (b - 1) + n + a) * (T (∏ j, P (f j)) - stageCost ^ a * B) ∈
          relationSpace p K n k' (Construction6.clearedFractionVector p K n den num) * weightAtMost p _ K 1 k' := by
      intro f
      refine ⟨T (∏ j, R (f j)), hTWeight _ (PeriodBounds.QuotientAndDeterminantSizeBounds.prod_mem_weightAtMost2 _
          fun j => (hPR (f j)).2.2.1), ?_⟩
      have hPolyCondition2 := PeriodBounds.QuotientAndDeterminantSizeBounds.chart_vanishing_prod_sub_pow_mul (den :=
          den) (num := num) (fun j => P (f j))
          (fun j => R (f j)) stageCost
        fun j => (hPR (f j)).2.2.2.2
      have hIndexWeightEq : ∏ j, P (f j) - stageCost ^ a * ∏ j, R (f j) ∈ weightAtMost p (fun _ : α ⊕ β => n) K 1 b := by
        refine sub_mem (PeriodBounds.QuotientAndDeterminantSizeBounds.mem_weight_at_most_of_le
            (PeriodBounds.QuotientAndDeterminantSizeBounds.prod_mem_weightAtMost2 _
            fun j => (hPR (f j)).2.1) ?_)
          (PeriodBounds.QuotientAndDeterminantSizeBounds.mem_weight_at_most_of_le (mul_mem_weightAtMost (pow_mem_weight_le hStageWeight a)
              (PeriodBounds.QuotientAndDeterminantSizeBounds.prod_mem_weightAtMost2 _ fun j => (hPR (f j)).2.2.1)) ?_)
        · exact_mod_cast hab k (by omega)
        · have := hab (1 + k) (by omega)
          have h' : ((a * (1 + k) : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast this
          push_cast at h' ⊢
          linarith [h']
      have hT := hTSpec b _ hb1 hIndexWeightEq hPolyCondition2
      rw [hLevelEq] at hT
      have hTDiff : T (∏ j, P (f j) - stageCost ^ a * ∏ j, R (f j)) =
          T (∏ j, P (f j)) - stageCost ^ a * T (∏ j, R (f j)) := by
        rw [map_sub, hxb, PeriodBounds.QuotientAndDeterminantSizeBounds.left_frobenius_coord_eq_rename, ← map_pow, hTAdd]
      rw [hTDiff] at hT
      have hmul := PeriodBounds.QuotientAndDeterminantSizeBounds.mul_mem_mul_weight_at_most_add hT (pow_mem_weight_le hD (n + a))
      have heq : D ^ (n * (b - 1)) * (T (∏ j, P (f j)) - stageCost ^ a * T (∏ j, R (f j))) * D ^ (n + a) =
          D ^ (n * (b - 1) + n + a) * (T (∏ j, P (f j)) - stageCost ^ a * T (∏ j, R (f j))) := by ring
      rw [heq] at hmul
      refine PeriodBounds.QuotientAndDeterminantSizeBounds.relationSpace_mul_weight_mono _ (by rw [hk']; omega) ?_ hmul
      have h1 : b + n * N * b + (a + n) * N ≤ k' := by rw [hk']; omega
      have h2 := (Nat.cast_le (α := ℝ)).2 h1
      push_cast at h2 ⊢
      linarith
    intro Q hQ
    induction hQ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨f, rfl⟩ := hx
      exact gen f
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨B₁, hB₁, h₁⟩ := hx
      obtain ⟨B₂, hB₂, h₂⟩ := hy
      refine ⟨B₁ + B₂, add_mem hB₁ hB₂, ?_⟩
      have e : D ^ (n * (b - 1) + n + a) * (x + y - stageCost ^ a * (B₁ + B₂)) =
          D ^ (n * (b - 1) + n + a) * (x - stageCost ^ a * B₁) + D ^ (n * (b - 1) + n + a) *
              (y - stageCost ^ a * B₂) := by ring
      rw [e]
      exact add_mem h₁ h₂
    | smul c x _ hx =>
      obtain ⟨B, hB, h₁⟩ := hx
      refine ⟨c • B, Submodule.smul_mem _ c hB, ?_⟩
      have e : D ^ (n * (b - 1) + n + a) * (c • x - stageCost ^ a * (c • B)) =
          c • (D ^ (n * (b - 1) + n + a) * (x - stageCost ^ a * B)) := by
        simp only [Algebra.smul_def]
        ring
      rw [e]
      exact Submodule.smul_mem _ c h₁
  · set Y : Construction6.TruncWittPoly K n (α ⊕ β) := ∑ i, Construction6.renameWittVariables p K n Sum.inl (A i) * P i
      with hYDef
    have hYPowEq : Y ^ a = ∑ f : Fin a → Fin m, Construction6.renameWittVariables p K n Sum.inl (∏ j, A (f j)) * ∏ j, P
        (f j) := by
      rw [hYDef, ← Fin.prod_const, Finset.prod_univ_sum (fun _ => Finset.univ)
        (fun _ i => Construction6.renameWittVariables p K n Sum.inl (A i) * P i), Fintype.piFinset_univ]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.prod_mul_distrib, map_prod]
    have hPolyCondition2 : Construction6.vanishesOnGraph p K n den num ((D * H) ^ a - Y ^ a) :=
        PeriodBounds.QuotientAndDeterminantSizeBounds.chart_vanishing_pow_sub_pow a hY
    have hYWeight : Y ∈ weightAtMost p (fun _ : α ⊕ β => n) K 1 (k + k) :=
      Submodule.sum_mem _ fun i _ => mul_mem_weightAtMost
          ((hIterRegular Sum.inl Sum.inl_injective).1 1 _ _ (hPR i).2.2.2.1) (hPR i).2.1
    have hIndexWeightEq : (D * H) ^ a - Y ^ a ∈ weightAtMost p (fun _ : α ⊕ β => n) K 1 b := by
      refine sub_mem (PeriodBounds.QuotientAndDeterminantSizeBounds.mem_weight_at_most_of_le (pow_mem_weight_le
          (mul_mem_weightAtMost hD hH) a) ?_)
          (PeriodBounds.QuotientAndDeterminantSizeBounds.mem_weight_at_most_of_le (pow_mem_weight_le hYWeight a) ?_)
      · exact_mod_cast hab (N + κ) (by omega)
      · exact_mod_cast hab (k + k) (by omega)
    have hT := hTSpec b _ hb1 hIndexWeightEq hPolyCondition2
    rw [hLevelEq] at hT
    have hProdPowEq : (D * H) ^ a = Construction6.renameWittVariables p K n Sum.inl
        (((Construction6.wittEval p K (wittVariables p (fun _ : α => n) K) den).coeff 0 ^ p ^ (n - 1) * wittFrobeniusSubstitution p _ K
            (rename e h)) ^ a) := by
      rw [map_pow, map_mul, (hIterRegular Sum.inl Sum.inl_injective).2.2.2.1, rename_rename,
          ← PeriodBounds.QuotientAndDeterminantSizeBounds.denominator_lift_eq_rename]
      rfl
    have hTProdPow : T ((D * H) ^ a) = (D * H) ^ a * D ^ (n * 1) := by
      conv_lhs => rw [← mul_one ((D * H) ^ a), hProdPowEq, hTAdd, hFirst, ← hProdPowEq]
    have hTY : T (Y ^ a) = ∑ f : Fin a → Fin m,
        Construction6.renameWittVariables p K n Sum.inl (∏ j, A (f j)) * T (∏ j, P (f j)) := by
      rw [hYPowEq, map_sum]
      exact Finset.sum_congr rfl fun f _ => hTAdd _ _
    have heq : D ^ (n * (b - 1) + n + a) * H ^ a =
        D ^ (n * (b - 1)) * T ((D * H) ^ a - Y ^ a) +
          ∑ f : Fin a → Fin m, T (∏ j, P (f j)) *
              (D ^ (n * (b - 1)) * Construction6.renameWittVariables p K n Sum.inl (∏ j, A (f j))) := by
      rw [map_sub, hTProdPow, hTY, mul_sub, Finset.mul_sum]
      have : ∑ f : Fin a → Fin m, D ^ (n * (b - 1)) *
          (Construction6.renameWittVariables p K n Sum.inl (∏ j, A (f j)) * T (∏ j, P (f j))) = ∑ f : Fin a → Fin
              m,
              T (∏ j, P (f j)) * (D ^ (n * (b - 1)) * Construction6.renameWittVariables p K n Sum.inl (∏ j, A (f
                  j))) :=
        Finset.sum_congr rfl fun f _ => by ring
      rw [this]
      ring
    rw [heq]
    refine add_mem ?_ (Submodule.sum_mem _ fun f _ => ?_)
    · refine (mul_le_mul' le_sup_right le_rfl :
        relationSpace p K n k' (Construction6.clearedFractionVector p K n den num) * weightAtMost p _ K 1 k' ≤
        (𝒳 ⊔ relationSpace p K n k' (Construction6.clearedFractionVector p K n den num)) * _) ?_
      refine PeriodBounds.QuotientAndDeterminantSizeBounds.relationSpace_mul_weight_mono _ (by rw [hk']; omega) ?_ hT
      have h1 : b + n * N * b ≤ k' := by rw [hk']; omega
      exact_mod_cast h1
    · refine Submodule.mul_mem_mul (le_sup_left (a := 𝒳) (hgen f)) ?_
      refine PeriodBounds.QuotientAndDeterminantSizeBounds.mem_weight_at_most_of_le (mul_mem_weightAtMost (pow_mem_weight_le hD _)
          (hWeightMono _ (PeriodBounds.QuotientAndDeterminantSizeBounds.prod_mem_weightAtMost2 _ fun j => (hPR (f j)).2.2.2.1))) ?_
      have h1 : n * (b - 1) * N ≤ n * N * b := by
        rw [show n * (b - 1) * N = n * N * (b - 1) by ring]
        exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      have h3 : n * (b - 1) * N + a * k ≤ k' := by rw [hk']; omega
      have h2 := (Nat.cast_le (α := ℝ)).2 h3
      push_cast at h2 ⊢
      linarith

private theorem base_pow_nine_le_forward {A : ℕ} {G G' : ℕ → ℕ} (hG : ForwardStep A G G') (x : ℕ) :
    (A + x + 2) ^ 9 ≤ G' x := by
  have hGGrowth : ∀ y, (A + y + 2) ^ (A + 10) ^ 2 ≤ G y := hG.1.2
  have hpos : (A + 10) ^ 2 ≠ 0 := by positivity
  have hIdLeG : id ≤ G := fun y =>
    (Nat.le_add_left y A).trans ((Nat.le_succ _).trans ((Nat.le_succ _).trans
      ((Nat.le_self_pow hpos _).trans (hGGrowth y))))
  have hLeIter : x ≤ G^[8] x := Function.id_le_iterate_of_id_le hIdLeG 8 x
  have hPowerStep2 : G x ≤ G^[9] x := by
    rw [Function.iterate_succ_apply']
    exact hG.1.1 hLeIter
  have hNineLe : 9 ≤ (A + 10) ^ 2 :=
    (by norm_num : 9 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (Nat.le_add_left 10 A) 2)
  calc (A + x + 2) ^ 9 ≤ (A + x + 2) ^ (A + 10) ^ 2 := Nat.pow_le_pow_right (by omega) hNineLe
    _ ≤ G x := hGGrowth x
    _ ≤ G^[9] x := hPowerStep2
    _ ≤ G' x := hG.2 x

private theorem degree_four_poly_le_pow_nine {S : ℕ} (hS : 2 ≤ S) :
    4 * S ^ 4 + 5 * S ^ 3 + 10 * S ^ 2 + 4 * S + 2 ≤ S ^ 9 := by
  have h1 : 1 ≤ S := by omega
  have h2 : S ≤ S ^ 2 := by nlinarith
  have h3 : S ^ 2 ≤ S ^ 3 := by nlinarith
  have h4 : S ^ 3 ≤ S ^ 4 := by nlinarith
  have h5 : 32 ≤ S ^ 5 := by
    calc 32 = 2 ^ 5 := by norm_num
      _ ≤ S ^ 5 := Nat.pow_le_pow_left hS 5
  have hPowerStep2 : S ^ 9 = S ^ 4 * S ^ 5 := by ring
  have hOneLeSPow : 1 ≤ S ^ 4 := by nlinarith
  rw [hPowerStep2]
  nlinarith

theorem ForwardStepInputs.witt_membership_bound : holdsAfterForwardStep EffectiveChain.wittMembershipBound := by
  intro A G G' hG n N hn
  refine ⟨(n * N + N + 1) * 1, ?_, fun k κ a => ?_⟩
  · refine le_trans ?_ (base_pow_nine_le_forward hG (n + N))
    have hS : 2 ≤ A + (n + N) + 2 := by omega
    have hq := degree_four_poly_le_pow_nine hS
    have hn' : n ≤ A + (n + N) + 2 := by omega
    have hN' : N ≤ A + (n + N) + 2 := by omega
    have hm : n * N ≤ (A + (n + N) + 2) ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul hn' hN'
    nlinarith
  refine ⟨n * (a * (N + κ + 2 * k + 1) + 1 - 1) + n + a,
    (a * (N + κ + 2 * k + 1) + 1) + n * N * (a * (N + κ + 2 * k + 1) + 1) + (a + n) * N + a * k +
      (n * N + N + 1) * 1, ?_, fun p _ K α β σ _ _ _ _ den num e u τ γ t₀ hden hnum hDenNeZero5 hτ hPeriodBounds =>
      membership_bound_core iter_regular N hn k κ a _ rfl p K α β σ den num e u τ γ t₀ hden hnum
        hDenNeZero5 hτ hPeriodBounds⟩
  refine le_trans ?_ (base_pow_nine_le_forward hG (n + N + k + κ + a))
  set S := A + (n + N + k + κ + a) + 2 with hS4
  have hS : 2 ≤ S := by omega
  have hnS : n ≤ S := by omega
  have hNLeS : N ≤ S := by omega
  have hKLeS : k ≤ S := by omega
  have hKappaLeS : κ ≤ S := by omega
  have haS : a ≤ S := by omega
  rw [Nat.add_sub_cancel]
  calc n * (a * (N + κ + 2 * k + 1)) + n + a +
        ((a * (N + κ + 2 * k + 1) + 1) + n * N * (a * (N + κ + 2 * k + 1) + 1) + (a + n) * N +
          a * k + (n * N + N + 1) * 1)
      ≤ S * (S * (S + S + 2 * S + 1)) + S + S +
        ((S * (S + S + 2 * S + 1) + 1) + S * S * (S * (S + S + 2 * S + 1) + 1) + (S + S) * S +
          S * S + (S * S + S + 1) * 1) := by gcongr
    _ = 4 * S ^ 4 + 5 * S ^ 3 + 10 * S ^ 2 + 4 * S + 2 := by ring
    _ ≤ S ^ 9 := degree_four_poly_le_pow_nine hS

end ArithBounds.ProjectiveEstimates.OrderedLevels
