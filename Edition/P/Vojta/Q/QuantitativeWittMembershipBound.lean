/- Reading edition
Derives explicit inequalities from lifted growth functions and combines them with
quantitative inputs to bound the membership degree for Witt vector numerator and
denominator data.
-/

module
public import P.Vojta.E.EffectiveHeightTransferStatements
public import P.Vojta.W.WeightedChartProductsAndLifts

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.TransferCertificate
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.UniformSelection.SplitGadget ArithmeticCore.V.QuotientClosure

namespace quantitativeWittMembershipBound
open ArithmeticCore.V.QuotientClosure.WeightedChartLifting

theorem self_le_apply9 {G : ℕ → ℕ} (hG : Good G) (x : ℕ) : x ≤ G x := by
  have h1 : x + 2 ≤ (x + 2) ^ (x + 2) := Nat.le_self_pow (by omega) _
  have := hG.2 x
  omega

theorem self_le_iterate7 {G : ℕ → ℕ} (hG : Good G) (j x : ℕ) : x ≤ G^[j] x := by
  induction j generalizing x with
  | zero => exact le_rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    exact (self_le_apply9 hG x).trans (ih _)

theorem lift_growth_bounds {G G' : ℕ → ℕ} (hL : Lift G G') (x : ℕ) : x ≤ G x ∧ (G x + 2) ^ 6 ≤ G' x := by
  refine ⟨self_le_apply9 hL.1 x, ?_⟩
  set y := G x with hy
  have h4 : 4 ≤ y := by
    have h1 : 2 ^ 2 ≤ (x + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : (x + 2) ^ 2 ≤ (x + 2) ^ (x + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have := hL.1.2 x
    omega
  have h6 : (y + 2) ^ 6 ≤ (y + 2) ^ (y + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hIterate2 : G^[99] x = G^[97] (G^[2] x) := by rw [← Function.iterate_add_apply]
  have h2 : G^[2] x = G y := rfl
  calc (y + 2) ^ 6 ≤ G y := h6.trans (hL.1.2 y)
    _ ≤ G^[99] x := by rw [hIterate2, h2]; exact self_le_iterate7 hL.1 _ _
    _ ≤ G' x := hL.2 x

theorem hForward (jump_iterate_property : QuantitativeInputs) {n : ℕ} (N : ℕ) (hn : 0 < n) (k κ a b : ℕ) (hb : b = a * (N + κ + 2 * k + 1) + 1) :
    ∀ (p : ℕ) [Fact p.Prime] (K α β σ : Type) [Field K] [CharP K p] [Fintype α] [Fintype β]
    (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α)
    (τ : α ⊕ β → ℝ) (γ t₀ : ℝ), den.totalDegree ≤ N → (∀ l, (num l).totalDegree ≤ N) →
    denominatorFrobeniusPower p K n (β := β) den ≠ 0 → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → WeightedCopyFamily p K n den num e u τ γ κ k →
    IsLiftData p K n den num e u τ (a * γ + t₀ * ((n * N + N + 1) * 1 : ℕ)) a a κ (n * (b - 1) + n + a)
      (b + n * N * b + (a + n) * N + a * k + (n * N + N + 1) * 1) := by
  have hb1 : 1 ≤ b := by omega
  have hab : ∀ x : ℕ, x ≤ N + κ + 2 * k + 1 → a * x ≤ b := fun x hx =>
    hb ▸ (Nat.mul_le_mul_left a hx).trans (Nat.le_succ _)
  intro p _ K α β σ _ _ _ _ den num e u τ γ t₀ hden hnum hFrob hτ hFrameCond
  classical
  obtain ⟨m, P, R, A, h, hPR, hARel, hhom, hY⟩ := hFrameCond
  obtain ⟨hRegular, -, -, hIterRegular, -⟩ := jump_iterate_property p K n
  obtain ⟨T, hTAdd, hFirst, hHomogeneous, hTSpec⟩ := hRegular α β den num N 1 hn one_pos hden hnum hFrob
  set k' : ℕ := b + n * N * b + (a + n) * N + a * k + (n * N + N + 1) * 1 with hk'
  set D := denominatorFrobeniusPower p K n (β := β) den with hDDef
  set H : JetCoeffIndex K n (α ⊕ β) := wittFrobeniusSubstitution p _ K (rename (fun s => Sum.inl (e s)) h) with hHDef
  set jetCoeff : JetCoeffIndex K n (α ⊕ β) := leftVariableFrobeniusPower p K n (β := β) u with hxb
  have ht₀ : 0 ≤ t₀ := (hτ (.inl u)).1.trans (hτ (.inl u)).2
  have hUnitBounds : ∀ l : α ⊕ β, 0 ≤ (1 : α ⊕ β → ℝ) l ∧ (1 : α ⊕ β → ℝ) l ≤ 1 := fun _ => ⟨zero_le_one, le_rfl⟩
  have hD : D ∈ weightAtMost p (fun _ : α ⊕ β => n) K 1 N := denominator_frobenius_power_weight_bound hn hden
  have hH : H ∈ weightAtMost p (fun _ : α ⊕ β => n) K 1 κ := by
    have h1 := homogeneous_lift_exactWeight (p := p) (K := K) (dep := fun _ : α ⊕ β => n) (fun _ => hn) (hhom.rename_isHomogeneous
      (f := fun s => (Sum.inl (e s) : α ⊕ β)))
    exact mem_weightAtMost_iff.2 fun c hc => le_of_eq (mem_exactWeight_iff.1 h1 c hc)
  have hLeftCoordWeight : jetCoeff ∈ weightAtMost p (fun _ : α ⊕ β => n) K 1 1 := coord_var_mem_weight_at_most_one hn (Sum.inl u : α ⊕ β)
  have hWeightMap : ∀ x : JetCoeffIndex K n α, x ∈ weightAtMost p _ K 1 (a * k) →
      pull p K n Sum.inl x ∈ weightAtMost p (fun _ : α ⊕ β => n) K 1 (a * k) :=
    fun x hx => (hIterRegular Sum.inl Sum.inl_injective).1 1 _ x hx
  have hTWeight : ∀ x : JetCoeffIndex K n (α ⊕ β), x ∈ weightAtMost p _ K 1 (a * k) → T x ∈ weightAtMost p _ K 1 k' := fun x hx =>
    mem_weight_at_most_of_le15 (hHomogeneous 1 1 _ x zero_le_one hUnitBounds hx) (by
      have h1 : a * k + (n * N + N + 1) * 1 ≤ k' := by rw [hk']; omega
      have h2 := (Nat.cast_le (α := ℝ)).2 h1
      push_cast at h2 ⊢
      linarith)
  let 𝒳 : Submodule K (JetCoeffIndex K n (α ⊕ β)) := Submodule.span K (Set.range fun f : Fin a → Fin m => T (∏ j, P (f j)))
  have hgen : ∀ f : Fin a → Fin m, T (∏ j, P (f j)) ∈ 𝒳 := fun f => Submodule.subset_span ⟨f, rfl⟩
  have hRelEq : ∀ c : ℕ, squareThickening p K n ((1 : ℕ) : ℝ) c (rel p K n den num) = relationSpace p K n c (rel p K n den num) :=
    fun c => by simp only [squareThickening, relationSpace, Nat.cast_one]
  refine ⟨𝒳, ?_, ?_, ?_, h, hARel, hhom, ?_⟩
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨f, rfl⟩
    exact hTWeight _ (prod_mem_weight_at_most_card_mul2 _ fun j => (hPR (f j)).2.1)
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨f, rfl⟩
    exact hHomogeneous τ t₀ _ _ ht₀ hτ (prod_mem_weight_at_most_card_mul2 _ fun j => (hPR (f j)).1)
  · have gen : ∀ f : Fin a → Fin m, ∃ B ∈ weightAtMost p (fun _ : α ⊕ β => n) K 1 k',
        D ^ (n * (b - 1) + n + a) * (T (∏ j, P (f j)) - jetCoeff ^ a * B) ∈
          relationSpace p K n k' (rel p K n den num) * weightAtMost p _ K 1 k' := by
      intro f
      refine ⟨T (∏ j, R (f j)), hTWeight _ (prod_mem_weight_at_most_card_mul2 _ fun j => (hPR (f j)).2.2.1), ?_⟩
      have hDiffMem12 := jet_relation_prod_sub_pow_mul_prod (den := den) (num := num) (fun j => P (f j)) (fun j => R (f j)) jetCoeff
        fun j => (hPR (f j)).2.2.2.2
      have hIndexWeightEq : ∏ j, P (f j) - jetCoeff ^ a * ∏ j, R (f j) ∈ weightAtMost p (fun _ : α ⊕ β => n) K 1 b := by
        refine sub_mem (mem_weight_at_most_of_le15 (prod_mem_weight_at_most_card_mul2 _ fun j => (hPR (f j)).2.1) ?_)
          (mem_weight_at_most_of_le15 (mul_mem_weightAtMost (pow_mem_weight_le hLeftCoordWeight a) (prod_mem_weight_at_most_card_mul2 _ fun j => (hPR (f j)).2.2.1)) ?_)
        · exact_mod_cast hab k (by omega)
        · have := hab (1 + k) (by omega)
          have h' : ((a * (1 + k) : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast this
          push_cast at h' ⊢
          linarith [h']
      have hT := hTSpec b _ hb1 hIndexWeightEq hDiffMem12
      rw [hRelEq] at hT
      have hTSub : T (∏ j, P (f j) - jetCoeff ^ a * ∏ j, R (f j)) = T (∏ j, P (f j)) - jetCoeff ^ a * T (∏ j, R (f j)) := by
        rw [map_sub, hxb, left_variable_frobenius_power_eq_pull, ← map_pow, hTAdd]
      rw [hTSub] at hT
      have hmul := mul_mem_submodule_mul_weight_at_most6 hT (pow_mem_weight_le hD (n + a))
      have heq : D ^ (n * (b - 1)) * (T (∏ j, P (f j)) - jetCoeff ^ a * T (∏ j, R (f j))) * D ^ (n + a) =
          D ^ (n * (b - 1) + n + a) * (T (∏ j, P (f j)) - jetCoeff ^ a * T (∏ j, R (f j))) := by ring
      rw [heq] at hmul
      refine relation_space_mul_weight_at_most_mono _ (by rw [hk']; omega) ?_ hmul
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
      have e : D ^ (n * (b - 1) + n + a) * (x + y - jetCoeff ^ a * (B₁ + B₂)) =
          D ^ (n * (b - 1) + n + a) * (x - jetCoeff ^ a * B₁) + D ^ (n * (b - 1) + n + a) * (y - jetCoeff ^ a * B₂) := by ring
      rw [e]
      exact add_mem h₁ h₂
    | smul c x _ hx =>
      obtain ⟨B, hB, h₁⟩ := hx
      refine ⟨c • B, Submodule.smul_mem _ c hB, ?_⟩
      have e : D ^ (n * (b - 1) + n + a) * (c • x - jetCoeff ^ a * (c • B)) =
          c • (D ^ (n * (b - 1) + n + a) * (x - jetCoeff ^ a * B)) := by
        simp only [Algebra.smul_def]
        ring
      rw [e]
      exact Submodule.smul_mem _ c h₁
  · set Y : JetCoeffIndex K n (α ⊕ β) := ∑ i, pull p K n Sum.inl (A i) * P i with hYDef
    have hYPow : Y ^ a = ∑ f : Fin a → Fin m, pull p K n Sum.inl (∏ j, A (f j)) * ∏ j, P (f j) := by
      rw [hYDef, ← Fin.prod_const, Finset.prod_univ_sum (fun _ => Finset.univ)
        (fun _ i => pull p K n Sum.inl (A i) * P i), Fintype.piFinset_univ]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.prod_mul_distrib, map_prod]
    have hDiffMem12 : VanishesOnGraph p K n den num ((D * H) ^ a - Y ^ a) := jet_relation_pow_sub_pow a hY
    have hYWeight : Y ∈ weightAtMost p (fun _ : α ⊕ β => n) K 1 (k + k) :=
      Submodule.sum_mem _ fun i _ => mul_mem_weightAtMost ((hIterRegular Sum.inl Sum.inl_injective).1 1 _ _ (hPR i).2.2.2.1) (hPR i).2.1
    have hIndexWeightEq : (D * H) ^ a - Y ^ a ∈ weightAtMost p (fun _ : α ⊕ β => n) K 1 b := by
      refine sub_mem (mem_weight_at_most_of_le15 (pow_mem_weight_le (mul_mem_weightAtMost hD hH) a) ?_) (mem_weight_at_most_of_le15 (pow_mem_weight_le hYWeight a) ?_)
      · exact_mod_cast hab (N + κ) (by omega)
      · exact_mod_cast hab (k + k) (by omega)
    have hT := hTSpec b _ hb1 hIndexWeightEq hDiffMem12
    rw [hRelEq] at hT
    have hDHPow : (D * H) ^ a = pull p K n Sum.inl
        (((evalWittPolynomial p K (wittVariables p (fun _ : α => n) K) den).coeff 0 ^ p ^ (n - 1) * wittFrobeniusSubstitution p _ K (rename e h)) ^ a) := by
      rw [map_pow, map_mul, (hIterRegular Sum.inl Sum.inl_injective).2.2.2.1, rename_rename, ← denominator_frobenius_power_eq_pull]
      rfl
    have hTProdPow : T ((D * H) ^ a) = (D * H) ^ a * D ^ (n * 1) := by
      conv_lhs => rw [← mul_one ((D * H) ^ a), hDHPow, hTAdd, hFirst, ← hDHPow]
    have hTY : T (Y ^ a) = ∑ f : Fin a → Fin m, pull p K n Sum.inl (∏ j, A (f j)) * T (∏ j, P (f j)) := by
      rw [hYPow, map_sum]
      exact Finset.sum_congr rfl fun f _ => hTAdd _ _
    have heq : D ^ (n * (b - 1) + n + a) * H ^ a =
        D ^ (n * (b - 1)) * T ((D * H) ^ a - Y ^ a) +
          ∑ f : Fin a → Fin m, T (∏ j, P (f j)) * (D ^ (n * (b - 1)) * pull p K n Sum.inl (∏ j, A (f j))) := by
      rw [map_sub, hTProdPow, hTY, mul_sub, Finset.mul_sum]
      have : ∑ f : Fin a → Fin m, D ^ (n * (b - 1)) * (pull p K n Sum.inl (∏ j, A (f j)) * T (∏ j, P (f j))) =
          ∑ f : Fin a → Fin m, T (∏ j, P (f j)) * (D ^ (n * (b - 1)) * pull p K n Sum.inl (∏ j, A (f j))) :=
        Finset.sum_congr rfl fun f _ => by ring
      rw [this]
      ring
    rw [heq]
    refine add_mem ?_ (Submodule.sum_mem _ fun f _ => ?_)
    · refine (mul_le_mul' le_sup_right le_rfl :
        relationSpace p K n k' (rel p K n den num) * weightAtMost p _ K 1 k' ≤ (𝒳 ⊔ relationSpace p K n k' (rel p K n den num)) * _) ?_
      refine relation_space_mul_weight_at_most_mono _ (by rw [hk']; omega) ?_ hT
      have h1 : b + n * N * b ≤ k' := by rw [hk']; omega
      exact_mod_cast h1
    · refine Submodule.mul_mem_mul (le_sup_left (a := 𝒳) (hgen f)) ?_
      refine mem_weight_at_most_of_le15 (mul_mem_weightAtMost (pow_mem_weight_le hD _) (hWeightMap _ (prod_mem_weight_at_most_card_mul2 _ fun j => (hPR (f j)).2.2.2.1))) ?_
      have h1 : n * (b - 1) * N ≤ n * N * b := by
        rw [show n * (b - 1) * N = n * N * (b - 1) by ring]
        exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      have h3 : n * (b - 1) * N + a * k ≤ k' := by rw [hk']; omega
      have h2 := (Nat.cast_le (α := ℝ)).2 h3
      push_cast at h2 ⊢
      linarith


theorem succ_mul_add_le_lift {G G' : ℕ → ℕ} (hL : Lift G G') (n N : ℕ) : (n * N + N + 1) * 1 ≤ G' (n + N) := by
  obtain ⟨hx, h6⟩ := lift_growth_bounds hL (n + N)
  set y := G (n + N)
  calc (n * N + N + 1) * 1 ≤ (y * y + y + 1) * 1 := by gcongr <;> omega
    _ ≤ (y + 2) ^ 6 := by
      have e : (y + 2) ^ 6 = (y * y + y + 1) * 1 + (y ^ 6 + 12 * y ^ 5 + 60 * y ^ 4 + 160 * y ^ 3 + 239 * y ^ 2 + 191 * y + 63) := by ring
      omega
    _ ≤ _ := h6

theorem combinedBound_le_lift {G G' : ℕ → ℕ} (hL : Lift G G') (n N k κ a : ℕ) :
    let b := a * (N + κ + 2 * k + 1) + 1
    n * (b - 1) + n + a + (b + n * N * b + (a + n) * N + a * k + (n * N + N + 1) * 1) ≤ G' (n + N + k + κ + a) := by
  intro b
  obtain ⟨hx, h6⟩ := lift_growth_bounds hL (n + N + k + κ + a)
  set y := G (n + N + k + κ + a)
  have hb : b - 1 = a * (N + κ + 2 * k + 1) := rfl
  rw [hb]
  calc n * (a * (N + κ + 2 * k + 1)) + n + a + (a * (N + κ + 2 * k + 1) + 1 + n * N * (a * (N + κ + 2 * k + 1) + 1) +
        (a + n) * N + a * k + (n * N + N + 1) * 1)
      ≤ y * (y * (y + y + 2 * y + 1)) + y + y + (y * (y + y + 2 * y + 1) + 1 + y * y * (y * (y + y + 2 * y + 1) + 1) +
        (y + y) * y + y * y + (y * y + y + 1) * 1) := by gcongr <;> omega
    _ ≤ (y + 2) ^ 6 := by
      have e : (y + 2) ^ 6 = y * (y * (y + y + 2 * y + 1)) + y + y + (y * (y + y + 2 * y + 1) + 1 +
          y * y * (y * (y + y + 2 * y + 1) + 1) + (y + y) * y + y * y + (y * y + y + 1) * 1) +
          (y ^ 6 + 12 * y ^ 5 + 56 * y ^ 4 + 155 * y ^ 3 + 230 * y ^ 2 + 188 * y + 62) := by ring
      omega
    _ ≤ _ := h6

end quantitativeWittMembershipBound

open quantitativeWittMembershipBound in
theorem quantitative_step_holds : quantitativeWittMembershipBound := by
  intro jump_iterate_property G G' hL n N hn
  refine ⟨(n * N + N + 1) * 1, succ_mul_add_le_lift hL n N, fun k κ a => ?_⟩
  exact ⟨_, _, combinedBound_le_lift hL n N k κ a, hForward jump_iterate_property N hn k κ a _ rfl⟩

end ArithmeticCore.V.Vojta.TransferCertificate
