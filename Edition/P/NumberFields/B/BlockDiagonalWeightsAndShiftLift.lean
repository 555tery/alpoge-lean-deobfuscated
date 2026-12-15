/- Reading edition
Computes block-diagonal weight entries on each pair of sum components, rewrites scaled
coefficient sums as transformed Taylor coefficients, and proves a lift step for weighted
shift flags with cone values.
-/

import P.NumberFields.B.BoundedSlopeProofDependencies

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open NumberField HeightElimination

private theorem card_subsets_card_le_pow_succ (r : ℕ) : ∀ j : ℕ,
    (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ j).card ≤ (r + 1) ^ j
  | 0 => by
    calc _ ≤ ({∅} : Finset (Finset (Fin r))).card := by
          apply Finset.card_le_card
          intro I hI
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, nonpos_iff_eq_zero,
            Finset.card_eq_zero] at hI
          simp [hI]
      _ = (r + 1) ^ 0 := by simp
  | j + 1 => by
    have hsub : (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ j + 1) ⊆
        (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ j) ∪
          Finset.powersetCard (j + 1) Finset.univ := by
      intro I hI
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI
      rcases Nat.lt_or_ge I.card (j + 1) with h | h
      · apply Finset.mem_union_left
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · apply Finset.mem_union_right
        exact Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by omega⟩
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ (r + 1) ^ j + r ^ (j + 1) := by
          gcongr
          · exact card_subsets_card_le_pow_succ r j
          · rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
            exact Nat.choose_le_pow _ _
      _ ≤ (r + 1) ^ (j + 1) := by
          calc (r + 1) ^ j + r ^ (j + 1) = (r + 1) ^ j + r * r ^ j := by ring
            _ ≤ (r + 1) ^ j + r * (r + 1) ^ j := by gcongr; omega
            _ = (r + 1) ^ (j + 1) := by ring

private theorem card_nonempty_small_subsets_le (m r : ℕ) : Fintype.card (NonemptySmallSubsets m r) ≤ (r + 1) ^ m := by
  calc Fintype.card (NonemptySmallSubsets m r)
        ≤ (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ m).card := by
        rw [Fintype.card_subtype]
        apply Finset.card_le_card
        intro I
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
    _ ≤ _ := card_subsets_card_le_pow_succ r m

private theorem sum_update_add_eq_add {ι M : Type} [Fintype ι] [DecidableEq ι] [AddCommMonoid M]
    (f : ι → ℕ) (i : ι) (k : ℕ) (φ : ℕ → ι → M) :
    ∑ x, φ (Function.update f i k x) x + φ (f i) i = ∑ x, φ (f x) x + φ k i := by
  have h : ∑ x ∈ Finset.univ.erase i, φ (Function.update f i k x) x =
      ∑ x ∈ Finset.univ.erase i, φ (f x) x :=
    Finset.sum_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i), h, Function.update_self]
  abel

private theorem sum_subtype_le_sum {ι : Type} [Fintype ι] (p : ι → Prop) [DecidablePred p]
    (f : ι → ℕ) : ∑ x : {x // p x}, f x.1 ≤ ∑ x, f x := by
  rw [← Finset.sum_subtype (Finset.univ.filter p) (fun x => by simp) f]
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

private theorem block_diag_weights_inl_inl {R 𝒜 𝒜' σ σ' : Type} [Zero R] (w : σ → 𝒜 → R)
    (w' : σ' → 𝒜' → R) (α : σ) (l : 𝒜) : blockDiagWeights w w' (.inl α) (.inl l) = w α l := rfl

private theorem block_diag_weights_inl_inr {R 𝒜 𝒜' σ σ' : Type} [Zero R] (w : σ → 𝒜 → R)
    (w' : σ' → 𝒜' → R) (α : σ) (l : 𝒜') : blockDiagWeights w w' (.inl α) (.inr l) = 0 := rfl

private theorem block_diag_weights_inr_inl {R 𝒜 𝒜' σ σ' : Type} [Zero R] (w : σ → 𝒜 → R)
    (w' : σ' → 𝒜' → R) (α : σ') (l : 𝒜) : blockDiagWeights w w' (.inr α) (.inl l) = 0 := rfl

private theorem block_diag_weights_inr_inr {R 𝒜 𝒜' σ σ' : Type} [Zero R] (w : σ → 𝒜 → R)
    (w' : σ' → 𝒜' → R) (α : σ') (l : 𝒜') : blockDiagWeights w w' (.inr α) (.inr l) = w' α l := rfl

private theorem sum_scaled_coeff_eq_transformed_coeff {F : Type} [Field F] [NumberField F] {r m : ℕ} {s : Fin r → 𝓞 F}
    {ℓ H T : ℝ} (Φ : WeightedPresentationData s m ℓ H T) (I : AboveCutIndex Φ) (N : ℤ) (c : Finset (Fin r) → ℤ) :
    ∑ J, flagCoefficient Φ I J * ((N * c J : ℤ) : 𝓞 F) = N * transformedTaylorCoeff s Φ.g I.1 c := by
  simp only [flagCoefficient, transformedTaylorCoeff, Int.cast_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

set_option maxHeartbeats 1000000 in
theorem weighted_shift_lift_step : consequenceOfDecrementAndBasicLifts := by
  intro hTate hMain6 A n L hL H T G c₀ hF j hj C iC hThird ω z o c D hConeValue hz ho hD hc hS
  have hHundredLeU : 100 ≤ L.U := hL.sizes2.1
  have hn : 0 < n := hL.sizes2.2.1
  have hxU : (L.U : ℝ) ≤ L.x := hL.size.2.2.2
  have hOneLeH : (1 : ℝ) ≤ L.H := hL.size.2.2.1
  have hUPowLeJ : (L.U : ℝ) ^ 36 * (L.H + L.x) ≤ L.J := hL.size.1
  have hFourHLe : 4 * H ≤ L.J := hF.size.1
  have hEllNonneg : 0 ≤ G.ℓ := G.weight.1
  have hRLe9 : G.ℓ * G.r ≤ H := G.weight.2
  have hCount2 : 100 * (n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n) ≤ L.U :=
    le_trans (le_of_eq (by ring)) hF.count.2
  have hc' : c ≤ 40 * (n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n) := le_trans hc (le_of_eq (by ring))
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hHundredLeU
  have hOneLeU : (1 : ℝ) ≤ L.U := by linarith
  have hx0 : 0 ≤ L.x := by linarith
  have hHNonneg : 0 ≤ H := le_trans (mul_nonneg hEllNonneg (Nat.cast_nonneg _)) hRLe9
  have hP0 : 1 ≤ (G.r + 1) ^ n := Nat.one_le_pow _ _ (by omega)
  have hSelfLePow : G.r + 1 ≤ (G.r + 1) ^ n := Nat.le_self_pow hn.ne' _
  have hLogBound : (G.r + 1) ^ n ≤ n * (G.r + 1) ^ n := Nat.le_mul_of_pos_left _ hn
  have hNLe16 : n ≤ n * (G.r + 1) ^ n := Nat.le_mul_of_pos_right _ (by omega)
  have hQ : n * (G.r + 1) ^ n ≤ n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n := by
    have h1 : n * (G.r + 1) ^ n ≤ n * (G.r + 1) ^ n * (n * (c₀ + 1)) :=
      Nat.le_mul_of_pos_right _ (by positivity)
    exact h1.trans (le_of_eq (by ring))
  have hAux2 : 10 * n * (G.r + 1) ^ n = 10 * (n * (G.r + 1) ^ n) := by ring
  have hK : Fintype.card (NonemptySmallSubsets (j + 1) G.r) ≤ (G.r + 1) ^ n :=
    (card_nonempty_small_subsets_le (j + 1) G.r).trans (Nat.pow_le_pow_right (by omega) hj)
  have hRangeBound5 : G.r + 1 ≤ L.U := by omega
  have hRLeUReal : (G.r : ℝ) + 1 ≤ L.U := by exact_mod_cast hRangeBound5
  have hHundredUPow15 : 100 * (L.U : ℝ) ≤ (L.U : ℝ) ^ 15 := by
    calc 100 * (L.U : ℝ) ≤ L.U * L.U := by nlinarith
      _ = (L.U : ℝ) ^ 2 := by ring
      _ ≤ (L.U : ℝ) ^ 15 := pow_le_pow_right₀ hOneLeU (by norm_num)
  have hHundredPow30 : 100 * (L.U : ℝ) ^ 15 ≤ (L.U : ℝ) ^ 30 := by
    calc 100 * (L.U : ℝ) ^ 15 ≤ L.U * (L.U : ℝ) ^ 15 := by gcongr
      _ = (L.U : ℝ) ^ 16 := by ring
      _ ≤ (L.U : ℝ) ^ 30 := pow_le_pow_right₀ hOneLeU (by norm_num)
  have hHundredPow36 : 100 * (L.U : ℝ) ^ 30 ≤ (L.U : ℝ) ^ 36 := by
    calc 100 * (L.U : ℝ) ^ 30 ≤ L.U * (L.U : ℝ) ^ 30 := by gcongr
      _ = (L.U : ℝ) ^ 31 := by ring
      _ ≤ (L.U : ℝ) ^ 36 := pow_le_pow_right₀ hOneLeU (by norm_num)
  have hJx : (L.U : ℝ) ^ 36 * L.x ≤ L.J := by
    have h1 : 0 ≤ (L.U : ℝ) ^ 36 * L.H := by positivity
    nlinarith
  have hx1 : L.x ≤ L.U * L.x := by nlinarith
  have hHundredUx15 : 100 * (L.U * L.x) ≤ (L.U : ℝ) ^ 15 * L.x := by
    have := mul_le_mul_of_nonneg_right hHundredUPow15 hx0; linarith
  have hHundredUx30 : 100 * ((L.U : ℝ) ^ 15 * L.x) ≤ (L.U : ℝ) ^ 30 * L.x := by
    have := mul_le_mul_of_nonneg_right hHundredPow30 hx0; linarith
  have hHundredUx36 : 100 * ((L.U : ℝ) ^ 30 * L.x) ≤ (L.U : ℝ) ^ 36 * L.x := by
    have := mul_le_mul_of_nonneg_right hHundredPow36 hx0; linarith
  have hJNonneg : 0 ≤ L.J := by linarith
  set Φ := G.flag j hj with hΦ
  set inducedMap : Finset (Fin G.r) → ℝ := blockOfSubmodules L.J (G.ℓ + 4 * L.x) with graphSubgroup_def
  have hgr : ∀ I : Finset (Fin G.r), 5 * L.x + (L.U : ℝ) ^ 15 * L.x ≤ inducedMap I ∧ inducedMap I ≤ L.J := by
    intro I
    have hI : (I.card : ℝ) ≤ G.r := by
      have := Finset.card_le_univ I
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    have h1 : G.ℓ * I.card ≤ H := le_trans (mul_le_mul_of_nonneg_left hI hEllNonneg) hRLe9
    have h2 : L.x * I.card ≤ L.x * L.U :=
      mul_le_mul_of_nonneg_left (by linarith) hx0
    have h3 : 0 ≤ G.ℓ * I.card := mul_nonneg hEllNonneg (Nat.cast_nonneg _)
    have h4 : 0 ≤ L.x * I.card := mul_nonneg hx0 (Nat.cast_nonneg _)
    have he : inducedMap I = L.J - G.ℓ * I.card - 4 * (L.x * I.card) := by
      simp only [graphSubgroup_def, blockOfSubmodules]; ring
    rw [he]
    constructor <;> nlinarith
  have hFiveX : 5 * L.x ≤ L.J := by
    have := (hgr ∅).1; have := (hgr ∅).2; nlinarith
  set W : AboveCutIndex Φ ⊕ Unit → Finset (Fin G.r) ⊕ C → A.CoordPolynomial := blockDiagWeights (flagCoefficient Φ) fun _ : Unit => ω
    with hW
  set traceOrthogonalCenter : Finset (Fin G.r) ⊕ C → ℝ := Sum.elim inducedMap z with hzAux
  have hPowLe : ∀ l, L.x ≤ traceOrthogonalCenter l := by
    rintro (I | b)
    · have := (hgr I).1
      have : 0 ≤ (L.U : ℝ) ^ 15 * L.x := by positivity
      show L.x ≤ inducedMap I
      linarith
    · exact hz b
  have hCardN2 : Fintype.card (Finset (Fin G.r) ⊕ C) + 2 ≤ L.N := by
    rw [Fintype.card_sum, Fintype.card_finset, Fintype.card_fin]; omega
  let M : ℕ := Finset.univ.sup (fun I : AboveCutIndex Φ => Φ.rank I.1) + 1
  have hM : ∀ I : AboveCutIndex Φ, Φ.rank I.1 < M := fun I =>
    Nat.lt_succ_of_le (Finset.le_sup (f := fun I : AboveCutIndex Φ => Φ.rank I.1) (Finset.mem_univ I))
  let rk : AboveCutIndex Φ ⊕ Unit → ℕ := Sum.elim (fun I => Φ.rank I.1) fun _ => M
  let ord : (AboveCutIndex Φ → ℕ) → AboveCutIndex Φ ⊕ Unit → ℕ := fun p => Sum.elim p fun _ => o
  let S₀ : ℕ := ∑ I : AboveCutIndex Φ, flagRowOrder Φ I
  have hSZero : S₀ ≤ n * (G.r + 1) ^ n := by
    calc S₀ ≤ ∑ _I : AboveCutIndex Φ, n := Finset.sum_le_sum fun I _ =>
          (Nat.sub_le _ _).trans (Nat.succ_le_of_lt hj)
      _ = Fintype.card (AboveCutIndex Φ) * n := by simp
      _ ≤ (G.r + 1) ^ n * n := Nat.mul_le_mul ((Fintype.card_subtype_le _).trans hK) le_rfl
      _ = n * (G.r + 1) ^ n := Nat.mul_comm _ _
  let weightFun2 : (AboveCutIndex Φ → ℕ) → ℝ := fun p =>
    D + ∑ I, (p I : ℝ) * (inducedMap I.1.1 - 5 * L.x) + 5 * L.x * (S₀ : ℝ)
  let ratioScale : (AboveCutIndex Φ → ℕ) → ℕ := fun p => c + 7 * (S₀ - ∑ I, p I)
  have hSumRewrite2 : ∀ (a : ℕ) (p : AboveCutIndex Φ → ℕ), ∑ I, p I ≤ S₀ →
      ∑ β : {β // a ≤ rk β}, ord p β.1 ≤ S₀ + o := by
    intro a p hp
    refine (sum_subtype_le_sum (fun β => a ≤ rk β) (ord p)).trans ?_
    simp only [Fintype.sum_sum_type, ord, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique,
      Finset.sum_singleton]
    omega
  have hWeightBound18 : ∀ p : AboveCutIndex Φ → ℕ, ∑ I, p I ≤ S₀ → 4 * |weightFun2 p| ≤ L.U * L.J := by
    intro p hp
    have hT0 : 0 ≤ ∑ I, (p I : ℝ) * (inducedMap I.1.1 - 5 * L.x) := Finset.sum_nonneg fun I _ =>
      mul_nonneg (Nat.cast_nonneg _) (by
        have := (hgr I.1.1).1
        have : 0 ≤ (L.U : ℝ) ^ 15 * L.x := by positivity
        linarith)
    have hT1 : ∑ I, (p I : ℝ) * (inducedMap I.1.1 - 5 * L.x) ≤ (S₀ : ℝ) * L.J := by
      calc ∑ I, (p I : ℝ) * (inducedMap I.1.1 - 5 * L.x) ≤ ∑ I, (p I : ℝ) * L.J :=
            Finset.sum_le_sum fun I _ => mul_le_mul_of_nonneg_left
              (by linarith [(hgr I.1.1).2]) (Nat.cast_nonneg _)
        _ = ((∑ I, p I : ℕ) : ℝ) * L.J := by push_cast; rw [Finset.sum_mul]
        _ ≤ (S₀ : ℝ) * L.J := by gcongr
    have hUpperBound : 5 * L.x * (S₀ : ℝ) ≤ L.J * S₀ := mul_le_mul_of_nonneg_right hFiveX (Nat.cast_nonneg _)
    have hnum : ((4 * n + 8 * S₀ : ℕ) : ℝ) * L.J ≤ L.U * L.J :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 4 * n + 8 * S₀ ≤ L.U)) hJNonneg
    push_cast at hnum
    have hEvalNe := abs_le.1 hD
    have hInd2 : weightFun2 p ≤ L.U * L.J / 4 := by simp only [weightFun2]; nlinarith
    have hlo : -(L.U * L.J / 4) ≤ weightFun2 p := by simp only [weightFun2]; nlinarith
    have := abs_le.2 ⟨hlo, hInd2⟩
    linarith
  have hApply : ∀ (a : ℕ) (p : AboveCutIndex Φ → ℕ), (∀ I, p I ≤ n) → ∑ I, p I ≤ S₀ →
      L.HarmonicBalance traceOrthogonalCenter (fun β : {β // a ≤ rk β} => ord p β.1) (weightFun2 p) (ratioScale p) := by
    intro a p hle hp
    refine ⟨by omega, hPowLe, ?_, ?_, hWeightBound18 p hp, ?_⟩
    · rintro ⟨I | ⟨⟩, _⟩
      · exact hle I
      · exact ho
    · have := hSumRewrite2 a p hp
      omega
    · have : ratioScale p ≤ c + 7 * S₀ := by simp only [ratioScale]; omega
      omega
  have hBase4 : logHouse (1 : A.CoordPolynomial) ≤ L.J := by
    have h : logHouse (1 : 𝓞 A.F) = 0 := by
      unfold HeightElimination.logHouse
      have h1 : ((1 : 𝓞 A.F) : A.F) = ((1 : ℤ) : A.F) := by simp
      rw [h1, house_intCast]
      simp
    rw [h]; exact hJNonneg
  have hStep17 : ∀ (a : ℕ) (I : AboveCutIndex Φ) (p : AboveCutIndex Φ → ℕ), Φ.rank I.1 = a → p I ≠ 0 →
      (∀ I', Φ.rank I'.1 < a → p I' = 0) → (∀ I', p I' ≤ n) → ∑ I', p I' ≤ S₀ →
      L.AbcCriteria traceOrthogonalCenter (fun β : {β // a ≤ rk β} => W β.1) (fun β => ord p β.1) (weightFun2 p) (ratioScale p) →
      L.AbcCriteria traceOrthogonalCenter (fun β : {β // a ≤ rk β} => W β.1)
        (fun β => ord (Function.update p I (p I - 1)) β.1)
        (weightFun2 (Function.update p I (p I - 1))) (ratioScale (Function.update p I (p I - 1))) := by
    intro a I p hEnergy2 hI0 affine_height_le_projection_add_const hle hsum hSp
    let α : {β // a ≤ rk β} := ⟨Sum.inl I, show a ≤ Φ.rank I.1 by omega⟩
    have hYBound : (L.U : ℝ) ^ 15 * L.x ≤ inducedMap I.1.1 - 5 * L.x := by linarith [(hgr I.1.1).1]
    have hYAux : inducedMap I.1.1 - 5 * L.x ≤ 2 * L.J := by linarith [(hgr I.1.1).2]
    have hTest : ∀ N : ℤ, |(N : ℝ)| ≤ Real.exp (inducedMap I.1.1 - 5 * L.x) →
        ∃ F : Finset (Fin G.r) ⊕ C → ℤ, (∀ l, |(F l : ℝ)| * Real.exp (5 * L.x) ≤ Real.exp (traceOrthogonalCenter l)) ∧
          ∀ β : {β // a ≤ rk β}, tripleForm (fun β : {β // a ≤ rk β} => W β.1) β F =
            if α = β then (N : A.CoordPolynomial) * 1 else 0 := by
      intro N hN
      obtain ⟨intCast_mulVec_eq, -, hOneBounded, hHigh, hcSpec⟩ := Φ.shift I.1
      refine ⟨Sum.elim (fun J => N * intCast_mulVec_eq J) fun _ => 0, ?_, ?_⟩
      · rintro (J | b)
        · show |((N * intCast_mulVec_eq J : ℤ) : ℝ)| * Real.exp (5 * L.x) ≤ Real.exp (inducedMap J)
          have hcAtJ := hcSpec J
          push_cast
          rw [abs_mul]
          by_cases hIndexJ : J.card = I.1.1.card
          · rw [if_pos hIndexJ] at hcAtJ
            have h1 : |(intCast_mulVec_eq J : ℝ)| ≤ 1 := by exact_mod_cast hcAtJ
            have hGraphEq : inducedMap J = inducedMap I.1.1 := by simp only [graphSubgroup_def, blockOfSubmodules, hIndexJ]
            calc |(N : ℝ)| * |(intCast_mulVec_eq J : ℝ)| * Real.exp (5 * L.x)
                ≤ Real.exp (inducedMap I.1.1 - 5 * L.x) * 1 * Real.exp (5 * L.x) := by gcongr
              _ = Real.exp (inducedMap J) := by
                rw [hGraphEq, mul_one, ← Real.exp_add]
                congr 1
                ring
          · rw [if_neg hIndexJ] at hcAtJ
            have h0 : intCast_mulVec_eq J = 0 := abs_nonpos_iff.1 hcAtJ
            simp only [h0, Int.cast_zero, abs_zero, mul_zero, zero_mul]
            positivity
        · show |((0 : ℤ) : ℝ)| * Real.exp (5 * L.x) ≤ Real.exp (z b)
          simp only [Int.cast_zero, abs_zero, zero_mul]
          positivity
      · have hAction4 : ∀ I' : AboveCutIndex Φ, tripleForm W (Sum.inl I') (Sum.elim (fun J => N * intCast_mulVec_eq J) fun _ => 0) =
            N * transformedTaylorCoeff G.s Φ.g I'.1 intCast_mulVec_eq := by
          intro I'
          simp only [tripleForm, Fintype.sum_sum_type, hW, block_diag_weights_inl_inl, block_diag_weights_inl_inr,
            Sum.elim_inl, Sum.elim_inr, Int.cast_zero, mul_zero, Finset.sum_const_zero, add_zero]
          exact sum_scaled_coeff_eq_transformed_coeff Φ I' N intCast_mulVec_eq
        rintro ⟨I' | ⟨⟩, hβ⟩
        · change tripleForm W (Sum.inl I') _ = _
          rw [hAction4]
          by_cases hConeMeasurable : I' = I
          · subst hConeMeasurable
            rw [if_pos rfl, hOneBounded]
          · have hNonzero : α ≠ ⟨Sum.inl I', hβ⟩ := fun h => by
              have := congrArg Subtype.val h
              simp only [α, Sum.inl.injEq] at this
              exact hConeMeasurable this.symm
            rw [if_neg hNonzero]
            have hlt : Φ.rank I.1 < Φ.rank I'.1 := by
              have h1 : a ≤ Φ.rank I'.1 := hβ
              have h2 : Φ.rank I'.1 ≠ Φ.rank I.1 := fun h =>
                hConeMeasurable (Subtype.ext (Φ.rank_inj h))
              omega
            rw [hHigh I'.1 hlt, mul_zero]
        · have hNonzero : α ≠ ⟨Sum.inr (), hβ⟩ := fun h => by
            have := congrArg Subtype.val h
            simp [α] at this
          rw [if_neg hNonzero]
          change tripleForm W (Sum.inr ()) _ = 0
          simp only [tripleForm, Fintype.sum_sum_type, hW, block_diag_weights_inr_inl, block_diag_weights_inr_inr,
            Sum.elim_inl, Sum.elim_inr, Int.cast_zero, mul_zero, zero_mul,
            Finset.sum_const_zero, add_zero]
    have hApplied := hTate L hL hF.base.1 traceOrthogonalCenter (fun β : {β // a ≤ rk β} => W β.1)
      (fun β => ord p β.1) α 1 (inducedMap I.1.1 - 5 * L.x) (weightFun2 p) (ratioScale p)
      (hApply a p hle hsum) hCardN2 (by have := hSumRewrite2 a p hsum; omega) hI0 one_ne_zero hBase4 hYBound hYAux
      hTest hSp
    have hValEq : Function.update (fun β : {β // a ≤ rk β} => ord p β.1) α
        ((fun β : {β // a ≤ rk β} => ord p β.1) α - 1) =
        fun β => ord (Function.update p I (p I - 1)) β.1 := by
      funext ⟨β, hβ⟩
      rcases β with I' | ⟨⟩
      · by_cases hConeMeasurable : I' = I
        · subst hConeMeasurable
          simp [α, ord]
        · have hNonzero : (⟨Sum.inl I', hβ⟩ : {β // a ≤ rk β}) ≠ α := fun h => by
            have := congrArg Subtype.val h
            simp only [α, Sum.inl.injEq] at this
            exact hConeMeasurable this
          rw [Function.update_of_ne hNonzero]
          simp [ord, Function.update_of_ne hConeMeasurable]
      · have hNonzero : (⟨Sum.inr (), hβ⟩ : {β // a ≤ rk β}) ≠ α := fun h => by
          have := congrArg Subtype.val h
          simp [α] at this
        rw [Function.update_of_ne hNonzero]
        rfl
    rw [hValEq] at hApplied
    have hs1 := sum_update_add_eq_add p I (p I - 1) (fun k _ => k)
    have hSqrtLe4 := sum_update_add_eq_add p I (p I - 1) (fun k I' => (k : ℝ) * (inducedMap I'.1.1 - 5 * L.x))
    have hcast : ((p I - 1 : ℕ) : ℝ) = (p I : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      simp
    rw [hcast] at hSqrtLe4
    refine ((hMain6 L hL _ _ _ _ _).2 hApplied).1 _ _ ?_ ?_
    · simp only [weightFun2]
      linarith
    · simp only [ratioScale]
      omega
  let Inv : ℕ → (AboveCutIndex Φ → ℕ) → Prop := fun a p =>
    (∀ I', Φ.rank I'.1 < a → p I' = 0) ∧ (∀ I', p I' ≤ n) ∧ ∑ I', p I' ≤ S₀ ∧
      L.AbcCriteria traceOrthogonalCenter (fun β : {β // a ≤ rk β} => W β.1) (fun β => ord p β.1) (weightFun2 p) (ratioScale p)
  have hInv14 : ∀ a I p, Φ.rank I.1 = a → p I ≠ 0 → Inv a p →
      Inv a (Function.update p I (p I - 1)) := by
    rintro a I p hEnergy2 hI0 ⟨affine_height_le_projection_add_const, hle, hsum, hSp⟩
    refine ⟨fun I' hI' => ?_, fun I' => ?_, ?_, hStep17 a I p hEnergy2 hI0 affine_height_le_projection_add_const hle hsum hSp⟩
    · by_cases h : I' = I
      · subst h
        omega
      · rw [Function.update_of_ne h]
        exact affine_height_le_projection_add_const I' hI'
    · by_cases h : I' = I
      · subst h
        rw [Function.update_self]
        exact (Nat.sub_le _ _).trans (hle _)
      · rw [Function.update_of_ne h]
        exact hle I'
    · have := sum_update_add_eq_add p I (p I - 1) (fun k _ => k)
      omega
  have hIterate : ∀ a I (k : ℕ) p, Φ.rank I.1 = a → p I = k → Inv a p →
      Inv a (Function.update p I 0) := by
    intro a I k
    induction k with
    | zero =>
      intro p _ hk h
      rwa [Function.update_eq_self_iff.2 hk.symm]
    | succ k ih =>
      intro p hEnergy2 hk h
      have h1 := hInv14 a I p hEnergy2 (by omega) h
      have h2 := ih _ hEnergy2 (by simp [hk]) h1
      rwa [Function.update_idem] at h2
  have init : Inv 0 (flagRowOrder Φ) := by
    refine ⟨fun I h => absurd h (Nat.not_lt_zero _), fun I =>
      (Nat.sub_le _ _).trans (Nat.succ_le_of_lt hj), le_rfl, ?_⟩
    have h0 := ((hMain6 L hL _ _ _ _ _).2 hS).2.2.2.1 (Subtype.val : {β // 0 ≤ rk β} → _)
      Subtype.val_injective (fun β hβ => absurd ⟨⟨β, Nat.zero_le _⟩, rfl⟩ hβ)
    have hD0 : D + flagRowWeightedCost Φ inducedMap ≤ weightFun2 (flagRowOrder Φ) := by
      have h1 : ∑ I : AboveCutIndex Φ, (flagRowOrder Φ I : ℝ) * inducedMap I.1.1 =
          ∑ I : AboveCutIndex Φ, (flagRowOrder Φ I : ℝ) * (inducedMap I.1.1 - 5 * L.x) + 5 * L.x * (S₀ : ℝ) := by
        simp only [S₀]
        push_cast
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      simp only [weightFun2, flagRowWeightedCost]
      linarith
    exact ((hMain6 L hL _ _ _ _ _).2 h0).1 _ _ hD0 (Nat.le_add_right _ _)
  have hout : ∀ a, a ≤ M → ∃ p, Inv a p := by
    intro a
    induction a with
    | zero => exact fun _ => ⟨flagRowOrder Φ, init⟩
    | succ a ih =>
      intro ha
      obtain ⟨p, hp⟩ := ih (by omega)
      obtain ⟨p', hp', hzero'⟩ : ∃ p', Inv a p' ∧ ∀ I, Φ.rank I.1 = a → p' I = 0 := by
        by_cases hex : ∃ I : AboveCutIndex Φ, Φ.rank I.1 = a
        · obtain ⟨I, hI⟩ := hex
          refine ⟨_, hIterate a I _ p hI rfl hp, fun I' hI' => ?_⟩
          have : I' = I := Subtype.ext (Φ.rank_inj (hI'.trans hI.symm))
          subst this
          simp
        · exact ⟨p, hp, fun I hI => absurd ⟨I, hI⟩ hex⟩
      obtain ⟨affine_height_le_projection_add_const, hle, hsum, hSp⟩ := hp'
      refine ⟨p', fun I hI => ?_, hle, hsum, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hI with h | h
        · exact affine_height_le_projection_add_const I h
        · exact hzero' I h
      · let f : {β // a + 1 ≤ rk β} → {β // a ≤ rk β} := fun β => ⟨β.1, by have := β.2; omega⟩
        have hf : Function.Injective f := fun β β' h => Subtype.ext (congrArg Subtype.val h :)
        refine ((hMain6 L hL _ _ _ _ _).2 hSp).2.2.2.1 f hf ?_
        rintro ⟨I | ⟨⟩, hβ⟩ hnr
        · by_cases h : a + 1 ≤ Φ.rank I.1
          · exact absurd ⟨⟨Sum.inl I, h⟩, rfl⟩ hnr
          · have : a ≤ Φ.rank I.1 := hβ
            exact hzero' I (by omega)
        · exact absurd ⟨⟨Sum.inr (), show a + 1 ≤ M by omega⟩, rfl⟩ hnr
  obtain ⟨p, affine_height_le_projection_add_const, hle, hsum, hSp⟩ := hout M le_rfl
  have hp0 : ∀ I, p I = 0 := fun I => affine_height_le_projection_add_const I (hM I)
  let evenLinearForm : Unit → {β // M ≤ rk β} := fun _ => ⟨Sum.inr (), le_rfl⟩
  have hfin := ((hMain6 L hL _ _ _ _ _).2 hSp).2.2.2.1 evenLinearForm (fun _ _ _ => rfl) (by
    rintro ⟨I | ⟨⟩, hβ⟩ hnr
    · exact hp0 I
    · exact absurd ⟨(), rfl⟩ hnr)
  have hAux5 := ((hMain6 L hL _ _ _ _ _).2 hfin).2.1
  have hOrdEq2 : ∑ _α : Unit, o ≤ L.U := by
    simp only [Finset.univ_unique, Finset.sum_singleton]
    omega
  have hMap := ((hMain6 L hL _ _ _ _ _).2 hAux5).2.2.2.2.1 (Sum.inr : C → Finset (Fin G.r) ⊕ C)
    (fun _ : Unit => ω) Sum.inr_injective (fun _ v => by
      simp only [Function.comp, evenLinearForm, tripleForm, Fintype.sum_sum_type, hW, block_diag_weights_inr_inl,
        block_diag_weights_inr_inr, zero_mul, Finset.sum_const_zero, zero_add])
    hPowLe (by omega) (fun _ => ho) hOrdEq2
  refine ((hMain6 L hL _ _ _ _ _).2 hMap).1 _ _ ?_ ?_
  · have hS5Lower : ((5 * S₀ : ℕ) : ℝ) ≤ L.U := by exact_mod_cast (by omega : 5 * S₀ ≤ L.U)
    push_cast at hS5Lower
    have h1 : 5 * L.x * (S₀ : ℝ) ≤ L.U * L.x :=    by nlinarith
    simp only [weightFun2, hp0, Nat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
    linarith
  · have h1 : ratioScale p ≤ c + 7 * S₀ := by simp only [ratioScale]; omega
    omega

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
