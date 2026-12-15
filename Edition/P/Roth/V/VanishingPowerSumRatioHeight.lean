/- Reading edition
Combines minimal vanishing subsums with height inequalities and finite place support
estimates to bound a weighted base ratio height for two distinct terms.
-/

module
public import P.Roth.E.ExponentialZeroHeightBoundParameters
public import P.Roth.B.BasicHeightLowerBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField

variable {K : Type} [Field K] [NumberField K]

private theorem form_height_one (hH : HeightProperties) : formHeight2 ![(1 : K)] = 0 := by
  have h := (hH K).2.1 (1 : K) 2 one_ne_zero
  have h2 : |((2 : ℤ) : ℝ)| = 2 := by norm_num
  rw [one_zpow, h2] at h
  linarith

private theorem form_height_neg_one (hH : HeightProperties) : formHeight2 ![(-1 : K)] = 0 := by
  have h := (hH K).2.1 (-1 : K) 2 (neg_ne_zero.mpr one_ne_zero)
  have e : (-1 : K) ^ (2 : ℤ) = 1 := by norm_num
  have h2 : |((2 : ℤ) : ℝ)| = 2 := by norm_num
  rw [e, h2, form_height_one hH] at h
  linarith

private theorem form_height_inv (hH : HeightProperties) {a : K} (ha : a ≠ 0) : formHeight2 ![a⁻¹] = formHeight2 ![a] := by
  have h := (hH K).2.1 a (-1) ha
  have h1 : |((-1 : ℤ) : ℝ)| = 1 := by norm_num
  rw [zpow_neg_one, h1, one_mul] at h
  exact h

private theorem form_height_div_le (hH : HeightProperties) (a : K) {b : K} (hb : b ≠ 0) :
    formHeight2 ![a / b] ≤ formHeight2 ![a] + formHeight2 ![b] := by
  rw [div_eq_mul_inv, ← form_height_inv hH hb]
  exact (hH K).1 a b⁻¹

private theorem zpow_ratio_height_le (hH : HeightProperties) {ci powAct bi hBij : K} (k : ℤ) (hci : ci ≠ 0)
    (hcj : powAct ≠ 0) (hbIntegrable : bi ≠ 0) (hbj : hBij ≠ 0) :
    |(k : ℝ)| * formHeight2 ![bi / hBij] ≤ formHeight2 ![ci * bi ^ k / (powAct * hBij ^ k)] + formHeight2 ![ci] +
        formHeight2 ![powAct] := by
  have h1 : hBij ^ k ≠ 0 := zpow_ne_zero k hbj
  have h2 : powAct * hBij ^ k * ci ≠ 0 := mul_ne_zero (mul_ne_zero hcj h1) hci
  have hq : (bi / hBij) ^ k = ci * bi ^ k / (powAct * hBij ^ k) * (powAct / ci) := by
    rw [div_zpow, div_mul_div_comm, div_eq_div_iff h1 h2]
    ring
  rw [← (hH K).2.1 (bi / hBij) k (div_ne_zero hbIntegrable hbj), hq]
  have h3 := (hH K).1 (ci * bi ^ k / (powAct * hBij ^ k)) (powAct / ci)
  have h4 := form_height_div_le hH powAct hci
  linarith

private theorem finsum_le_sum_finsum_of_support {α ι : Type} [Fintype ι] (U : α → ℝ) (f : ι → α → ℝ)
    (hf : ∀ q, (Function.support (f q)).Finite)
    (hU : Function.support U ⊆ ⋃ q, Function.support (f q))
    (hPoint4 : ∀ v, U v ≤ ∑ q, f q v) : ∑ᶠ v, U v ≤ ∑ q, ∑ᶠ v, f q v := by
  classical
  let S : Finset α := Finset.univ.biUnion fun q => (hf q).toFinset
  have hMapLe2 : ∀ q, Function.support (f q) ⊆ (S : Set α) := fun q v hWitness =>
    Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ q, (hf q).mem_toFinset.mpr hWitness⟩)
  have hUS : Function.support U ⊆ (S : Set α) := by
    intro v hWitness
    obtain ⟨q, hq⟩ := Set.mem_iUnion.mp (hU hWitness)
    exact hMapLe2 q hq
  rw [finsum_eq_sum_of_support_subset U hUS]
  calc ∑ v ∈ S, U v ≤ ∑ v ∈ S, ∑ q, f q v := Finset.sum_le_sum fun v _ => hPoint4 v
    _ = ∑ q, ∑ v ∈ S, f q v := Finset.sum_comm
    _ = ∑ q, ∑ᶠ v, f q v :=
        Finset.sum_congr rfl fun q _ => (finsum_eq_sum_of_support_subset (f q) (hMapLe2 q)).symm

private theorem finite_place_sum_le_cover_heights (hH : HeightProperties) {n : ℕ} (x : Fin (n + 1) → K) {ι : Type} [Fintype ι]
    (g : ι → K) (hg : ∀ q, g q ≠ 0)
    (hcov : ∀ v : FinitePlace K, (∃ i j, v (x i) ≠ v (x j)) → ∃ q, v (g q) ≠ 1) :
    logRadical2 x ≤ ∑ q, 2 * formHeight2 ![g q] := by
  have hLBound : ∀ v : FinitePlace K, 0 ≤ Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
    fun v => Real.log_natCast_nonneg _
  have hdNonneg : (0 : ℝ) ≤ Module.finrank ℚ K := Nat.cast_nonneg _
  have hq : ∀ q, (∑ᶠ v : FinitePlace K, if v (g q) ≠ 1 then
      Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0) / (Module.finrank ℚ K : ℝ) ≤
      2 * formHeight2 ![g q] := fun q => (hH K).2.2.2.2 (g q) (hg q)
  have hP0 : ∀ (q : ι) (v : FinitePlace K), 0 ≤ (if v (g q) ≠ 1 then
      Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0) := by
    intro q v
    by_cases h : v (g q) ≠ 1
    · rw [ite_eq_left h]; exact hLBound v
    · rw [ite_eq_right h]
  unfold logRadical2
  refine le_trans (div_le_div_of_nonneg_right (finsum_le_sum_finsum_of_support _
    (fun q (v : FinitePlace K) => if v (g q) ≠ 1 then
      Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0) ?_ ?_ ?_) hdNonneg) ?_
  · intro q
    have hfin : (Function.mulSupport fun v : FinitePlace K => v (g q)).Finite :=
      FinitePlace.hasFiniteMulSupport (hg q)
    refine hfin.subset ?_
    intro v hWitness
    rw [Function.mem_support] at hWitness
    rw [Function.mem_mulSupport]
    intro h1
    exact hWitness (by simp [h1])
  · intro v hWitness
    rw [Function.mem_support] at hWitness
    by_cases hex : ∃ i j, v (x i) ≠ v (x j)
    · rw [ite_eq_left hex] at hWitness
      obtain ⟨q, hqLower⟩ := hcov v hex
      refine Set.mem_iUnion.mpr ⟨q, ?_⟩
      rw [Function.mem_support]
      rw [ite_eq_left hqLower]
      exact hWitness
    · rw [ite_eq_right hex] at hWitness
      exact absurd rfl hWitness
  · intro v
    by_cases hex : ∃ i j, v (x i) ≠ v (x j)
    · rw [ite_eq_left hex]
      obtain ⟨q, hqLower⟩ := hcov v hex
      calc Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
          = (if v (g q) ≠ 1 then Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0) :=
            (ite_eq_left hqLower).symm
        _ ≤ ∑ q, (if v (g q) ≠ 1 then Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0) :=
            Finset.single_le_sum (f := fun q => if v (g q) ≠ 1 then
              Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0)
              (fun q _ => hP0 q v) (Finset.mem_univ q)
    · rw [ite_eq_right hex]
      exact Finset.sum_nonneg fun q _ => hP0 q v
  · rw [Finset.sum_div]
    exact Finset.sum_le_sum fun q _ => hq q

theorem vanishing_power_sum_ratio_height {A : ℕ → ℕ → ℕ → ℕ} (hN : UniformZeroSumRadicalBound A) (hM : MinimalVanishingSubsum)
    (hH : HeightProperties) : VanishingSumRatioHeightBound A := by
  intro K _ _ d hd m c β k hβ hc hsum
  set y : Fin m → K := fun l => c l * β l ^ k with hy
  have hy0 : y ≠ 0 := by
    intro h
    apply hc
    funext l
    have h1 : c l * β l ^ k = 0 := congrFun h l
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact h2
    · exact absurd h2 (zpow_ne_zero k (hβ l))
  obtain ⟨I, hI2, hNeTop3, hISum, hIMinimal⟩ := hM K m y hsum hy0
  have hIAux : ∀ l ∈ I, c l ≠ 0 := fun l hl h0 =>
    hNeTop3 l hl (show c l * β l ^ k = 0 by rw [h0, zero_mul])
  have hF0 : ∀ a : K, 0 ≤ formHeight2 ![a] := fun a => form_height_nonneg _
  have hD0 : 0 ≤ Real.log |(discr K : ℝ)| := log_abs_discr_nonneg30
  have hT0 : 0 ≤ ∑ l, (formHeight2 ![c l] + formHeight2 ![β l]) :=
    Finset.sum_nonneg fun l _ => add_nonneg (hF0 _) (hF0 _)
  have hBetaNonneg : 0 ≤ (maxConstantUpTo A m d : ℝ) * (1 + Real.log |(discr K : ℝ)|) := by positivity
  have hm1 : (1 : ℝ) ≤ 2 * ((m : ℝ) ^ 2 + 2) := by nlinarith [sq_nonneg (m : ℝ)]
  have hNondeg : ∀ i j, i ≠ j → formHeight2 ![c i] + formHeight2 ![c j] ≤ ∑ l, (formHeight2 ![c l] + formHeight2 ![β l]) := by
    intro i j hij
    have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun l => formHeight2 ![c l] + formHeight2 ![β l])
      (Finset.subset_univ {i, j}) (fun l _ _ => add_nonneg (hF0 (c l)) (hF0 (β l)))
    rw [Finset.sum_pair hij] at h
    have := hF0 (β i)
    have := hF0 (β j)
    linarith
  rcases Nat.lt_or_ge I.card 3 with h3 | h3
  ·
    obtain ⟨i, j, hij, hIEq⟩ := Finset.card_eq_two.mp (by omega : I.card = 2)
    have hi : i ∈ I := by rw [hIEq]; exact Finset.mem_insert_self i {j}
    have hj : j ∈ I := by rw [hIEq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
    refine ⟨i, j, hij, hIAux i hi, hIAux j hj, ?_⟩
    have hk : |(k : ℝ)| * formHeight2 ![β i / β j] ≤ formHeight2 ![y i / y j] + formHeight2 ![c i] + formHeight2 ![c j] :=
      zpow_ratio_height_le hH k (hIAux i hi) (hIAux j hj) (hβ i) (hβ j)
    have hs : y i + y j = 0 := by
      have h := hISum
      rw [hIEq, Finset.sum_pair hij] at h
      exact h
    have hBnd : y i / y j = -1 := by
      rw [eq_neg_of_add_eq_zero_left hs, neg_div, div_self (hNeTop3 j hj)]
    rw [hBnd, form_height_neg_one hH] at hk
    have hT : ∑ l, (formHeight2 ![c l] + formHeight2 ![β l]) ≤
        2 * ((m : ℝ) ^ 2 + 2) * ∑ l, (formHeight2 ![c l] + formHeight2 ![β l]) :=
      le_mul_of_one_le_left hT0 hm1
    have := hNondeg i j hij
    linarith
  ·
    obtain ⟨n, hn⟩ : ∃ n, I.card = n + 1 := ⟨I.card - 1, by omega⟩
    have hn2 : 2 ≤ n := by omega
    have hIm : I.card ≤ m := by
      have h := Finset.card_le_univ I
      rwa [Fintype.card_fin] at h
    have hnm : n < m := by omega
    let e : Fin (n + 1) ≃ I := (I.equivFinOfCardEq hn).symm
    let ι : Fin (n + 1) → Fin m := fun a => (e a : Fin m)
    have hIotaInj : Function.Injective ι := fun a b h => e.injective (Subtype.ext h)
    have hIotaMem2 : ∀ a, ι a ∈ I := fun a => (e a).2
    have hSumRewrite2 : ∀ f : Fin m → K, ∑ a, f (ι a) = ∑ l ∈ I, f l := fun f =>
      (Equiv.sum_comp e (fun i : I => f i)).trans (Finset.sum_coe_sort I f)
    have hSum11 : ∀ f : Fin m → ℝ, ∑ a, f (ι a) = ∑ l ∈ I, f l := fun f =>
      (Equiv.sum_comp e (fun i : I => f i)).trans (Finset.sum_coe_sort I f)
    let x : Fin (n + 1) → K := fun a => y (ι a)
    have hxSum : ∑ a, x a = 0 := (hSumRewrite2 y).trans hISum
    have hSubsumNeZero : NoVanishingSubsum x := by
      intro J hIndexJ hJPow
      have hsBound : ∑ a ∈ J, x a = ∑ l ∈ J.image ι, y l :=
        (Finset.sum_image (f := y) (s := J) (g := ι) hIotaInj.injOn).symm
      rw [hsBound]
      apply hIMinimal
      · rw [Finset.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · intro l hl
          obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hl
          exact hIotaMem2 a
        · intro hExpandEq
          apply hJPow
          ext a
          simp only [Finset.mem_univ, iff_true]
          have ha : ι a ∈ J.image ι := by rw [hExpandEq]; exact hIotaMem2 a
          obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp ha
          exact hIotaInj hba ▸ hb
      · exact hIndexJ.image ι
    have hBN := hN n d 0 hn2 K hd x hxSum hSubsumNeZero
    have hPair2 : (1 : ℝ) / (((0 : ℕ) : ℝ) + 1) = 1 := by norm_num
    rw [hPair2] at hBN
    have hg : ∀ q, (Sum.elim (fun a => c (ι a)) (fun a => β (ι a)) q : K) ≠ 0 := by
      rintro (a | a)
      · exact hIAux _ (hIotaMem2 a)
      · exact hβ _
    have hcov : ∀ v : FinitePlace K, (∃ a b, v (x a) ≠ v (x b)) →
        ∃ q, v (Sum.elim (fun a => c (ι a)) (fun a => β (ι a)) q) ≠ 1 := by
      rintro v ⟨a, b, hab⟩
      by_contra hno
      push Not at hno
      have h1 : ∀ a, v (x a) = 1 := by
        intro a
        have hc1 : v (c (ι a)) = 1 := hno (Sum.inl a)
        have hb1 : v (β (ι a)) = 1 := hno (Sum.inr a)
        show v (c (ι a) * β (ι a) ^ k) = 1
        rw [map_mul, map_zpow₀, hc1, hb1, one_zpow, one_mul]
      exact hab (by rw [h1 a, h1 b])
    have hN1 : logRadical2 x ≤ 2 * ∑ l ∈ I, (formHeight2 ![c l] + formHeight2 ![β l]) := by
      refine (finite_place_sum_le_cover_heights hH x _ hg hcov).trans (le_of_eq ?_)
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add, ← Finset.sum_add_distrib]
      exact congrArg (2 * ·) (hSum11 fun l => formHeight2 ![c l] + formHeight2 ![β l])
    have hRestriction : ∑ l ∈ I, (formHeight2 ![c l] + formHeight2 ![β l]) ≤ ∑ l, (formHeight2 ![c l] + formHeight2 ![β l]) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I)
        (fun l _ _ => add_nonneg (hF0 (c l)) (hF0 (β l)))
    let a0 : Fin (n + 1) := ⟨0, by omega⟩
    let a1 : Fin (n + 1) := ⟨1, by omega⟩
    have ha01 : a0 ≠ a1 := fun h => absurd (congrArg Fin.val h) (by simp [a0, a1])
    have hij : ι a0 ≠ ι a1 := fun h => ha01 (hIotaInj h)
    refine ⟨ι a0, ι a1, hij, hIAux _ (hIotaMem2 a0), hIAux _ (hIotaMem2 a1), ?_⟩
    have hk : |(k : ℝ)| * formHeight2 ![β (ι a0) / β (ι a1)] ≤
        formHeight2 ![x a0 / x a1] + formHeight2 ![c (ι a0)] + formHeight2 ![c (ι a1)] :=
      zpow_ratio_height_le hH k (hIAux _ (hIotaMem2 a0)) (hIAux _ (hIotaMem2 a1)) (hβ _) (hβ _)
    have hyx : formHeight2 ![x a0 / x a1] ≤ absoluteLogProjectiveHeight x := (hH K).2.2.2.1 (n + 1) x a0 a1 (hNeTop3 _ (hIotaMem2 a1))
    have hA : (A n d 0 : ℝ) ≤ maxConstantUpTo A m d := by
      have h : A n d 0 ≤ maxConstantUpTo A m d :=
        Finset.le_sup (f := fun n => A n d 0) (Finset.mem_range.mpr hnm)
      exact_mod_cast h
    have hC : (n.choose 2 : ℝ) ≤ (m : ℝ) ^ 2 := by
      have h : n.choose 2 ≤ m ^ 2 := by
        rw [Nat.choose_two_right, sq]
        calc n * (n - 1) / 2 ≤ n * (n - 1) := Nat.div_le_self _ _
          _ ≤ m * m := Nat.mul_le_mul (by omega) (by omega)
      exact_mod_cast h
    have hD1 : 0 ≤ 1 + Real.log |(discr K : ℝ)| := by linarith
    have h6 : (A n d 0 : ℝ) * (1 + Real.log |(discr K : ℝ)|) ≤
        (maxConstantUpTo A m d : ℝ) * (1 + Real.log |(discr K : ℝ)|) := mul_le_mul_of_nonneg_right hA hD1
    have hOneLe2 : (0 : ℝ) ≤ (n.choose 2 : ℝ) + 1 := by positivity
    have h7 : ((n.choose 2 : ℝ) + 1) * logRadical2 x ≤
        ((n.choose 2 : ℝ) + 1) * (2 * ∑ l, (formHeight2 ![c l] + formHeight2 ![β l])) :=
      mul_le_mul_of_nonneg_left (hN1.trans (by linarith)) hOneLe2
    have hAuxBound : 0 ≤ (2 * ((m : ℝ) ^ 2 + 2) - 2 * ((n.choose 2 : ℝ) + 1) - 1) *
        ∑ l, (formHeight2 ![c l] + formHeight2 ![β l]) := mul_nonneg (by linarith) hT0
    have := hNondeg _ _ hij
    nlinarith

end ArithmeticCore.Roth2.Subspace2
