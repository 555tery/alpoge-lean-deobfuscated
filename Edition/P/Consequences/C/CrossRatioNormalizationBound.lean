/- Reading edition
Normalizes a set by a cross ratio transformation sending three chosen points to a frame of
low height, and solves a linear height inequality to obtain a bound for the transformed
configuration.
-/

module

public import P.Consequences.C.CrossRatioSmallHeightCover
public import P.Consequences.N.NormalizedNumberFieldHeights

public section

namespace ArithmeticResults.HyperellipticHeights

open Module StatementData ArithmeticResults.QuadraticModelGenusFormula ArithmeticResults.ConjugateSquareBounds

private theorem exists_injective_fin_of_encard {α : Type*} {S : Set α} {k : ℕ}
    (h : (k : ℕ∞) ≤ S.encard) : ∃ f : Fin k → α, Function.Injective f ∧ ∀ i, f i ∈ S := by
  obtain ⟨T, hTS, hT⟩ := Set.exists_subset_encard_eq h
  have hfin : T.Finite := Set.finite_of_encard_eq_coe hT
  have hcard : Nat.card T = k := by
    rw [Nat.card_coe_set_eq, ← Nat.cast_inj (R := ℕ∞), hfin.cast_ncard_eq, hT]
  have : Finite T := hfin
  let g : Fin k ≃ T := (finCongr hcard.symm).trans (Finite.equivFin T).symm
  exact ⟨fun i => g i, Subtype.val_injective.comp g.injective, fun i => hTS (g i).2⟩

variable {K : Type} [Field K]

private theorem cross_ratio_ne_zero {a b c z : K} (hab : a ≠ b) (hac : a ≠ c) (hzb : z ≠ b)
    (hInput5 : z ≠ c) : crossRatio2 a b c z ≠ 0 := by
  rw [crossRatio2]
  exact div_ne_zero (mul_ne_zero (sub_ne_zero.2 hac) (sub_ne_zero.2 hzb))
    (mul_ne_zero (sub_ne_zero.2 hab) (sub_ne_zero.2 hInput5))

variable [NumberField K]

private theorem linear_height_inequality {x y p q r J C : ℝ} (hIndexJ : 1 ≤ J) (hC : 0 ≤ C)
    (hx : x ≤ y + 4 * (1 + p + q + r)) (hp : p ≤ J) (hq : q ≤ J) (hr : r ≤ J)
    (hy : y ≤ (x + J) / 68 + C) : x + J ≤ 2 * C + 34 * J ∧ y ≤ J / 2 + 2 * C := by
  have h : x + J ≤ 2 * C + 34 * J := by linarith
  exact ⟨h, by linarith⟩

private def hasLowHeightFrame (S : Set K) (M J : ℕ) : Prop :=
  1 ≤ J ∧ ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∃ e : Fin M → K, DistinctNonzeroRoots e ∧
    (∀ i, e i ∈ crossRatio2 a b c '' (S \ {c})) ∧ ∀ i, ht (e i) ≤ J

private theorem exists_low_height_frame (hCF : CrossRatioMapProperties) (σ : K ≃ₐ[ℚ] K) {S : Set K} {M : ℕ}
    (hS : ((M + 3 : ℕ) : ℕ∞) ≤ S.encard) : ∃ J, hasLowHeightFrame S M J := by
  obtain ⟨f, hf, hfMem⟩ := exists_injective_fin_of_encard hS
  have hFNe {p q : Fin (M + 3)} (h : p.val ≠ q.val) : f p ≠ f q :=
    fun hpq => h (congrArg Fin.val (hf hpq))
  set a := f (Fin.natAdd M 0)
  set b := f (Fin.natAdd M 1)
  set c := f (Fin.natAdd M 2)
  have hab : a ≠ b := hFNe (by simp)
  have hac : a ≠ c := hFNe (by simp)
  have hbc : b ≠ c := hFNe (by simp)
  have hwb (i : Fin M) : f (Fin.castAdd 3 i) ≠ b := hFNe (by simp; omega)
  have hwc (i : Fin M) : f (Fin.castAdd 3 i) ≠ c := hFNe (by simp; omega)
  obtain ⟨hinj, -, -, -⟩ := hCF K σ S a b c hab hac hbc
  set e : Fin M → K := fun i => crossRatio2 a b c (f (Fin.castAdd 3 i))
  refine ⟨⌈∑ i, ht (e i)⌉₊ + 1, Nat.le_add_left _ _, a, hfMem _, b, hfMem _, c, hfMem _, hab, hac, hbc,
    e, ⟨fun i j h => Fin.castAdd_injective _ _ (hf (hinj (Set.mem_compl_singleton_iff.2 (hwc i))
      (Set.mem_compl_singleton_iff.2 (hwc j)) h)), fun i => cross_ratio_ne_zero hab hac (hwb i) (hwc i)⟩,
    fun i => ⟨_, Set.mem_sdiff_singleton.2 ⟨hfMem _, hwc i⟩, rfl⟩, fun i => ?_⟩
  calc ht (e i) ≤ ∑ j, ht (e j) :=
        Finset.single_le_sum (fun j _ => ht_nonneg (e j)) (Finset.mem_univ i)
    _ ≤ ⌈∑ j, ht (e j)⌉₊ := Nat.le_ceil _
    _ ≤ ((⌈∑ j, ht (e j)⌉₊ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _

theorem frame_normalized_bound : CrossRatioCurveBoundReduction := by
  intro hMainAux hCF hCurveBound B M n R C hFAux K _ _ σ S hK hS hB hN
  classical
  have hM3 : ((M + 3 : ℕ) : ℕ∞) ≤ S.encard := by
    refine le_trans ?_ hN.le
    rw [coverCardinalityBound]
    exact_mod_cast (by generalize R + M ^ 4 + quadraticHeightCount (138 * C + 136) = x; omega :
      M + 3 ≤ R + M ^ 4 + quadraticHeightCount (138 * C + 136) + M + 3)
  have hex := exists_low_height_frame hCF σ hM3
  obtain ⟨hJ1, a, ha, b, hb, c, hc, hab, hac, hbc, e, he, hEraseSumLe, heJBound⟩ := Nat.find_spec hex
  set J := Nat.find hex with hJDef2
  obtain ⟨-, hCFSpec, hLiftAux, hFew⟩ := hCF K σ S a b c hab hac hbc
  have hOneLeJ : (1 : ℝ) ≤ J := by exact_mod_cast hJ1
  have hCNonneg : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  obtain ⟨P, hP0, hPBound, hX⟩ := hFAux K σ _ e J hK (hLiftAux ha hb hc hS) (hFew B hB) he hEraseSumLe hOneLeJ heJBound
  refine ⟨a, ha, b, hb, c, hc, hab, hac, hbc, P, hP0, hPBound, ?_⟩
  set S' := crossRatio2 a b c '' (S \ {c}) with hS'
  let T : Fin M × Fin M × Fin M → Set K := fun t => {z ∈ S' | (∀ i, z ≠ e i) ∧ t.1 ≠ t.2.1 ∧
    t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧ ht (crossRatio2 (e t.1) (e t.2.1) (e t.2.2) z) ≤ (ht z + J) / 68 + C}
  have hsub : {z ∈ S' | MvPolynomial.aeval ![z, σ z] P ≠ 0} ⊆
      {z ∈ S' | MvPolynomial.aeval ![z, σ z] P ≠ 0 ∧ ¬ ((∀ i, z ≠ e i) ∧ ∃ i j l, i ≠ j ∧ i ≠ l ∧
        j ≠ l ∧ ht (crossRatio2 (e i) (e j) (e l) z) ≤ (ht z + J) / 68 + C)} ∪ ⋃ t, T t := by
    rintro z ⟨hzT, hzHt⟩
    by_cases h : (∀ i, z ≠ e i) ∧ ∃ i j l, i ≠ j ∧ i ≠ l ∧ j ≠ l ∧
        ht (crossRatio2 (e i) (e j) (e l) z) ≤ (ht z + J) / 68 + C
    · obtain ⟨hzE, i, j, l, hij, hIL, hjl, hχ⟩ := h
      exact Or.inr (Set.mem_iUnion.2 ⟨(i, j, l), hzT, hzE, hij, hIL, hjl, hχ⟩)
    · exact Or.inl ⟨hzT, hzHt, h⟩
  have hTBound : ∀ t, ∀ z ∈ T t, ht z + J ≤ 2 * C + 34 * J ∧
      ht (crossRatio2 (e t.1) (e t.2.1) (e t.2.2) z) ≤ J / 2 + 2 * C := by
    rintro ⟨i, j, l⟩ z ⟨-, hzE, hij, hIL, hjl, hχ⟩
    exact linear_height_inequality hOneLeJ hCNonneg
      (hMainAux K _ _ _ z (he.1.ne hij) (he.1.ne hIL) (he.1.ne hjl) (hzE l)) (heJBound i) (heJBound j) (heJBound l) hχ
  have hU : (⋃ t, T t).encard ≤ ((M ^ 4 : ℕ) : ℕ∞) + (quadraticHeightCount (138 * C + 136) : ℕ∞) := by
    by_cases h1 : ∃ t, (M : ℕ∞) ≤ (T t).encard
    · refine le_add_left ?_
      obtain ⟨⟨i, j, l⟩, hIJL⟩ := h1
      obtain ⟨f, hf, hTControl⟩ := exists_injective_fin_of_encard hIJL
      obtain ⟨-, -, hij, hIL, hjl, -⟩ := hTControl ⟨0, i.pos⟩
      obtain ⟨a', ha', hai⟩ := hEraseSumLe i
      obtain ⟨b', hb', hbj⟩ := hEraseSumLe j
      obtain ⟨c', hc', hcEq⟩ := hEraseSumLe l
      rw [Set.mem_sdiff_singleton] at ha' hb' hc'
      obtain ⟨hinj, -, -, -⟩ :=
        hCF K σ S (e i) (e j) (e l) (he.1.ne hij) (he.1.ne hIL) (he.1.ne hjl)
      have hJ' : hasLowHeightFrame S M ⌈(J : ℝ) / 2 + 2 * C⌉₊ := by
        refine ⟨Nat.ceil_pos.2 (by linarith), a', ha'.1, b', hb'.1, c', hc'.1,
          fun h => he.1.ne hij (by rw [← hai, ← hbj, h]),
          fun h => he.1.ne hIL (by rw [← hai, ← hcEq, h]),
          fun h => he.1.ne hjl (by rw [← hbj, ← hcEq, h]),
          fun m => crossRatio2 (e i) (e j) (e l) (f m),
          ⟨fun m m' h => hf (hinj (Set.mem_compl_singleton_iff.2 ((hTControl m).2.1 l))
            (Set.mem_compl_singleton_iff.2 ((hTControl m').2.1 l)) h),
            fun m => cross_ratio_ne_zero (he.1.ne hij) (he.1.ne hIL) ((hTControl m).2.1 j) ((hTControl m).2.1 l)⟩,
          fun m => ?_, fun m => (hTBound (i, j, l) (f m) (hTControl m)).2.trans (Nat.le_ceil _)⟩
        obtain ⟨w, hw, hwEq⟩ := (hTControl m).1
        rw [Set.mem_sdiff_singleton] at hw
        have hWNeC : w ≠ c' := fun h => (hTControl m).2.1 l (by rw [← hwEq, ← hcEq, h])
        refine ⟨w, Set.mem_sdiff_singleton.2 ⟨hw.1, hWNeC⟩, ?_⟩
        change crossRatio2 a' b' c' w = crossRatio2 (e i) (e j) (e l) (f m)
        rw [← hai, ← hbj, ← hcEq, ← hwEq]
        exact (hCFSpec a' b' c' w ha'.2 hb'.2 hc'.2 hw.2).symm
      have hJLt : (J : ℝ) < J / 2 + 2 * C + 1 :=
        (Nat.cast_le.2 (Nat.find_min' hex hJ')).trans_lt (Nat.ceil_lt_add_one (by positivity))
      have hUnionSub : ⋃ t, T t ⊆ {z : K | ht z ≤ ((138 * C + 136 : ℕ) : ℝ)} := by
        intro z hz
        obtain ⟨t, hzt⟩ := Set.mem_iUnion.1 hz
        have := (hTBound t z hzt).1
        simp only [Set.mem_ofPred_eq]
        push_cast
        linarith
      exact (Set.encard_le_encard hUnionSub).trans (hCurveBound _ K hK)
    · push Not at h1
      refine le_add_right ?_
      calc (⋃ t, T t).encard ≤ ∑ t, (T t).encard := Set.encard_iUnion_le_of_fintype T
        _ ≤ ∑ _t : Fin M × Fin M × Fin M, (M : ℕ∞) := Finset.sum_le_sum fun t _ => (h1 t).le
        _ = ((M ^ 4 : ℕ) : ℕ∞) := by simp; ring
  calc _ ≤ _ := Set.encard_le_encard hsub
    _ ≤ _ := Set.encard_union_le _ _
    _ ≤ (R : ℕ∞) + (((M ^ 4 : ℕ) : ℕ∞) + (quadraticHeightCount (138 * C + 136) : ℕ∞)) :=
      add_le_add hX hU
    _ ≤ coverCardinalityBound M R C := by
      rw [coverCardinalityBound]
      exact_mod_cast (by generalize M ^ 4 = x; generalize quadraticHeightCount _ = y; omega :
        R + (M ^ 4 + quadraticHeightCount (138 * C + 136)) ≤
          R + M ^ 4 + quadraticHeightCount (138 * C + 136) + M + 3)

end ArithmeticResults.HyperellipticHeights
