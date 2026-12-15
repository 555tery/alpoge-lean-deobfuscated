/- Reading edition
Bounds archimedean logarithms by the logarithmic height and combines a cell decomposition
counting principle with number field facts and a cell estimate to derive a line counting
bound.
-/

module
public import P.Consequences.I.IntegralPointCountingInputs

@[expose] public section

noncomputable section
namespace ArithmeticResults.IntegralPointCounting
open NumberField Height Real ArithmeticCore.V.Vojta ArithmeticCore.ReciprocalDifferenceHeights ArithmeticResults.Curves2

private theorem abs_log_place_le_logHeight {L : Type} [Field L] [NumberField L] (w : InfinitePlace L) (y : L) :
    |log (w y)| ≤ logHeight₁ y := by
  have key : ∀ u : L, log (w u) ≤ logHeight₁ u := by
    intro u
    rw [NumberField.logHeight₁_eq]
    have h₁ : log (w u) ≤ (w.mult : ℝ) * log⁺ (w u) := by
      have h₀ : log (w u) ≤ log⁺ (w u) := le_max_right _ _
      have hm : (1 : ℝ) ≤ w.mult := InfinitePlace.one_le_mult
      nlinarith [posLog_nonneg (x := w u)]
    have h₂ : (w.mult : ℝ) * log⁺ (w u) ≤ ∑ v : InfinitePlace L, (v.mult : ℝ) * log⁺ (v u) :=
      Finset.single_le_sum (f := fun v : InfinitePlace L => (v.mult : ℝ) * log⁺ (v u))
        (fun v _ => mul_nonneg (Nat.cast_nonneg _) posLog_nonneg) (Finset.mem_univ w)
    have h₃ : 0 ≤ ∑ᶠ v : FinitePlace L, log⁺ (v u) := finsum_nonneg fun _ => posLog_nonneg
    linarith
  rw [abs_le]
  refine ⟨?_, key y⟩
  have := key y⁻¹
  rw [map_inv₀, log_inv, logHeight₁_inv] at this
  linarith

private theorem pointCount_bound_le_iterate {G : ℕ → ℕ} (h : Good G) (n : ℕ) :
    (n + 2) * (n + 2) * (2 * (n + 1)) * 10 ^ 4 * 9 ^ (n + G (4 * (n + 1) * (n + 4) ^ 3) + 1) *
      (G (4 * (n + 1) * (n + 4) ^ 3) + 1) ≤ G^[12] n := by
  have c : ∀ m ≤ 10 ^ 9, m ≤ G^[3] n := fun m hm => hm.trans (h.billion_le_growth_iterate_three n)
  have n₃ : n ≤ G^[3] n := h.le_growth_iterate 3 n
  have n₁ : n + 1 ≤ G^[4] n := h.val_add_le n₃ (c 1 (by norm_num))
  have n₂ : n + 2 ≤ G^[4] n := h.val_add_le n₃ (c 2 (by norm_num))
  have n₄ : n + 4 ≤ G^[4] n := h.val_add_le n₃ (c 4 (by norm_num))
  have p₃ : (n + 4) ^ 3 ≤ G^[5] n := h.twice_pow_le n₄ (h.up (c 3 (by norm_num)) (by norm_num))
  have m₄ : 4 * (n + 1) ≤ G^[5] n := h.val_prod_le_add (h.up (c 4 (by norm_num)) (by norm_num)) n₁
  have hg : 4 * (n + 1) * (n + 4) ^ 3 ≤ G^[6] n := h.val_prod_le_add m₄ p₃
  have hgGrowth : G (4 * (n + 1) * (n + 4) ^ 3) ≤ G^[7] n := h.growth_le_step hg
  have hC : n + G (4 * (n + 1) * (n + 4) ^ 3) + 1 ≤ G^[9] n :=
    h.val_add_le (h.val_add_le (h.up n₃ (by norm_num)) hgGrowth) (h.up (c 1 (by norm_num)) (by norm_num))
  have h₉ : 9 ^ (n + G (4 * (n + 1) * (n + 4) ^ 3) + 1) ≤ G^[10] n :=
    h.twice_pow_le (h.up (c 9 (by norm_num)) (by norm_num)) hC
  have hM : G (4 * (n + 1) * (n + 4) ^ 3) + 1 ≤ G^[8] n := h.val_add_le hgGrowth (h.up (c 1 (by norm_num)) (by norm_num))
  have a₁ : (n + 2) * (n + 2) ≤ G^[5] n := h.val_prod_le_add n₂ n₂
  have a₂ : (n + 2) * (n + 2) * (2 * (n + 1)) ≤ G^[6] n :=
    h.val_prod_le_add a₁ (h.val_prod_le_add (h.up (c 2 (by norm_num)) (by norm_num)) n₁)
  have a₃ : (n + 2) * (n + 2) * (2 * (n + 1)) * 10 ^ 4 ≤ G^[7] n :=
    h.val_prod_le_add a₂ (h.up (c (10 ^ 4) (by norm_num)) (by norm_num))
  have a₄ := h.val_prod_le_add (h.up a₃ (by norm_num : 7 ≤ 10)) h₉
  exact h.val_prod_le_add (h.up a₄ le_rfl) (h.up hM (by norm_num : 8 ≤ 11))


theorem line_count_of_cells (cells : CellDecomposition) (G G' : ℕ → ℕ) (hG : Lift G G') (hGInput3 : DiscriminantAndHeightCountBound G)
    (cell : LocalClusterHeightEstimate G) : PrimeSupportCountingBound G' := by
  intro k n J L _ _ ρ z X hk hL hIndexJ hρ hRhoLe4 hzJ hX
  classical
  have hK := (pointCount_bound_le_iterate hG.1 n).trans ((hG.1.iterate_growth_le_tower (by norm_num : 12 ≤ 99) le_rfl).trans (hG.2 n))
  set g : ℕ := 4 * (n + 1) * (n + 4) ^ 3 with hg
  set C : ℕ := n + G g + 1 with hC
  set θ : ℝ := exp (-(C + J / (4 * (n + 1)))) with hθ
  set R : ℝ := (n + 2) * J with hR
  set E : ℝ := exp (J / (2 * (n + 1))) with hE
  have hThetaPos6 : 0 < θ := exp_pos _
  have hThetaSmall : θ ≤ 1 := exp_le_one_iff.mpr (by
    have : 0 ≤ J / (4 * (n + 1)) := by positivity
    have : (0 : ℝ) ≤ C := Nat.cast_nonneg _
    linarith)
  have hLogTheta3 : log θ = -(C + J / (4 * (n + 1))) := log_exp _
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace L))
  choose controlled_approx_of_same_point hApproxDist using fun x : L => Finite.exists_min fun a =>
      w (x - exists_fourth_root_of_vanishing ρ a)
  have hRoot5 : ∀ a, logHeight₁ (exists_fourth_root_of_vanishing ρ a) ≤ J := by
    intro a
    cases a using Fin.cases with
    | zero => simp only [exists_fourth_root_of_vanishing, Fin.cons_zero, logHeight₁_zero]; linarith
    | succ j => simpa only [exists_fourth_root_of_vanishing, Fin.cons_succ] using hRhoLe4 j
  have hFiberSum : ∀ a, (({x ∈ X | controlled_approx_of_same_point x = a}.card : ℕ) : ℝ) ≤ 10 ^ 4 * R / θ ^ 2 * ((G g + 1 : ℕ) : ℝ) := by
    intro a
    refine cells L _ (fun x => w.embedding (x - exists_fourth_root_of_vanishing ρ a)) R θ (G g + 1) ?_ hThetaPos6 hThetaSmall ?_ ?_
    · have : (1 : ℝ) ≤ n + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      exact one_le_mul_of_one_le_of_one_le this hIndexJ
    · intro x hx
      obtain ⟨hxMem, -⟩ := Finset.mem_filter.mp hx
      obtain ⟨hxr, hxJ, -⟩ := hX x hxMem
      have hNonzero : x - exists_fourth_root_of_vanishing ρ a ≠ 0 := Finset.prod_ne_zero_iff.mp hxr a (Finset.mem_univ a)
      refine ⟨(map_ne_zero _).mpr hNonzero, ?_⟩
      rw [InfinitePlace.norm_embedding_eq]
      have h₁ := abs_log_place_le_logHeight w (x - exists_fourth_root_of_vanishing ρ a)
      have h₂ := logHeight₁_sub_le x (exists_fourth_root_of_vanishing ρ a)
      have h₃ : (totalWeight L : ℝ) ≤ n := by rw [totalWeight_eq_finrank]; exact_mod_cast hL.1
      have h₄ : log 2 ≤ J := by linarith [log_two_lt_d9]
      have h₅ : (totalWeight L : ℝ) * log 2 ≤ n * J :=
        mul_le_mul h₃ h₄ (log_nonneg (by norm_num)) (Nat.cast_nonneg _)
      linarith [hRoot5 a]
    · intro T' hT' hClosed4
      by_contra hlt'
      have hlt := not_le.mp hlt'
      obtain ⟨x₀, hx₀⟩ : T'.Nonempty := Finset.card_pos.mp (by omega)
      have hXZeroMem : x₀ ∈ X := (Finset.mem_filter.mp (hT' hx₀)).1
      obtain ⟨hX0Lt, hXZeroAux, -⟩ := hX x₀ hXZeroMem
      have hcard : G g < (T'.erase x₀).card := by rw [Finset.card_erase_of_mem hx₀]; omega
      obtain ⟨x, hx, hxc⟩ := cell k n g J θ L ρ z w x₀ (T'.erase x₀) hk hL (by
        rw [hg]; nlinarith [Nat.zero_le n]) hIndexJ hThetaPos6 hThetaSmall hρ hRhoLe4 hzJ hXZeroAux hX0Lt (by
          intro x hx
          obtain ⟨hxx₀, hxScale⟩ := Finset.mem_erase.mp hx
          obtain ⟨hxMem, hxa⟩ := Finset.mem_filter.mp (hT' hxScale)
          obtain ⟨hxr, hxJ, -⟩ := hX x hxMem
          refine ⟨hxr, hxx₀, hxJ, fun b => ?_⟩
          have h₁ := hClosed4 x hxScale x₀ hx₀
          rw [← map_sub, show x - exists_fourth_root_of_vanishing ρ a - (x₀ - exists_fourth_root_of_vanishing ρ a) = x - x₀ by ring,
            InfinitePlace.norm_embedding_eq, InfinitePlace.norm_embedding_eq] at h₁
          have h₂ := hApproxDist x b
          rw [hxa] at h₂
          exact h₁.trans (mul_le_mul_of_nonneg_left h₂ hThetaPos6.le)) hcard
      have hxMem : x ∈ X := (Finset.mem_filter.mp (hT' (Finset.mem_of_mem_erase hx))).1
      have hxS := (hX x hxMem).2.2 x₀ hXZeroMem
      have hgStep : ((n + 4) ^ 3 * J / g : ℝ) = J / (4 * (n + 1)) := by
        rw [hg]; push_cast; field_simp
      rw [hLogTheta3, hgStep, hC] at hxc
      push_cast at hxc
      linarith
  have hB : 0 ≤ 10 ^ 4 * R / θ ^ 2 * ((G g + 1 : ℕ) : ℝ) := by
    have : 0 ≤ R := by rw [hR]; positivity
    positivity
  have hsum : (X.card : ℝ) ≤ (n + 2) * (10 ^ 4 * R / θ ^ 2 * ((G g + 1 : ℕ) : ℝ)) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := controlled_approx_of_same_point) (t := Finset.univ) (fun _ _ =>
        Finset.mem_univ _), Nat.cast_sum]
    refine (Finset.sum_le_sum fun a _ => hFiberSum a).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    refine mul_le_mul_of_nonneg_right ?_ (by push_cast at hB; exact hB)
    have : (k : ℝ) ≤ n := by exact_mod_cast hk
    linarith
  have hTwoLeE : E * E = exp (J / (n + 1)) := by
    rw [hE, ← exp_add]
    congr 1
    field_simp
    ring
  have hJEstimate5 : J ≤ 2 * (n + 1) * E := by
    have h₁ := add_one_le_exp (J / (2 * (n + 1)))
    rw [← hE] at h₁
    have h₂ : J / (2 * (n + 1)) ≤ E := by linarith
    rwa [div_le_iff₀ (by positivity), mul_comm] at h₂
  have h₉ : exp (2 * C) ≤ 9 ^ C := by
    rw [show (2 : ℝ) * C = C * 2 by ring, exp_nat_mul]
    have : exp 2 ≤ 9 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
      nlinarith [exp_one_lt_d9, exp_pos 1]
    exact pow_le_pow_left₀ (exp_pos 2).le this C
  have hThetaIdentity : θ ^ 2 * (exp (2 * C) * E) = 1 := by
    rw [hθ, hE, sq, ← exp_add, ← exp_add, ← exp_add, exp_eq_one_iff]
    field_simp
    ring
  have hDivEq2 : 10 ^ 4 * R / θ ^ 2 = 10 ^ 4 * R * (exp (2 * C) * E) := by
    rw [div_eq_iff (by positivity)]
    linear_combination (-(10 ^ 4 * R)) * hThetaIdentity
  have hENonneg : 0 ≤ E := (exp_pos _).le
  calc (X.card : ℝ) ≤ (n + 2) * (10 ^ 4 * R / θ ^ 2 * ((G g + 1 : ℕ) : ℝ)) := hsum
    _ = (n + 2) * (10 ^ 4 * ((n + 2) * J) * (exp (2 * C) * E) * ((G g + 1 : ℕ) : ℝ)) := by rw [hDivEq2, hR]
    _ ≤ (n + 2) * (10 ^ 4 * ((n + 2) * (2 * (n + 1) * E)) * (9 ^ C * E) * ((G g + 1 : ℕ) : ℝ)) := by gcongr
    _ = (((n + 2) * (n + 2) * (2 * (n + 1)) * 10 ^ 4 * 9 ^ C * (G g + 1) : ℕ) : ℝ) * (E * E) := by
      push_cast
      ring
    _ ≤ G' n * exp (J / (n + 1)) := by
      rw [hTwoLeE]
      gcongr

end ArithmeticResults.IntegralPointCounting
