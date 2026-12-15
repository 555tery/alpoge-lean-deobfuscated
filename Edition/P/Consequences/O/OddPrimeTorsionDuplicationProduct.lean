/- Reading edition
Uses nonarchimedean duplication estimates and the permutation of nonzero residues by
doubling to bound a torsion product below by the discriminant absolute value raised to p −
1.
-/

module

public import P.Consequences.E.EllipticGaloisImageBoundStatements

@[expose] public section

namespace ArithmeticResults

open WeierstrassCurve WeierstrassCurve.Affine Finset

variable {K : Type} [Field K] {v : AbsoluteValue K ℝ}

private def closedUnitBallSubring (v : AbsoluteValue K ℝ) (hWitness : IsNonarchimedean v) : Subring K where
  carrier := {a | v a ≤ 1}
  mul_mem' {a b} ha hb := by
    simpa using mul_le_mul (show v a ≤ 1 from ha) (show v b ≤ 1 from hb) (v.nonneg b) zero_le_one
  one_mem' := by simp
  add_mem' {a b} ha hb := (hWitness a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using (show v a ≤ 1 from ha)

private lemma valuation_quartic_le (hWitness : IsNonarchimedean v) {a₀ a₁ a₂ a₃ a₄ : K} (h₀ : v a₀ ≤ 1)
    (h₁ : v a₁ ≤ 1) (h₂ : v a₂ ≤ 1) (h₃ : v a₃ ≤ 1) (h₄ : v a₄ ≤ 1) (x : K) :
    v (a₀ + a₁ * x + a₂ * x ^ 2 + a₃ * x ^ 3 + a₄ * x ^ 4) ≤ max 1 (v x) ^ 4 := by
  have hm : 1 ≤ max 1 (v x) := le_max_left _ _
  have term : ∀ {a : K} (i : ℕ), v a ≤ 1 → i ≤ 4 → v (a * x ^ i) ≤ max 1 (v x) ^ 4 := by
    intro a i ha hi
    rw [map_mul, map_pow]
    exact (mul_le_of_le_one_left (by positivity) ha).trans
      ((pow_le_pow_left₀ (v.nonneg x) (le_max_right _ _) i).trans (pow_le_pow_right₀ hm hi))
  have add : ∀ {a b : K} {C : ℝ}, v a ≤ C → v b ≤ C → v (a + b) ≤ C :=
    fun ha hb ↦ (hWitness _ _).trans (max_le ha hb)
  refine add (add (add (add (h₀.trans (one_le_pow₀ hm)) ?_) (term 2 h₂ (by norm_num)))
    (term 3 h₃ (by norm_num))) (term 4 h₄ (by norm_num))
  simpa using term 1 h₁ (by norm_num)

private def duplicationQuartic (W : WeierstrassCurve K) (x : K) : K :=
  x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈

private lemma discriminant_le_duplication_max (hWitness : IsNonarchimedean v) {W : WeierstrassCurve K}
    (h₂ : v W.b₂ ≤ 1) (h₄ : v W.b₄ ≤ 1) (h₆ : v W.b₆ ≤ 1) (h₈ : v W.b₈ ≤ 1) (x : K) :
    v W.Δ * max 1 (v x) ^ 4 ≤ max (v (duplicationQuartic W x)) (v (importedTwoCubic W x)) := by
  set S := closedUnitBallSubring v hWitness
  have hbTwoMem : W.b₂ ∈ S := h₂
  have hbFourMem : W.b₄ ∈ S := h₄
  have hbSixMem : W.b₆ ∈ S := h₆
  have hbEightMem : W.b₈ ∈ S := h₈
  have mem : ∀ {a : K}, a ∈ S → v a ≤ 1 := fun h ↦ h
  have hx : 0 ≤ max 1 (v x) ^ 4 := by positivity
  set M := max (v (duplicationQuartic W x)) (v (importedTwoCubic W x))
  have comb : ∀ a b : K, v a ≤ max 1 (v x) ^ 4 → v b ≤ max 1 (v x) ^ 4 →
      v (a * duplicationQuartic W x + b * importedTwoCubic W x) ≤ max 1 (v x) ^ 4 * M := by
    intro a b ha hb
    refine (hWitness _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
    · exact mul_le_mul ha (le_max_left _ _) (v.nonneg _) hx
    · exact mul_le_mul hb (le_max_right _ _) (v.nonneg _) hx
  have e₁ : W.Δ = ((W.b₂ ^ 2 - 32 * W.b₄) + (-8 * W.b₂) * x + (-48) * x ^ 2 + 0 * x ^ 3 +
      0 * x ^ 4) * duplicationQuartic W x + ((W.b₂ * W.b₄ - 27 * W.b₆) + (-10 * W.b₄) * x +
      (-W.b₂) * x ^ 2 + 12 * x ^ 3 + 0 * x ^ 4) * importedTwoCubic W x := by
    unfold duplicationQuartic importedTwoCubic Δ
    linear_combination (-2 * (W.b₂ * x + 4 * W.b₄ + 6 * x ^ 2)) * W.b_relation
  have e₂ : W.Δ * x ^ 8 = (0 + (6 * W.b₄ * W.b₆ * W.b₈ - 6 * W.b₆ ^ 3) * x +
      (-W.b₂ * W.b₆ * W.b₈ + W.b₄ * W.b₆ ^ 2 + 12 * W.b₄ ^ 2 * W.b₈ - 12 * W.b₄ * W.b₆ ^ 2) *
        x ^ 2 +
      (4 * W.b₂ * W.b₄ * W.b₈ - 4 * W.b₄ ^ 2 * W.b₆ - 20 * W.b₆ * W.b₈) * x ^ 3 + W.Δ * x ^ 4) *
      duplicationQuartic W x + (0 + (6 * W.b₄ * W.b₈ ^ 2 - 6 * W.b₆ ^ 2 * W.b₈) * x +
      (-W.b₂ * W.b₈ ^ 2 + W.b₄ * W.b₆ * W.b₈ + 12 * W.b₄ * W.b₆ * W.b₈ - 12 * W.b₆ ^ 3) * x ^ 2 +
      (4 * W.b₂ * W.b₆ * W.b₈ - 4 * W.b₄ * W.b₆ ^ 2 - 20 * W.b₈ ^ 2) * x ^ 3 +
      (-W.b₂ * W.b₄ * W.b₈ + W.b₄ ^ 2 * W.b₆ + 5 * W.b₆ * W.b₈) * x ^ 4) * importedTwoCubic W x := by
    unfold duplicationQuartic importedTwoCubic Δ
    linear_combination (-2 * x ^ 4 * (-3 * W.b₂ * W.b₈ * x + 4 * W.b₄ ^ 2 * x ^ 2 +
      11 * W.b₄ * W.b₆ * x - 2 * W.b₄ * W.b₈ + 6 * W.b₆ ^ 2 - 10 * W.b₈ * x ^ 2)) * W.b_relation
  have hDeltaMem6 : W.Δ ∈ S := by
    unfold Δ
    repeat' first | assumption | apply S.add_mem | apply S.sub_mem | apply S.mul_mem |
      apply S.neg_mem | apply S.pow_mem | apply ofNat_mem
  have d₁ : v W.Δ ≤ max 1 (v x) ^ 4 * M := by
    rw [e₁]
    refine comb _ _ (valuation_quartic_le hWitness ?_ ?_ ?_ ?_ ?_ x) (valuation_quartic_le hWitness ?_ ?_ ?_ ?_ ?_ x) <;>
      apply mem <;>
      repeat' first | assumption | apply S.add_mem | apply S.sub_mem | apply S.mul_mem |
        apply S.neg_mem | apply S.pow_mem | apply ofNat_mem | exact S.zero_mem
  have d₂ : v W.Δ * v x ^ 8 ≤ max 1 (v x) ^ 4 * M := by
    rw [← map_pow, ← map_mul, e₂]
    refine comb _ _ (valuation_quartic_le hWitness ?_ ?_ ?_ ?_ ?_ x) (valuation_quartic_le hWitness ?_ ?_ ?_ ?_ ?_ x) <;>
      apply mem <;>
      repeat' first | assumption | apply S.add_mem | apply S.sub_mem | apply S.mul_mem |
        apply S.neg_mem | apply S.pow_mem | apply ofNat_mem | exact S.zero_mem
  rcases le_total (v x) 1 with h | h
  · rw [max_eq_left h] at d₁ ⊢
    simpa using d₁
  · rw [max_eq_right h] at d₂ ⊢
    refine le_of_mul_le_mul_right ?_ (by positivity : 0 < v x ^ 4)
    calc v W.Δ * v x ^ 4 * v x ^ 4 = v W.Δ * v x ^ 8 := by ring
      _ ≤ v x ^ 4 * M := d₂
      _ = M * v x ^ 4 := mul_comm _ _

private lemma discriminant_le_double_x_bound [DecidableEq K] (hWitness : IsNonarchimedean v)
    {W : WeierstrassCurve K} (h₂ : v W.b₂ ≤ 1) (h₄ : v W.b₄ ≤ 1) (h₆ : v W.b₆ ≤ 1)
    (h₈ : v W.b₈ ≤ 1) {P : W.toAffine.Point} (hP : P ≠ 0) (hFixTwoP : P + P ≠ 0) :
    v W.Δ * max 1 (v (P.xRep 0)) ^ 4 ≤
      v (importedTwoCubic W (P.xRep 0)) * max 1 (v ((P + P).xRep 0)) := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y h =>
    have hy : y ≠ W.toAffine.negY x y := fun hy ↦ hFixTwoP (Point.add_self_of_Y_eq hy)
    have hψ : importedTwoCubic W x ≠ 0 := (den_duplication_eq_zero_iff h.1).not.mpr hy
    rw [Point.xRep_add_self_of_Y_ne h hy]
    simp only [Point.xRep_some, Matrix.cons_val_zero]
    change v W.Δ * max 1 (v x) ^ 4 ≤
      v (importedTwoCubic W x) * max 1 (v (duplicationQuartic W x / importedTwoCubic W x))
    have key := discriminant_le_duplication_max hWitness h₂ h₄ h₆ h₈ x
    rwa [map_div₀, mul_max_of_nonneg _ _ (v.nonneg _), mul_one, mul_div_cancel₀ _ (v.ne_zero hψ),
      max_comm (v (importedTwoCubic W x))]

private lemma double_mod_mem_nonzero_interval {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) {k : ℕ} (hk : k ∈ Ico 1 p) :
    2 * k % p ∈ Ico 1 p := by
  rw [mem_Ico] at hk ⊢
  refine ⟨Nat.pos_of_ne_zero fun h ↦ ?_, Nat.mod_lt _ hp.pos⟩
  rcases (Nat.Prime.dvd_mul hp).mp (Nat.dvd_of_mod_eq_zero h) with h2 | hk'
  · exact absurd (Nat.le_of_dvd two_pos h2) (by omega)
  · exact absurd (Nat.le_of_dvd (by omega) hk') (by omega)

private lemma double_mod_inj_on_nonzero_interval {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    Set.InjOn (fun k ↦ 2 * k % p) (Ico 1 p) := by
  intro a ha b hb hab
  simp only [coe_Ico, Set.mem_Ico] at ha hb
  have hc : Nat.Coprime p 2 := (Nat.coprime_primes hp Nat.prime_two).mpr (by omega)
  have := Nat.ModEq.cancel_left_of_coprime hc hab
  rwa [Nat.ModEq, Nat.mod_eq_of_lt ha.2, Nat.mod_eq_of_lt hb.2] at this

private lemma prod_double_mod_eq_prod {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (g : ℕ → ℝ) :
    ∏ k ∈ Ico 1 p, g (2 * k % p) = ∏ k ∈ Ico 1 p, g k := by
  rw [← prod_image (double_mod_inj_on_nonzero_interval hp hp3)]
  congr 1
  refine eq_of_subset_of_card_le (fun j hj ↦ ?_) (card_image_of_injOn (double_mod_inj_on_nonzero_interval hp hp3)).ge
  obtain ⟨k, hk, rfl⟩ := mem_image.mp hj
  exact double_mod_mem_nonzero_interval hp hp3 hk

theorem discriminant_pow_le_torsion_product : IntegralTorsionProductLowerBound := by
  intro K _ v W hWitness hΔ h₂ h₄ h₆ h₈ p T hp hp3 hT
  classical
  set f : ℕ → ℝ := fun k ↦ max 1 (v ((k • T).xRep 0))
  have hSmulTNe : ∀ k ∈ Ico 1 p, k • T ≠ 0 := fun k hk ↦
    nsmul_ne_zero_of_lt_addOrderOf (by have := (mem_Ico.mp hk).1; omega) (hT ▸ (mem_Ico.mp hk).2)
  have key : ∀ k ∈ Ico 1 p,
      v W.Δ * f k ^ 4 ≤ v (importedTwoCubic W ((k • T).xRep 0)) * f (2 * k % p) := by
    intro k hk
    have h2 : k • T + k • T = (2 * k % p) • T := by
      rw [← add_nsmul, ← two_mul, ← hT, mod_addOrderOf_nsmul]
    have := discriminant_le_double_x_bound hWitness h₂ h₄ h₆ h₈ (hSmulTNe k hk)
      (h2 ▸ hSmulTNe _ (double_mod_mem_nonzero_interval hp hp3 hk))
    rwa [h2] at this
  have hProdBound := prod_le_prod₀ (fun k _ ↦ by positivity) key
  rw [prod_mul_distrib, prod_mul_distrib, prod_const, Nat.card_Ico, prod_pow,
    prod_double_mod_eq_prod hp hp3] at hProdBound
  set M := ∏ k ∈ Ico 1 p, f k
  have hM : 1 ≤ M := one_le_prod₀ fun k _ ↦ le_max_left _ _
  have hψ : v W.Δ ^ (p - 1) ≤ ∏ k ∈ Ico 1 p, v (importedTwoCubic W ((k • T).xRep 0)) := by
    refine (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hM : 1 ≤ M ^ 3)).trans
      (le_of_mul_le_mul_right ?_ (by positivity : 0 < M))
    calc v W.Δ ^ (p - 1) * M ^ 3 * M = v W.Δ ^ (p - 1) * M ^ 4 := by ring
      _ ≤ _ := hProdBound
  unfold normalizedTorsionProduct
  rw [map_div₀, map_pow, map_pow, map_prod, le_div_iff₀ (pow_pos (v.pos hΔ) _), ← sq]
  exact pow_le_pow_left₀ (by positivity) hψ 2

end ArithmeticResults
