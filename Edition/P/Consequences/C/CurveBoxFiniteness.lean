/- Reading edition
Shows the set of integer pairs with bounded signed discriminant and bounded |A|³ lies in
an explicit integer rectangle and is therefore finite.
-/

module
public import P.Consequences.D.DiscriminantLatticeCountReductions

@[expose] public section

namespace ArithmeticResults.DiscriminantCounting

private lemma box_subset_Icc (σ : ℤ) (X Z : ℝ) :
    truncatedDiscriminantLattice σ X Z ⊆
      Set.Icc (-(⌈Z⌉₊ : ℤ)) ⌈Z⌉₊ ×ˢ Set.Icc (-(⌈X + 4 * Z⌉₊ : ℤ)) ⌈X + 4 * Z⌉₊ := by
  rintro ⟨A, B⟩ ⟨hpos, hX, hDataZ⟩
  have hσ : σ ≠ 0 := by rintro rfl; simp at hpos
  have hD : |discriminantForm A B| ≤ σ * discriminantForm A B :=
    calc |discriminantForm A B| ≤ |σ| * |discriminantForm A B| :=
          le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs hσ)
      _ = σ * discriminantForm A B := by rw [← abs_mul, abs_of_pos hpos]
  have hA : |A| ≤ |A| ^ 3 := by
    rcases eq_or_ne A 0 with rfl | h
    · simp
    · exact le_self_pow₀ (Int.one_le_abs h) (by norm_num)
  have hB : |B| ≤ |discriminantForm A B| + 4 * |A| ^ 3 := by
    have hPow27 : 27 * B ^ 2 = discriminantForm A B - 4 * A ^ 3 := by unfold discriminantForm; ring
    have hsq : |B| ≤ B ^ 2 := by rw [← sq_abs]; exact Int.le_self_sq _
    have hIneq2 : -(4 * A ^ 3) ≤ 4 * |A| ^ 3 := by
      have := neg_abs_le (A ^ 3); rw [abs_pow] at this; linarith
    have := le_abs_self (discriminantForm A B)
    linarith [sq_nonneg B]
  have hA' : ((|A| : ℤ) : ℝ) ≤ ⌈Z⌉₊ :=
    ((Int.cast_le.mpr hA).trans (by exact_mod_cast hDataZ)).trans (Nat.le_ceil Z)
  have hB' : ((|B| : ℤ) : ℝ) ≤ ⌈X + 4 * Z⌉₊ := by
    refine le_trans ?_ (Nat.le_ceil _)
    have h1 : ((|discriminantForm A B| : ℤ) : ℝ) ≤ X := (Int.cast_le.mpr hD).trans hX
    have h2 : ((|A| ^ 3 : ℤ) : ℝ) ≤ Z := by exact_mod_cast hDataZ
    have h3 : ((|B| : ℤ) : ℝ) ≤ ((|discriminantForm A B| + 4 * |A| ^ 3 : ℤ) : ℝ) := Int.cast_le.mpr hB
    push_cast at h1 h2 h3 ⊢
    linarith
  exact ⟨abs_le.mp (by exact_mod_cast hA'), abs_le.mp (by exact_mod_cast hB')⟩

theorem box_finite : TruncatedLatticeFiniteness := fun σ X Z =>
  ((Set.finite_Icc _ _).prod (Set.finite_Icc _ _)).subset (box_subset_Icc σ X Z)

end ArithmeticResults.DiscriminantCounting
