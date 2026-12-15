/- Reading edition
Bounds the explicit combined reduced basis constants by an explicit exponent tower, then
by twelve further iterations of a growth function, giving polynomial discriminant bounds.
-/

module
public import P.Arithmetic.G.GrowthIterateCardinalityBounds

@[expose] public section

noncomputable section

open ArithmeticCore.V.Vojta

namespace ArithmeticCore.FrobeniusProjectiveFiltration.ReducedBasisEstimates

private lemma scaled_pow_le_poly2 (t e : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    ((t : ℝ) * x) ^ e ≤ ((t ^ e + e : ℕ) : ℝ) * x ^ (t ^ e + e) := by
  rw [mul_pow]
  gcongr
  · push_cast
    linarith [show (0 : ℝ) ≤ e from e.cast_nonneg]
  · omega

private lemma mul_pow_le_pow2 {n x y : ℝ} {k a : ℕ} (hn : n ≤ y) (hx : 0 ≤ x) (hxy : x ≤ y)
    (hy : 1 ≤ y) (hka : k < a) : n * x ^ k ≤ y ^ a :=
  calc n * x ^ k ≤ y * y ^ k := by gcongr
    _ = y ^ (k + 1) := by ring
    _ ≤ y ^ a := pow_le_pow_right₀ hy hka

private def uniformPowerExponent (d boundVal c' : ℕ) : ℕ :=
  d + 2 * (boundVal + c' + 1) + (boundVal + c' + 1 + 1) * (d + 1) + 3

private def uniformPowerBound (d m boundVal c' : ℕ) : ℕ :=
  (10 + boundVal + c' + m) ^ uniformPowerExponent d boundVal c' + uniformPowerExponent d boundVal c'

private lemma final_constant_le_combined {d m boundVal c' D : ℕ} {κ C' : ℝ} (hD : 1 ≤ D) (hKappaLe : 1 ≤ κ)
    (hκ : κ ≤ boundVal * (D : ℝ) ^ boundVal) (hOneLe2 : 1 ≤ C') (hC : C' ≤ c' * (D : ℝ) ^ c') :
    (2 ^ d * D : ℝ) * (1 + m * C' * ((2 + 8 * (⌈8 * κ⌉₊ ^ d : ℕ) * κ) * C')) ≤
        (uniformPowerBound d m boundVal c' : ℕ) * (D : ℝ) ^ uniformPowerBound d m boundVal c' ∧
      (2 ^ d * D : ℝ) * (c' * (D : ℝ) ^ c') ≤
        (uniformPowerBound d m boundVal c' : ℕ) * (D : ℝ) ^ uniformPowerBound d m boundVal c' := by
  set a := boundVal + c' + 1
  set b := (a + 1) * (d + 1)
  set e := d + 2 * a + b + 3 with he
  set t := 10 + boundVal + c' + m
  have hc : uniformPowerBound d m boundVal c' = t ^ e + e := rfl
  rw [hc]
  set x : ℝ := (D : ℝ)
  have hx : 1 ≤ x := Nat.one_le_cast.mpr hD
  set y : ℝ := t * x
  have ht : (10 + boundVal + c' + m : ℝ) ≤ y := by
    have : ((10 + boundVal + c' + m : ℕ) : ℝ) * 1 ≤ t * x := by gcongr
    push_cast at this
    linarith
  have hCardFun2 : (boundVal : ℝ) ≤ y := by linarith [(c' : ℕ).cast_nonneg (α := ℝ), m.cast_nonneg (α := ℝ)]
  have hc' : (c' : ℝ) ≤ y := by linarith [boundVal.cast_nonneg (α := ℝ), m.cast_nonneg (α := ℝ)]
  have hm : (m : ℝ) ≤ y := by linarith [boundVal.cast_nonneg (α := ℝ), c'.cast_nonneg (α := ℝ)]
  have hyLower : 10 ≤ y := by linarith [boundVal.cast_nonneg (α := ℝ), c'.cast_nonneg (α := ℝ)]
  have hy : 1 ≤ y := by linarith
  have hxy : x ≤ y := by
    have : 1 * x ≤ t * x := by gcongr; push_cast [t]; linarith
    linarith
  have hKappaTower : κ ≤ y ^ a := hκ.trans (mul_pow_le_pow2 hCardFun2 (by linarith) hxy hy (by omega))
  have hCLe12 : C' ≤ y ^ a := hC.trans (mul_pow_le_pow2 hc' (by linarith) hxy hy (by omega))
  set Q : ℕ := ⌈8 * κ⌉₊ ^ d
  have hQLower : (1 : ℝ) ≤ Q := by
    have : 0 < ⌈8 * κ⌉₊ := Nat.lt_ceil.mpr (by push_cast; linarith)
    exact_mod_cast Nat.one_le_pow _ _ this
  have hQLe8 : (Q : ℝ) ≤ y ^ ((a + 1) * d) := by
    have hceil : (⌈8 * κ⌉₊ : ℝ) ≤ y ^ (a + 1) :=
      calc (⌈8 * κ⌉₊ : ℝ) ≤ 9 * κ := by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ 8 * κ)]
        _ ≤ y * y ^ a := by gcongr; linarith
        _ = y ^ (a + 1) := by ring
    rw [pow_mul]
    push_cast [Q]
    gcongr
  have hW : 2 + 8 * Q * κ ≤ y ^ b :=
    calc 2 + 8 * Q * κ ≤ 10 * Q * κ := by nlinarith
      _ ≤ y * y ^ ((a + 1) * d) * y ^ a := by gcongr
      _ = y ^ b := by ring
  have h2 : (2 : ℝ) ^ d * x ≤ y ^ (d + 1) :=
    calc (2 : ℝ) ^ d * x ≤ y ^ d * y := by gcongr; linarith
      _ = y ^ (d + 1) := by ring
  have hy1 : ∀ k : ℕ, (1 : ℝ) ≤ y ^ k := fun k => one_le_pow₀ hy
  have hCNonneg : 0 ≤ C' := by linarith
  have hWNeZero : 0 ≤ 2 + 8 * (Q : ℝ) * κ := by positivity
  have hIneq := scaled_pow_le_poly2 t e hx
  constructor
  · calc (2 : ℝ) ^ d * x * (1 + m * C' * ((2 + 8 * Q * κ) * C'))
        ≤ y ^ (d + 1) * (y ^ (2 * a + b + 1) + y ^ (2 * a + b + 1)) := by
          gcongr
          · exact hy1 _
          · calc (m : ℝ) * C' * ((2 + 8 * Q * κ) * C') ≤ y * y ^ a * (y ^ b * y ^ a) := by gcongr
              _ = y ^ (2 * a + b + 1) := by ring
      _ ≤ y ^ (d + 1) * (y * y ^ (2 * a + b + 1)) := by rw [← two_mul]; gcongr; linarith
      _ = y ^ e := by ring
      _ ≤ _ := hIneq
  · calc (2 : ℝ) ^ d * x * (c' * x ^ c') ≤ y ^ (d + 1) * y ^ a := by
          gcongr
          exact mul_pow_le_pow2 hc' (by linarith) hxy hy (by omega)
      _ = y ^ (d + 1 + a) := by ring
      _ ≤ y ^ e := pow_le_pow_right₀ hy (by omega)
      _ ≤ _ := hIneq

private lemma combined_constant_le_iterate {G : ℕ → ℕ} (hG : Good G) {i b d m boundVal c' : ℕ} (hd : d ≤ G^[i] b)
    (hm : m ≤ G^[i] b) (hCardFun2 : boundVal ≤ G^[i] b) (hc' : c' ≤ G^[i] b) : uniformPowerBound d m boundVal c' ≤ G^[i + 12] b := by
  have h1 : boundVal + c' ≤ G^[i + 1] b := hG.val_add_le hCardFun2 hc'
  have ha : boundVal + c' + 1 ≤ G^[i + 2] b := hG.add_one_le_iterate_succ h1
  have hA7 : boundVal + c' + 1 + 1 ≤ G^[i + 3] b := hG.add_one_le_iterate_succ ha
  have hBasicBound : d + 1 ≤ G^[i + 3] b := hG.up (hG.add_one_le_iterate_succ hd) (by omega)
  have hb : (boundVal + c' + 1 + 1) * (d + 1) ≤ G^[i + 4] b := hG.val_prod_le_add hA7 hBasicBound
  have hArith2 : 2 * (boundVal + c' + 1) ≤ G^[i + 3] b := hG.val_prod_le_add (hG.le_iterate_add_two_of_le_thousand2 (by norm_num)) ha
  have hda : d + 2 * (boundVal + c' + 1) ≤ G^[i + 4] b := hG.val_add_le (hG.up hd (by omega)) hArith2
  have hDistBound4 : d + 2 * (boundVal + c' + 1) + (boundVal + c' + 1 + 1) * (d + 1) ≤ G^[i + 5] b := hG.val_add_le hda hb
  have he : uniformPowerExponent d boundVal c' ≤ G^[i + 6] b :=
    hG.val_add_le hDistBound4 (hG.le_iterate_add_two_of_le_thousand2 (i := i + 3) (by norm_num))
  have htLower : 10 + boundVal ≤ G^[i + 3] b := hG.val_add_le (hG.le_iterate_add_two_of_le_thousand2 (by norm_num)) (hG.up hCardFun2 (by omega))
  have hSq : 10 + boundVal + c' ≤ G^[i + 4] b := hG.val_add_le htLower (hG.up hc' (by omega))
  have ht : 10 + boundVal + c' + m ≤ G^[i + 5] b := hG.val_add_le hSq (hG.up hm (by omega))
  have hp : (10 + boundVal + c' + m) ^ uniformPowerExponent d boundVal c' ≤ G^[i + 7] b := hG.twice_pow_le (hG.up ht (by omega)) he
  exact hG.up (hG.val_add_le hp (hG.up he (by omega))) (by omega)

theorem final_constant_le_iterate {G : ℕ → ℕ} (hG : Good G) {i b d m boundVal c' D : ℕ} {κ C' : ℝ} (hd : d ≤ G^[i] b)
    (hm : m ≤ G^[i] b) (hCardFun2 : boundVal ≤ G^[i] b) (hc' : c' ≤ G^[i] b) (hD : 1 ≤ D) (hκ₁ : 1 ≤ κ)
    (hκ : κ ≤ boundVal * (D : ℝ) ^ boundVal) (hC₁ : 1 ≤ C') (hC : C' ≤ c' * (D : ℝ) ^ c') :
    (2 ^ d * D : ℝ) * (1 + m * C' * ((2 + 8 * (⌈8 * κ⌉₊ ^ d : ℕ) * κ) * C')) ≤
        (G^[i + 12] b : ℕ) * (D : ℝ) ^ G^[i + 12] b ∧
      (2 ^ d * D : ℝ) * (c' * (D : ℝ) ^ c') ≤ (G^[i + 12] b : ℕ) * (D : ℝ) ^ G^[i + 12] b := by
  obtain ⟨h₁, h₂⟩ := final_constant_le_combined hD hκ₁ hκ hC₁ hC
  have hc := combined_constant_le_iterate hG hd hm hCardFun2 hc'
  have hD1 : (1 : ℝ) ≤ D := Nat.one_le_cast.mpr hD
  have hmono : ((uniformPowerBound d m boundVal c' : ℕ) : ℝ) * (D : ℝ) ^ uniformPowerBound d m boundVal c' ≤
      (G^[i + 12] b : ℕ) * (D : ℝ) ^ G^[i + 12] b := by
    gcongr
  exact ⟨h₁.trans hmono, h₂.trans hmono⟩

end ArithmeticCore.FrobeniusProjectiveFiltration.ReducedBasisEstimates
