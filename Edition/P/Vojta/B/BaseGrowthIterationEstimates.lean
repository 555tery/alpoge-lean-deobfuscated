/- Reading edition
Proves that the base growth function (a+b+2)^((a+10)²) is monotone and gives explicit
bounds on its iterates. Shows that admissible growth functions dominate powers and
products after one more iterate, which yields forward steps.
-/

module
public import P.Vojta.A.AdmissibleGrowthAndForwardSteps

@[expose] public section

namespace ArithmeticCore.V.FourPointHypotheses

private lemma add_add_two_le_base_growth (a b : ℕ) : a + b + 2 ≤ baseGrowth a b := by
  unfold baseGrowth
  calc a + b + 2 = (a + b + 2) ^ 1 := (pow_one _).symm
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 :=
      Nat.pow_le_pow_right (by omega) (Nat.one_le_pow _ _ (by omega))

private lemma monotone_base_growth (a : ℕ) : Monotone (baseGrowth a) := fun _ _ h =>
  Nat.pow_le_pow_left (by omega) _

private lemma add_iterate_base_growth_le_pow (a b : ℕ) :
    ∀ i, a + 2 + (baseGrowth a)^[i] b ≤ (a + b + 2) ^ (a + 11) ^ (2 * i)
  | 0 => by simp; omega
  | i + 1 => by
    have ih := add_iterate_base_growth_le_pow a b i
    have hN : 2 ≤ a + b + 2 := by omega
    have hE : 1 ≤ (a + 11) ^ (2 * i) := Nat.one_le_pow _ _ (by omega)
    have hM : (baseGrowth a)^[i + 1] b ≤ (a + b + 2) ^ ((a + 11) ^ (2 * i) * (a + 10) ^ 2) := by
      rw [Function.iterate_succ_apply', pow_mul]
      exact Nat.pow_le_pow_left (by omega) _
    have hk : 1 ≤ (a + 11) ^ (2 * i) * (a + 10) ^ 2 :=
      Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hM2 : 2 ≤ (a + b + 2) ^ ((a + 11) ^ (2 * i) * (a + 10) ^ 2) :=
      hN.trans ((pow_one _).symm.le.trans (Nat.pow_le_pow_right (by omega) hk))
    have hPowStep : (a + 11) ^ (2 * i) * (a + 10) ^ 2 + 1 ≤ (a + 11) ^ (2 * (i + 1)) := by
      rw [show 2 * (i + 1) = 2 * i + 2 by ring, pow_add]
      nlinarith
    calc a + 2 + (baseGrowth a)^[i + 1] b
        ≤ (a + b + 2) + (a + b + 2) ^ ((a + 11) ^ (2 * i) * (a + 10) ^ 2) := by omega
      _ ≤ (a + b + 2) ^ ((a + 11) ^ (2 * i) * (a + 10) ^ 2) * (a + b + 2) := by nlinarith
      _ = (a + b + 2) ^ ((a + 11) ^ (2 * i) * (a + 10) ^ 2 + 1) := (pow_succ _ _).symm
      _ ≤ (a + b + 2) ^ (a + 11) ^ (2 * (i + 1)) := Nat.pow_le_pow_right (by omega) hPowStep

namespace IsGrowthFunction

variable {a : ℕ} {G : ℕ → ℕ}

private lemma id_le2 (hG : IsGrowthFunction a G) : id ≤ G := fun b =>
  (by omega : b ≤ a + b + 2).trans ((add_add_two_le_base_growth a b).trans (hG.2 b))

private lemma iterate_le_iterate2 (hG : IsGrowthFunction a G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' :=
  (hG.1.iterate i hb).trans (Function.monotone_iterate_of_id_le hG.id_le2 hij b')

private lemma pow_le_iterate_succ6 (hG : IsGrowthFunction a G) {i b x e : ℕ} (hx : x ≤ G^[i] b + a + 2)
    (he : e ≤ (a + 10) ^ 2) : x ^ e ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  calc x ^ e ≤ (a + G^[i] b + 2) ^ e := Nat.pow_le_pow_left (by omega) e
    _ ≤ (a + G^[i] b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) he
    _ ≤ G (G^[i] b) := hG.2 _

private lemma scaled_sum_prod_le_iterate_succ2 (hG : IsGrowthFunction a G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    1000 * (x + y + x * y + 1) ≤ G^[i + 1] b := by
  have h1 : x + y + x * y + 1 ≤ (G^[i] b + 2) ^ 2 := by nlinarith
  have h2 : 1000 ≤ (G^[i] b + 2) ^ 10 :=
    (by norm_num : 1000 ≤ 2 ^ 10).trans (Nat.pow_le_pow_left (by omega) 10)
  calc 1000 * (x + y + x * y + 1) ≤ (G^[i] b + 2) ^ 10 * (G^[i] b + 2) ^ 2 :=
        Nat.mul_le_mul h2 h1
    _ = (G^[i] b + 2) ^ 12 := by ring
    _ ≤ G^[i + 1] b := hG.pow_le_iterate_succ6 (by omega)
        ((by norm_num : 12 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2))

private lemma forwardStep_of_iterate_le (hG : IsGrowthFunction a G) {i : ℕ} {G' : ℕ → ℕ}
    (h : ∀ b, G^[9 ^ (i + 1)] b ≤ G' b) : ForwardStep a G^[9 ^ i] G' := by
  refine ⟨⟨hG.1.iterate _, fun b => (hG.2 b).trans ?_⟩, fun b => ?_⟩
  · simpa using Function.monotone_iterate_of_id_le hG.id_le2 (Nat.one_le_pow i 9 (by omega)) b
  · rw [← Function.iterate_mul, ← pow_succ]
    exact h b

end IsGrowthFunction

theorem growth_properties : GrowthIterationProperties := fun a =>
  ⟨⟨monotone_base_growth a, fun _ => le_rfl⟩,
    fun i b => (by omega : (baseGrowth a)^[i] b ≤ a + 2 + (baseGrowth a)^[i] b).trans
      (add_iterate_base_growth_le_pow a b i),
    fun _ hG => ⟨fun _ _ _ _ hij hb => hG.iterate_le_iterate2 hij hb,
      fun _ _ _ _ hx he => hG.pow_le_iterate_succ6 hx he,
      fun _ _ _ _ hx hy => ⟨hG.scaled_sum_prod_le_iterate_succ2 hx hy, by
        rw [Function.iterate_succ_apply']
        exact hG.1 hx⟩,
      fun _ _ h => hG.forwardStep_of_iterate_le h⟩⟩

end ArithmeticCore.V.FourPointHypotheses
