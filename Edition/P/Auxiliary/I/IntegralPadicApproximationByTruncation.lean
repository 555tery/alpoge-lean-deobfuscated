/- Reading edition
Bounds the valuation of a partial tensor sum and uses a weighted decomposition to obtain
an integral approximation modulo a sufficiently large power of ℓ.
-/

module

public import P.Auxiliary.P.PadicTensorDecompositionBounds

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation
variable {V P : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)] {F : TensorValuation P} {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {G : ℝ} {y : V → P} {S : (∀ v, X v) → ℚ}
  {T : (∀ v, Y v) → ℚ} {r : ℝ}

set_option linter.unusedSectionVars false

private theorem partial_sum_val_le_of_exp_bound (hG : F.g y ≤ G) (hGPos3 : 0 < G) {J : ℕ} {t : Fin J → (∀ v, X v) → ℚ} {m : Fin J → ℤ}
    (hw : ∑ j, Real.exp ((F.val (mkLabeled (t j) y) - m j) / G) ≤ Real.exp (r / G)) {B : ℝ} {s : Finset (Fin J)}
    (hs : ∀ j ∈ s, m j ≤ B) (h0 : ∑ j ∈ s, t j ≠ 0) : F.val (mkLabeled (∑ j ∈ s, t j) y) ≤ r + B := by
  rw [← div_le_div_iff_of_pos_right hGPos3, ← Real.exp_le_exp, add_div, Real.exp_add]
  refine (F.exp_val_sum_le s (nonempty_of_sum_ne_zero h0) t y hG hGPos3).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    ((sum_le_univ_sum_of_nonneg (s := s) fun _ => (Real.exp_pos _).le).trans hw) (Real.exp_pos _).le)
  rw [sum_mul]
  refine sum_le_sum fun j hj => ?_
  rw [← Real.exp_add, ← add_div, Real.exp_le_exp]
  exact div_le_div_of_nonneg_right (by linarith [hs j hj]) hGPos3.le

theorem PadicDecompBound.eventually_exists_integral_approx (hG : F.g y ≤ G) (hGPos3 : 0 < G) (h :
    PadicDecompBound F ℓ G y S r) (hS : Integral S) (B : ℝ) :
    ∃ (b : ℕ) (U : (∀ v, X v) → ℚ), Integral U ∧ (∀ x, ∃ k : ℤ, S x - U x = ℓ ^ b * k) ∧ B ≤ b ∧
      (U ≠ 0 → F.val (mkLabeled U y) ≤ r + B) := by
  classical
  obtain ⟨J, t, m, hm, ht, hw⟩ := h
  rcases le_or_gt B 0 with hB | hB
  · exact ⟨0, 0, fun _ => ⟨0, rfl⟩, fun x => by simpa using hS x, by simpa using hB, fun h => absurd rfl h⟩
  set E := ∑ j with B ≤ m j, t j with hEDef6
  set R := ∑ j with ¬B ≤ m j, t j with hRDef
  have hsplit : S = E + R := ht.trans (sum_filter_add_sum_filter_not _ _ _).symm
  have hE : PadicTensorBound ℓ ⌈B⌉₊ E := PadicTensorBound.sum2 fun j hj => (hm j).mono <| by
    rw [Int.natCast_ceil_eq_ceil hB.le]
    exact Int.ceil_le.2 (mem_filter.1 hj).2
  have hR : PadicTensorBound ℓ 0 R := by
    rw [show R = S - E by rw [hsplit, add_sub_cancel_left]]
    exact (PadicTensorBound.of_integral2 hS).sub2 (hE.mono (Int.natCast_nonneg _))
  obtain ⟨M, hM, hMultipleSpec⟩ := hR.exists_integral_scaling ⌈B⌉₊
  refine ⟨⌈B⌉₊, (M : ℚ) • R, hM, PadicTensorBound.exists_prime_pow_mul_of_integral (S := S - (M : ℚ) • R) ?_ fun x =>
      ?_, Nat.le_ceil B, fun hU => ?_⟩
  · rw [hsplit, add_sub_assoc]
    exact hE.add hMultipleSpec
  · obtain ⟨a, ha⟩ := hS x
    obtain ⟨b, hb⟩ := hM x
    exact ⟨a - b, by rw [Pi.sub_apply, ha, hb, Int.cast_sub]⟩
  · rw [F.smul (left_ne_zero_of_smul hU)]
    exact partial_sum_val_le_of_exp_bound hG hGPos3 hw (fun j hj => (not_le.1 (mem_filter.1 hj).2).le) (right_ne_zero_of_smul hU)

end AuxiliaryTheory.PlanarValuation
