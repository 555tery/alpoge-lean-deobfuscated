/- Reading edition
Combines monotonicity of exceptional and error estimates with explicit tower inequalities
to derive indexed and uniform bounds for atlas height estimates.
-/

import P.Vojta.A.AtlasValuationAndHeightTransfer

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly
open NumberField Module ArithmeticCore.V.Vojta ArithmeticCore.Complete2
open StatementData (expTower)

namespace FrameAndPositivityAssembly

private theorem exceptional_mono {e e' : ℕ} {σ F : Type} [CommRing F] {t : σ → F} (h : e ≤ e')
    (ht : Exceptional2 e t) : Exceptional2 e' t := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := ht
  exact ⟨H, hH, ⟨hd.trans h, hc.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

private theorem atlas_height_estimate_mono {e e' : ℕ → ℕ → ℕ} {err err' : ℕ → ℕ → ℝ → ℝ} (h : AtlasHeightInequality e err)
    (he : ∀ g d, e g d ≤ e' g d) (hErrLe17 : ∀ g d L, 1 ≤ d → 0 ≤ L → err g d L ≤ err' g d L) :
    AtlasHeightInequality e' err' := by
  intro g k _ _ V q s 𝒜 K A φ κ a m σ hS hK hφ hκ hA hm hσ ha F _ _ _ P hP
  rcases h g k V q s 𝒜 K A φ κ a m σ hS hK hφ hκ hA hm hσ ha F P hP with hx | hb
  · exact Or.inl (exceptional_mono (he _ _) hx)
  · refine Or.inr fun c T D hh hc hD =>
      (hb c T D hh hc hD).trans (add_le_add le_rfl (hErrLe17 _ _ _ ?_ ?_))
    · exact Module.finrank_pos
    · apply Real.log_nonneg
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (discr_ne_zero F)

private theorem indexed_atlas_height_estimate_mono {e e' : ℕ → ℕ → ℕ → ℕ} {err err' : ℕ → ℕ → ℕ → ℝ → ℝ} (h : ParameterizedAtlasPlaceBound e err)
    (he : ∀ g j d, e g j d ≤ e' g j d) (hErrLe17 : ∀ g j d L, 1 ≤ d → 0 ≤ L → err g j d L ≤ err' g j d L) :
    ParameterizedAtlasPlaceBound e' err' := by
  intro g j k _ _ V q s 𝒜 K A φ κ a m σ hS hK hφ hκ hA hm hσ ha F _ _ _ P hP
  rcases h g j k V q s 𝒜 K A φ κ a m σ hS hK hφ hκ hA hm hσ ha F P hP with hx | hb
  · exact Or.inl (exceptional_mono (he _ _ _) hx)
  · refine Or.inr fun c T D hh hc hD =>
      (hb c T D hh hc hD).trans (add_le_add le_rfl (hErrLe17 _ _ _ _ ?_ ?_))
    · exact Module.finrank_pos
    · apply Real.log_nonneg
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (discr_ne_zero F)

private theorem le_two_pow_self4 (n : ℕ) : n ≤ 2 ^ n := (Nat.lt_two_pow_self (n := n)).le

private theorem two_pow_add_two_pow_le {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    2 ^ x + 2 ^ y ≤ 2 ^ (x + y) := by
  have h1 : 2 ≤ 2 ^ x := by simpa using Nat.pow_le_pow_right (show 0 < 2 by norm_num) hx
  have h2 : 2 ≤ 2 ^ y := by simpa using Nat.pow_le_pow_right (show 0 < 2 by norm_num) hy
  rw [pow_add]
  nlinarith

private theorem le_tower_self : ∀ (h x : ℕ), x ≤ expTower h x
  | 0, _ => le_rfl
  | h + 1, x => (le_tower_self h x).trans (le_two_pow_self4 _)

private theorem tower_mono9 : ∀ (h : ℕ) {x y : ℕ}, x ≤ y → expTower h x ≤ expTower h y
  | 0, _, _, hxy => hxy
  | h + 1, _, _, hxy => Nat.pow_le_pow_right (by norm_num) (tower_mono9 h hxy)

private theorem tower_add_le_tower_of_add :
    ∀ (h : ℕ) {x y : ℕ}, 1 ≤ x → 1 ≤ y → expTower h x + expTower h y ≤ expTower h (x + y)
  | 0, _, _, _, _ => le_rfl
  | h + 1, x, y, hx, hy =>
    (two_pow_add_two_pow_le (hx.trans (le_tower_self h x)) (hy.trans (le_tower_self h y))).trans
      (Nat.pow_le_pow_right (by norm_num) (tower_add_le_tower_of_add h hx hy))

private theorem tower_succ_mul_le_tower_succ_add (h : ℕ) {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    expTower (h + 1) x * expTower (h + 1) y ≤ expTower (h + 1) (x + y) := by
  change 2 ^ expTower h x * 2 ^ expTower h y ≤ 2 ^ expTower h (x + y)
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by norm_num) (tower_add_le_tower_of_add h hx hy)

private theorem tower_succ_eq_tower_two_pow3 (h x : ℕ) : expTower (h + 1) x = expTower h (2 ^ x) := by
  induction h with
  | zero => rfl
  | succ h ih => exact congrArg (2 ^ ·) ih

private theorem tower_five_eq_four_two_pow (x : ℕ) : expTower 5 x = expTower 4 (2 ^ x) := tower_succ_eq_tower_two_pow3 4 x

private theorem one_le_endpoint_cut_weight (g k : ℕ) : 1 ≤ endpointCutWeight g k := by
  have : 0 < endpointCutWeight g k := by unfold endpointCutWeight; positivity
  omega

private theorem sum_endpoint_cut_weights_le_quintic_bound {g b : ℕ} (h : g ≤ b) :
    10 ^ 4 * (b + 1) ^ 3 + endpointCutWeight g 5 + endpointCutWeight g 4 + 2 * b + 160 ≤ 2 * 10 ^ 15 * (b + 1) ^ 5 := by
  unfold endpointCutWeight
  have hq : 1000 * (g + 1) ≤ 1000 * (b + 1) := by omega
  have hb : b ≤ b + 1 := by omega
  have hp : 1 ≤ b + 1 := by omega
  generalize b + 1 = p at hq hb hp ⊢
  have h5 : (1000 * (g + 1)) ^ 5 ≤ 1000 ^ 5 * p ^ 5 := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left hq 5
  have h4 : (1000 * (g + 1)) ^ 4 ≤ 1000 ^ 4 * p ^ 4 := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left hq 4
  have hP4Le : p ^ 4 ≤ p ^ 5 := Nat.pow_le_pow_right hp (by norm_num)
  have hP3Le : p ^ 3 ≤ p ^ 5 := Nat.pow_le_pow_right hp (by norm_num)
  have hPLe : p ≤ p ^ 5 := by simpa using Nat.pow_le_pow_right hp (show 1 ≤ 5 by norm_num)
  nlinarith

private theorem tower_four_sum_le_three_pow {z z' x y j n : ℕ} (hz : 1 ≤ z) (hz' : 1 ≤ z') (he : z + z' = Nat.log 2 (j + 1) * x + y)
    (h : x + y ≤ n) : expTower 4 z + expTower 4 z' ≤ expTower 3 ((j + 2) ^ n) := by
  have hl : 2 ^ Nat.log 2 (j + 1) ≤ j + 2 := (Nat.pow_log_le_self 2 (by omega)).trans (by omega)
  refine (tower_add_le_tower_of_add 4 hz hz').trans ?_
  rw [he, tower_succ_eq_tower_two_pow3 3]
  refine tower_mono9 3 (le_trans ?_ (Nat.pow_le_pow_right (by omega) h))
  rw [pow_add, pow_add, pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hl _) (Nat.pow_le_pow_left (by omega) _)

private theorem tower_four_sum_le_three_double_pow {u c e y j : ℕ} (he : 1 ≤ e) (h : u + (c + 2) + e ≤ y) :
    expTower 4 (2 ^ u * (2 ^ c + (Nat.log 2 (j + 1) + 1) + 1)) + expTower 4 e ≤ expTower 3 ((j + 2) ^ 2 ^ y) := by
  refine tower_four_sum_le_three_pow (x := 2 ^ u) (y := 2 ^ u * (2 ^ c + 2) + e) (Nat.one_le_iff_ne_zero.mpr (by positivity)) he
    (by ring) ?_
  have h1 : 2 ^ u + 2 ^ u * (2 ^ c + 2) ≤ 2 ^ (u + (c + 2)) := by
    have : 0 < 2 ^ c := by positivity
    rw [pow_add, pow_add]
    nlinarith [Nat.zero_le (2 ^ u), Nat.mul_le_mul_left (2 ^ u) this]
  calc _ ≤ 2 ^ (u + (c + 2)) + 2 ^ e := by
        have := le_two_pow_self4 e
        omega
    _ ≤ 2 ^ (u + (c + 2) + e) := two_pow_add_two_pow_le (by omega) he
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) h

private theorem frame_error_sum_le_tower_bound (g j d : ℕ) :
    tangentMinorTowerBound (g + d) (logSizeBudget g j) + (d + 1) * expTower 4 (endpointCutWeight g 4) ≤ atlasPlaceTowerBound (g + d) j := by
  have h4 := one_le_endpoint_cut_weight g 4
  have hm : (d + 1) * expTower 4 (endpointCutWeight g 4) ≤ expTower 4 (d + 1 + endpointCutWeight g 4) :=
    (Nat.mul_le_mul_right _ (le_tower_self 4 (d + 1))).trans (tower_succ_mul_le_tower_succ_add 3 (by omega) h4)
  have hs := sum_endpoint_cut_weights_le_quintic_bound (show g ≤ g + d by omega)
  rw [tangentMinorTowerBound, logSizeBudget, atlasPlaceTowerBound]
  generalize 10 ^ 4 * (g + d + 1) ^ 3 = u at hs ⊢
  generalize 2 * 10 ^ 15 * (g + d + 1) ^ 5 = y at hs ⊢
  generalize endpointCutWeight g 5 = c at hs ⊢
  generalize endpointCutWeight g 4 = e at hs h4 hm ⊢
  exact (Nat.add_le_add_left hm _).trans (tower_four_sum_le_three_double_pow (by omega) (by omega))

private theorem tower_bound_le_genus_bound {b j : ℕ} (h : j ≤ b) : atlasPlaceTowerBound b j ≤ atlasSmallPointTowerBound b := by
  have hs : j + 2 + 2 * 10 ^ 15 * (b + 1) ^ 5 ≤ 10 ^ 16 * (b + 1) ^ 5 := by
    have : b + 1 ≤ (b + 1) ^ 5 := Nat.le_self_pow (by norm_num) _
    generalize (b + 1) ^ 5 = q at this ⊢
    omega
  rw [atlasPlaceTowerBound, atlasSmallPointTowerBound]
  generalize 2 * 10 ^ 15 * (b + 1) ^ 5 = y at hs ⊢
  generalize 10 ^ 16 * (b + 1) ^ 5 = z at hs ⊢
  rw [tower_five_eq_four_two_pow, tower_succ_eq_tower_two_pow3 3]
  refine tower_mono9 3 ((Nat.pow_le_pow_left (le_two_pow_self4 _) _).trans ?_)
  rw [← pow_mul]
  refine Nat.pow_le_pow_right (by norm_num) ((Nat.mul_le_mul_right _ (le_two_pow_self4 _)).trans ?_)
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by norm_num) hs

private theorem third_weight_tower_le_fourth (g : ℕ) : expTower 3 (endpointCutWeight g 3) ≤ expTower 4 (endpointCutWeight g 4) := by
  have h : endpointCutWeight g 3 ≤ endpointCutWeight g 4 := by
    unfold endpointCutWeight
    exact Nat.pow_le_pow_right (by positivity) (by norm_num)
  exact (tower_mono9 3 h).trans (le_two_pow_self4 _)

private theorem exceptional_and_error_le_of_sum_le {A B C E d : ℕ} (hB : B ≤ C) (h : A + (d + 1) * C ≤ E) :
    A + B ≤ E ∧ ∀ L : ℝ, L + A + ((d * C : ℕ) : ℝ) ≤ L + E := by
  rw [add_mul, one_mul] at h
  refine ⟨by omega, fun L => ?_⟩
  have h' : ((A + d * C : ℕ) : ℝ) ≤ (E : ℝ) := Nat.cast_le.2 (by omega)
  rw [Nat.cast_add] at h'
  linarith

end FrameAndPositivityAssembly

open FrameAndPositivityAssembly in
theorem assemble_atlas_tower_bounds : FrameAndPositivityAssembly := by
  intro hAD hMid hBC
  have h : ExplicitAtlasPlaceBound :=
    indexed_atlas_height_estimate_mono (hAD (fun n β d => tangentMinorTowerBound (n + d) β) (fun n β d L => L + tangentMinorTowerBound (n + d) β) hMid)
      (fun g j d => (exceptional_and_error_le_of_sum_le (third_weight_tower_le_fourth g) (frame_error_sum_le_tower_bound g j d)).1)
      fun g j d L _ _ => (exceptional_and_error_le_of_sum_le (third_weight_tower_le_fourth g) (frame_error_sum_le_tower_bound g j d)).2 L
  refine ⟨h, atlas_height_estimate_mono h.diagonal_specialization (fun g d => ?_) fun g d _ _ _ =>
    add_le_add le_rfl (Nat.cast_le.2 (tower_bound_le_genus_bound (Nat.le_add_right g d))), hBC⟩
  rw [growthValue]
  exact tower_bound_le_genus_bound (Nat.le_add_right g d)

end ArithmeticCore.V.AtlasAssembly
