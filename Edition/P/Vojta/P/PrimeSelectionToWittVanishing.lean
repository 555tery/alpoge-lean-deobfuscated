/- Reading edition
Derives Witt vanishing from uniform prime selection by bounding the rescaled power in
terms of the next growth function.
-/

module
public import P.Vojta.W.WittIdentityAndHeightTransferHypotheses
public import P.Arithmetic.P.PrimeSelectionByParameterRescaling

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.FourPointHypotheses
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField Module
open ArithmeticCore.HeightElimination (logHouse onePlusLogAbsDiscriminant)
open Fintype (card)

private theorem one_le_lD2 (F : Type) [Field F] [NumberField F] : 1 ≤ onePlusLogAbsDiscriminant F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  simp only [onePlusLogAbsDiscriminant]
  linarith

private theorem log_house_nonneg5 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : 0 ≤ logHouse x :=
  Real.log_nonneg (le_max_left _ _)

private theorem integer_log_height_norm_le_finrank_mul_log_house {F : Type} [Field F] [NumberField F] (x : 𝓞 F) :
    integerLogHeight (Algebra.norm ℤ x) ≤ finrank ℚ F * logHouse x := by
  set h := max 1 (house (x : F))
  have h1 : 1 ≤ h := le_max_left _ _
  have hw : ∀ w : InfinitePlace F, w (x : F) ≤ h := fun w => by
    rw [← w.norm_embedding_eq]
    exact (norm_embedding_le_house _ _).trans (le_max_right _ _)
  have hN : |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ h ^ finrank ℚ F := by
    have e : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (x : F) ^ w.mult := by
      rw [InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int]
      push_cast
      rfl
    rw [e, ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod₀ (fun w _ => pow_nonneg (by positivity) _)
      fun w _ => pow_le_pow_left₀ (by positivity) (hw w) _
  have hmax : max 1 |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ h ^ finrank ℚ F :=
    max_le (one_le_pow₀ h1) hN
  calc integerLogHeight (Algebra.norm ℤ x) ≤ Real.log (h ^ finrank ℚ F) :=
        Real.log_le_log (by positivity) hmax
    _ = finrank ℚ F * logHouse x := by rw [Real.log_pow]; rfl

private theorem add_two_le_growth {a : ℕ} {G : ℕ → ℕ} (hG : IsGrowthFunction a G) (b : ℕ) : b + 2 ≤ G b := by
  have h : a + b + 2 ≤ (a + b + 2) ^ (a + 10) ^ 2 :=
    Nat.le_self_pow (pow_pos (by omega : 0 < a + 10) 2).ne' _
  exact (by omega : b + 2 ≤ a + b + 2).trans (h.trans (hG.2 b))

private theorem cube_add_two_le_growth {a : ℕ} {G : ℕ → ℕ} (hG : IsGrowthFunction a G) (m : ℕ) : (m + 2) ^ 3 ≤ G m := by
  have h3 : (m + 2) ^ 3 ≤ (a + m + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h4 : (a + m + 2) ^ 3 ≤ (a + m + 2) ^ (a + 10) ^ 2 :=
    Nat.pow_le_pow_right (by omega)
      ((by norm_num : 3 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2))
  exact h3.trans (h4.trans (hG.2 m))

private theorem linear_mul_growth_add_one_le_forward_growth {a : ℕ} {G G' : ℕ → ℕ} (hS : ForwardStep a G G') (y : ℕ) :
    (2 * y + 3) * G y + 1 ≤ G' y := by
  have hm := add_two_le_growth hS.1 y
  have hIdLe : id ≤ G := fun x => (by omega : x ≤ x + 2).trans (add_two_le_growth hS.1 x)
  have h0 : (2 * y + 3) * G y ≤ 2 * G y * G y := by nlinarith
  have e : (G y + 2) ^ 3 = G y ^ 3 + 6 * (G y * G y) + 12 * G y + 8 := by ring
  have h1 : (2 * y + 3) * G y + 1 ≤ (G y + 2) ^ 3 := by rw [e]; nlinarith [Nat.zero_le (G y ^ 3)]
  calc (2 * y + 3) * G y + 1 ≤ G (G y) := h1.trans (cube_add_two_le_growth hS.1 _)
    _ = G^[2] y := rfl
    _ ≤ G^[7] (G^[2] y) := Function.id_le_iterate_of_id_le hIdLe 7 _
    _ = G^[9] y := (Function.iterate_add_apply G 7 2 y).symm
    _ ≤ G' y := hS.2 y

private theorem five_mul_degree_add_two_le_pow {d k y : ℕ} (hd : d ≤ y) (hk : 0 < k) :
    5 * k * (d + 1) * (y + k) + 2 ≤ (k + 2) ^ (2 * y + 3) := by
  have hA : y + 1 ≤ (k + 2) ^ y :=
    (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left (by omega) y)
  have e : (k + 2) ^ (2 * y + 3) = (k + 2) ^ 3 * ((k + 2) ^ y) ^ 2 := by
    rw [← pow_mul, ← pow_add]
    congr 1
    ring
  have hyk : y + k ≤ (y + 1) * (k + 1) := by nlinarith
  have hsq : 1 ≤ (y + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hCubeBound : 5 * k * (k + 1) + 2 ≤ (k + 2) ^ 3 := by
    have hCubeExpand : (k + 2) ^ 3 = k ^ 3 + 6 * (k * k) + 12 * k + 8 := by ring
    rw [hCubeExpand]
    nlinarith [Nat.zero_le (k ^ 3)]
  calc 5 * k * (d + 1) * (y + k) + 2 ≤ 5 * k * (y + 1) * ((y + 1) * (k + 1)) + 2 := by
        gcongr
    _ ≤ (5 * k * (k + 1) + 2) * (y + 1) ^ 2 := by nlinarith
    _ ≤ (k + 2) ^ 3 * ((k + 2) ^ y) ^ 2 := by gcongr
    _ = (k + 2) ^ (2 * y + 3) := e.symm

private theorem scaled_pow_add_one_le_forward_growth {a : ℕ} {G G' : ℕ → ℕ} (hS : ForwardStep a G G') {d k y : ℕ} (hd : d ≤ y)
    (hk : 0 < k) : (5 * k * (d + 1) * (y + k) + 2) ^ G y + 1 ≤ (k + 2) ^ G' y := by
  have h1 : (5 * k * (d + 1) * (y + k) + 2) ^ G y ≤ (k + 2) ^ ((2 * y + 3) * G y) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (five_mul_degree_add_two_le_pow hd hk) _
  have h2 : (k + 2) ^ ((2 * y + 3) * G y) + 1 ≤ (k + 2) ^ ((2 * y + 3) * G y + 1) := by
    rw [pow_succ]
    have := Nat.one_le_pow ((2 * y + 3) * G y) (k + 2) (by omega)
    nlinarith
  exact (Nat.add_le_add_right h1 1).trans
    (h2.trans (Nat.pow_le_pow_right (by omega) (linear_mul_growth_add_one_le_forward_growth hS y)))

theorem prime_selection_to_witt_vanishing : UniformAuxiliaryVanishingReduction := by
  intro a G G' hS hG2 d ι κ _ _ n s k hn hk
  set y := d + card ι + card κ + n + s with hyDef
  set b := y + k with hbDef2
  set c := 5 * k * (d + 1) with hcEq4
  have hc : 0 < c := by positivity
  have hKLeB2 : k ≤ b := by omega
  have hcb : ∀ x, x ≤ b → x ≤ c * b := fun x hx => hx.trans (Nat.le_mul_of_pos_left b hc)
  have hKLeCB : k ≤ c * b := hcb k hKLeB2
  have hC := hG2 d ι κ n s y (c * b) le_rfl (hcb _ (by omega)) hn
  have hT : (c * b + 2) ^ G y + 1 ≤ (k + 2) ^ G' y := scaled_pow_add_one_le_forward_growth hS (by omega) hk
  set Q : ℝ := (((c * b + 2) ^ G y : ℕ) : ℝ) with hQEq2
  have hQNonneg : 0 ≤ Q := Nat.cast_nonneg _
  have hQ : 0 < Q + 1 := by positivity
  refine ⟨1 / (Q + 1), ?_, ?_⟩
  · rw [mul_one_div, le_div_iff₀ hQ, one_mul, hQEq2]
    exact_mod_cast hT
  intro F _ _ hd J z r u g τ γ M hJLarge hz hr hg hM hCond
  have scale : ∀ x : ℝ, x ≤ 1 / (Q + 1) * J → (Q + 1) * x ≤ J := fun x hx => by
    rwa [one_div_mul_eq_div, le_div_iff₀' hQ] at hx
  have hD1 := one_le_lD2 F
  have hScaled := scale _ hJLarge
  have hJ1 : Q + 1 ≤ J := by nlinarith
  have hJPos : 0 < J := by linarith
  have hOneLeK : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have hcR : (c : ℝ) = 5 * k * (d + 1) := by rw [hcEq4]; push_cast; ring
  have hc1 : (1 : ℝ) ≤ c := Nat.one_le_cast.2 hc
  have hcpos : (0 : ℝ) < c := by linarith
  have hDNonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hJLeCJ : J ≤ c * J := by nlinarith
  have hKLeB : (k : ℝ) ≤ b := by exact_mod_cast hKLeB2
  have hCastMul : ((c * b : ℕ) : ℝ) = c * b := by push_cast; ring
  obtain ⟨p, hp, σ, hSigma, hkp, hnorm, hG⟩ :=
    hC F hd (c * J) z r u g (fun l => τ l / c) (fun j => γ j / c) M
    (by linarith)
    (by
      have : Q * onePlusLogAbsDiscriminant F ≤ (Q + 1) * onePlusLogAbsDiscriminant F := by nlinarith
      have e : onePlusLogAbsDiscriminant F = 1 + Real.log |(discr F : ℝ)| := rfl
      rw [← e]
      linarith)
    (fun l => by
      refine ⟨?_, ?_⟩
      · have e : τ l / c * (c * J) = τ l * J := by field_simp
        rw [e]
        exact (hz l).1
      · rw [div_le_iff₀ hcpos, hcR]
        nlinarith [(hz l).2])
    (fun i => by
      refine ⟨((hr i).1).trans hKLeCB, fun a => ?_, (hr i).2.2⟩
      have h1 := scale _ ((hr i).2.1 a)
      have h0 := log_house_nonneg5 ((r i).coeff a)
      have h2 : Q * logHouse ((r i).coeff a) ≤ J := by nlinarith
      exact h2.trans hJLeCJ)
    (fun j hj => by
      obtain ⟨hg1, hNormBound, hγ⟩ := hg j hj
      have hn1 : integerLogHeight (Algebra.norm ℤ (z (u j))) ≤ d * logHouse (z (u j)) := by
        have := integer_log_height_norm_le_finrank_mul_log_house (z (u j))
        rwa [hd] at this
      have hHtLe : logHouse (z (u j)) ≤ k * J := by
        nlinarith [(hz (u j)).1, (hz (u j)).2]
      refine ⟨hg1.trans hKLeCB, ?_, div_nonneg hNormBound hcpos.le, ?_⟩
      · rw [hcR]
        nlinarith [mul_le_mul_of_nonneg_left hHtLe hDNonneg]
      · have e₁ : (γ j + 1 / k) / c = γ j / c + 1 / (c * k) := by field_simp
        have e₂ : (g j : ℝ) * (integerLogHeight (Algebra.norm ℤ (z (u j))) / (c * J)) =
            (g j * (integerLogHeight (Algebra.norm ℤ (z (u j))) / J)) / c := by
          field_simp
        have h3 : 1 / ((c * b : ℕ) : ℝ) ≤ 1 / (c * k) := by
          rw [hCastMul]
          exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hKLeB hcpos.le)
        rw [e₂]
        calc γ j / c + 1 / ((c * b : ℕ) : ℝ) ≤ (γ j + 1 / k) / c := by rw [e₁]; linarith
          _ ≤ _ := div_le_div_of_nonneg_right hγ hcpos.le)
    hM
    (by
      rw [hCastMul]
      have : (k : ℝ) * J ≤ (c * b) * (c * J) := mul_le_mul (by nlinarith) hJLeCJ hJPos.le (by positivity)
      linarith)
  exact ⟨p, hp, σ, hSigma, lt_of_le_of_lt hKLeCB hkp, hnorm, fun Q hQ' =>
    hG Q (ArithmeticCore.UniformSelection.Core.null_mono_of_rescale p _ n hKLeCB hcpos _ _ γ _ s hQ')⟩

end ArithmeticCore.V.FourPointHypotheses
