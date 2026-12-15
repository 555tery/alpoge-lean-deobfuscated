/- Reading edition
Combines an existential Gaussian dominance bound with theta product expansions and
characteristic spanning to obtain a common lower threshold for both levels.
-/

module
public import P.AbelianHeights.T.ThetaProductSurjectivityStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

section Helpers

variable {g : ℕ}

private def zmodVecToInt (n : ℕ) (t : Fin g → ZMod n) : Fin g → ℤ := fun j => ((t j).val : ℤ)

private def intVecToZMod (n : ℕ) (s : Fin g → ℤ) : Fin g → ZMod n := fun j => (s j : ZMod n)

private lemma coordinate_class_fibre_rep (n : ℕ) [NeZero n] (t : Fin g → ZMod n) :
    intVecToZMod n (zmodVecToInt n t) = t := by
  funext j
  simp [intVecToZMod, zmodVecToInt]

private lemma theta_add_level_smul (n : ℕ) (hn : 0 < n) (τ : Matrix (Fin g) (Fin g) ℂ)
    (s k : Fin g → ℤ) : thetaWithCharacteristic n τ (s + (n : ℤ) • k) = thetaWithCharacteristic n τ s := by
  funext z
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  let T : (Fin g → ℂ) → ℂ := fun w =>
    exp (Real.pi * I * n * (w ⬝ᵥ τ *ᵥ w) + 2 * Real.pi * I * n * (w ⬝ᵥ z))
  change ∑' m : Fin g → ℤ, T (fun j => (m j : ℂ) + (((s + (n : ℤ) • k) j : ℤ) : ℂ) / n) =
    ∑' m : Fin g → ℤ, T (fun j => (m j : ℂ) + ((s j : ℤ) : ℂ) / n)
  rw [← (Equiv.addRight k).tsum_eq (fun m : Fin g → ℤ => T (fun j => (m j : ℂ) + (s j : ℂ) / n))]
  congr 1
  funext m
  congr 1
  funext j
  simp only [Equiv.coe_addRight, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  field_simp
  ring

private lemma theta_fibre_rep_coordinate_class (n : ℕ) (hn : 0 < n) (τ : Matrix (Fin g) (Fin g) ℂ)
    (s : Fin g → ℤ) : thetaWithCharacteristic n τ (zmodVecToInt n (intVecToZMod n s)) = thetaWithCharacteristic n τ s := by
  have : NeZero n := ⟨hn.ne'⟩
  have h : s = zmodVecToInt n (intVecToZMod n s) + (n : ℤ) • fun j => s j / n := by
    funext j
    simp only [zmodVecToInt, intVecToZMod, ZMod.val_intCast, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact (Int.emod_add_mul_ediv (s j) n).symm
  conv_rhs => rw [h]
  rw [theta_add_level_smul n hn]

private def roundedCharacteristicSplit (a b : ℕ) (s : Fin g → ℤ) : Fin g → ℤ :=
  fun j => round ((a : ℝ) * s j / (a + b))

private lemma rounded_split_difference_le (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (s : Fin g → ℤ) (j : Fin g) :
    |((roundedCharacteristicSplit a b s j : ℤ) : ℝ) / a - (((s - roundedCharacteristicSplit a b s) j : ℤ) : ℝ) / b| ≤
      1 / (2 * ((a * b : ℝ) / (a + b))) := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  set x : ℝ := (a : ℝ) * s j / (a + b) with hx
  have hu : ((roundedCharacteristicSplit a b s j : ℤ) : ℝ) = ((round x : ℤ) : ℝ) := rfl
  have key : ((roundedCharacteristicSplit a b s j : ℤ) : ℝ) / a - (((s - roundedCharacteristicSplit a b s) j : ℤ) : ℝ) / b =
      ((a + b) / (a * b)) * (((round x : ℤ) : ℝ) - x) := by
    simp only [Pi.sub_apply, Int.cast_sub]
    rw [hu, hx]
    field_simp
    ring
  rw [key, abs_mul, abs_of_pos (by positivity), abs_sub_comm]
  calc (a + b) / (a * b) * |x - ((round x : ℤ) : ℝ)| ≤ (a + b) / (a * b) * (1 / 2) := by
        gcongr
        exact abs_sub_round x
    _ = 1 / (2 * ((a * b : ℝ) / (a + b))) := by
        field_simp

private lemma norm_product_theta_gaussian_term (a b : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (u v d : Fin g → ℤ) :
    ‖productThetaGaussianTerm a b τ u v d‖ = Real.exp (-(Real.pi * ((a * b : ℝ) / (a + b)) *
      ((fun j => (d j : ℝ) + ((u j : ℝ) / a - (v j : ℝ) / b)) ⬝ᵥ τ.map Complex.im *ᵥ
        fun j => (d j : ℝ) + ((u j : ℝ) / a - (v j : ℝ) / b)))) := by
  set w : Fin g → ℝ := fun j => (d j : ℝ) + ((u j : ℝ) / a - (v j : ℝ) / b) with hw
  have hwc : (fun j => (d j : ℂ) + (u j : ℂ) / a - (v j : ℂ) / b) = fun j => ((w j : ℝ) : ℂ) := by
    funext j
    simp only [hw]
    push_cast
    ring
  have hImEq : ((fun j => ((w j : ℝ) : ℂ)) ⬝ᵥ τ *ᵥ fun j => ((w j : ℝ) : ℂ)).im =
      w ⬝ᵥ τ.map Complex.im *ᵥ w := by
    simp only [dotProduct, mulVec, Complex.im_sum, Matrix.map_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.im_ofReal_mul, Complex.im_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.im_mul_ofReal]
  have hκ : (Real.pi : ℂ) * I * ((a * b : ℕ) : ℂ) / ((a + b : ℕ) : ℂ) =
      I * ((Real.pi * ((a * b : ℝ) / (a + b)) : ℝ) : ℂ) := by
    push_cast
    ring
  unfold productThetaGaussianTerm
  dsimp only
  rw [hwc, Complex.norm_exp]
  congr 1
  rw [hκ, mul_assoc, Complex.I_mul_re, Complex.im_ofReal_mul, hImEq]

private lemma norm_product_theta_gaussian_zero (a b : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (u v : Fin g → ℤ) :
    ‖productThetaGaussianTerm a b τ u v 0‖ = Real.exp (-(Real.pi * ((a * b : ℝ) / (a + b)) *
      ((fun j => (u j : ℝ) / a - (v j : ℝ) / b) ⬝ᵥ τ.map Complex.im *ᵥ
        fun j => (u j : ℝ) / a - (v j : ℝ) / b))) := by
  rw [norm_product_theta_gaussian_term]
  simp only [Pi.zero_apply, Int.cast_zero, zero_add]

private lemma tsum_mul_eq_sum_over_classes {S : Type*} [Fintype S] [DecidableEq S]
    (cls : (Fin g → ℤ) → S) (c : (Fin g → ℤ) → ℂ) (hc : Summable fun d => ‖c d‖) (Φ : S → ℂ) :
    ∑' d, c d * Φ (cls d) = ∑ t, (∑' d, if cls d = t then c d else 0) * Φ t := by
  have hs : ∀ t, Summable fun d => if cls d = t then c d else 0 := fun t =>
    Summable.of_norm_bounded hc fun d => by split_ifs <;> simp
  have h1 : ∀ d, c d * Φ (cls d) = ∑ t, (if cls d = t then c d else 0) * Φ t := by
    intro d
    simp [ite_mul, Finset.sum_ite_eq]
  simp only [h1]
  rw [Summable.tsum_finsetSum fun t _ => (hs t).mul_right (Φ t)]
  exact Finset.sum_congr rfl fun t _ => Summable.tsum_mul_right (Φ t) (hs t)

private lemma class_sum_strict_dominance {S : Type*} [Fintype S] [DecidableEq S]
    (cls : (Fin g → ℤ) → S) (c : (Fin g → ℤ) → ℂ) (t : S) (h0 : cls 0 = t)
    (hc : Summable fun d => ‖c d‖)
    (hdom : 2 * ∑' d : {d : Fin g → ℤ // d ≠ 0}, ‖c d.1‖ < ‖c 0‖) :
    ∑ t' ∈ Finset.univ.erase t, ‖∑' d, if cls d = t' then c d else 0‖ <
      ‖∑' d, if cls d = t then c d else 0‖ := by
  set R : ℝ := ∑' d, if d = 0 then (0 : ℝ) else ‖c d‖ with hR
  have hRs : Summable fun d => if d = (0 : Fin g → ℤ) then (0 : ℝ) else ‖c d‖ :=
    Summable.of_nonneg_of_le (fun d => by split_ifs <;> simp) (fun d => by split_ifs <;> simp) hc
  have hSummableClass : ∀ t', Summable fun d => if cls d = t' then ‖c d‖ else 0 := fun t' =>
    Summable.of_nonneg_of_le (fun d => by split_ifs <;> simp) (fun d => by split_ifs <;> simp) hc
  have hs : ∀ t', Summable fun d => if cls d = t' then c d else 0 := fun t' =>
    Summable.of_norm_bounded hc fun d => by split_ifs <;> simp
  have hTsumEq : ∑' d : {d : Fin g → ℤ // d ≠ 0}, ‖c d.1‖ = R := by
    refine (tsum_subtype {d : Fin g → ℤ | d ≠ 0} fun d => ‖c d‖).trans ?_
    congr 1
    funext d
    by_cases hd : d = 0 <;> simp [hd]
  have hRNonneg : 0 ≤ R := tsum_nonneg fun d => by split_ifs <;> simp
  have hA : ‖(∑' d, if cls d = t then c d else 0) - c 0‖ ≤ R := by
    rw [(hs t).tsum_eq_add_tsum_ite 0]
    simp only [h0, ↓reduceIte, add_sub_cancel_left]
    have hn : Summable fun d => ‖if d = 0 then 0 else if cls d = t then c d else 0‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun d => by split_ifs <;> simp) hRs
    refine (norm_tsum_le_tsum_norm hn).trans ?_
    exact Summable.tsum_le_tsum (fun d => by split_ifs <;> simp) hn hRs
  have hB : ∑ t' ∈ Finset.univ.erase t, ‖∑' d, if cls d = t' then c d else 0‖ ≤ R := by
    calc ∑ t' ∈ Finset.univ.erase t, ‖∑' d, if cls d = t' then c d else 0‖
        ≤ ∑ t' ∈ Finset.univ.erase t, ∑' d, (if cls d = t' then ‖c d‖ else 0) := by
          refine Finset.sum_le_sum fun t' _ => ?_
          have hn : Summable fun d => ‖if cls d = t' then c d else 0‖ :=
            Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
              (fun d => by split_ifs <;> simp) (hSummableClass t')
          exact (norm_tsum_le_tsum_norm hn).trans
            (Summable.tsum_le_tsum (fun d => by split_ifs <;> simp) hn (hSummableClass t'))
      _ = ∑' d, ∑ t' ∈ Finset.univ.erase t, (if cls d = t' then ‖c d‖ else 0) :=
          (Summable.tsum_finsetSum fun t' _ => hSummableClass t').symm
      _ ≤ R := by
          refine Summable.tsum_le_tsum (fun d => ?_) (summable_sum fun t' _ => hSummableClass t') hRs
          rw [Finset.sum_ite_eq]
          by_cases hd : d = 0
          · subst hd
            simp [h0]
          · simp only [hd, ↓reduceIte]
            split_ifs <;> simp
  have hdiag : ‖c 0‖ - R ≤ ‖∑' d, if cls d = t then c d else 0‖ := by
    have := norm_sub_norm_le (c 0) (∑' d, if cls d = t then c d else 0)
    rw [norm_sub_rev] at this
    linarith
  rw [hTsumEq] at hdom
  linarith

private lemma theta_mem_product_span_of_dominance (hSiegelInput3 : thetaCharacteristicIsTheta) (hChartInput5 : thetaProductAdditionFormula)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ)
    (u : (Fin g → ZMod (a + b)) → Fin g → ℤ)
    (hsum : ∀ t, Summable fun d =>
      ‖productThetaGaussianTerm a b τ (u t) (zmodVecToInt (a + b) t - u t) d‖)
    (hdom : ∀ t, 2 * ∑' d : {d : Fin g → ℤ // d ≠ 0},
      ‖productThetaGaussianTerm a b τ (u t) (zmodVecToInt (a + b) t - u t) d.1‖ <
        ‖productThetaGaussianTerm a b τ (u t) (zmodVecToInt (a + b) t - u t) 0‖)
    (t : Fin g → ZMod (a + b)) :
    thetaWithCharacteristic (a + b) τ (zmodVecToInt (a + b) t) ∈ productSpan2 a b τ := by
  have hn : 0 < a + b := by omega
  have : NeZero (a + b) := ⟨hn.ne'⟩
  set M : Matrix (Fin g → ZMod (a + b)) (Fin g → ZMod (a + b)) ℂ := fun t t' =>
    ∑' d, if intVecToZMod (a + b) (zmodVecToInt (a + b) t + (a : ℤ) • d) = t' then
      productThetaGaussianTerm a b τ (u t) (zmodVecToInt (a + b) t - u t) d else 0 with hM
  have hDetNeZero : M.det ≠ 0 := by
    refine det_ne_zero_of_sum_row_lt_diag fun k => ?_
    exact class_sum_strict_dominance (fun d => intVecToZMod (a + b) (zmodVecToInt (a + b) k + (a : ℤ) • d))
      (fun d => productThetaGaussianTerm a b τ (u k) (zmodVecToInt (a + b) k - u k) d) k
      (by simp [coordinate_class_fibre_rep]) (hsum k) (hdom k)
  have hProdEq : ∀ z, (fun t => thetaWithCharacteristic a τ (u t) z * thetaWithCharacteristic b τ (zmodVecToInt (a + b) t - u t) z)
      = M *ᵥ fun t' => thetaWithCharacteristic (a + b) τ (zmodVecToInt (a + b) t') z := by
    intro z
    funext t
    have hs : u t + (zmodVecToInt (a + b) t - u t) = zmodVecToInt (a + b) t := by abel
    rw [hChartInput5 g a b τ ha hb hτ (u t) _ z, hs]
    have hper : ∀ d, thetaWithCharacteristic (a + b) τ (zmodVecToInt (a + b) t + (a : ℤ) • d) z =
        thetaWithCharacteristic (a + b) τ (zmodVecToInt (a + b)
          (intVecToZMod (a + b) (zmodVecToInt (a + b) t + (a : ℤ) • d))) z := fun d => by
      rw [theta_fibre_rep_coordinate_class _ hn]
    simp only [hper]
    exact tsum_mul_eq_sum_over_classes (fun d => intVecToZMod (a + b) (zmodVecToInt (a + b) t + (a : ℤ) • d))
      (fun d => productThetaGaussianTerm a b τ (u t) (zmodVecToInt (a + b) t - u t) d) (hsum t)
      (fun t' => thetaWithCharacteristic (a + b) τ (zmodVecToInt (a + b) t') z)
  have hinv : thetaWithCharacteristic (a + b) τ (zmodVecToInt (a + b) t) = ∑ t', M⁻¹ t t' •
      (thetaWithCharacteristic a τ (u t') * thetaWithCharacteristic b τ (zmodVecToInt (a + b) t' - u t')) := by
    funext z
    have h1 := congrArg (fun w => (M⁻¹ *ᵥ w) t) (hProdEq z)
    simp only [mulVec_mulVec, nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hDetNeZero), one_mulVec] at h1
    rw [← h1]
    simp [mulVec, dotProduct, Finset.sum_apply]
  rw [hinv]
  refine Submodule.sum_mem _ fun t' _ => Submodule.smul_mem _ _ ?_
  exact Submodule.subset_span ⟨_, _, hSiegelInput3 g a τ ha hτ (u t'), hSiegelInput3 g b τ hb hτ _, rfl⟩

private lemma le_mul_div_add_of_level_bounds (K : ℝ) {a b : ℕ} (ha : ⌈2 * K⌉₊ + 1 ≤ a) (hb : ⌈2 * K⌉₊ + 1 ≤ b) :
    K ≤ (a * b : ℝ) / (a + b) := by
  have hN : 2 * K ≤ (⌈2 * K⌉₊ : ℝ) := Nat.le_ceil _
  have hCeilNonneg : (0 : ℝ) ≤ (⌈2 * K⌉₊ : ℝ) := Nat.cast_nonneg _
  have hCeilAddLeA : (⌈2 * K⌉₊ : ℝ) + 1 ≤ a := by exact_mod_cast ha
  have hCeilAddLeB : (⌈2 * K⌉₊ : ℝ) + 1 ≤ b := by exact_mod_cast hb
  have hpos : (0 : ℝ) < a + b := by linarith
  rw [le_div_iff₀ hpos]
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ a - ⌈2 * K⌉₊) (by linarith : (0 : ℝ) ≤ b),
    mul_nonneg (by linarith : (0 : ℝ) ≤ b - ⌈2 * K⌉₊) (by linarith : (0 : ℝ) ≤ a)]

end Helpers

theorem eventual_theta_product_spanning : reducedSurjectivityFromBasis := by
  intro hSiegelInput3 hSecondInput hChartInput5 hBoundExists g c hc
  obtain ⟨K, hK⟩ := hBoundExists g c hc
  refine ⟨⌈2 * K⌉₊ + 1, fun a b ha hb τ hτ hTauBound F hF => ?_⟩
  have ha0 : 0 < a := by omega
  have hbPos : 0 < b := by omega
  have habPos : 0 < a + b := by omega
  have hκ : K ≤ (a * b : ℝ) / (a + b) := le_mul_div_add_of_level_bounds K ha hb
  have hSummable : ∀ t : Fin g → ZMod (a + b),
      (Summable fun d => ‖productThetaGaussianTerm a b τ (roundedCharacteristicSplit a b (zmodVecToInt (a + b) t))
        (zmodVecToInt (a + b) t - roundedCharacteristicSplit a b (zmodVecToInt (a + b) t)) d‖) ∧
      2 * ∑' d : {d : Fin g → ℤ // d ≠ 0}, ‖productThetaGaussianTerm a b τ
        (roundedCharacteristicSplit a b (zmodVecToInt (a + b) t))
        (zmodVecToInt (a + b) t - roundedCharacteristicSplit a b (zmodVecToInt (a + b) t)) d.1‖ <
        ‖productThetaGaussianTerm a b τ (roundedCharacteristicSplit a b (zmodVecToInt (a + b) t))
          (zmodVecToInt (a + b) t - roundedCharacteristicSplit a b (zmodVecToInt (a + b) t)) 0‖ := by
    intro t
    obtain ⟨h1, h2⟩ := hK τ hτ hTauBound _ hκ _
      (rounded_split_difference_le a b ha0 hbPos (zmodVecToInt (a + b) t))
    refine ⟨?_, ?_⟩
    · simp only [norm_product_theta_gaussian_term]
      exact h1
    · rw [norm_product_theta_gaussian_zero]
      simp only [norm_product_theta_gaussian_term]
      exact h2
  refine Submodule.span_le.mpr ?_ (hSecondInput g (a + b) τ habPos hτ F hF)
  rintro _ ⟨s, rfl⟩
  rw [← theta_fibre_rep_coordinate_class (a + b) habPos τ s]
  exact theta_mem_product_span_of_dominance hSiegelInput3 hChartInput5 ha0 hbPos hτ
    (fun t => roundedCharacteristicSplit a b (zmodVecToInt (a + b) t)) (fun t => (hSummable t).1) (fun t => (hSummable t).2)
    (intVecToZMod (a + b) s)

end ArithmeticCore.AbelianHeights2
