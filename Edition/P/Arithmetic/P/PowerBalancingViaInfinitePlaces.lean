/- Reading edition
Combines ideal approximation and integral size hypotheses with infinite place
multiplicity, logarithmic house, and norm identities to establish the power balancing
statement.
-/

import P.Arithmetic.B.BinaryFormHeightAndShearStatements

noncomputable section
namespace ArithmeticCore.Gadget
open NumberField Module ArithmeticCore.HeightElimination ArithmeticCore.F

namespace PowerBalancingFromIdealBounds

variable {F : Type} [Field F] [NumberField F]

theorem one_le_lD4 : 1 ≤ onePlusLogAbsDiscriminant F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  unfold onePlusLogAbsDiscriminant
  linarith

theorem infinite_place_le_house13 (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq w x]
  have h := norm_le_pi_norm (canonicalEmbedding F x) w.embedding
  simpa [house] using h

theorem logHouse_le {x : 𝓞 F} {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp L) : logHouse x ≤ L := by
  have h1 : house (x : F) ≤ Real.exp L := by
    refine (pi_norm_le_iff_of_nonneg (Real.exp_pos L).le).2 fun φ => ?_
    have := h (InfinitePlace.mk φ)
    simpa using this
  have h2 : max 1 (house (x : F)) ≤ Real.exp L := max_le (Real.one_le_exp hL) h1
  unfold logHouse
  calc Real.log (max 1 (house (x : F))) ≤ Real.log (Real.exp L) :=
        Real.log_le_log (by positivity) h2
    _ = L := Real.log_exp L

theorem log_place_le_logHouse2 (x : 𝓞 F) (hx : x ≠ 0) (w : InfinitePlace F) :
    Real.log (w (x : F)) ≤ logHouse x := by
  have hx' : (x : F) ≠ 0 := by exact_mod_cast hx
  have hpos : 0 < w (x : F) := InfinitePlace.pos_iff.2 hx'
  unfold logHouse
  exact Real.log_le_log hpos ((infinite_place_le_house13 w _).trans (le_max_right _ _))

theorem sum_mult_log_eq_log_norm (x : 𝓞 F) (hx : x ≠ 0) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (x : F)) = logNorm2 x := by
  have hx' : (x : F) ≠ 0 := by exact_mod_cast hx
  have h1 := InfinitePlace.prod_eq_abs_norm (x : F)
  have h2 : ((Algebra.norm ℤ x : ℤ) : ℚ) = Algebra.norm ℚ (x : F) := Algebra.coe_norm_int x
  rw [← h2] at h1
  push_cast at h1
  unfold logNorm2
  rw [← h1, Real.log_prod (fun w _ => pow_ne_zero _ (InfinitePlace.pos_iff.2 hx').ne')]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Real.log_pow]

theorem sum_place_mult_eq_finrank2 : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
  exact_mod_cast InfinitePlace.sum_mult_eq

omit [NumberField F] in
theorem one_le_place_mult2 (w : InfinitePlace F) : (1 : ℝ) ≤ w.mult := by
  unfold InfinitePlace.mult
  split_ifs <;> norm_num

omit [NumberField F] in
theorem infinite_place_nat_cast8 (w : InfinitePlace F) (k : ℕ) : w (k : F) = k := by
  rw [← InfinitePlace.norm_embedding_eq, map_natCast, Complex.norm_natCast]

end PowerBalancingFromIdealBounds

open PowerBalancingFromIdealBounds in
theorem power_balancing_from_ideal_bounds : PowerBalancingFromIdealBounds := by
  classical
  intro hApproximation4 field_estimates F _ _ r hr y hy
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hy' : (y : F) ≠ 0 := by exact_mod_cast hy
  have hGSize := (field_estimates F y y).2.2.2.2.2.1 hy
  have hNBound : 0 ≤ logNorm2 y := hGSize.1
  have hLD : 1 ≤ onePlusLogAbsDiscriminant F := one_le_lD4
  set g : InfinitePlace F → ℝ := fun w => (logNorm2 y / finrank ℚ F - Real.log (w (y : F))) / r with hgDef2
  have hRG : ∀ w : InfinitePlace F, (r : ℝ) * g w = logNorm2 y / finrank ℚ F - Real.log (w (y : F)) := by
    intro w
    simp only [hgDef2]
    field_simp
  have hg : ∑ w : InfinitePlace F, (w.mult : ℝ) * g w = 0 := by
    have e1 : ∀ w : InfinitePlace F, (w.mult : ℝ) * g w =
        ((w.mult : ℝ) * (logNorm2 y / finrank ℚ F) - (w.mult : ℝ) * Real.log (w (y : F))) / r := by
      intro w; simp only [hgDef2]; ring
    rw [Finset.sum_congr rfl (fun w _ => e1 w), ← Finset.sum_div, Finset.sum_sub_distrib,
      ← Finset.sum_mul, sum_place_mult_eq_finrank2, sum_mult_log_eq_log_norm y hy]
    have : (finrank ℚ F : ℝ) * (logNorm2 y / finrank ℚ F) = logNorm2 y := by field_simp
    rw [this, sub_self, zero_div]
  have hbase : ∑ w : InfinitePlace F, (w.mult : ℝ) * (onePlusLogAbsDiscriminant F + g w) = finrank ℚ F * onePlusLogAbsDiscriminant F := by
    have : ∑ w : InfinitePlace F, (w.mult : ℝ) * (onePlusLogAbsDiscriminant F + g w) =
        (∑ w : InfinitePlace F, (w.mult : ℝ)) * onePlusLogAbsDiscriminant F + ∑ w : InfinitePlace F, (w.mult : ℝ) * g w := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      ring
    rw [this, sum_place_mult_eq_finrank2, hg, add_zero]
  have hNormLe : (Ideal.absNorm (⊤ : Ideal (𝓞 F)) : ℝ) ≤ ∏ w : InfinitePlace F, Real.exp (g w) ^ w.mult := by
    have : ∏ w : InfinitePlace F, Real.exp (g w) ^ w.mult =
        Real.exp (∑ w : InfinitePlace F, (w.mult : ℝ) * g w) := by
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun w _ => ?_
      rw [← Real.exp_nat_mul]
    rw [this, hg, Real.exp_zero, Ideal.absNorm_top]
    simp
  obtain ⟨ζ, -, hZetaNe, hζ⟩ := hApproximation4 F ⊤ top_ne_bot (fun w => Real.exp (g w)) (fun w => Real.exp_pos _) hNormLe
  have hζ' : (ζ : F) ≠ 0 := by exact_mod_cast hZetaNe
  have hLogBound : ∀ w : InfinitePlace F, Real.log (w (ζ : F)) ≤ onePlusLogAbsDiscriminant F + g w := by
    intro w
    have := hζ w
    rw [← Real.exp_add] at this
    exact (Real.log_le_iff_le_exp (InfinitePlace.pos_iff.2 hζ')).2 this
  have hρ : ∀ w : InfinitePlace F, (w.mult : ℝ) * (Real.log (w (ζ : F)) - (onePlusLogAbsDiscriminant F + g w)) ≤ 0 :=
    fun w => mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [hLogBound w])
  have hsplit : logNorm2 ζ = finrank ℚ F * onePlusLogAbsDiscriminant F +
      ∑ w : InfinitePlace F, (w.mult : ℝ) * (Real.log (w (ζ : F)) - (onePlusLogAbsDiscriminant F + g w)) := by
    rw [← sum_mult_log_eq_log_norm ζ hZetaNe, ← hbase, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    ring
  have hLogNormLe : logNorm2 ζ ≤ finrank ℚ F * onePlusLogAbsDiscriminant F := by
    have := Finset.sum_nonpos (s := Finset.univ) fun w _ => hρ w
    linarith
  have hSumLe : ∀ w : InfinitePlace F,
      ∑ w' : InfinitePlace F, (w'.mult : ℝ) * (Real.log (w' (ζ : F)) - (onePlusLogAbsDiscriminant F + g w')) ≤
        Real.log (w (ζ : F)) - (onePlusLogAbsDiscriminant F + g w) := by
    intro w
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w)]
    have h1 : ∑ w' ∈ Finset.univ.erase w, (w'.mult : ℝ) * (Real.log (w' (ζ : F)) - (onePlusLogAbsDiscriminant F + g w')) ≤ 0 :=
      Finset.sum_nonpos fun w' _ => hρ w'
    have hm := one_le_place_mult2 w
    have hneg : Real.log (w (ζ : F)) - (onePlusLogAbsDiscriminant F + g w) ≤ 0 := by linarith [hLogBound w]
    have h2 : (w.mult : ℝ) * (Real.log (w (ζ : F)) - (onePlusLogAbsDiscriminant F + g w)) ≤ Real.log (w (ζ : F)) - (onePlusLogAbsDiscriminant F + g w) := by
      nlinarith
    linarith
  have hNormNe : Algebra.norm ℤ ζ ≠ 0 := Algebra.norm_ne_zero_iff.2 hZetaNe
  obtain ⟨α, hα⟩ := Ideal.mem_span_singleton'.1 (Ideal.absNorm_mem (Ideal.span {ζ}))
  rw [Ideal.absNorm_span_singleton] at hα
  have hk : (((Algebra.norm ℤ ζ).natAbs : ℕ) : ℝ) = |((Algebra.norm ℤ ζ : ℤ) : ℝ)| := by
    simp [Nat.cast_natAbs, Int.cast_abs]
  have hCastNe : (((Algebra.norm ℤ ζ).natAbs : ℕ) : 𝓞 F) ≠ 0 := by
    exact_mod_cast Int.natAbs_ne_zero.2 hNormNe
  have hα0 : α ≠ 0 := left_ne_zero_of_mul (hα ▸ hCastNe)
  have hα' : (α : F) ≠ 0 := by exact_mod_cast hα0
  have hGapLe : 0 ≤ logHouse y - logNorm2 y / finrank ℚ F := by
    have : logNorm2 y / finrank ℚ F ≤ logHouse y := by
      rw [div_le_iff₀ hd, mul_comm]
      exact hGSize.2
    linarith
  refine ⟨ζ, α, ((Algebra.norm ℤ ζ).natAbs : ℤ), ?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast Int.natAbs_ne_zero.2 hNormNe
  · rw [mul_comm, hα, Int.cast_natCast]
  · have hs : |((((Algebra.norm ℤ ζ).natAbs : ℤ)) : ℝ)| = |((Algebra.norm ℤ ζ : ℤ) : ℝ)| := by
      rw [Int.natCast_natAbs, Int.cast_abs, abs_abs]
    rw [hs]
    exact hLogNormLe
  · refine logHouse_le (add_nonneg (div_nonneg hNBound hd.le) (mul_nonneg hr'.le (by linarith))) fun w => ?_
    have hwy : 0 < w (y : F) := InfinitePlace.pos_iff.2 hy'
    have hPos51 : 0 < w (ζ : F) := InfinitePlace.pos_iff.2 hζ'
    have e : w (((y * ζ ^ r : 𝓞 F)) : F) =
        Real.exp (Real.log (w (y : F)) + r * Real.log (w (ζ : F))) := by
      rw [Real.exp_add, Real.exp_log hwy, Real.exp_nat_mul, Real.exp_log hPos51]
      push_cast
      rw [map_mul, map_pow]
    rw [e]
    apply Real.exp_le_exp.2
    have h1 := mul_le_mul_of_nonneg_left (hLogBound w) hr'.le
    rw [mul_add, hRG w] at h1
    linarith
  · refine logHouse_le (add_nonneg (div_nonneg hGapLe hr'.le) (mul_nonneg hd.le (by linarith)))
      fun w => ?_
    have hAlphaPos : 0 < w (α : F) := InfinitePlace.pos_iff.2 hα'
    have hPos51 : 0 < w (ζ : F) := InfinitePlace.pos_iff.2 hζ'
    have e1 : ((α * ζ : 𝓞 F) : F) = (((Algebra.norm ℤ ζ).natAbs : ℕ) : F) := by
      rw [hα]
      simp
    have hProdEq : w (α : F) * w (ζ : F) = |((Algebra.norm ℤ ζ : ℤ) : ℝ)| := by
      calc w (α : F) * w (ζ : F) = w ((α : F) * (ζ : F)) := (map_mul w _ _).symm
        _ = w ((α * ζ : 𝓞 F) : F) := by norm_cast
        _ = w (((Algebra.norm ℤ ζ).natAbs : ℕ) : F) := by rw [e1]
        _ = _ := by rw [infinite_place_nat_cast8, hk]
    have hLogAlphaEq : Real.log (w (α : F)) = logNorm2 ζ - Real.log (w (ζ : F)) := by
      unfold logNorm2
      rw [← hProdEq, Real.log_mul hAlphaPos.ne' hPos51.ne']
      ring
    have hMain : -g w ≤ (logHouse y - logNorm2 y / finrank ℚ F) / r := by
      have h1 : Real.log (w (y : F)) ≤ logHouse y := log_place_le_logHouse2 y hy w
      have h3 : -g w = (Real.log (w (y : F)) - logNorm2 y / finrank ℚ F) / r := by
        simp only [hgDef2]
        ring
      rw [h3]
      gcongr
    refine (Real.log_le_iff_le_exp hAlphaPos).1 ?_
    have := hSumLe w
    rw [hLogAlphaEq, hsplit]
    linarith

end ArithmeticCore.Gadget
