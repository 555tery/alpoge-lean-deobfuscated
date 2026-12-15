/- Reading edition
Establishes norm formulas and absolute summability of polynomially weighted theta terms
over shifted and scaled integer lattices, using a coercive lower bound for Im τ and
Gaussian product estimates.
-/

module
public import P.AbelianHeights.W.WeightedThetaSumsAndSiegelReduction

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

theorem norm_thetaTerm (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (u : Fin g → ℝ) :
    ‖thetaExpTerm τ z u‖ =
      Real.exp (-Real.pi * (u ⬝ᵥ τ.map Complex.im *ᵥ u) - 2 * Real.pi * (u ⬝ᵥ fun j => (z j).im)) := by
  rw [thetaExpTerm, Complex.norm_exp]
  congr 1
  simp [dotProduct, mulVec, Complex.re_sum, Finset.mul_sum]
  ring

private theorem quadForm_smul (Y : Matrix (Fin g) (Fin g) ℝ) (c : ℝ) (x : Fin g → ℝ) :
    (c • x) ⬝ᵥ Y *ᵥ (c • x) = c ^ 2 * (x ⬝ᵥ Y *ᵥ x) := by
  simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

theorem sourceSiegel.exists_coercive_bound {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : Fin g → ℝ, δ * ∑ j, x j ^ 2 ≤ x ⬝ᵥ τ.map Complex.im *ᵥ x := by
  set Y := τ.map Complex.im
  rcases isEmpty_or_nonempty (Fin g) with hg | hg
  · exact ⟨1, one_pos, fun x => by simp [dotProduct]⟩
  have hQ : Continuous fun x : Fin g → ℝ => x ⬝ᵥ Y *ᵥ x := by
    simp only [dotProduct, mulVec]
    fun_prop
  have hpos : ∀ x : Fin g → ℝ, x ≠ 0 → 0 < x ⬝ᵥ Y *ᵥ x := fun x hx => by
    simpa using hτ.2.dotProduct_mulVec_pos hx
  obtain ⟨y, hy, hMin⟩ := (isCompact_sphere (0 : Fin g → ℝ) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) hQ.continuousOn
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hy
  have hm := hpos y hy0
  have hg0 : (0 : ℝ) < Fintype.card (Fin g) := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨(y ⬝ᵥ Y *ᵥ y) / Fintype.card (Fin g), div_pos hm hg0, fun x => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  set t := ‖x‖
  have ht : 0 < t := norm_pos_iff.mpr hx
  have hsum : ∑ j, x j ^ 2 ≤ Fintype.card (Fin g) * t ^ 2 := by
    calc ∑ j, x j ^ 2 ≤ ∑ _j : Fin g, t ^ 2 := Finset.sum_le_sum fun j _ => by
          rw [← sq_abs, ← Real.norm_eq_abs]
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x j) 2
      _ = Fintype.card (Fin g) * t ^ 2 := by simp
  have hxy : t⁻¹ • x ∈ Metric.sphere (0 : Fin g → ℝ) 1 := by
    simp [norm_smul, t, ht.ne']
  have hle : y ⬝ᵥ Y *ᵥ y ≤ (t⁻¹ • x) ⬝ᵥ Y *ᵥ (t⁻¹ • x) := hMin hxy
  rw [quadForm_smul] at hle
  calc (y ⬝ᵥ Y *ᵥ y) / Fintype.card (Fin g) * ∑ j, x j ^ 2
      ≤ (y ⬝ᵥ Y *ᵥ y) / Fintype.card (Fin g) * (Fintype.card (Fin g) * t ^ 2) :=
        mul_le_mul_of_nonneg_left hsum (div_pos hm hg0).le
    _ = t ^ 2 * (y ⬝ᵥ Y *ᵥ y) := by field_simp
    _ ≤ t ^ 2 * (t⁻¹ ^ 2 * (x ⬝ᵥ Y *ᵥ x)) := mul_le_mul_of_nonneg_left hle (sq_nonneg t)
    _ = x ⬝ᵥ Y *ᵥ x := by field_simp

private theorem summable_pi_prod_of_nonneg {f : Fin g → ℤ → ℝ} (hSummable14 : ∀ j m, 0 ≤ f j m)
    (hf : ∀ j, Summable (f j)) : Summable fun n : Fin g → ℤ => ∏ j, f j (n j) := by
  refine summable_of_sum_le (c := ∏ j, ∑' m, f j m)
    (fun n => Finset.prod_nonneg fun j _ => hSummable14 j (n j)) fun u => ?_
  calc ∑ n ∈ u, ∏ j, f j (n j)
      ≤ ∑ n ∈ Fintype.piFinset fun j => u.image fun n => n j, ∏ j, f j (n j) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => ?_)
          fun n _ _ => Finset.prod_nonneg fun j _ => hSummable14 j (n j)
        simp only [Fintype.mem_piFinset, Finset.mem_image]
        exact fun j => ⟨n, hn, rfl⟩
    _ = ∏ j, ∑ m ∈ u.image fun n => n j, f j m := (Finset.prod_univ_sum _ _).symm
    _ ≤ ∏ j, ∑' m, f j m := Finset.prod_le_prod₀ (fun j _ => Finset.sum_nonneg fun m _ => hSummable14 j m)
        fun j _ => (hf j).sum_le_tsum _ fun m _ => hSummable14 j m

private theorem summable_exp_quadratic_linear (a : ℝ) {δ r : ℝ} (hδ : 0 < δ) (hr : r ≠ 0) (R : ℝ) :
    Summable fun m : ℤ => Real.exp (-δ * (a + r * m) ^ 2 + R * |a + r * m|) := by
  have hT : 0 < δ * r ^ 2 / Real.pi := div_pos (mul_pos hδ (pow_pos (abs_pos.mpr hr) 2 |>.trans_eq
    (sq_abs r))) Real.pi_pos
  refine Summable.of_nonneg_of_le (fun m => (Real.exp_pos _).le) (fun m => ?_)
    ((summable_pow_mul_jacobiTheta₂_term_bound ((2 * δ * |a| * |r| + |R| * |r|) / (2 * Real.pi)) hT 0).mul_left
      (Real.exp (|R| * |a|)))
  rw [pow_zero, one_mul, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  rw [Int.cast_abs]
  have hπ := Real.pi_pos.ne'
  have key : |R| * |a| + -Real.pi * (δ * r ^ 2 / Real.pi * (m : ℝ) ^ 2 -
      2 * ((2 * δ * |a| * |r| + |R| * |r|) / (2 * Real.pi)) * |(m : ℝ)|) =
      |R| * |a| - δ * (r ^ 2 * (m : ℝ) ^ 2) + 2 * δ * (|a| * |r| * |(m : ℝ)|) + |R| * (|r| * |(m : ℝ)|) := by
    field_simp
    ring
  rw [key]
  have h1 : -(a * r * m) ≤ |a| * |r| * |(m : ℝ)| := by
    rw [← abs_mul, ← abs_mul]
    exact neg_le_abs _
  have h2 : δ * (r ^ 2 * (m : ℝ) ^ 2 - 2 * (|a| * |r| * |(m : ℝ)|)) ≤ δ * (a + r * m) ^ 2 :=
    mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg a]) hδ.le
  have h3 : R * |a + r * m| ≤ |R| * (|a| + |r| * |(m : ℝ)|) :=
    (mul_le_mul_of_nonneg_right (le_abs_self R) (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans_eq (by rw [abs_mul])) (abs_nonneg R))
  nlinarith [h2, h3]

private theorem abs_prod_nonneg (s : Multiset (Fin g)) (v : Fin g → ℝ) : 0 ≤ (s.map fun j => |v j|).prod :=
  Multiset.prod_nonneg fun x hx => by
    obtain ⟨j, -, rfl⟩ := Multiset.mem_map.mp hx
    exact abs_nonneg _

private theorem abs_prod_le_exp (s : Multiset (Fin g)) (v : Fin g → ℝ) :
    (s.map fun j => |v j|).prod ≤ Real.exp (Multiset.card s * ∑ j, |v j|) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons i s ih =>
    have hi : |v i| ≤ Real.exp (∑ j, |v j|) :=
      (Finset.single_le_sum (fun j _ => abs_nonneg (v j)) (Finset.mem_univ i)).trans
        ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
    calc ((i ::ₘ s).map fun j => |v j|).prod = |v i| * (s.map fun j => |v j|).prod := by simp
      _ ≤ Real.exp (∑ j, |v j|) * Real.exp (Multiset.card s * ∑ j, |v j|) :=
        mul_le_mul hi ih (abs_prod_nonneg s v) (Real.exp_pos _).le
      _ = Real.exp (Multiset.card (i ::ₘ s) * ∑ j, |v j|) := by
        rw [← Real.exp_add, Multiset.card_cons]
        push_cast
        ring_nf

theorem summable_poly_gaussian (s : Multiset (Fin g)) {δ r : ℝ} (hδ : 0 < δ) (hr : r ≠ 0) (R : ℝ)
    (a : Fin g → ℝ) :
    Summable fun n : Fin g → ℤ => (s.map fun j => |a j + r * n j|).prod *
      Real.exp (-δ * ∑ j, (a j + r * n j) ^ 2 + R * ∑ j, |a j + r * n j|) := by
  refine (summable_pi_prod_of_nonneg (fun j m => (Real.exp_pos _).le)
    fun j => summable_exp_quadratic_linear (a j) hδ hr (R + Multiset.card s)).of_nonneg_of_le
      (fun n => mul_nonneg (abs_prod_nonneg s _) (Real.exp_pos _).le) fun n => ?_
  calc _ ≤ Real.exp (Multiset.card s * ∑ j, |a j + r * n j|) *
        Real.exp (-δ * ∑ j, (a j + r * n j) ^ 2 + R * ∑ j, |a j + r * n j|) :=
        mul_le_mul_of_nonneg_right (abs_prod_le_exp s _) (Real.exp_pos _).le
    _ = ∏ j, Real.exp (-δ * (a j + r * n j) ^ 2 + (R + Multiset.card s) * |a j + r * n j|) := by
      rw [← Real.exp_add, ← Real.exp_sum]
      congr 1
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      ring

private theorem norm_multisetMonomial (s : Multiset (Fin g)) (u : Fin g → ℝ) :
    ‖multisetMonomial s u‖ = (s.map fun j => |u j|).prod := by
  induction s using Multiset.induction_on with
  | empty => simp [multisetMonomial]
  | cons i s ih =>
    simp only [multisetMonomial, Multiset.map_cons, Multiset.prod_cons, norm_mul, Complex.norm_real,
      Real.norm_eq_abs] at ih ⊢
    rw [ih]

private theorem summable_norm_weighted_scaled (s : Multiset (Fin g)) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ)
    (a : Fin g → ℝ) {r : ℝ} (hr : r ≠ 0) (z : Fin g → ℂ) :
    Summable fun n : Fin g → ℤ =>
      ‖multisetMonomial s (fun j => a j + r * n j) * thetaExpTerm τ z fun j => a j + r * n j‖ := by
  obtain ⟨δ, hδ, hY⟩ := hτ.exists_coercive_bound
  set W := ∑ j, |(z j).im|
  refine (summable_poly_gaussian s (mul_pos Real.pi_pos hδ) hr (2 * Real.pi * W) a).of_nonneg_of_le
    (fun n => norm_nonneg _) fun n => ?_
  set v : Fin g → ℝ := fun j => a j + r * n j
  rw [norm_mul, norm_multisetMonomial, norm_thetaTerm]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_prod_nonneg s v)
  have h1 : -(v ⬝ᵥ fun j => (z j).im) ≤ W * ∑ j, |v j| := by
    calc -(v ⬝ᵥ fun j => (z j).im) ≤ |∑ j, v j * (z j).im| := neg_le_abs _
      _ ≤ ∑ j, |v j * (z j).im| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, W * |v j| := Finset.sum_le_sum fun j _ => by
          rw [abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right
            (Finset.single_le_sum (fun k _ => abs_nonneg (z k).im) (Finset.mem_univ j)) (abs_nonneg _)
      _ = W * ∑ j, |v j| := (Finset.mul_sum _ _ _).symm
  have h2 := mul_le_mul_of_nonneg_left (hY v) Real.pi_pos.le
  have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
  nlinarith [h2, h3]

theorem summable_norm_weighted_term (s : Multiset (Fin g)) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ)
    (a : Fin g → ℝ) (z : Fin g → ℂ) :
    Summable fun n : Fin g → ℤ =>
      ‖multisetMonomial s (fun j => n j + a j) * thetaExpTerm τ z fun j => n j + a j‖ := by
  refine (summable_norm_weighted_scaled s hτ a one_ne_zero z).congr fun n => ?_
  have : (fun j => a j + 1 * (n j : ℝ)) = fun j => (n j : ℝ) + a j := funext fun j => by ring
  rw [this]

theorem summable_norm_weighted_mul (s : Multiset (Fin g)) {M : ℕ} (hM : 0 < M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : sourceSiegel τ) (u : Fin g → ℝ) (z : Fin g → ℂ) :
    Summable fun k : Fin g → ℤ =>
      ‖multisetMonomial s (fun j => u j + M * k j) * thetaExpTerm τ z fun j => u j + M * k j‖ :=
  summable_norm_weighted_scaled s hτ u (Nat.cast_ne_zero.mpr hM.ne') z

end ArithmeticCore.AbelianHeights2
