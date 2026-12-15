/- Reading edition
Shows that ratios of coordinates interleaved with a primitive element generate over ℚ the
same chart algebra as the original ratios generate over the number field.
-/

module
public import P.Vojta.A.ArithmeticHeightReductionStatements

@[expose] public section

namespace ArithmeticCore.V.SchemeSetting2

open NumberField SmoothProjModel

variable {k : Type} [Field k] [NumberField k]

private theorem theta_coord_ratio_eq (V : SmoothProjModel k) (θ : 𝓞 k) (hθ : θ ≠ 0)
    (i j : Fin (2 * V.M + 1 + 1)) (a b : Fin (V.M + 1)) (ha : (i : ℕ) / 2 = a)
    (hb : (j : ℕ) / 2 = b) :
    V.thetaInterleavedCoords θ i / V.thetaInterleavedCoords θ j =
      algebraMap k V.K ((θ : k) ^ ((i : ℕ) % 2) / (θ : k) ^ ((j : ℕ) % 2)) *
        (V.coord a / V.coord b) := by
  have hThetaNe2 : (θ : k) ≠ 0 := by exact_mod_cast hθ
  have hc : algebraMap k V.K (θ : k) ≠ 0 := (map_ne_zero _).2 hThetaNe2
  have ha' : (⟨(i : ℕ) / 2, by have := i.isLt; omega⟩ : Fin (V.M + 1)) = a := Fin.ext ha
  have hb' : (⟨(j : ℕ) / 2, by have := j.isLt; omega⟩ : Fin (V.M + 1)) = b := Fin.ext hb
  have h0 := V.coordNeZero 0
  have ha0 := V.coordNeZero a
  have hNonneg6 := V.coordNeZero b
  simp only [thetaInterleavedCoords, interleaveWithTheta, ha', hb', map_div₀, map_pow]
  field_simp

private theorem adjoin_inv_eq_top {α : k} (h : IntermediateField.adjoin ℚ {α} = ⊤) :
    IntermediateField.adjoin ℚ {α⁻¹} = ⊤ := by
  refine eq_top_iff.2 (h ▸ ?_)
  rw [IntermediateField.adjoin_simple_le_iff]
  simpa using IntermediateField.inv_mem _ (IntermediateField.mem_adjoin_simple_self ℚ α⁻¹)

private theorem base_mem_of_primitive_element_mem2 (V : SmoothProjModel k)
    {R : Subalgebra ℚ V.K} {α : k} (h : IntermediateField.adjoin ℚ {α} = ⊤)
    (hα : algebraMap k V.K α ∈ R) (r : k) : algebraMap k V.K r ∈ R := by
  have hint : IsIntegral ℚ α := Algebra.IsIntegral.isIntegral α
  have h2 : Algebra.adjoin ℚ {α} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic, h,
      IntermediateField.top_toSubalgebra]
  have hr : r ∈ Algebra.adjoin ℚ {α} := h2 ▸ Algebra.mem_top
  induction hr using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    exact hx ▸ hα
  | algebraMap q =>
    rw [eq_ratCast (algebraMap ℚ k), map_ratCast, ← eq_ratCast (algebraMap ℚ V.K)]
    exact R.algebraMap_mem q
  | add x y _ _ hx hy => simpa using R.add_mem hx hy
  | mul x y _ _ hx hy => simpa using R.mul_mem hx hy

theorem theta_chart_adjoin_eq : ThetaChartAdjoinEq := by
  intro k _ _ V θ hθ hgen j
  have hThetaNe2 : (θ : k) ≠ 0 := by exact_mod_cast hθ
  have hj := j.isLt
  set b : Fin (V.M + 1) := ⟨j / 2, by omega⟩ with hbDef
  apply Set.Subset.antisymm
  · intro x hx
    rw [SetLike.mem_coe] at hx ⊢
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      have hi := i.isLt
      change V.thetaInterleavedCoords θ i / V.thetaInterleavedCoords θ j ∈ _
      rw [theta_coord_ratio_eq V θ hθ i j ⟨i / 2, by omega⟩ b rfl rfl]
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
        (Algebra.subset_adjoin ⟨_, rfl⟩)
    | algebraMap q =>
      rw [eq_ratCast (algebraMap ℚ V.K), ← map_ratCast (algebraMap k V.K)]
      exact Subalgebra.algebraMap_mem _ _
    | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
    | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy
  · set R := Algebra.adjoin ℚ (Set.range fun i => V.thetaInterleavedCoords θ i / V.thetaInterleavedCoords θ j)
    have hmem : ∀ i, V.thetaInterleavedCoords θ i / V.thetaInterleavedCoords θ j ∈ R := fun i => Algebra.subset_adjoin ⟨i, rfl⟩
    have hconst : ∀ r : k, algebraMap k V.K r ∈ R := by
      have h0 := hmem ⟨2 * (j / 2) + (1 - j % 2), by omega⟩
      rw [theta_coord_ratio_eq V θ hθ _ j b b (by simp [hbDef]; omega) rfl,
        div_self (V.coordNeZero b), mul_one] at h0
      have hExp : (2 * ((j : ℕ) / 2) + (1 - (j : ℕ) % 2)) % 2 = 1 - (j : ℕ) % 2 := by omega
      simp only [hExp] at h0
      rcases Nat.mod_two_eq_zero_or_one j with he | he
      · simp only [he, Nat.sub_zero, pow_one, pow_zero, div_one] at h0
        exact base_mem_of_primitive_element_mem2 V hgen h0
      · simp only [he, Nat.sub_self, pow_one, pow_zero, one_div] at h0
        exact base_mem_of_primitive_element_mem2 V (adjoin_inv_eq_top hgen) h0
    intro x hx
    rw [SetLike.mem_coe] at hx ⊢
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      have ha := a.isLt
      have h0 := hmem ⟨2 * a + j % 2, by omega⟩
      have h1 : (2 * (a : ℕ) + (j : ℕ) % 2) % 2 = (j : ℕ) % 2 := by omega
      rw [theta_coord_ratio_eq V θ hθ _ j a b (by simp; omega) rfl] at h0
      simpa only [h1, div_self (pow_ne_zero _ hThetaNe2), map_one, one_mul] using h0
    | algebraMap r => exact hconst r
    | add x y _ _ hx hy => exact R.add_mem hx hy
    | mul x y _ _ hx hy => exact R.mul_mem hx hy

end ArithmeticCore.V.SchemeSetting2
