/- Reading edition
Embeds a sheared natural grid in the sector and combines sparsity with eventual polynomial
sections and grid avoidance to exclude packing polynomials of degree above two.
-/

module
public import P.Arithmetic.S.SectorPackingReductionFramework

@[expose] public section

namespace ArithmeticCore.Deduction2.sourceSectorPacking
open ArithmeticCore.Deduction2.BinaryValues2

private theorem sheared_grid_mem_slope_sector {α : ℝ} (hα : 0 < α) {k : ℕ} (hk : 1 ≤ (k : ℝ) * α) (x y : ℕ) :
    (((((x : ℤ) + k * y : ℤ) : ℚ)), (((y : ℤ) : ℚ))) ∈ slopeSector α := by
  refine ⟨by positivity, ?_⟩
  push_cast
  have hx : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have hy : (0 : ℝ) ≤ y := Nat.cast_nonneg y
  nlinarith [mul_nonneg hα.le hx, mul_le_mul_of_nonneg_right hk hy]

theorem packing_degree_le_two_of_sections : PackingDegreeUpperReduction := by
  intro hExistsPair proof_of_aux_hypothesis hDecompose3 f α hP
  by_contra hdeg
  have h3 : 3 ≤ f.totalDegree := by omega
  have hα : 0 < α := hP.1
  have hinj := hP.2.injOn
  obtain ⟨L, n₀, hL⟩ := hDecompose3 f α hP (proof_of_aux_hypothesis f α hP h3)
  obtain ⟨k, hk⟩ := exists_nat_ge (1 / α)
  have hAlphaSpec5 : 1 ≤ (k : ℝ) * α := (div_le_iff₀ hα).1 hk
  choose g hEq3 hgEq using fun m : ℕ => hP.2.surjOn (Set.mem_range_self m)
  classical
  obtain ⟨x, y, hxy⟩ := hExistsPair
    (L.image (fun l => (l.1 - Polynomial.C (k : ℚ) * l.2, l.2)) ∪
      (Finset.range n₀).image fun m =>
        (Polynomial.C (((g m).1 : ℚ) - k * (g m).2), Polynomial.C ((g m).2 : ℚ)))
  have hpAux : ((x : ℤ) + k * y, (y : ℤ)) ∈ {z : ℤ × ℤ | ((z.1 : ℚ), (z.2 : ℚ)) ∈ slopeSector α} :=
    sheared_grid_mem_slope_sector hα hAlphaSpec5 x y
  obtain ⟨n, hn⟩ := hP.2.mapsTo hpAux
  by_cases hlt : n < n₀
  · have hg : g n = ((x : ℤ) + k * y, (y : ℤ)) :=
      hinj (hEq3 n) hpAux (by rw [hgEq n, hn])
    refine hxy _ (Finset.mem_union_right _ (Finset.mem_image.2
      ⟨n, Finset.mem_range.2 hlt, rfl⟩)) 0 ?_
    simp only [Polynomial.eval_C, hg]
    push_cast
    ring_nf
  · obtain ⟨l, hl, z, hz, hVal2, hLogNonneg2⟩ := hL n (not_lt.1 hlt)
    have hFAux6 : z = ((x : ℤ) + k * y, (y : ℤ)) := hinj hz hpAux (by rw [hVal2, hn])
    subst hFAux6
    simp only [Prod.mk.injEq] at hLogNonneg2
    refine hxy _ (Finset.mem_union_left _ (Finset.mem_image.2 ⟨l, hl, rfl⟩)) n ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, hLogNonneg2.1, hLogNonneg2.2]
    push_cast
    ring_nf

end ArithmeticCore.Deduction2.sourceSectorPacking
