/- Reading edition
Identifies integer points of the closed nonnegative rational quadrant with pairs of
naturals, then argues by contradiction that a polynomial bijection ℕ² → ℕ cannot have
total degree at least three.
-/

module
public import P.Arithmetic.P.PolynomialValueSetsOnIntegerLattice

@[expose] public section

namespace ArithmeticCore.Deduction2.BinaryValues2

namespace DegreeBound

theorem exists_nat_of_mem_quadrant {z : ℤ × ℤ} (h : ((z.1 : ℚ), (z.2 : ℚ)) ∈ firstQuadrant) :
    ∃ x y : ℕ, z = ((x : ℤ), (y : ℤ)) := by
  have hqLower : (0 : ℚ) ≤ z.1 := h.1
  have hTwoLe7 : (0 : ℚ) ≤ z.2 := h.2
  have h1 : 0 ≤ z.1 := by exact_mod_cast hqLower
  have h2 : 0 ≤ z.2 := by exact_mod_cast hTwoLe7
  exact ⟨z.1.toNat, z.2.toNat, Prod.ext (by simp [h1]) (by simp [h2])⟩

theorem nat_pair_mem_quadrant (x y : ℕ) : ((((x : ℤ) : ℚ)), (((y : ℤ) : ℚ))) ∈ firstQuadrant := by
  simp [firstQuadrant]

end DegreeBound

open DegreeBound in
theorem total_degree_le_two_of_bijection : PairingDegreeAssembly := by
  intro hQuantitative hDecompose3 hExistsPair hScaleAux30 hScaleCond hFewOpt f ⟨e, he⟩
  by_contra hdeg
  have h3 : 3 ≤ f.totalDegree := by omega
  have hinj : Set.InjOn (val f) {z : ℤ × ℤ | ((z.1 : ℚ), (z.2 : ℚ)) ∈ firstQuadrant} := by
    intro z hz w hw hzw
    obtain ⟨x, y, rfl⟩ := exists_nat_of_mem_quadrant hz
    obtain ⟨x', y', rfl⟩ := exists_nat_of_mem_quadrant hw
    rw [he, he] at hzw
    have hxy : (x, y) = (x', y') := e.injective (by exact_mod_cast hzw)
    simp only [Prod.mk.injEq] at hxy
    rw [hxy.1, hxy.2]
  have hsurj : ∀ n : ℕ, val f (((e.symm n).1 : ℤ), ((e.symm n).2 : ℤ)) = n := by
    intro n
    rw [he]
    simp
  rcases hQuantitative f h3 with hS | hL | hT | ⟨-, hB⟩
  · obtain ⟨L, n₀, hL⟩ := hDecompose3 f firstQuadrant (Or.inl rfl) hS fun n =>
      ⟨_, nat_pair_mem_quadrant _ _, hsurj n⟩
    classical
    obtain ⟨x, y, hxy⟩ := hExistsPair (L ∪ (Finset.range n₀).image fun n =>
      (Polynomial.C ((e.symm n).1 : ℚ), Polynomial.C ((e.symm n).2 : ℚ)))
    by_cases hn : e (x, y) < n₀
    · refine hxy _ (Finset.mem_union_right _ (Finset.mem_image.2
        ⟨e (x, y), Finset.mem_range.2 hn, rfl⟩)) 0 ?_
      simp
    · obtain ⟨l, hl, z, hz, hVal2, hLogNonneg2⟩ := hL _ (not_lt.1 hn)
      obtain ⟨x', y', rfl⟩ := exists_nat_of_mem_quadrant hz
      rw [he] at hVal2
      have hxy' : (x', y') = (x, y) := e.injective (by exact_mod_cast hVal2)
      simp only [Prod.mk.injEq] at hxy'
      obtain ⟨rfl, rfl⟩ := hxy'
      exact hxy l (Finset.mem_union_left _ hl) _ (by simpa using hLogNonneg2)
  · exact hScaleAux30 f firstQuadrant hL hinj
  · obtain ⟨n, hn⟩ := hFewOpt f (hScaleCond f hT)
    exact hn ⟨_, hsurj n⟩
  · refine hB ⟨1, 0, one_pos, fun z hz _ _ => ?_⟩
    obtain ⟨x, y, rfl⟩ := exists_nat_of_mem_quadrant hz
    rw [he]
    exact_mod_cast Nat.zero_le _

end ArithmeticCore.Deduction2.BinaryValues2
