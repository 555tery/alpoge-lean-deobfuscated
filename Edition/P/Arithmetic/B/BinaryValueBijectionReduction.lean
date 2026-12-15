/- Reading edition
Shows that power-saving counts survive negation and combines counting estimates with
structural obstructions in an argument using injectivity and surjectivity.
-/

module
public import P.Arithmetic.P.PolynomialValueSetsOnIntegerLattice

@[expose] public section

namespace ArithmeticCore.Deduction2.BinaryValues2

namespace BijectionReduction

theorem val_neg2 (f : BinaryPolynomial2) (z : ℤ × ℤ) : val (-f) z = -val f z := by
  simp [val, ev]

theorem power_saving_neg {f : BinaryPolynomial2} {S : Set (ℚ × ℚ)} (h : HasPowerSavingCount f S) : HasPowerSavingCount (-f) S := by
  obtain ⟨H, δ, C, hH, hδ, hb⟩ := h
  refine ⟨H, δ, C, hH, hδ, fun N hN T hT => hb N hN T fun z hz => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hT z hz
  exact ⟨h1, h2, by simpa [val_neg2] using h3⟩

end BijectionReduction

open BijectionReduction in
theorem assemble_bijection_obstructions : IntegerBijectionAssembly := by
  intro hW hCAux7 hConeValue hData8 hQCAux hTLe4 hStep12 f hf
  obtain ⟨hmaps, hinj, hsurj⟩ := hf
  have hInj : Function.Injective (val f) := fun a b h => hinj (Set.mem_univ a) (Set.mem_univ b) h
  have hpre : ∀ m : ℤ, ∃ z, val f z = m := fun m => by
    obtain ⟨z, -, hz⟩ := hsurj ⟨m, rfl⟩
    exact ⟨z, hz⟩
  rcases hW f with hS | hL | hT | ⟨hQ, -⟩
  · obtain ⟨L, n₀, hL⟩ := hCAux7 f Set.univ (Or.inr rfl) hS fun n => by
      obtain ⟨z, hz⟩ := hpre n
      exact ⟨z, Set.mem_univ _, by simpa using hz⟩
    obtain ⟨L', n₁, hL'⟩ := hCAux7 (-f) Set.univ (Or.inr rfl) (power_saving_neg hS) fun n => by
      obtain ⟨z, hz⟩ := hpre (-n)
      exact ⟨z, Set.mem_univ _, by simp [val_neg2, hz]⟩
    choose pt hPoint4 using hpre
    obtain ⟨x, y, hxy⟩ := hConeValue (L ∪ L' ∪ (Finset.Ioo (-(n₁ : ℤ)) n₀).image
      fun m => (Polynomial.C ((pt m).1 : ℚ), Polynomial.C ((pt m).2 : ℚ)))
    obtain ⟨m, hm⟩ := hmaps (Set.mem_univ ((x : ℤ), (y : ℤ)))
    by_cases h0 : (n₀ : ℤ) ≤ m
    · obtain ⟨l, hl, z, -, hz, hLogNonneg2⟩ := hL m.toNat (by omega)
      have e : ((m.toNat : ℕ) : ℚ) = m := by
        rw [show ((m.toNat : ℕ) : ℚ) = ((m.toNat : ℤ) : ℚ) by norm_cast,
          Int.toNat_of_nonneg (by omega)]
      have hFirstMoment : z = ((x : ℤ), (y : ℤ)) := hInj (by linarith)
      subst hFirstMoment
      exact hxy l (by simp [hl]) _ (by simpa using hLogNonneg2)
    by_cases h1 : m ≤ -(n₁ : ℤ)
    · obtain ⟨l, hl, z, -, hz, hLogNonneg2⟩ := hL' (-m).toNat (by omega)
      have e : (((-m).toNat : ℕ) : ℚ) = -m := by
        rw [show (((-m).toNat : ℕ) : ℚ) = (((-m).toNat : ℤ) : ℚ) by norm_cast,
          Int.toNat_of_nonneg (by omega)]
        push_cast
        ring
      rw [val_neg2] at hz
      have hFirstMoment : z = ((x : ℤ), (y : ℤ)) := hInj (by linarith)
      subst hFirstMoment
      exact hxy l (by simp [hl]) _ (by simpa using hLogNonneg2)
    · have hp : pt m = ((x : ℤ), (y : ℤ)) := hInj (by rw [hPoint4, hm])
      refine hxy _ (Finset.mem_union_right _
        (Finset.mem_image.2 ⟨m, Finset.mem_Ioo.2 ⟨by omega, by omega⟩, rfl⟩)) 0 ?_
      simp [hp]
  · exact hData8 f Set.univ hL fun a _ b _ h => hInj h
  · obtain ⟨n, hn⟩ := hStep12 f (hTLe4 f hT)
    obtain ⟨z, hz⟩ := hpre n
    exact hn ⟨z, by simpa using hz⟩
  · exact hQCAux f hQ hInj

end ArithmeticCore.Deduction2.BinaryValues2
