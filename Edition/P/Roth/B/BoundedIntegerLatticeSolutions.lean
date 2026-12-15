/- Reading edition
If a rational linear system admits scaled integer solutions with bounded entries, then
right sides divisible by the scale have bounded integer solutions. Combines this with an
annihilator construction for the lattice bound.
-/

module
public import P.Roth.E.ExponentialZeroSetsAndPrimePowerSystems

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2

private theorem integer_solution_of_divisible_rhs {L D H : ℕ} {C' : Fin L → Fin D → ℤ} {M : ℤ}
    (hMBound : M ≠ 0)
    (hM : ∀ (v : Fin L → ℤ) (V : ℕ), (∀ r, |v r| ≤ V) →
        (∃ t : Fin D → ℚ, ∀ r, (v r : ℚ) = ∑ d, (C' r d : ℚ) * t d) →
          ∃ y : Fin D → ℤ, (∀ r, ∑ d, C' r d * y d = M * v r) ∧
            ∀ d, |y d| ≤ L * minorDeterminantBound L H * V)
    (u : Fin L → ℤ) (V : ℕ) (hu : ∀ r, |u r| ≤ V) (hdvd : ∀ r, M ∣ u r)
    (t : Fin D → ℚ) (ht : ∀ r, (u r : ℚ) = ∑ d, (C' r d : ℚ) * t d) :
    ∃ y : Fin D → ℤ, (∀ r, ∑ d, C' r d * y d = u r) ∧
      ∀ d, |y d| ≤ L * minorDeterminantBound L H * V := by
  obtain ⟨v, huv⟩ : ∃ v : Fin L → ℤ, ∀ r, u r = M * v r :=
    ⟨fun r => u r / M, fun r => (Int.mul_ediv_cancel' (hdvd r)).symm⟩
  have hvV : ∀ r, |v r| ≤ V := by
    intro r
    refine le_trans ?_ (hu r)
    rw [huv r, abs_mul]
    exact le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs hMBound)
  have hMq : (M : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hMBound
  have hvt : ∃ s : Fin D → ℚ, ∀ r, (v r : ℚ) = ∑ d, (C' r d : ℚ) * s d := by
    refine ⟨fun d => t d / M, fun r => ?_⟩
    have h := ht r
    rw [huv r, Int.cast_mul] at h
    calc (v r : ℚ) = (M : ℚ) * v r / M := (mul_div_cancel_left₀ _ hMq).symm
      _ = (∑ d, (C' r d : ℚ) * t d) / M := by rw [h]
      _ = ∑ d, (C' r d : ℚ) * (t d / M) := by
        rw [Finset.sum_div]
        simp_rw [mul_div_assoc]
  obtain ⟨y, hy, hyb⟩ := hM v V hvV hvt
  exact ⟨y, fun r => by rw [hy r, ← huv r], hyb⟩

theorem bounded_integer_lattice_solution : IntegerImageOfRationalImageBounds := by
  intro hMainBound2 hCF L D H C' hC
  obtain ⟨M, hMBound, hMFBound, hM⟩ := hMainBound2 L D H C' hC
  obtain ⟨f, hFSpec, hf⟩ := hCF L D H C' hC
  refine ⟨M, f, hMBound, hMFBound, hFSpec, fun w => ⟨?_, ?_⟩, fun w W hw hz => ?_⟩
  · rintro ⟨z, hz⟩
    refine ⟨(hf w).mpr ⟨fun d => (z d : ℚ), fun r => ?_⟩, z, fun r => by simp [hz r]⟩
    rw [← hz r]
    push_cast
    rfl
  · rintro ⟨hEvalEq6, z₀, hz₀⟩
    obtain ⟨t, ht⟩ := (hf w).mp hEvalEq6
    obtain ⟨u, hu⟩ : ∃ u : Fin L → ℤ, ∀ r, u r = w r - ∑ d, C' r d * z₀ d := ⟨_, fun _ => rfl⟩
    have huV : ∀ r, |u r| ≤ ((∑ r, (u r).natAbs : ℕ) : ℤ) := fun r => by
      rw [← Int.natCast_natAbs]
      exact_mod_cast Finset.single_le_sum (f := fun r => (u r).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
    have hut : ∀ r, (u r : ℚ) = ∑ d, (C' r d : ℚ) * (t d - z₀ d) := fun r => by
      rw [hu r]
      push_cast
      rw [ht r, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun d _ => by ring
    obtain ⟨y, hy, -⟩ := integer_solution_of_divisible_rhs hMBound hM u _ huV
      (fun r => by rw [hu r]; exact hz₀ r) _ hut
    refine ⟨z₀ + y, fun r => ?_⟩
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hy r, hu r]
    ring
  · obtain ⟨z, hz⟩ := hz
    obtain ⟨z₀, k, hSizeBound18, hz₀⟩ : ∃ z₀ k : Fin D → ℤ, (∀ d, z d = z₀ d + M * k d) ∧
        ∀ d, |z₀ d| ≤ minorDeterminantBound L H :=
      ⟨fun d => z d % M, fun d => z d / M, fun d => by simp only [Int.emod_def]; ring, fun d => by
        rw [abs_of_nonneg (Int.emod_nonneg _ hMBound)]
        exact ((Int.emod_lt_abs _ hMBound).trans_le hMFBound).le⟩
    obtain ⟨u, hu⟩ : ∃ u : Fin L → ℤ, ∀ r, u r = w r - ∑ d, C' r d * z₀ d := ⟨_, fun _ => rfl⟩
    have hUBound13 : ∀ r, u r = M * ∑ d, C' r d * k d := fun r => by
      rw [hu r, ← hz r, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [hSizeBound18 d]
      ring
    have hut : ∀ r, (u r : ℚ) = ∑ d, (C' r d : ℚ) * ((M : ℚ) * k d) := fun r => by
      rw [hUBound13 r]
      push_cast
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ => by ring
    have huV : ∀ r, |u r| ≤ ((W + D * (H + 1) * minorDeterminantBound L H : ℕ) : ℤ) := fun r => by
      have hs : |∑ d, C' r d * z₀ d| ≤ ∑ _d : Fin D, ((H : ℤ) + 1) * minorDeterminantBound L H := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => ?_)
        rw [abs_mul]
        exact mul_le_mul ((hC r d).trans (by linarith)) (hz₀ d) (abs_nonneg _) (by positivity)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
      have hw' := hw r
      have hsub : |u r| ≤ |w r| + |∑ d, C' r d * z₀ d| := by
        rw [hu r]
        exact abs_sub _ _
      push_cast
      nlinarith
    obtain ⟨y, hy, hyb⟩ := integer_solution_of_divisible_rhs hMBound hM u _ huV
      (fun r => by rw [hUBound13 r]; exact dvd_mul_right M _) _ hut
    refine ⟨z₀ + y, fun r => ?_, fun d => ?_⟩
    · simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hy r, hu r]
      ring
    · have hy' := hyb d
      push_cast at hy'
      exact (abs_add_le _ _).trans (add_le_add (hz₀ d) hy')

end ArithmeticCore.Roth2.Subspace2
