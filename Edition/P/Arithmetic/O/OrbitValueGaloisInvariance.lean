/- Reading edition
Derives a weighted orbit sum eigenidentity and uses it to prove that compatible
automorphisms fix orbit values satisfying the index condition.
-/

module
public import P.Arithmetic.H.HeightDescentFramework

@[expose] public section

namespace ArithmeticCore.UniformSelection.PolyNorms

theorem perm_pow_factorial_eq_one2 {d : ℕ} (π : Equiv.Perm (Fin d)) : π ^ d.factorial = 1 := by
  have h := pow_card_eq_one (G := Equiv.Perm (Fin d)) (x := π)
  rwa [Fintype.card_perm, Fintype.card_fin] at h

theorem aut_coordinate_transform {L : Type} [Field L] [NumberField L] (γ : L ≃ₐ[ℚ] L) (c : Fin 3) (z : L) :
    γ (coordinateTransform2 c z) = coordinateTransform2 c (γ z) := by
  fin_cases c <;> simp [coordinateTransform2, map_sub, map_one, map_inv₀]

theorem weighted_orbit_sum_eigenidentity {L : Type} [Field L] [NumberField L] {d : ℕ} (ζ : L) (x : Fin d → L)
    (γ : L ≃ₐ[ℚ] L) (π : Equiv.Perm (Fin d)) (c : Fin 3) (i₀ : Fin d) (k : ℕ)
    (hζ : IsPrimitiveRoot ζ d.factorial) (hγ : RealizesPermutation ζ x γ π) :
    ζ ^ k * γ (∑ j ∈ Finset.range d.factorial, ζ ^ (j * k) * coordinateTransform2 c (x ((π ^ j) i₀))) =
      ∑ j ∈ Finset.range d.factorial, ζ ^ (j * k) * coordinateTransform2 c (x ((π ^ j) i₀)) := by
  set f : ℕ → L := fun j => ζ ^ (j * k) * coordinateTransform2 c (x ((π ^ j) i₀)) with hf
  have hp : ∀ j : ℕ, (π ^ (j + 1)) i₀ = π ((π ^ j) i₀) := fun j => by
    rw [pow_succ', Equiv.Perm.mul_apply]
  have hCycle : ∀ j, ζ ^ k * γ (f j) = f (j + 1) := by
    intro j
    simp only [hf, map_mul, map_pow, hγ.1, aut_coordinate_transform, hγ.2, hp]
    ring
  have hfN : f d.factorial = f 0 := by
    simp only [hf, perm_pow_factorial_eq_one2, pow_mul, hζ.pow_eq_one, one_pow, zero_mul, pow_zero,
      Equiv.Perm.one_apply]
  have h1 := Finset.sum_range_succ' f d.factorial
  have h2 := Finset.sum_range_succ f d.factorial
  calc ζ ^ k * γ (∑ j ∈ Finset.range d.factorial, f j)
      = ∑ j ∈ Finset.range d.factorial, ζ ^ k * γ (f j) := by rw [map_sum, Finset.mul_sum]
    _ = ∑ j ∈ Finset.range d.factorial, f (j + 1) := Finset.sum_congr rfl fun j _ => hCycle j
    _ = ∑ j ∈ Finset.range d.factorial, f j := by linear_combination -h1 + h2 + hfN

theorem orbit_value_invariance : OrbitValueInvariance := by
  intro L _ _ d ζ x γ b hζ hPointwise2 hγ
  have hsum := weighted_orbit_sum_eigenidentity ζ x γ b.perm b.coord b.start (b.permIndex2 : ℕ) hζ hγ
  have hb : b.base_proof ζ x = (∑ j ∈ Finset.range d.factorial,
      ζ ^ (j * (b.permIndex2 : ℕ)) * coordinateTransform2 b.coord (x ((b.perm ^ j) b.start))) +
      (if b.shift then 1 else 0) := rfl
  cases hs : b.shift
  · simp only [OrbitIndex.val, hb, hs, Bool.false_eq_true, if_false, add_zero, map_pow]
    conv_rhs => rw [← hsum, mul_pow, ← pow_mul, mul_comm (b.permIndex2 : ℕ), pow_mul, hζ.pow_eq_one, one_pow,
      one_mul]
  · have hk : (b.permIndex2 : ℕ) = 0 := hPointwise2 hs
    rw [hk, pow_zero, one_mul] at hsum
    simp only [OrbitIndex.val, hb, hs, if_true, map_pow, map_add, map_one, hk, hsum]
end ArithmeticCore.UniformSelection.PolyNorms
