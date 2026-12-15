/- Reading edition
Constructs homogeneous logarithmic form coefficients for torus extension coordinates,
identifies the required boundary indices and computes their evaluation away from the
distinguished diagonal charts.
-/

module
public import P.Consequences.T.TorusExtensionCoordinateSupport
public import P.Consequences.L.LogValueCoefficientIdentities

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open Module MvPolynomial
variable {k : Type} [Field k] {r t : ℕ}

namespace TorusExtension

open Classical in
def coordDependencies (r t : ℕ) (c : Fin (ambientDimension r t + 1)) : Finset (Fin (ambientDimension r t + 1)) :=
  if ((index r t c).2.1 = (index r t c).1 ∧ (index r t c).2.2 = none) then ∅ else
    insert (coord2 r t (index r t c).2.1 (index r t c).2.1 none)
      (Finset.univ.image fun j => coord2 r t (index r t c).2.1 (index r t c).2.1 (some (j, true)))

theorem boundary_eq_empty_iff (c : Fin (ambientDimension r t + 1)) :
    coordDependencies r t c = ∅ ↔ ((index r t c).2.1 = (index r t c).1 ∧ (index r t c).2.2 = none) := by
  unfold coordDependencies
  split_ifs with h
  · simp [h]
  · simp [h]

theorem boundary_mem_cases {c n : Fin (ambientDimension r t + 1)} (h : n ∈ coordDependencies r t c) :
    n = coord2 r t (index r t c).2.1 (index r t c).2.1 none ∨
      ∃ j, n = coord2 r t (index r t c).2.1 (index r t c).2.1 (some (j, true)) := by
  unfold coordDependencies at h
  split_ifs at h
  · simp at h
  · simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at h
    rcases h with h | ⟨j, rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨j, rfl⟩

theorem base_coord_mem_boundary {c : Fin (ambientDimension r t + 1)} (hc : ¬ ((index r t c).2.1 = (index r t c).1 ∧
    (index r t c).2.2 = none)) :
    coord2 r t (index r t c).2.1 (index r t c).2.1 none ∈ coordDependencies r t c := by
  simp [coordDependencies, hc]

theorem torus_coord_mem_boundary {c : Fin (ambientDimension r t + 1)} (hc : ¬ ((index r t c).2.1 = (index r t c).1 ∧
    (index r t c).2.2 = none)) (j : Fin t) :
    coord2 r t (index r t c).2.1 (index r t c).2.1 (some (j, true)) ∈ coordDependencies r t c := by
  simp [coordDependencies, hc]

theorem row_coord_eq_of_mem_boundary {c : Fin (ambientDimension r t + 1)} (m : Fin (r + 1))
    (h : coord2 r t (index r t c).1 m (index r t c).2.2 ∈ coordDependencies r t c) :
    coord2 r t (index r t c).1 m (index r t c).2.2 = c := by
  have hc : ¬ ((index r t c).2.1 = (index r t c).1 ∧ (index r t c).2.2 = none) := fun hc => by simp [(boundary_eq_empty_iff c).2 hc] at h
  rcases boundary_mem_cases h with h' | ⟨j, h'⟩
  · obtain ⟨h1, h2, h3⟩ := coord_inj h'
    exact absurd ⟨by rw [h1], h3⟩ hc
  · obtain ⟨h1, h2, -⟩ := coord_inj h'
    rw [h2]
    exact (index r t).symm_apply_apply c

def extensionFormCoeffs (c : Fin (ambientDimension r t + 1)) (d : ℕ) (Q : Fin (r + 1) → MvPolynomial (Fin (ambientDimension r t + 1)) k)
    (κ : Fin t → k) : Fin (ambientDimension r t + 1) → MvPolynomial (Fin (ambientDimension r t + 1)) k :=
  ∑ m, Pi.single (coord2 r t (index r t c).1 m (index r t c).2.2) (Q m * X c) -
    Pi.single c (∑ m, Q m * X (coord2 r t (index r t c).1 m (index r t c).2.2)) +
    ∑ j, Pi.single (coord2 r t (index r t c).2.1 (index r t c).2.1 (some (j, true))) (C (κ j) * X c ^ (d + 1)) -
    Pi.single (coord2 r t (index r t c).2.1 (index r t c).2.1 none) (C (∑ j, κ j) * X c ^ (d + 1))

theorem extension_form_coeffs_homogeneous (c : Fin (ambientDimension r t + 1)) (d : ℕ)
    {Q : Fin (r + 1) → MvPolynomial (Fin (ambientDimension r t + 1)) k} (hQ : ∀ m, (Q m).IsHomogeneous d) (κ : Fin t → k)
    (n : Fin (ambientDimension r t + 1)) : (extensionFormCoeffs c d Q κ n).IsHomogeneous (d + 1) := by
  classical
  have hs : ∀ (a : Fin (ambientDimension r t + 1)) (p : MvPolynomial (Fin (ambientDimension r t + 1)) k),
      p.IsHomogeneous (d + 1) → (if n = a then p else 0).IsHomogeneous (d + 1) := fun a p hp => by
    split_ifs
    · exact hp
    · exact isHomogeneous_zero _ _ _
  have hX : ∀ m, (Q m * X c).IsHomogeneous (d + 1) := fun m => (hQ m).mul (isHomogeneous_X k c)
  have hX' : ∀ m, (Q m * X (coord2 r t (index r t c).1 m (index r t c).2.2)).IsHomogeneous (d + 1) :=
    fun m => (hQ m).mul (isHomogeneous_X k _)
  have hκ : ∀ a : k, (C a * X c ^ (d + 1) : MvPolynomial (Fin (ambientDimension r t + 1)) k).IsHomogeneous (d + 1) :=
    fun a => by simpa using (isHomogeneous_C _ a).mul (isHomogeneous_X_pow c (d + 1))
  simp only [extensionFormCoeffs, Pi.sub_apply, Pi.add_apply, Finset.sum_apply, Pi.single_apply]
  refine (((IsHomogeneous.sum _ _ _ fun m _ => hs _ _ (hX m)).sub
    (hs _ _ (IsHomogeneous.sum _ _ _ fun m _ => hX' m))).add
    (IsHomogeneous.sum _ _ _ fun j _ => hs _ _ (hκ _))).sub (hs _ _ (hκ _))

theorem log_value_extension_form_coeffs {L : Type} [Field L] [Algebra k L] {c : Fin (ambientDimension r t + 1)}
    (hc : ¬ ((index r t c).2.1 = (index r t c).1 ∧ (index r t c).2.2 = none)) (d : ℕ) (Q : Fin (r + 1) →
        MvPolynomial (Fin (ambientDimension r t + 1)) k)
    (κ : Fin t → k) {x : Fin (ambientDimension r t + 1) → L} (y : Fin (ambientDimension r t + 1) → L) (hxc : x c ≠ 0)
    (h0 : x (coord2 r t (index r t c).2.1 (index r t c).2.1 none) ≠ 0)
    (hj : ∀ j, x (coord2 r t (index r t c).2.1 (index r t c).2.1 (some (j, true))) ≠ 0) :
    logValue2 (d + 1) (extensionFormCoeffs c d Q κ) (coordDependencies r t c) c x y =
      ∑ m, aeval x (Q m) * ((x c * y (coord2 r t (index r t c).1 m (index r t c).2.2) -
          x (coord2 r t (index r t c).1 m (index r t c).2.2) * y c) / x c ^ (d + 2)) +
        ∑ j, algebraMap k L (κ j) *
          (y (coord2 r t (index r t c).2.1 (index r t c).2.1 (some (j, true))) /
              x (coord2 r t (index r t c).2.1 (index r t c).2.1 (some (j, true))) -
            y (coord2 r t (index r t c).2.1 (index r t c).2.1 none) /
              x (coord2 r t (index r t c).2.1 (index r t c).2.1 none)) := by
  classical
  have hw : ∀ m, (if coord2 r t (index r t c).1 m (index r t c).2.2 ∈ coordDependencies r t c then
      x c / x (coord2 r t (index r t c).1 m (index r t c).2.2) else 1) = 1 := fun m => by
    split_ifs with h
    · rw [row_coord_eq_of_mem_boundary m h, div_self hxc]
    · rfl
  have hcc : (if c ∈ coordDependencies r t c then x c / x c else 1) = 1 := by split_ifs <;> simp [hxc]
  simp only [extensionFormCoeffs, logValue_sub, logValue_add, logValue_sum, logValue_single, hw, hcc,
    if_pos (base_coord_mem_boundary hc), if_pos (torus_coord_mem_boundary hc _), map_mul, map_sum, map_pow,
    aeval_X, aeval_C, mul_one]
  simp only [Finset.sum_mul, Finset.sum_div]
  rw [show ∀ A B C D : L, A - B + C - D = (A - B) + (C - D) by intros; ring, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun m _ => ?_
    field_simp
  · refine Finset.sum_congr rfl fun j _ => ?_
    have := hj j
    field_simp
    ring

end TorusExtension
end ArithmeticResults.LogCotangent2
