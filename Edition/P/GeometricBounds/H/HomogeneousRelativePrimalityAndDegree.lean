/- Reading edition
Proves that top homogeneous parts of divisors of a homogeneous form divide it, deduces
relative primality of two forms sharing no common zero with a third, and shows low-degree
ideal elements vanish.
-/

import Mathlib

open MvPolynomial

namespace ArithmeticCore.MilnorWood2.PlaneCurveHeights.HomogeneousRelPrimeAndDegree

variable {L : Type} [Field L]

private lemma homogeneousComponent_totalDegree_ne_zero4 {f : MvPolynomial (Fin 3) L} (hf : f ≠ 0) :
    homogeneousComponent f.totalDegree f ≠ 0 := by
  obtain ⟨d, hd, hDegLt14⟩ := Finset.exists_mem_eq_sup f.support
    (Finset.nonempty_iff_ne_empty.mpr (by rwa [Ne, support_eq_empty])) (fun s => s.sum fun _ e => e)
  intro h
  have hc := congrArg (fun p : MvPolynomial (Fin 3) L => p.coeff d) h
  simp only [coeff_homogeneousComponent] at hc
  have hDegBound : d.degree = f.totalDegree := by
    rw [totalDegree, hDegLt14]; rfl
  simp only [hDegBound, ↓reduceIte] at hc
  exact (mem_support_iff.mp hd) (by simpa using hc)

private lemma homogeneousComponent_totalDegree_mul2 (f g : MvPolynomial (Fin 3) L) :
    homogeneousComponent (f.totalDegree + g.totalDegree) (f * g) =
      homogeneousComponent f.totalDegree f * homogeneousComponent g.totalDegree g := by
  have hsum : homogeneousComponent (f.totalDegree + g.totalDegree) (f * g) =
      homogeneousComponent (f.totalDegree + g.totalDegree)
        ((∑ i ∈ Finset.range (f.totalDegree + 1), homogeneousComponent i f) *
          (∑ j ∈ Finset.range (g.totalDegree + 1), homogeneousComponent j g)) := by
    rw [sum_homogeneousComponent, sum_homogeneousComponent]
  rw [hsum, Finset.sum_mul_sum, map_sum]
  have hPointwise : ∀ i ∈ Finset.range (f.totalDegree + 1), ∀ j ∈ Finset.range (g.totalDegree + 1),
      homogeneousComponent (f.totalDegree + g.totalDegree)
        (homogeneousComponent i f * homogeneousComponent j g) =
      if i = f.totalDegree ∧ j = g.totalDegree then
        homogeneousComponent i f * homogeneousComponent j g else 0 := by
    intro i hi j hj
    rw [Finset.mem_range] at hi hj
    rw [homogeneousComponent_of_mem (((homogeneousComponent_isHomogeneous i f).mul
      (homogeneousComponent_isHomogeneous j g)))]
    split_ifs <;> first | rfl | omega
  rw [Finset.sum_congr rfl fun i hi => map_sum _ _ _, Finset.sum_congr rfl fun i hi =>
    Finset.sum_congr rfl fun j hj => hPointwise i hi j hj]
  rw [Finset.sum_eq_single f.totalDegree, Finset.sum_eq_single g.totalDegree]
  · simp
  · intro j _ hj; simp [hj]
  · intro hj; simp at hj
  · intro i _ hi
    exact Finset.sum_eq_zero fun j _ => by simp [hi]
  · intro hi; simp at hi

private lemma top_homogeneous_dvd_of_dvd {n : ℕ} {D F : MvPolynomial (Fin 3) L}
    (hF : F.IsHomogeneous n) (hF0 : F ≠ 0) (hD : D ∣ F) :
    homogeneousComponent D.totalDegree D ∣ F := by
  obtain ⟨K, rfl⟩ := hD
  have hD0 : D ≠ 0 := left_ne_zero_of_mul hF0
  have hK0 : K ≠ 0 := right_ne_zero_of_mul hF0
  have h := homogeneousComponent_totalDegree_mul2 D K
  have hNonzero : homogeneousComponent D.totalDegree D * homogeneousComponent K.totalDegree K ≠ 0 :=
    mul_ne_zero (homogeneousComponent_totalDegree_ne_zero4 hD0)
      (homogeneousComponent_totalDegree_ne_zero4 hK0)
  rw [homogeneousComponent_of_mem hF] at h
  split_ifs at h with hn
  · exact ⟨homogeneousComponent K.totalDegree K, h⟩
  · exact absurd h.symm hNonzero

theorem isRelPrime_of_trivial_common_zero2
    (hz : ∀ {a b : ℕ} {G H : MvPolynomial (Fin 3) L}, 0 < a → 0 < b → G.IsHomogeneous a →
      H.IsHomogeneous b → ∃ x ≠ (0 : Fin 3 → L), eval x G = 0 ∧ eval x H = 0)
    {a b c : ℕ} {A B E : MvPolynomial (Fin 3) L}
    (hA : A.IsHomogeneous a) (hB : B.IsHomogeneous b) (hE : E.IsHomogeneous c) (hc : 0 < c)
    (hANe9 : A ≠ 0) (h : ∀ x, eval x A = 0 → eval x B = 0 → eval x E = 0 → x = 0) :
    IsRelPrime A B := by
  intro D hDA hHeightSum
  by_contra hu
  have hD0 : D ≠ 0 := by rintro rfl; exact hANe9 (zero_dvd_iff.mp hDA)
  have hpos : 0 < D.totalDegree := by
    rw [Nat.pos_iff_ne_zero]
    intro h0
    rw [totalDegree_eq_zero_iff_eq_C] at h0
    apply hu
    rw [h0]
    have hc0 : D.coeff 0 ≠ 0 := by
      intro hc0; rw [hc0, map_zero] at h0; exact hD0 h0
    exact (Ne.isUnit hc0).map C
  have hT4 := top_homogeneous_dvd_of_dvd hA hANe9 hDA
  have hTB : homogeneousComponent D.totalDegree D ∣ B := by
    by_cases hB0 : B = 0
    · rw [hB0]; exact dvd_zero _
    · exact top_homogeneous_dvd_of_dvd hB hB0 hHeightSum
  obtain ⟨x, hx, hxScale, hxE⟩ := hz hpos hc (homogeneousComponent_isHomogeneous _ D) hE
  apply hx
  refine h x ?_ ?_ hxE
  · obtain ⟨K, hK⟩ := hT4
    rw [hK, map_mul, hxScale, zero_mul]
  · obtain ⟨K, hK⟩ := hTB
    rw [hK, map_mul, hxScale, zero_mul]

private lemma coeff_mul_homogeneous_of_degree_lt {m : ℕ} {A : MvPolynomial (Fin 3) L} (hA : A.IsHomogeneous m)
    (a : MvPolynomial (Fin 3) L) {d : Fin 3 →₀ ℕ} (hd : d.degree < m) : (a * A).coeff d = 0 := by
  classical
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  have hle : p.2.degree ≤ d.degree := by
    rw [← hp, map_add]; exact Nat.le_add_left _ _
  rw [hA.coeff_eq_zero (by omega), mul_zero]

theorem eq_zero_of_mem_span_degree_lt {m : ℕ} {A B g : MvPolynomial (Fin 3) L} (hA : A.IsHomogeneous m)
    (hB : B.IsHomogeneous m) (hg : g ∈ Ideal.span {A, B}) (hDegLt14 : g.totalDegree < m) : g = 0 := by
  obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.mp hg
  ext d
  rw [show (0 : MvPolynomial (Fin 3) L).coeff d = 0 by simp]
  by_contra hNonzero
  have hd : d.degree ≤ (a * A + b * B).totalDegree := le_totalDegree (mem_support_iff.mpr hNonzero)
  rw [show (a * A + b * B).coeff d = (a * A).coeff d + (b * B).coeff d by simp,
    coeff_mul_homogeneous_of_degree_lt hA a (by omega), coeff_mul_homogeneous_of_degree_lt hB b (by omega),
    add_zero] at hNonzero
  exact hNonzero rfl

end ArithmeticCore.MilnorWood2.PlaneCurveHeights.HomogeneousRelPrimeAndDegree
