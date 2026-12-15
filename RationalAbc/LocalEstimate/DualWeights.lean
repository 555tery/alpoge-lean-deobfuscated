import RationalAbc.LocalEstimate.Duality

/-!
# Dual weights and the kernel of the pairing

The high-weight terms form an ideal. A factor with constant coefficient
one cannot hide a term below the cutoff. Choose a term of minimum weight
among the offending terms and inspect its coefficient in the product.

The second part regroups the dual weights by slots to compare two
descriptions of the weight of a coefficient projection.
-/

open MvPolynomial
open RationalAbcReading.Auxiliary RationalAbcReading.Certificates
open RationalAbcReading.WeightedCount.Support RationalAbcReading.WeightedPoint

noncomputable section

namespace RationalAbcReading.LocalEstimate

section Grid
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

-- Project 11 · P.M29448 · lines 19–19
def coordinatesOver (dep : ι → ℕ) (T : Finset ι) : Finset (WittCoordIdx dep) := Finset.univ.filter fun β => β.1.1 ∈ T

-- Project 11 · P.M31216 · lines 64–65
def gridCoordinateWeight (p : ℕ) (t : WittCoordIdx dep → ℕ) (β : WittCoordIdx dep) : ℝ := t β / (p : ℝ) ^ β.1.2

def gridWeight (p : ℕ) (ω : ι → ℝ) (t : WittCoordIdx dep → ℕ) : ℝ := ∑ β, ω β.1.1 * gridCoordinateWeight p t β

end Grid

-- Project 11 · P.M79791 · lines 11–94
section Degrees
variable {p : ℕ} {ι : Type} {dep : ι → ℕ}

theorem dualWeight_eq_sum [Fintype ι] [DecidableEq ι] (ω : ι → ℝ) (a : WittMultiIndex dep) :
    dualWeight p ω a = ∑ l, ω l * dualWeight p (indicatorWeight {l}) a := by
  simp only [dualWeight, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.sum_eq_single β.1.1 (fun l _ hl => by simp [indicatorWeight, Ne.symm hl]) (by simp)]
  simp only [indicatorWeight, Finset.mem_singleton, ↓reduceIte, nsmul_eq_mul]
  ring

theorem dualWeight_nonneg (a : WittMultiIndex dep) : 0 ≤ dualWeight p 1 a := by
  simp only [dualWeight, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, nsmul_eq_mul]
  exact Finset.sum_nonneg fun β _ => by positivity

theorem dualWeight_pos [Fact p.Prime] {a : WittMultiIndex dep} (ha : a ≠ 0) : 0 < dualWeight p 1 a := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  simp only [dualWeight, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, nsmul_eq_mul]
  obtain ⟨β, hβ⟩ := Finsupp.support_nonempty_iff.2 ha
  refine Finset.sum_pos (fun β hβ => ?_) ⟨β, hβ⟩
  have : 0 < a β := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hβ)
  positivity

theorem mul_mem_dualWeightAtLeast {K : Type} [CommRing K] {N : ℝ} (φ : WittCoordinatePolynomial K dep) {g : WittCoordinatePolynomial K dep}
    (hg : g ∈ dualWeightAtLeast p dep K 1 N) : φ * g ∈ dualWeightAtLeast p dep K 1 N := by
  have hs : IsUpperSet {a : WittMultiIndex dep | N ≤ dualWeight p 1 a} := fun a b hab ha => by
    obtain ⟨c, rfl⟩ := exists_add_of_le hab
    change N ≤ dualWeight p 1 (a + c)
    simp only [dualWeight, map_add]
    exact (show N ≤ dualWeight p 1 a from ha).trans (le_add_of_nonneg_right (dualWeight_nonneg c))
  exact (restrictSupportIdeal K _ hs).mul_mem_left φ hg

theorem cancel_mem_dualWeightAtLeast [Fact p.Prime] {K : Type} [CommRing K] {N : ℝ} {u g : WittCoordinatePolynomial K dep}
    (hu : constantCoeff u = 1) (h : u * g ∈ dualWeightAtLeast p dep K 1 N) : g ∈ dualWeightAtLeast p dep K 1 N := by
  classical
  rw [dualWeightAtLeast, mem_restrictSupport_iff] at h ⊢
  by_contra hne
  obtain ⟨a, ha, haN⟩ := Set.not_subset.1 hne
  obtain ⟨c, hc, hmin⟩ := (g.support.filter fun a => dualWeight p 1 a < N).exists_min_image (dualWeight p 1)
    ⟨a, Finset.mem_filter.2 ⟨ha, lt_of_not_ge haN⟩⟩
  obtain ⟨hcg, hcut⟩ := Finset.mem_filter.1 hc
  have h0 : (u * g).coeff c = 0 := by
    by_contra h1
    exact absurd (h (mem_support_iff.2 h1)) (not_le.2 hcut)
  rw [coeff_mul, Finset.sum_eq_single (0, c)] at h0
  · rw [← constantCoeff_eq, hu, one_mul] at h0
    exact mem_support_iff.1 hcg h0
  · rintro ⟨x, y⟩ hxy hne'
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hxy
    have hx : x ≠ 0 := by
      rintro rfl
      exact hne' (by simp_all)
    by_cases hy : g.coeff y = 0
    · rw [hy, mul_zero]
    · have hadd : dualWeight p 1 (x + y) = dualWeight p 1 x + dualWeight p 1 y := map_add (Finsupp.weight _) x y
      have hlt : dualWeight p 1 y < dualWeight p 1 c := by
        rw [← hxy]
        change dualWeight p 1 y < dualWeight p 1 (x + y)
        linarith [dualWeight_pos (p := p) hx]
      exact absurd (hmin y (Finset.mem_filter.2 ⟨mem_support_iff.2 hy, hlt.trans hcut⟩))
        (not_le.2 hlt)
  · intro h'
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add c)) h'

variable [Fintype ι] [DecidableEq ι]

theorem gridWeight_eq_sum (ω : ι → ℝ) (t : WittCoordIdx dep → ℕ) :
    gridWeight p ω t = ∑ l, ω l * ∑ β ∈ coordinatesOver dep {l}, gridCoordinateWeight p t β := by
  simp only [gridWeight, coordinatesOver, Finset.mul_sum, Finset.mem_singleton]
  rw [← Finset.sum_fiberwise Finset.univ (fun β : WittCoordIdx dep => β.1.1)]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun β hβ => ?_
  rw [(Finset.mem_filter.1 hβ).2]

theorem dualWeight_eq_gridWeight {a : WittMultiIndex dep} {t : WittCoordIdx dep → ℕ}
    (h : ∀ l, dualWeight p (indicatorWeight {l}) a = ∑ β ∈ coordinatesOver dep {l}, gridCoordinateWeight p t β) (ω : ι → ℝ) :
    dualWeight p ω a = gridWeight p ω t := by
  rw [dualWeight_eq_sum, gridWeight_eq_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [h l]

theorem gridWeight_indicator (T : Finset ι) (t : WittCoordIdx dep → ℕ) :
    gridWeight p (indicatorWeight T) t = ∑ β ∈ coordinatesOver dep T, gridCoordinateWeight p t β := by
  simp [gridWeight, coordinatesOver, indicatorWeight, Finset.sum_filter]
end Degrees

end RationalAbcReading.LocalEstimate
