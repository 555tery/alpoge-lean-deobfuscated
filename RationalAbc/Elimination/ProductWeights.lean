import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Extremal monomial weights in products

Project 11, P.M86852, theorem w105064. Original mathematics:
Alpöge–Anonymous–Claude.

Over a domain, the product of the two nonzero minimum-weight homogeneous
components is nonzero. Its monomials have the sum of the minimum weights
and their coefficients agree with the corresponding product coefficients.
Negating the weights gives the maximum-weight version. Real weights need
not be positive. This is a standalone translation using Mathlib only.
-/

open MvPolynomial Finsupp

noncomputable section
namespace RationalAbcReading.Elimination

-- Project 11 · P.M00775 · lines 38–41
def ProductWeightExtremes : Prop :=
  ∀ (σ A : Type) [CommRing A] [IsDomain A] (w : σ → ℝ) (F G : MvPolynomial σ A), ∀ a ∈ F.support, ∀ b ∈ G.support,
    (∃ c ∈ (F * G).support, weight w c ≤ weight w a + weight w b) ∧
      ∃ c ∈ (F * G).support, weight w a + weight w b ≤ weight w c

variable {σ A : Type} [CommRing A]

-- Project 11 · P.M86852 · lines 9–25
private theorem coeff_product_at_minimum_weight (w : σ → ℝ) (F G : MvPolynomial σ A) (m n : ℝ)
    (hF : ∀ x ∈ F.support, m ≤ weight w x) (hG : ∀ y ∈ G.support, n ≤ weight w y) (c : σ →₀ ℕ)
    (hc : weight w c = m + n) :
    (F * G).coeff c = (weightedHomogeneousComponent w m F * weightedHomogeneousComponent w n G).coeff c := by
  classical
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun xy hxy => ?_
  have hsum : weight w xy.1 + weight w xy.2 = m + n := by
    rw [← map_add, Finset.HasAntidiagonal.mem_antidiagonal.mp hxy, hc]
  rw [coeff_weightedHomogeneousComponent, coeff_weightedHomogeneousComponent]
  by_cases hx : F.coeff xy.1 = 0
  · simp [hx]
  by_cases hy : G.coeff xy.2 = 0
  · simp [hy]
  have h1 := hF _ (MvPolynomial.mem_support_iff.mpr hx)
  have h2 := hG _ (MvPolynomial.mem_support_iff.mpr hy)
  simp [show weight w xy.1 = m by linarith, show weight w xy.2 = n by linarith]

-- Project 11 · P.M86852 · lines 27–53
private theorem exists_product_weight_le [IsDomain A] (w : σ → ℝ) (F G : MvPolynomial σ A) (a : σ →₀ ℕ)
    (ha : a ∈ F.support) (b : σ →₀ ℕ) (hb : b ∈ G.support) :
    ∃ c ∈ (F * G).support, weight w c ≤ weight w a + weight w b := by
  classical
  obtain ⟨a₀, ha₀, haMin⟩ := F.support.exists_min_image (weight w) ⟨a, ha⟩
  obtain ⟨b₀, hb₀, hbMin⟩ := G.support.exists_min_image (weight w) ⟨b, hb⟩
  set F₀ := weightedHomogeneousComponent w (weight w a₀) F
  set G₀ := weightedHomogeneousComponent w (weight w b₀) G
  have hF₀ : F₀ ≠ 0 := fun h => by
    have := congrArg (fun P : MvPolynomial σ A => P.coeff a₀) h
    rw [coeff_weightedHomogeneousComponent] at this
    simp at this
    exact MvPolynomial.mem_support_iff.mp ha₀ this
  have hG₀ : G₀ ≠ 0 := fun h => by
    have := congrArg (fun P : MvPolynomial σ A => P.coeff b₀) h
    rw [coeff_weightedHomogeneousComponent] at this
    simp at this
    exact MvPolynomial.mem_support_iff.mp hb₀ this
  obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.mpr (mt MvPolynomial.support_eq_empty.mp (mul_ne_zero hF₀ hG₀))
  have hwc : weight w c = weight w a₀ + weight w b₀ :=
    ((weightedHomogeneousComponent_isWeightedHomogeneous _ F).mul
      (weightedHomogeneousComponent_isWeightedHomogeneous _ G)) (MvPolynomial.mem_support_iff.mp hc)
  refine ⟨c, ?_, ?_⟩
  · rw [MvPolynomial.mem_support_iff, coeff_product_at_minimum_weight w F G _ _ haMin hbMin c hwc]
    exact MvPolynomial.mem_support_iff.mp hc
  · rw [hwc]
    exact add_le_add (haMin a ha) (hbMin b hb)

-- Project 11 · P.M86852 · lines 55–56
private theorem weight_neg (w : σ → ℝ) (c : σ →₀ ℕ) : weight (-w) c = -weight w c := by
  simp [weight_apply, Finsupp.sum]

-- Project 11 · P.M86852 · lines 58–64
theorem product_weight_extremes : ProductWeightExtremes := by
  intro σ A _ _ w F G a ha b hb
  refine ⟨exists_product_weight_le w F G a ha b hb, ?_⟩
  obtain ⟨c, hc, hle⟩ := exists_product_weight_le (-w) F G a ha b hb
  refine ⟨c, hc, ?_⟩
  simp only [weight_neg] at hle
  linarith

end RationalAbcReading.Elimination
