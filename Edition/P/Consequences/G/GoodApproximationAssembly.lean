/- Reading edition
Shows constant Fourier coefficients agree across matrices of equal determinant, derives
analytic order dominance from auxiliary data, and combines transform, orbit, stabilizer
and counting inputs to prove existence of good approximations.
-/

module
public import P.Consequences.S.SerreUniformityReductionStatements
public import P.Consequences.H.HeckeOrbitAndLocalOrderEstimates
import all P.Consequences.M.ModularNonvanishingByMatrixCounting

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open UpperHalfPlane Matrix
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime] {t : ZMod p} {N₀ m₀ : ℕ} {c : CoeffFamily p}
  {F : ModMatrix p → ModMatrix p → ℍ → ℂ} {A r n : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → cyclotomicIntegers p}
  {m : ModMatrix p → Fin r → Fin r → cyclotomicIntegers p} {R : ModMatrix p → ℍ → ℍ → ℂ}

theorem constant_coeff_indep_of_det (H : IsAdmissibleData t N₀ m₀ c F) (ht : t ≠ 0) {ψ ψ' : ModMatrix p} (hψ : ψ.det = t)
    (hψ' : ψ'.det = t) (k : ℤ) : c ψ' k 0 = c ψ k 0 := by
  have hu : IsUnit ψ.det := (hψ ▸ ht).isUnit
  have hg : (ψ' * ψ⁻¹).det = 1 := by
    rw [det_mul, hψ', ← hψ, mul_comm, det_nonsing_inv_mul_det _ hu]
  have h := (H.2.2 ψ hψ).2.2.2.2.2.2.2.1 ⟨ψ' * ψ⁻¹, hg⟩ 1 k 0
  simpa [Matrix.mul_assoc, nonsing_inv_mul _ hu] using h

theorem order_dominance_of_aux (hF : MatrixFourierIdentities) (hIndexJ : jSurjectiveOrbits) (hO :
    jRamificationOrder) (hS : stabilizerCard)
    (H : IsAdmissibleData t N₀ m₀ c F) (ht : t ≠ 0) (h : AuxiliaryData c m₀ N₀ t A r b β n m R) :
    analyticOrderDominance t R := by
  intro ψ ψ' τ₁ τ₂ hψ hψ' hX
  obtain ⟨s, hs, hsum⟩ := exists_compatible_weighted_sum hIndexJ hS H τ₁ τ₂
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hProdBound := analytic_order_finset_prod (Finset.univ.filter fun ψ : ModMatrix p => ψ.det = t)
    (fun ψ (z : ℂ) => R ψ τ₁ (ofComplex z)) τ₂
    fun ψ hψ => h.analytic_at_second_variable (Finset.mem_filter.mp hψ).2 τ₁ τ₂
  simp only [h.prod_eq hIndexJ H ht τ₁] at hProdBound
  rw [analytic_order_hecke_product hO τ₁ τ₂ (pow_ne_zero _ hp0), hsum] at hProdBound
  have hle := fun (φ : ModMatrix p) (hφ : φ.det = t) =>
    term_le_of_sum_le_and_lower_bounds _ _ (fun ψ => (24 * ∑ X ∈ s, latticeCoeff c ψ X).toNat)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ φ, hφ⟩)
      (fun ψ' hψ' => h.analyticOrder_ge_lattice_sum hF H (Finset.mem_filter.mp hψ').2 τ₁ τ₂ s hs) hProdBound.ge
  refine ⟨ne_top_of_le_ne_top (ENat.natCast_ne_top _) (hle ψ' hψ'), (hle ψ hψ).trans
    (le_trans ?_ (h.analyticOrder_ge_lattice_sum hF H hψ' τ₁ τ₂ s hs))⟩
  refine Nat.cast_le.2 (Int.toNat_le_toNat (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun X hXs => ?_) (by norm_num)))
  by_cases hM : IsTraceOrthogonalOrScalarMod ψ X
  · unfold latticeCoeff
    rw [hX X (hs X hXs).1 hM, constant_coeff_indep_of_det H ht hψ hψ']
  · rw [(matrix_weight_nonneg_and_support H hψ (hs X hXs).1.1).2 hM]
    exact (matrix_weight_nonneg_and_support H hψ' (hs X hXs).1.1).1

theorem good_approx_exists (hE : AuxiliaryFunctionExists) (hF : MatrixFourierIdentities) (hIndexJ :
    jSurjectiveOrbits) (hO : jRamificationOrder)
    (hSt : stabilizerCard) (hI : WeightedNormProductBound) (hL : BoundedLiftCountLowerBound) (hH : HeckeOrbitHeightSumBound)
    (hD : WeightedDivisorSumBound) (hS : jLogGrowth) : goodApproxExistence := by
  intro p _ t hp ht
  obtain ⟨N₀, m₀, c, F, H⟩ := hE p t hp ht
  obtain ⟨A, r, b, β, n, m, R, h⟩ := H.exists_auxiliary_data3 hF hp ht
  exact ⟨N₀ / 50, A, r, b, β, n, m, R,
    { pos := h.pos
      pole := h.pole
      expansion := h.expansion
      base12 := h.base12
      level := h.level
      tensor := h.tensor
      twist := h.twist
      center_equivariant := h.center_equivariant
      cusp_of_orders_11223 := h.cusp_of_orders_11223
      order := fun ψ τ₁ τ₂ s hψ hs => h.order ψ τ₁ τ₂ s hψ hs
      ne_zero := fun ψ τ₁ τ₂ hψ hX => h.ne_zero_of_supported_compatible_matrices hF hIndexJ hO hSt H ht ψ τ₁ τ₂ hψ hX
      size := fun ψ τ₁ τ₂ hψ => h.size hIndexJ hI hL hH hD hS H hp ht ψ τ₁ τ₂ hψ },
    order_dominance_of_aux hF hIndexJ hO hSt H ht h⟩

end ArithmeticResults.DegreeTheory
