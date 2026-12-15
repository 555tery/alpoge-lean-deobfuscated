/- Reading edition
Proves that n+1 polynomials in n variables of degree at most g satisfy a nontrivial
algebraic relation of bounded degree. A linear map on monomial coefficient spaces is shown
non-injective by binomial counting.
-/

module
public import P.AdditionalResults.E.EffectiveNullstellensatzStatements

@[expose] public section

noncomputable section
namespace EffectiveAlgebra.Nullstellensatz2
open MvPolynomial Finset
open Fintype (card)

namespace DependenceBound

def monomialsOfDegreeAtMost (σ : Type) [Fintype σ] [DecidableEq σ] (m : ℕ) : Finset (σ →₀ ℕ) :=
  (range (m + 1)).biUnion fun d => univ.finsuppAntidiag d

theorem mem_products_up_to_iff {σ : Type} [Fintype σ] [DecidableEq σ] {m : ℕ} {α : σ →₀ ℕ} :
    α ∈ monomialsOfDegreeAtMost σ m ↔ ∑ i, α i ≤ m := by
  simp [monomialsOfDegreeAtMost]

theorem support_sum_eq_univ_sum {σ : Type} [Fintype σ] (α : σ →₀ ℕ) : ∑ i ∈ α.support, α i = ∑ i, α i :=
  sum_subset (subset_univ _) fun _ _ hi => Finsupp.notMem_support_iff.mp hi

theorem card_products_up_to (σ : Type) [Fintype σ] [DecidableEq σ] (m : ℕ) :
    (monomialsOfDegreeAtMost σ m).card = (m + card σ).choose (card σ) := by
  rw [monomialsOfDegreeAtMost, card_biUnion]
  · simp only [card_finsuppAntidiag_nat_eq_choose, card_univ]
    generalize card σ = k
    cases k with
    | zero =>
      rw [sum_range_succ']
      simp
    | succ k =>
      have : ∀ d, (k + 1 + d - 1).choose d = (d + k).choose k := fun d => by
        rw [show k + 1 + d - 1 = d + k by omega, Nat.choose_symm_add]
      rw [sum_congr rfl fun d _ => this d, Nat.sum_range_add_choose, ← add_assoc]
  · intro x _ y _ hxy
    rw [Function.onFun, Finset.disjoint_left]
    intro α hx hy
    simp only [mem_finsuppAntidiag] at hx hy
    exact hxy (hx.1.symm.trans hy.1)

theorem choose_scaled_le {g : ℕ} (hg : 0 < g) (D : ℕ) :
    ∀ k, (g * D + k).choose k ≤ g ^ k * (D + k).choose k
  | 0 => by simp
  | k + 1 => by
    have ih := choose_scaled_le hg D k
    have h1 := Nat.add_one_mul_choose_eq (g * D + k) k
    have h2 := Nat.add_one_mul_choose_eq (D + k) k
    have h3 : g * D + k + 1 ≤ g * (D + k + 1) := by nlinarith
    refine Nat.le_of_mul_le_mul_right (c := k + 1) ?_ (Nat.succ_pos k)
    rw [← add_assoc, ← add_assoc, ← h1, mul_assoc, ← h2, pow_succ]
    calc (g * D + k + 1) * (g * D + k).choose k ≤ (g * (D + k + 1)) * (g ^ k * (D + k).choose k) :=
          Nat.mul_le_mul h3 ih
      _ = g ^ k * g * ((D + k + 1) * (D + k).choose k) := by ring

theorem choose_count_lt {g : ℕ} (hg : 0 < g) (n : ℕ) :
    (g * ((n + 1) * g ^ n) + n).choose n < ((n + 1) * g ^ n + (n + 1)).choose (n + 1) := by
  set D := (n + 1) * g ^ n
  have hc := Nat.choose_pos (Nat.le_add_left n D)
  have h1 := choose_scaled_le hg D n
  have h2 := Nat.add_one_mul_choose_eq (D + n) n
  refine Nat.lt_of_mul_lt_mul_right (a := n + 1) ?_
  rw [← add_assoc, ← h2]
  calc (g * D + n).choose n * (n + 1) ≤ g ^ n * (D + n).choose n * (n + 1) := Nat.mul_le_mul_right _ h1
    _ = D * (D + n).choose n := by simp only [D]; ring
    _ < (D + n + 1) * (D + n).choose n := Nat.mul_lt_mul_of_pos_right (by omega) hc

variable {K ι : Type} [Field K] [Fintype ι]

theorem aeval_monomial_degree_le {g : ℕ} {f : Option ι → MvPolynomial ι K} (hf : ∀ o, (f o).totalDegree ≤ g)
    (α : Option ι →₀ ℕ) (c : K) : (aeval f (monomial α c)).totalDegree ≤ g * ∑ o, α o := by
  rw [aeval_monomial, algebraMap_eq, Finsupp.prod, ← support_sum_eq_univ_sum, mul_sum]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans (sum_le_sum fun o _ => ?_)
  refine (totalDegree_pow _ _).trans ?_
  rw [mul_comm]
  exact Nat.mul_le_mul_right _ (hf o)

def polynomialOfCoefficients2 {σ : Type} {S : Finset (σ →₀ ℕ)} (c : S → K) : MvPolynomial σ K := ∑ α : S, monomial α.1 (c α)

theorem coeff_polynomial_of_coefficients {σ : Type} {S : Finset (σ →₀ ℕ)} (c : S → K) (β : S) : (polynomialOfCoefficients2 c).coeff β.1 = c β := by
  classical
  simp [polynomialOfCoefficients2, coeff_monomial]

variable [DecidableEq ι]

def substitutionCoeffMap (f : Option ι → MvPolynomial ι K) (D E : ℕ) :
    (monomialsOfDegreeAtMost (Option ι) D → K) →ₗ[K] (monomialsOfDegreeAtMost ι E → K) where
  toFun c β := (aeval f (polynomialOfCoefficients2 c)).coeff β.1
  map_add' c c' := by
    funext β
    simp [polynomialOfCoefficients2, sum_add_distrib]
  map_smul' r c := by
    have hp : polynomialOfCoefficients2 (r • c) = r • polynomialOfCoefficients2 c := by
      simp only [polynomialOfCoefficients2, Pi.smul_apply, smul_sum, smul_monomial]
    funext β
    simp only [RingHom.id_apply, Pi.smul_apply]
    rw [hp, map_smul, coeff_smul]

end DependenceBound

open DependenceBound in
theorem algebraic_dependence_degree : DependenceBound := by
  intro K ι _ _ g f hg hf
  classical
  set n := card ι
  set D := (n + 1) * g ^ n
  set Φ := substitutionCoeffMap f D (g * D)
  have hlt : Module.finrank K (monomialsOfDegreeAtMost ι (g * D) → K) < Module.finrank K (monomialsOfDegreeAtMost (Option ι) D → K) := by
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, card_products_up_to, Fintype.card_option]
    exact choose_count_lt hg n
  obtain ⟨c, hc, hc0⟩ := Submodule.ne_bot_iff _ |>.mp (LinearMap.ker_ne_bot_of_finrank_lt (f := Φ) hlt)
  obtain ⟨α₀, hα₀⟩ := Function.ne_iff.mp hc0
  refine ⟨polynomialOfCoefficients2 c, fun h => hα₀ ?_, ?_, ?_⟩
  · have := coeff_polynomial_of_coefficients c α₀
    rw [h] at this
    simpa using this.symm
  · refine totalDegree_finsetSum_le fun α _ => (totalDegree_monomial_le _ _).trans ?_
    have := mem_products_up_to_iff.mp α.2
    simpa [Finsupp.sum, support_sum_eq_univ_sum] using this
  · have hAevalDegreeLe : (aeval f (polynomialOfCoefficients2 c)).totalDegree ≤ g * D := by
      rw [polynomialOfCoefficients2, map_sum]
      refine totalDegree_finsetSum_le fun α _ => (aeval_monomial_degree_le hf _ _).trans ?_
      exact Nat.mul_le_mul_left _ (mem_products_up_to_iff.mp α.2)
    ext β
    suffices (aeval f (polynomialOfCoefficients2 c)).coeff β = 0 by simpa using this
    by_cases hβ : ∑ i, β i ≤ g * D
    · exact congrFun (LinearMap.mem_ker.mp hc) ⟨β, mem_products_up_to_iff.mpr hβ⟩
    · exact coeff_eq_zero_of_totalDegree_lt (by rw [support_sum_eq_univ_sum]; omega)

end EffectiveAlgebra.Nullstellensatz2
