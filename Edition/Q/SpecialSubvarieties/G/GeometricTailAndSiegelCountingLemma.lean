/- Reading edition
Computes geometric tail sums in extended nonnegative reals and uses a generating function
counting argument to obtain a nonzero solution of a weight-compatible linear system
whenever one mass exceeds the other.
-/

module
public import Q.SpecialSubvarieties.W.WittAuxiliaryPolynomialSetup

@[expose] public section

noncomputable section
namespace WittAuxiliary
open MvPolynomial
open scoped Polynomial ENNReal

namespace SupportChange

lemma tsum_geometric_tail (x : ℝ≥0∞) (d : ℕ) :
    ∑' s : ℕ, (if d ≤ s then x ^ s else 0) = x ^ d * (1 - x)⁻¹ := by
  set g : ℕ → ℝ≥0∞ := fun s => if d ≤ s then x ^ s else 0 with hg
  rw [← (ENNReal.summable (f := fun n => g (n + d))).sum_add_tsum_nat_add',
    Finset.sum_eq_zero fun i hi => by
      simp only [hg, Finset.mem_range] at hi ⊢
      exact if_neg (by omega),
    zero_add, ← ENNReal.tsum_geometric, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun n => by
    simp only [hg, if_pos (Nat.le_add_left d n), pow_add, mul_comm]
open Classical in
lemma change_support_weight_bound {A : Type*} (σ : A → ℕ) (x : ℝ≥0∞) :
    ∑' s : ℕ, x ^ s * ∑' a, (if σ a ≤ s then (1:ℝ≥0∞) else 0) = (1 - x)⁻¹ * ∑' a, x ^ σ a := by
  simp_rw [← ENNReal.tsum_mul_left, mul_ite, mul_one, mul_zero]
  rw [ENNReal.tsum_comm]
  simp_rw [tsum_geometric_tail]
  rw [ENNReal.tsum_mul_right, mul_comm, ENNReal.tsum_mul_left]

private lemma tsum_indicator_le_eq_encard {B : Type*} (τ : B → ℕ) (s : ℕ) :
    ∑' b, (if τ b ≤ s then (1:ℝ≥0∞) else 0) = (({b | τ b ≤ s} : Set B).encard : ℝ≥0∞) := by
  rw [← ENNReal.tsum_set_one, tsum_subtype {b | τ b ≤ s} fun _ => (1:ℝ≥0∞)]
  exact tsum_congr fun b => by simp [Set.indicator_apply]
end SupportChange

theorem exists_nonzero_solution_of_mass_lt {A C k : Type*} [Field k] (σ : A → ℕ) (level2 : C → ℕ) {x : ℝ≥0∞} (hx0 : 0 < x)
    (hx : x < 1) (h : ∑' c, x ^ level2 c < ∑' a, x ^ σ a) (M : C → A → k)
    (hM : ∀ c a, M c a ≠ 0 → level2 c ≤ σ a) :
    ∃ u : A →₀ k, u ≠ 0 ∧ ∀ c, (u.sum fun a t => t * M c a) = 0 := by
  classical
  obtain ⟨s, hs⟩ : ∃ s : ℕ, ∑' c, (if level2 c ≤ s then (1:ℝ≥0∞) else 0)
      < ∑' a, (if σ a ≤ s then (1:ℝ≥0∞) else 0) := by
    by_contra hNonzero
    push_neg at hNonzero
    have h1 := ENNReal.tsum_le_tsum fun s => mul_le_mul' (le_refl (x ^ s)) (hNonzero s)
    rw [SupportChange.change_support_weight_bound, SupportChange.change_support_weight_bound, ENNReal.mul_le_mul_iff_right (by simp)
      (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hx).ne')] at h1
    exact h1.not_gt h
  rw [SupportChange.tsum_indicator_le_eq_encard, SupportChange.tsum_indicator_le_eq_encard, ENat.toENNReal_lt] at hs
  have hSC : ({c | level2 c ≤ s} : Set C).Finite := Set.encard_lt_top_iff.1 (hs.trans_le le_top)
  set FC := hSC.toFinset
  rw [hSC.encard_eq_coe_toFinset_card] at hs
  obtain ⟨T, hTSubset, hT⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt hs)
  have hTFinite : T.Finite := Set.finite_of_encard_eq_coe (k := FC.card + 1) (by rw [hT]; push_cast; rfl)
  set tFinset := hTFinite.toFinset
  have hcard : tFinset.card = FC.card + 1 := by
    have := hTFinite.encard_eq_coe_toFinset_card
    rw [hT] at this
    exact_mod_cast this.symm
  let L : (tFinset →₀ k) →ₗ[k] (FC → k) :=
    Finsupp.linearCombination k (fun a : tFinset => fun c : FC => M c.1 a.1)
  have hKerNeBot : LinearMap.ker L ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    rw [Module.finrank_finsupp_self, Module.finrank_fintype_fun_eq_card, Fintype.card_coe,
      Fintype.card_coe, hcard]
    omega)
  obtain ⟨v, hvMem, hvNeZero⟩ := (Submodule.ne_bot_iff _).1 hKerNeBot
  refine ⟨Finsupp.mapDomain Subtype.val v, fun h => hvNeZero ?_, fun c => ?_⟩
  · exact Finsupp.mapDomain_injective Subtype.val_injective (by rw [h, Finsupp.mapDomain_zero])
  rw [Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  by_cases hc : c ∈ FC
  · have := congrFun (LinearMap.mem_ker.1 hvMem) ⟨c, hc⟩
    simpa [L, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply] using this
  · simp only [Finsupp.sum]
    refine Finset.sum_eq_zero fun a _ => ?_
    have ha : σ a.1 ≤ s := hTSubset (hTFinite.mem_toFinset.1 a.2)
    have hMZero : M c a.1 = 0 := by
      by_contra hNonzero
      exact hc (hSC.mem_toFinset.2 ((hM c a.1 hNonzero).trans ha))
    simp [hMZero]
end WittAuxiliary
