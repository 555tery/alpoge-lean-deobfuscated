/- Reading edition
Expresses polynomial pair scores through vanishing deficits and relates the resulting
total defect to degree bounds for pairs satisfying prescribed vanishing conditions.
-/

module

public import P.PrimeCoordinates.P.PrescribedVanishingDeterminantBasis

@[expose] public section

open Polynomial
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.ProjectiveInterpolation

variable {k : Type} [Field k] {ι : Type}

open Classical in
def localPairDefect (a : ℕ) (b l : OnePoint k) (f g : k[X]) : ℕ :=
  if targetPolynomial l f g = 0 then 0 else a - projectiveVanishingOrder b (pairDegree f g) (targetPolynomial l f g)

def pairDefect (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (f g : k[X]) : ℕ :=
  ∑ v ∈ N, localPairDefect (a v) (b v) (l v) f g + pairDegree f g

theorem local_score_eq_weight_sub_twice_defect (a : ℕ) (b l : OnePoint k) (f g : k[X]) : localPairScore a b l f g =
    a - 2 * localPairDefect a b l f g := by
  unfold localPairScore localPairDefect
  split_ifs
  · simp
  · omega

theorem pair_score_eq_sum_sub_twice_defect (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (f g : k[X]) :
    pairScore a N b l f g = (∑ v ∈ N, a v : ℕ) - 2 * pairDefect a N b l f g := by
  simp only [pairScore, pairDefect, local_score_eq_weight_sub_twice_defect, Finset.sum_sub_distrib, ← Finset.mul_sum]
  push_cast
  ring

theorem target_natDegree_le_pairDegree (l : OnePoint k) (f g : k[X]) : (targetPolynomial l f g).natDegree ≤ pairDegree f g :=
  natDegree_targetPolynomial_le2 l (le_max_left _ _) (le_max_right _ _)

variable {a : ι → ℕ} {N : Finset ι} {b l : ι → OnePoint k} {D D' : ℕ} {x y x' y' f g : k[X]}

theorem exists_multiple_in_coefficientSpace (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (f g : k[X]) :
    ∃ c : k[X], c ≠ 0 ∧ coefficientSpace a N b l (pairDefect a N b l f g) (c * f) (c * g) := by
  classical
  have h : coefficientSpace (fun v => a v - localPairDefect (a v) (b v) (l v) f g) N b l (pairDegree f g) f g := by
    refine ⟨le_max_left _ _, le_max_right _ _, fun v _ => (vanishes_iff_zero_or_le_order (target_natDegree_le_pairDegree _ f g)).2 ?_⟩
    unfold localPairDefect
    split_ifs with h0
    · exact Or.inl h0
    · exact Or.inr (by omega)
  exact ⟨_, vanishingProduct_ne_zero _ N b, h.mul (natDegree_vanishingProduct_le _ N b) (fun v hWitness =>
      vanishesToOrder_vanishingProduct _ b hWitness)
    fun v _ => by omega⟩

theorem sum_le_defect_add_degree_of_det_ne (hb : Set.InjOn b N) (h : coefficientSpace a N b l D x y) (hNonzero : f * y ≠ g * x) :
    ∑ v ∈ N, a v ≤ pairDefect a N b l f g + D := by
  obtain ⟨c, hc, hs⟩ := exists_multiple_in_coefficientSpace a N b l f g
  refine hs.val_sum_le_log_card hb h fun e => mul_ne_zero hc (sub_ne_zero.2 hNonzero) ?_
  rw [← e]
  ring

theorem exists_multiple_of_coprime_cross_eq (hfg : IsCoprime f g) (e : f * y = g * x) : ∃ c, x = c * f ∧ y = c * g := by
  obtain ⟨p, q, hpq⟩ := hfg
  exact ⟨p * x + q * y, by linear_combination (-x) * hpq - q * e, by linear_combination (-y) * hpq + p * e⟩

theorem pairDegree_mul_of_coprime {c : k[X]} (hc : c ≠ 0) (hfg : IsCoprime f g) :
    pairDegree (c * f) (c * g) = c.natDegree + pairDegree f g := by
  unfold pairDegree
  by_cases hf : f = 0
  · have hg : g ≠ 0 := hfg.ne_zero_or_ne_zero.resolve_left (not_not.2 hf)
    simp [hf, natDegree_mul hc hg]
  by_cases hg : g = 0
  · simp [hg, natDegree_mul hc hf]
  rw [natDegree_mul hc hf, natDegree_mul hc hg]
  omega

theorem pairDefect_le_degree_of_multiple (hb : Set.InjOn b N) (hfg : IsCoprime f g) {c : k[X]} (hc : c ≠ 0)
    (h : coefficientSpace a N b l D (c * f) (c * g)) : pairDefect a N b l f g ≤ D := by
  have hD : c.natDegree + pairDegree f g ≤ D := pairDegree_mul_of_coprime hc hfg ▸ max_le h.hDegX3 h.hDegY4
  obtain ⟨E, rfl⟩ : ∃ E, D = E + pairDegree f g := ⟨D - pairDegree f g, by omega⟩
  have hE : c.natDegree ≤ E := by omega
  have hWitness : ∀ v ∈ N, VanishesToOrder (b v) E (localPairDefect (a v) (b v) (l v) f g) c := fun v hWitness => by
    unfold localPairDefect
    split_ifs with h0
    · exact vanishesToOrder_zero_order _ _ _
    · have h1 := (vanishes_iff_le_order_of_ne_zero (targetPolynomial_mul (l v) c f g ▸ mul_ne_zero hc h0)
        (h.generatorPencil v)).1 (h.transfer_coefficient_sum_vanishing v hWitness)
      rw [targetPolynomial_mul, projectiveVanishingOrder_mul _ hE (target_natDegree_le_pairDegree _ f g) hc h0] at h1
      exact (vanishes_iff_le_order_of_ne_zero hc hE).2 (by omega)
  obtain ⟨e, -, he, -⟩ := exists_vanishingProduct_quotient _ b N hb hc hE hWitness
  unfold pairDefect
  omega

theorem pairDefect_eq_of_complementary_degrees (hb : Set.InjOn b N) (h : coefficientSpace a N b l D x y) (h' :
    coefficientSpace a N b l D' x' y')
    (hD : D + D' = ∑ v ∈ N, a v) (hd : x * y' - y * x' ≠ 0) (hfg : IsCoprime f g) (e : f * y = g * x) :
    pairDefect a N b l f g = D := by
  obtain ⟨c, rfl, rfl⟩ := exists_multiple_of_coprime_cross_eq hfg e
  have hc : c ≠ 0 := fun e => hd (by simp [e])
  have hNonzero : f * y' ≠ g * x' := fun e => hd (by linear_combination c * e)
  have h1 := sum_le_defect_add_degree_of_det_ne hb h' hNonzero
  have h2 := pairDefect_le_degree_of_multiple hb hfg hc h
  omega

theorem exists_model_for_weighted_support (x y : k[X]) : ∃ f g : k[X], IsCoprime f g ∧ f * y = g * x := by
  classical
  obtain ⟨f, g, hf, hg, hu⟩ := extract_gcd x y
  exact ⟨f, g, (gcd_isUnit_iff f g).1 hu, by linear_combination f * hg - g * hf⟩

theorem ratio_mul_left_of_ne_zero {u : k} (hu : u ≠ 0) (s t : k) : ratio_const_of_sq_eq (u * s) (u * t) = ratio_const_of_sq_eq s t := by
  unfold ratio_const_of_sq_eq
  by_cases hs : s = 0
  · simp [hs]
  · rw [ite_eq_right hs, ite_eq_right (mul_ne_zero hu hs), mul_div_mul_left _ _ hu]

theorem projectivePairEval_const_mul {u : k} (hu : u ≠ 0) (f g : k[X]) : projectivePairEval (C u * f) (C u * g) =
    projectivePairEval f g := by
  funext s
  induction s using OnePoint.rec with
  | infty => simp [projectivePairEval, pairDegree, natDegree_C_mul hu, ratio_mul_left_of_ne_zero hu]
  | coe v => simp [projectivePairEval, ratio_mul_left_of_ne_zero hu]

theorem local_score_weight_lipschitz (a a' : ℕ) (b l : OnePoint k) (f g : k[X]) :
    |localPairScore a b l f g - localPairScore a' b l f g| ≤ |(a : ℤ) - a'| := by
  unfold localPairScore
  split_ifs
  · exact le_rfl
  · rw [abs_le]
    rcases abs_cases ((a : ℤ) - a') with h | h <;> omega

end AuxiliaryTheory.PrimeCoordinates.ProjectiveInterpolation
