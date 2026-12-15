/- Reading edition
Proves weighted homogeneity of Witt matrix substitutions and translates monomial weights
into tuple sums to apply a counting hypothesis in the auxiliary polynomial construction.
-/

import P.ExplicitBounds.W.WittWeightCountingAndFactorization
import P.CoordinateModels.W.WittWeightFiltrationsAndAnnihilators
import Q.AdditionalResults.T.TeichmullerScalingAndFilteredWitt

noncomputable section
namespace ArithBounds.SubspaceTheorem2.AuxiliaryPolynomial
open ArithmeticCore ArithmeticCore.Roth2 ArithmeticCore.Roth2.Subspace2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore

section Grading
variable {σ τ K : Type} [CommRing K] {M : Type} [AddCommMonoid M]

private theorem aeval_is_weighted_homogeneous {w : σ → M} {w' : τ → M} {g : σ → MvPolynomial τ K}
    (hg : ∀ v, (g v).IsWeightedHomogeneous w' (w v)) {R : MvPolynomial σ K} {n : M}
    (hR : R.IsWeightedHomogeneous w n) : (aeval g R).IsWeightedHomogeneous w' n := by
  classical
  rw [R.as_sum, map_sum]
  refine IsWeightedHomogeneous.sum _ _ _ fun a ha => ?_
  rw [aeval_monomial, algebraMap_eq, ← hR (mem_support_iff.1 ha), Finsupp.weight_apply, Finsupp.sum]
  refine IsWeightedHomogeneous.C_mul ?_ _
  rw [Finsupp.prod]
  exact IsWeightedHomogeneous.prod _ _ _ fun v _ => (hg v).pow _

variable (K) in
private def homogeneousFiltration (w : σ → ℤ) : WittAuxiliary.Filtration2 (MvPolynomial σ K) where
  F z := (weightedHomogeneousSubmodule K w z).toAddSubgroup
  one := isWeightedHomogeneous_one K w
  mul ha hb := IsWeightedHomogeneous.mul ha hb

private theorem mem_homogeneous_filtration_iff {w : σ → ℤ} {z : ℤ} {R : MvPolynomial σ K} :
    R ∈ (homogeneousFiltration K w).F z ↔ R.IsWeightedHomogeneous w z := Iff.rfl
end Grading

section Frames
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private def wittCoordWeight (p : ℕ) {ι : Type} {dep : ι → ℕ} : CoordIndex dep → ℤ := fun v => (p : ℤ) ^ v.1.2

private theorem witt_substitution_eq_matrix_action (m N : ℕ) (matrix2 : Matrix (Fin N) (Fin N) (WittVector p K)) :
    matrixActionFamily p K m N matrix2 = WittAuxiliary.act2 matrix2 (wittVariables p (fun _ : Fin N => m + 1) K) := by
  funext i
  simp only [matrixActionFamily, WittAuxiliary.act2, Matrix.mulVec, dotProduct, Matrix.map_apply,
      WittAuxiliary.constantLift, algebraMap_eq]

private theorem witt_variable_homogeneous_degree (m N : ℕ) (l : Fin N) :
    WittAuxiliary.HasWittDegreeBound (homogeneousFiltration K (wittCoordWeight p (dep := fun _ : Fin N => m + 1))) 1 m
        (wittVariables p (fun _ : Fin N => m + 1) K l) := by
  intro j hj
  simp only [wittVariables, WittVector.coeff_mk, dif_pos (Nat.lt_succ_of_le hj), mem_homogeneous_filtration_iff, one_mul]
  exact isWeightedHomogeneous_X K _ _

private theorem matrix_action_coeff_homogeneous (m N : ℕ)
    (matrix2 : Matrix (Fin N) (Fin N) (WittVector p K))
    (v : CoordIndex fun _ : Fin N => m + 1) :
    ((matrixActionFamily p K m N matrix2 v.1.1).coeff v.1.2).IsWeightedHomogeneous (wittCoordWeight p) (wittCoordWeight p v) := by
  have h := WittAuxiliary.HasWittDegreeBound.act2 (Φ := homogeneousFiltration K (wittCoordWeight p)) (k := K)
      (fun c => isWeightedHomogeneous_C _ c) matrix2
    (fun l => witt_variable_homogeneous_degree m N l) v.1.1 v.1.2 (Nat.le_of_lt_succ v.2)
  rw [mem_homogeneous_filtration_iff, one_mul] at h
  rw [witt_substitution_eq_matrix_action]
  exact h
end Frames

section Count
variable {N m : ℕ}

private def productEquivWittCoord : Fin N × Fin (m + 1) ≃ CoordIndex (fun _ : Fin N => m + 1) where
  toFun x := ⟨(x.1, x.2.1), x.2.2⟩
  invFun v := (v.1.1, ⟨v.1.2, v.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem product_equiv_witt_coord_apply (x : Fin N × Fin (m + 1)) : productEquivWittCoord x = ⟨(x.1, x.2.1), x.2.2⟩ := rfl

private def multiIndexEquivTuples : WittMultiIndex (fun _ : Fin N => m + 1) ≃ (Fin N → Fin (m + 1) → ℕ) :=
  Finsupp.equivFunOnFinite.trans
    { toFun := fun f k j => f (productEquivWittCoord (k, j))
      invFun := fun α v => α (productEquivWittCoord.symm v).1 (productEquivWittCoord.symm v).2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private theorem finsupp_weight_eq_double_sum {R : Type} [AddCommMonoid R] (w : CoordIndex (fun _ : Fin N => m + 1) → R)
    (a : WittMultiIndex fun _ : Fin N => m + 1) :
    Finsupp.weight w a = ∑ k : Fin N, ∑ j : Fin (m + 1), multiIndexEquivTuples a k j • w (productEquivWittCoord (k, j)) := by
  calc Finsupp.weight w a = ∑ v, a v • w v := by
        rw [Finsupp.weight_apply]
        exact Finsupp.sum_fintype _ _ fun _ => zero_smul _ _
    _ = ∑ x : Fin N × Fin (m + 1), multiIndexEquivTuples a x.1 x.2 • w (productEquivWittCoord (x.1, x.2)) :=
        (Fintype.sum_equiv productEquivWittCoord _ _ fun _ => rfl).symm
    _ = _ := Fintype.sum_prod_type' (fun k j => multiIndexEquivTuples a k j • w (productEquivWittCoord (k, j)))

variable {p : ℕ} [Fact p.Prime]

private theorem witt_weight_eq_sum_tuple_weights (a : WittMultiIndex fun _ : Fin N => m + 1) :
    Finsupp.weight (wittCoordWeight p) a = ((∑ k, pWeightedSum p (multiIndexEquivTuples a k) : ℕ) : ℤ) := by
  rw [finsupp_weight_eq_double_sum]
  simp only [pWeightedSum, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  simp [wittCoordWeight, product_equiv_witt_coord_apply, mul_comm]

private theorem index_weight_eq_weighted_tuple_sum (ω : Fin N → ℝ) (a : WittMultiIndex fun _ : Fin N => m + 1) :
    indexWeight p ω a = (∑ k, ω k * (pWeightedSum p (multiIndexEquivTuples a k) : ℝ)) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [indexWeight, finsupp_weight_eq_double_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [pWeightedSum, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [coordWeight, product_equiv_witt_coord_apply, nsmul_eq_mul, pow_succ]
  field_simp

private theorem indicator_weight_eq_tuple_ratio (i : Fin N) (a : WittMultiIndex fun _ : Fin N => m + 1) :
    indexWeight p (indicatorWeight2 {i}) a = (pWeightedSum p (multiIndexEquivTuples a i) : ℝ) / (p : ℝ) ^ m := by
  rw [index_weight_eq_weighted_tuple_sum]
  congr 1
  simp [indicatorWeight2]
end Count

theorem aux_poly_of_tuple_counting : PolynomialExistenceFromCounting := by
  classical
  intro hExistsS p _ K _ _ N q b X m θ matrix2 hN hb hX hm hθ
  obtain ⟨S, hS, hSBound⟩ := hExistsS p N q b X m θ (Fact.out : p.Prime).two_le hN hb hX hm hθ
  have hq : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have hfin : {a : Fin N → Fin (m + 1) → ℕ | ∑ k, pWeightedSum p (a k) = S}.Finite :=
    Set.finite_of_ncard_pos (lt_of_le_of_lt (Nat.zero_le _) hSBound)
  have hWeightFibers : ∀ i : Fin N, {a : Fin N → Fin (m + 1) → ℕ | ∑ k, pWeightedSum p (a k) = S ∧
      (pWeightedSum p (a i) : ℝ) < (m + 1) * (1 - 1 / X) * θ * p ^ m}.Finite := fun i =>
    hfin.subset fun a ha => by
      simp only [Set.mem_setOf_eq] at ha ⊢
      exact ha.1
  obtain ⟨indexSet, hCardLe, hToNNReal⟩ : ∃ indexSet : Finset (WittMultiIndex fun _ : Fin N => m + 1),
      (∀ a, a ∈ indexSet ↔ ∑ k, pWeightedSum p (multiIndexEquivTuples a k) = S) ∧
      indexSet.card = Set.ncard {a : Fin N → Fin (m + 1) → ℕ | ∑ k, pWeightedSum p (a k) = S} :=
    ⟨hfin.toFinset.map multiIndexEquivTuples.symm.toEmbedding, fun a => by
      simp only [Finset.mem_map_equiv, Equiv.symm_symm, Set.Finite.mem_toFinset, Set.mem_setOf_eq],
      by rw [Finset.card_map, Set.ncard_eq_toFinset_card _ hfin]⟩
  obtain ⟨block, hBlockBound, hSupport6⟩ : ∃ block : Fin N → Finset (WittMultiIndex fun _ : Fin N => m + 1),
      (∀ i a, a ∈ block i ↔ ∑ k, pWeightedSum p (multiIndexEquivTuples a k) = S ∧
        (pWeightedSum p (multiIndexEquivTuples a i) : ℝ) < (m + 1) * (1 - 1 / X) * θ * p ^ m) ∧
      ∀ i, (block i).card = Set.ncard {a : Fin N → Fin (m + 1) → ℕ | ∑ k, pWeightedSum p (a k) = S ∧
        (pWeightedSum p (a i) : ℝ) < (m + 1) * (1 - 1 / X) * θ * p ^ m} :=
    ⟨fun i => (hWeightFibers i).toFinset.map multiIndexEquivTuples.symm.toEmbedding, fun i a => by
      simp only [Finset.mem_map_equiv, Equiv.symm_symm, Set.Finite.mem_toFinset, Set.mem_setOf_eq],
      fun i => by rw [Finset.card_map, Set.ncard_eq_toFinset_card _ (hWeightFibers i)]⟩
  have hlt : q * ∑ i, (block i).card < indexSet.card := by
    rw [hToNNReal]
    simp only [hSupport6]
    exact hSBound
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ({a // a ∈ indexSet} → K) →ₗ[K] CoordPolynomial K fun _ : Fin N => m + 1,
      ∀ c, Φ c = ∑ a, c a • monomial (a : WittMultiIndex fun _ : Fin N => m + 1) (1 : K) :=
    ⟨Fintype.linearCombination K fun a => monomial (a : WittMultiIndex fun _ : Fin N => m + 1) (1 : K),
        fun _ => rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : ({a // a ∈ indexSet} → K) →ₗ[K] ((Σ x : Fin q × Fin N, {a // a ∈ block x.2}) → K),
      ∀ c j, L c j = (ev K (fun _ : Fin N => m + 1) (matrixActionFamily p K m N (matrix2 j.1.1)) (Φ c)).coeff
        (j.2 : WittMultiIndex fun _ : Fin N => m + 1) :=
    ⟨LinearMap.pi fun j => (lcoeff K (j.2 : WittMultiIndex fun _ : Fin N => m + 1)).comp
      ((ev K (fun _ : Fin N => m + 1) (matrixActionFamily p K m N (matrix2 j.1.1))).toLinearMap.comp Φ),
          fun _ _ => rfl⟩
  have hSigmaCard : Fintype.card (Σ x : Fin q × Fin N, {a // a ∈ block x.2}) = q * ∑ i, (block i).card := by
    rw [Fintype.card_sigma, Fintype.sum_prod_type]
    simp only [Fintype.card_coe, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hrank : Module.finrank K ((Σ x : Fin q × Fin N, {a // a ∈ block x.2}) → K) <
      Module.finrank K ({a // a ∈ indexSet} → K) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, hSigmaCard,
        Fintype.card_coe]
    exact hlt
  obtain ⟨c, hc, hc0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt (f := L) hrank)
  rw [LinearMap.mem_ker] at hc
  have hcoeff : ∀ a, (Φ c).coeff a = if h : a ∈ indexSet then c ⟨a, h⟩ else 0 := by
    intro a
    rw [hΦ, coeff_sum]
    simp only [coeff_smul, coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
    split_ifs with h
    · rw [Finset.sum_eq_single_of_mem ⟨a, h⟩ (Finset.mem_univ _) fun b _ hb =>
        if_neg fun e => hb (Subtype.ext e)]
      exact if_pos rfl
    · exact Finset.sum_eq_zero fun b _ => if_neg fun e => h (by rw [← e]; exact b.2)
  have hsupp : ∀ a ∈ (Φ c).support, a ∈ indexSet := fun a ha => by
    by_contra h
    rw [mem_support_iff, hcoeff, dif_neg h] at ha
    exact ha rfl
  have hP0 : Φ c ≠ 0 := by
    obtain ⟨a, ha⟩ := Function.ne_iff.1 hc0
    intro h
    have h' := hcoeff a.1
    rw [h, dif_pos a.2] at h'
    exact ha (by simpa using h'.symm)
  have hhom : (Φ c).IsWeightedHomogeneous (wittCoordWeight p) (S : ℤ) := fun a ha => by
    rw [witt_weight_eq_sum_tuple_weights, (hCardLe a).1 (hsupp a (mem_support_iff.2 ha))]
  refine ⟨Φ c, (S : ℝ) / (p : ℝ) ^ m, hP0, ?_, (div_le_iff₀ hq).2 hS, fun f i => ?_⟩
  · refine mem_exactWeight_iff.2 fun a ha => ?_
    rw [index_weight_eq_weighted_tuple_sum]
    simp only [Pi.one_apply, one_mul]
    rw [← Nat.cast_sum, (hCardLe a).1 (hsupp a ha)]
  · refine mem_weightedDegGeOne.2 fun a ha => ?_
    have hQ := aeval_is_weighted_homogeneous (matrix_action_coeff_homogeneous m N (matrix2 f)) hhom
    have hw : Finsupp.weight (wittCoordWeight p) a = (S : ℤ) := hQ (mem_support_iff.1 ha)
    rw [witt_weight_eq_sum_tuple_weights, Nat.cast_inj] at hw
    by_contra hOff2
    have hlt' : (pWeightedSum p (multiIndexEquivTuples a i) : ℝ) < (m + 1) * (1 - 1 / X) * θ * p ^ m := by
      rw [← div_lt_iff₀ hq, ← indicator_weight_eq_tuple_ratio i a]
      exact not_le.1 hOff2
    have h0 := congrFun hc ⟨(f, i), ⟨a, (hBlockBound i a).2 ⟨hw, hlt'⟩⟩⟩
    rw [hL, Pi.zero_apply] at h0
    exact (mem_support_iff.1 ha) h0

end ArithBounds.SubspaceTheorem2.AuxiliaryPolynomial
