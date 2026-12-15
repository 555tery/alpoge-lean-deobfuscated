/- Reading edition
Establishes that shear substitutions preserve total degree, have bounded coefficient norm,
are mutually inverse and commute with later partial derivatives. It then shows that a
suitable shear makes a polynomial leading in its last variable.
-/

import Mathlib
import P.AdditionalResults.E.EliminationFrameworkDefinitions
import P.AdditionalResults.P.PolynomialCoefficientNormAndDegreeBounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.E

open MvPolynomial CyclicIsogenyBounds.G

namespace Auxiliary29

variable {n : ℕ}

theorem isHomogeneous_shear (j : Fin n) (c : Fin n → ℕ) (i : Fin n) : (shearMap j c i).IsHomogeneous 1 := by
  unfold shearMap
  split_ifs
  · exact (isHomogeneous_X (R := ℤ) i).add (isHomogeneous_C_mul_X _ _)
  · exact isHomogeneous_X (R := ℤ) i

theorem isHomogeneous_shearInverse (j : Fin n) (c : Fin n → ℕ) (i : Fin n) :
    (shearInverse2 j c i).IsHomogeneous 1 := by
  unfold shearInverse2
  split_ifs
  · exact (isHomogeneous_X (R := ℤ) i).sub (isHomogeneous_C_mul_X _ _)
  · exact isHomogeneous_X (R := ℤ) i

theorem coeffNorm_X (i : Fin n) : mvPolynomialCoeffNorm (X i : MvPolynomial (Fin n) ℤ) = 1 := by
  rw [X, Bounds20.coeff_norm_monomial4]; rfl

theorem C_mul_X_eq_monomial2 (a : ℤ) (i : Fin n) :
    (C a * X i : MvPolynomial (Fin n) ℤ) = monomial (Finsupp.single i 1) a := by
  rw [X, C_mul_monomial, mul_one]

theorem coeffNorm_shear_le (j : Fin n) (c : Fin n → ℕ) (b : ℕ) (hc : ∀ i, c i ≤ b) (i : Fin n) :
    mvPolynomialCoeffNorm (shearMap j c i) ≤ b + 1 := by
  unfold shearMap
  split_ifs
  · calc mvPolynomialCoeffNorm (X i + C (c i : ℤ) * X j)
        ≤ mvPolynomialCoeffNorm (X i : MvPolynomial (Fin n) ℤ) + mvPolynomialCoeffNorm (C (c i : ℤ) * X j : MvPolynomial (Fin n) ℤ) :=
          Bounds20.coeffNorm_add_le9 _ _
      _ ≤ b + 1 := by
          rw [coeffNorm_X, C_mul_X_eq_monomial2, Bounds20.coeff_norm_monomial4, Int.natAbs_natCast]
          have := hc i; omega
  · rw [coeffNorm_X]; omega

theorem coeffNorm_inverseShear_le (j : Fin n) (c : Fin n → ℕ) (b : ℕ) (hc : ∀ i, c i ≤ b) (i : Fin n) :
    mvPolynomialCoeffNorm (shearInverse2 j c i) ≤ b + 1 := by
  unfold shearInverse2
  split_ifs
  · have e : (X i - C (c i : ℤ) * X j : MvPolynomial (Fin n) ℤ) = X i + C (-(c i : ℤ)) * X j := by
      rw [C_neg, neg_mul, sub_eq_add_neg]
    rw [e]
    calc mvPolynomialCoeffNorm (X i + C (-(c i : ℤ)) * X j)
        ≤ mvPolynomialCoeffNorm (X i : MvPolynomial (Fin n) ℤ) +
            mvPolynomialCoeffNorm (C (-(c i : ℤ)) * X j : MvPolynomial (Fin n) ℤ) := Bounds20.coeffNorm_add_le9 _ _
      _ ≤ b + 1 := by
          rw [coeffNorm_X, C_mul_X_eq_monomial2, Bounds20.coeff_norm_monomial4, Int.natAbs_neg, Int.natAbs_natCast]
          have := hc i; omega
  · rw [coeffNorm_X]; omega

theorem shear_bind_inverseShear (j : Fin n) (c : Fin n → ℕ) (H : MvPolynomial (Fin n) ℤ) :
    bind₁ (shearMap j c) (bind₁ (shearInverse2 j c) H) = H := by
  have h : (fun i => bind₁ (shearMap j c) (shearInverse2 j c i)) = X := by
    funext i
    unfold shearInverse2
    split_ifs with hi
    · simp [shearMap, hi]
    · simp [shearMap, hi]
  rw [bind₁_bind₁, h, bind₁_X_left, AlgHom.id_apply]

theorem inverseShear_bind_shear (j : Fin n) (c : Fin n → ℕ) (H : MvPolynomial (Fin n) ℤ) :
    bind₁ (shearInverse2 j c) (bind₁ (shearMap j c) H) = H := by
  have h : (fun i => bind₁ (shearInverse2 j c) (shearMap j c i)) = X := by
    funext i
    unfold shearMap
    split_ifs with hi
    · simp [shearInverse2, hi]
    · simp [shearInverse2, hi]
  rw [bind₁_bind₁, h, bind₁_X_left, AlgHom.id_apply]

theorem totalDegree_shear (j : Fin n) (c : Fin n → ℕ) (H : MvPolynomial (Fin n) ℤ) :
    (bind₁ (shearMap j c) H).totalDegree = H.totalDegree := by
  apply le_antisymm
  · exact (polynomial_substitution_bounds _ _ H _).2 (fun i => (isHomogeneous_shear j c i).totalDegree_le)
  · calc H.totalDegree = (bind₁ (shearInverse2 j c) (bind₁ (shearMap j c) H)).totalDegree := by
          rw [inverseShear_bind_shear]
      _ ≤ _ := (polynomial_substitution_bounds _ _ _ _).2 (fun i => (isHomogeneous_shearInverse j c i).totalDegree_le)

theorem totalDegree_inverseShear (j : Fin n) (c : Fin n → ℕ) (H : MvPolynomial (Fin n) ℤ) :
    (bind₁ (shearInverse2 j c) H).totalDegree = H.totalDegree := by
  apply le_antisymm
  · exact (polynomial_substitution_bounds _ _ H _).2 (fun i => (isHomogeneous_shearInverse j c i).totalDegree_le)
  · calc H.totalDegree = (bind₁ (shearMap j c) (bind₁ (shearInverse2 j c) H)).totalDegree := by
          rw [shear_bind_inverseShear]
      _ ≤ _ := (polynomial_substitution_bounds _ _ _ _).2 (fun i => (isHomogeneous_shear j c i).totalDegree_le)

theorem homogeneousComponent_bind_linear (f : Fin n → MvPolynomial (Fin n) ℤ) (hf : ∀ i, (f i).IsHomogeneous 1) (D : ℕ)
    (F : MvPolynomial (Fin n) ℤ) :
    homogeneousComponent D (bind₁ f F) = bind₁ f (homogeneousComponent D F) := by
  conv_lhs => rw [← sum_homogeneousComponent F]
  rw [map_sum, map_sum]
  have hk : ∀ k, homogeneousComponent D (bind₁ f (homogeneousComponent k F)) =
      if D = k then bind₁ f (homogeneousComponent k F) else 0 := by
    intro k
    apply homogeneousComponent_of_mem
    have := (homogeneousComponent_isHomogeneous k F).aeval f hf
    rw [one_mul, aeval_eq_bind₁] at this
    exact (mem_homogeneousSubmodule _ _).mpr this
  simp_rw [hk]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [homogeneousComponent_eq_zero, map_zero]
    simp only [Finset.mem_range, not_lt] at h
    omega

theorem eval_single_eq_coeff_of_homogeneous (j : Fin n) (D : ℕ) (F : MvPolynomial (Fin n) ℤ) (hF : F.IsHomogeneous D) :
    eval (Pi.single j 1) F = F.coeff (Finsupp.single j D) := by
  rw [eval_eq']
  have key : ∀ d ∈ F.support, F.coeff d * ∏ i, (Pi.single j (1 : ℤ) : Fin n → ℤ) i ^ d i =
      if d = Finsupp.single j D then F.coeff d else 0 := by
    intro d hd
    have hdeg : ∑ i ∈ d.support, d i = D := (hF.degree_eq_sum_deg_support hd).symm
    split_ifs with h
    · rw [Finset.prod_eq_one, mul_one]
      intro i _
      by_cases hij : i = j
      · rw [hij]; simp
      · simp [Pi.single_apply, hij, h, Finsupp.single_apply, Ne.symm hij]
    · obtain ⟨i, hij, hi⟩ : ∃ i, i ≠ j ∧ d i ≠ 0 := by
        by_contra hNonzero
        simp only [not_exists, not_and, not_not] at hNonzero
        apply h
        have hd' : d = Finsupp.single j (d j) := by
          ext i
          by_cases hij : i = j
          · rw [hij]; simp
          · rw [Finsupp.single_apply, if_neg (Ne.symm hij), hNonzero i hij]
        have h2 : (Finsupp.single j (d j)).degree = D := by
          rw [← hd']; exact hdeg
        rw [Finsupp.degree_single] at h2
        rw [hd', h2]
      rw [Finset.prod_eq_zero (Finset.mem_univ i), mul_zero]
      simp [Pi.single_apply, hij, hi]
  rw [Finset.sum_congr rfl key, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [mem_support_iff, not_not] at h
    exact h.symm

theorem coeff_single_eq_eval_component (j : Fin n) (D : ℕ) (F : MvPolynomial (Fin n) ℤ) :
    F.coeff (Finsupp.single j D) = eval (Pi.single j 1) (homogeneousComponent D F) := by
  rw [eval_single_eq_coeff_of_homogeneous j D _ (homogeneousComponent_isHomogeneous D F), coeff_homogeneousComponent,
    if_pos (Finsupp.degree_single _ _)]

theorem eval_bind2 (x : Fin n → ℤ) (f : Fin n → MvPolynomial (Fin n) ℤ) (p : MvPolynomial (Fin n) ℤ) :
    eval x (bind₁ f p) = eval (fun i => eval x (f i)) p :=
  eval₂Hom_bind₁ _ _ _ _

theorem coeff_single_bind_shear (j : Fin n) (c : Fin n → ℕ) (D : ℕ) (F : MvPolynomial (Fin n) ℤ) (j' : Fin n) :
    (bind₁ (shearMap j c) F).coeff (Finsupp.single j' D) =
      eval (fun i => eval (Pi.single j' 1) (shearMap j c i)) (homogeneousComponent D F) := by
  rw [coeff_single_eq_eval_component, homogeneousComponent_bind_linear _ (isHomogeneous_shear j c), eval_bind2]

theorem shear_eval_single_of_lt (j j' : Fin n) (hj : j < j') (c : Fin n → ℕ) :
    (fun i => eval (Pi.single j' 1) (shearMap j c i)) = Pi.single j' 1 := by
  funext i
  unfold shearMap
  split_ifs with hi
  · simp [Pi.single_apply, (hi.trans hj).ne, hj.ne]
  · simp

theorem vars_shear_entry (j : Fin n) (c : Fin n → ℕ) (i k : Fin n) (hk : k ∈ (shearMap j c i).vars) :
    k = i ∨ k = j := by
  classical
  unfold shearMap at hk
  split_ifs at hk
  · rcases Finset.mem_union.mp (vars_add_subset _ _ hk) with h | h
    · left; simpa [vars_X] using h
    · right
      have := vars_mul _ _ h
      rw [vars_C, Finset.empty_union, vars_X] at this
      simpa using this
  · left; simpa [vars_X] using hk

theorem shear_preserves_leading_of_lt (j j' : Fin n) (hj : j < j') (c : Fin n → ℕ) (H : MvPolynomial (Fin n) ℤ)
    (hL : IsLeadingInVar j' H) : IsLeadingInVar j' (bind₁ (shearMap j c) H) := by
  classical
  refine ⟨?_, ?_⟩
  · intro k hk
    have := vars_bind₁ (shearMap j c) H hk
    rw [Finset.mem_biUnion] at this
    obtain ⟨i, hi, hk'⟩ := this
    have hi' := hL.1 hi
    simp only [indicesLe, Finset.mem_filter, Finset.mem_univ, true_and] at hi' ⊢
    rcases vars_shear_entry j c i k hk' with rfl | rfl
    · exact hi'
    · exact hj.le
  · rw [totalDegree_shear, coeff_single_bind_shear, shear_eval_single_of_lt j j' hj c, ← coeff_single_eq_eval_component]
    exact hL.2

theorem pderiv_shear_comm_of_lt (j j' : Fin n) (hj : j < j') (c : Fin n → ℕ) (H : MvPolynomial (Fin n) ℤ) :
    pderiv j' (bind₁ (shearMap j c) H) = bind₁ (shearMap j c) (pderiv j' H) := by
  classical
  induction H using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p k ih =>
    have hk : pderiv j' (shearMap j c k) = bind₁ (shearMap j c) (pderiv j' (X k)) := by
      unfold shearMap
      by_cases hkj : k = j'
      · subst hkj
        have : ¬ k < j := not_lt.mpr hj.le
        simp [pderiv_X, this]
      · split_ifs with hk
        · simp [pderiv_X, Pi.single_apply, hkj, hj.ne]
        · simp [pderiv_X, Pi.single_apply, hkj]
    simp only [map_mul, pderiv_mul, ih, bind₁_X_right, map_add, hk]

end Auxiliary29

open Auxiliary29 in
theorem noetherian_points : ShearPreservesBounds := by
  intro n j c b hc H
  exact ⟨totalDegree_shear j c H, totalDegree_inverseShear j c H,
    (polynomial_substitution_bounds _ _ H (shearMap j c)).1 (b + 1) (by omega) (coeffNorm_shear_le j c b hc),
    (polynomial_substitution_bounds _ _ H (shearInverse2 j c)).1 (b + 1) (by omega) (coeffNorm_inverseShear_le j c b hc),
    shear_bind_inverseShear j c H, inverseShear_bind_shear j c H,
    fun j' hj => ⟨shear_preserves_leading_of_lt j j' hj c H, pderiv_shear_comm_of_lt j j' hj c H⟩⟩


namespace Auxiliary29

variable {n : ℕ}

noncomputable def leadingSubstitution (j : Fin n) : Fin n → MvPolynomial (Fin n) ℤ :=
  fun i => if i < j then X i else if i = j then 1 else 0

def truncatedPoint {L : Type} [Zero L] [One L] (j : Fin n) (x : Fin n → L) : Fin n → L :=
  fun i => if i < j then x i else if i = j then 1 else 0

noncomputable def affineLinearForm {L : Type} [Field L] (j : Fin n) (relativeMass : L) (l1 : Fin n → L) :
    MvPolynomial (Fin n) L :=
  C relativeMass + ∑ i ∈ Finset.univ.filter (fun i => i < j), C (l1 i) * X i

theorem eval_affineLinearForm {L : Type} [Field L] (j : Fin n) (relativeMass : L) (l1 : Fin n → L) (x : Fin n → L) :
    eval x (affineLinearForm j relativeMass l1) = relativeMass + ∑ i ∈ Finset.univ.filter (fun i => i < j), l1 i * x i := by
  simp [affineLinearForm, map_sum]

theorem affineLinearForm_ne_zero {L : Type} [Field L] (j : Fin n) (relativeMass : L) (l1 : Fin n → L)
    (hl : relativeMass ≠ 0 ∨ ∃ i, i < j ∧ l1 i ≠ 0) : affineLinearForm j relativeMass l1 ≠ 0 := by
  have key : ∃ x, eval x (affineLinearForm j relativeMass l1) ≠ 0 := by
    by_cases h0 : relativeMass = 0
    · rcases hl with hNotZeroCase | ⟨i, hi, hli⟩
      · exact absurd h0 hNotZeroCase
      · refine ⟨Pi.single i 1, ?_⟩
        rw [eval_affineLinearForm, h0, zero_add, Finset.sum_eq_single i]
        · simpa using hli
        · intro k _ hk; simp [Pi.single_apply, hk]
        · intro hni; simp [hi] at hni
    · exact ⟨0, by rw [eval_affineLinearForm]; simpa using h0⟩
  obtain ⟨x, hx⟩ := key
  intro h; apply hx; rw [h, map_zero]

theorem totalDegree_affineLinearForm_le {L : Type} [Field L] (j : Fin n) (relativeMass : L) (l1 : Fin n → L) :
    (affineLinearForm j relativeMass l1).totalDegree ≤ 1 := by
  unfold affineLinearForm
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · rw [totalDegree_C]; omega
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
    exact (isHomogeneous_C_mul_X _ _).totalDegree_le

theorem totalDegree_map_intCast_le {L : Type} [Field L] (p : MvPolynomial (Fin n) ℤ) :
    (map (Int.castRingHom L) p).totalDegree ≤ p.totalDegree := by
  unfold totalDegree
  exact Finset.sup_mono (support_map_subset _ _)

theorem intCast_eval {L : Type} [CommRing L] (v : Fin n → ℤ) (P : MvPolynomial (Fin n) ℤ) :
    (Int.castRingHom L) (eval v P) = eval (fun i => (v i : L)) (map (Int.castRingHom L) P) := by
  rw [eval_map]
  show (Int.castRingHom L) (eval₂ (RingHom.id ℤ) v P) = _
  rw [eval₂_comp_left, RingHom.comp_id]
  rfl

theorem eval_component_eq_of_agree {L : Type} [CommRing L] (j : Fin n) (G : MvPolynomial (Fin n) ℤ)
    (hG : G.vars ⊆ indicesLe j) (D : ℕ) (x y : Fin n → L) (hxy : ∀ i, i ≤ j → x i = y i) :
    eval x (map (Int.castRingHom L) (homogeneousComponent D G)) =
      eval y (map (Int.castRingHom L) (homogeneousComponent D G)) := by
  show eval₂ (RingHom.id L) x _ = eval₂ (RingHom.id L) y _
  apply eval₂_congr
  intro i d hi hd
  apply hxy
  have hd' : G.coeff d ≠ 0 := by
    rw [coeff_map, coeff_homogeneousComponent] at hd
    split_ifs at hd
    · intro h0; apply hd; rw [h0, map_zero]
    · exact absurd (map_zero _) hd
  have hWitness : i ∈ G.vars := (mem_vars_iff_mem_support i).mpr ⟨d, mem_support_iff.mpr hd', hi⟩
  have := hG hWitness
  simpa [indicesLe] using this

theorem eval_smul_of_homogeneous14 {L : Type} [Field L] (F : MvPolynomial (Fin n) L) (D : ℕ)
    (hF : F.IsHomogeneous D) (a : L) (x : Fin n → L) :
    eval (a • x) F = a ^ D * eval x F := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hdeg : ∑ i, d i = D := by
    rw [hF.degree_eq_sum_deg_support hd]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi; simpa using hi
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hdeg]
  ring

theorem homogeneousComponent_totalDegree_ne_zero5 (G : MvPolynomial (Fin n) ℤ) (hG : G ≠ 0) :
    homogeneousComponent G.totalDegree G ≠ 0 := by
  obtain ⟨d, hd, hdeg⟩ := Finset.exists_mem_eq_sup G.support (Finset.nonempty_iff_ne_empty.mpr (fun h => hG (support_eq_empty.mp h)))
    (fun s => s.sum fun _ e => e)
  have hDegreeEqTotal : d.degree = G.totalDegree := by
    unfold totalDegree; rw [hdeg]; rfl
  intro h0
  have : (homogeneousComponent G.totalDegree G).coeff d = G.coeff d := by
    rw [coeff_homogeneousComponent, if_pos hDegreeEqTotal]
  rw [h0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
  exact (mem_support_iff.mp hd) this.symm

theorem truncation_entry_totalDegree_le (j : Fin n) (i : Fin n) : (leadingSubstitution j i).totalDegree ≤ 1 := by
  unfold leadingSubstitution
  split_ifs
  · rw [totalDegree_X]
  · rw [totalDegree_one]; omega
  · rw [totalDegree_zero]; omega

theorem eval_bind_truncation {L : Type} [Field L] (j : Fin n) (P : MvPolynomial (Fin n) ℤ) (x : Fin n → L) :
    eval x (map (Int.castRingHom L) (bind₁ (leadingSubstitution j) P)) = eval (truncatedPoint j x) (map (Int.castRingHom L) P) := by
  rw [eval_map, eval_map]
  show eval₂Hom (Int.castRingHom L) x (bind₁ (leadingSubstitution j) P) = _
  rw [eval₂Hom_bind₁]
  show eval₂ (Int.castRingHom L) _ P = eval₂ (Int.castRingHom L) _ P
  congr 1
  funext i
  simp only [leadingSubstitution, truncatedPoint]
  split_ifs <;> simp

theorem exists_shear_making_leading (j : Fin n) (G : MvPolynomial (Fin n) ℤ) (hGNeZero2 : G ≠ 0) (hG : G.vars ⊆ indicesLe j)
    (L : Type) [Field L] [CharZero L] (relativeMass : L) (l1 : Fin n → L)
    (hl : relativeMass ≠ 0 ∨ ∃ i, i < j ∧ l1 i ≠ 0) :
    ∃ c : Fin n → ℕ, (∀ i, c i ≤ G.totalDegree + 1) ∧ (∀ i, j ≤ i → c i = 0) ∧
      relativeMass + ∑ i ∈ Finset.univ.filter (fun i => i < j), l1 i * (c i : L) ≠ 0 ∧
      IsLeadingInVar j (bind₁ (shearMap j c) G) := by
  classical
  obtain ⟨D, hD⟩ : ∃ D, D = G.totalDegree := ⟨_, rfl⟩
  rw [← hD]
  have hComponentNeZero : homogeneousComponent D G ≠ 0 := by rw [hD]; exact homogeneousComponent_totalDegree_ne_zero5 G hGNeZero2
  haveI : Infinite L := Infinite.of_injective (Nat.cast : ℕ → L) Nat.cast_injective
  have hMappedBindNeZero : map (Int.castRingHom L) (bind₁ (leadingSubstitution j) (homogeneousComponent D G)) ≠ 0 := by
    intro hQ
    have hEvalComponentZero : ∀ x : Fin n → L,
        eval (truncatedPoint j x) (map (Int.castRingHom L) (homogeneousComponent D G)) = 0 := by
      intro x; rw [← eval_bind_truncation, hQ, map_zero]
    have hXMulComponent : (X j : MvPolynomial (Fin n) L) *
        map (Int.castRingHom L) (homogeneousComponent D G) = 0 := by
      apply MvPolynomial.funext
      intro x
      rw [map_mul, eval_X, map_zero]
      by_cases hx : x j = 0
      · rw [hx, zero_mul]
      · have hScaleNormalize : x = (x j) • ((x j)⁻¹ • x) := by rw [smul_smul, mul_inv_cancel₀ hx, one_smul]
        have e1 : eval x (map (Int.castRingHom L) (homogeneousComponent D G)) =
            (x j) ^ D * eval ((x j)⁻¹ • x) (map (Int.castRingHom L) (homogeneousComponent D G)) := by
          conv_lhs => rw [hScaleNormalize]
          exact eval_smul_of_homogeneous14 _ D ((homogeneousComponent_isHomogeneous D G).map _) _ _
        rw [e1, eval_component_eq_of_agree j G hG D _ (truncatedPoint j ((x       j)⁻¹ • x)), hEvalComponentZero, mul_zero, mul_zero]
        intro i hi
        simp only [truncatedPoint]
        split_ifs with h1 h2
        · rfl
        · rw [h2]; simp [hx]
        · exact absurd (lt_of_le_of_ne hi h2) h1
    have hMappedComponentZero : map (Int.castRingHom L) (homogeneousComponent D G) = 0 :=
      (mul_eq_zero.mp hXMulComponent).resolve_left (X_ne_zero j)
    apply hComponentNeZero
    apply map_injective (Int.castRingHom L) (Int.cast_injective (α := L))
    rw [hMappedComponentZero, map_zero]
  have hp0 : map (Int.castRingHom L) (bind₁ (leadingSubstitution j) (homogeneousComponent D G)) * affineLinearForm j relativeMass l1 ≠ 0 :=
    mul_ne_zero hMappedBindNeZero (affineLinearForm_ne_zero j relativeMass l1 hl)
  have hpdeg : (map (Int.castRingHom L) (bind₁ (leadingSubstitution j) (homogeneousComponent D G)) *
      affineLinearForm j relativeMass l1).totalDegree ≤ D + 1 := by
    refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_ (totalDegree_affineLinearForm_le j relativeMass l1))
    refine (totalDegree_map_intCast_le _).trans ?_
    refine ((polynomial_substitution_bounds _ _ _ _).2 (truncation_entry_totalDegree_le j)).trans ?_
    exact (homogeneousComponent_isHomogeneous D G).totalDegree_le
  obtain ⟨S, hSDef⟩ : ∃ S : Finset L, S = (Finset.range (D + 2)).image (Nat.cast : ℕ → L) :=
    ⟨_, rfl⟩
  have hS : S.card = D + 2 := by
    rw [hSDef, Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hSchwartzZippel := schwartz_zippel_totalDegree hp0 S
  obtain ⟨f, hf, hfp⟩ : ∃ f ∈ Fintype.piFinset (fun _ : Fin n => S),
      eval f (map (Int.castRingHom L) (bind₁ (leadingSubstitution j) (homogeneousComponent D G)) *
        affineLinearForm j relativeMass l1) ≠ 0 := by
    by_contra hNonzero
    simp only [not_exists, not_and, not_not] at hNonzero
    rw [Finset.filter_true_of_mem hNonzero, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, hS] at hSchwartzZippel
    have hpos : (0 : NNRat) < ((D + 2 : ℕ) : NNRat) := by positivity
    have h1 : (1 : NNRat) ≤ (((map (Int.castRingHom L) (bind₁ (leadingSubstitution j) (homogeneousComponent D G)) *
        affineLinearForm j relativeMass l1).totalDegree : ℕ) : NNRat) / ((D + 2 : ℕ) : NNRat) := by
      have hCastGridCardNeZero : (((D + 2) ^ n : ℕ) : NNRat) ≠ 0 := by positivity
      push_cast at hSchwartzZippel hCastGridCardNeZero ⊢
      rw [div_self hCastGridCardNeZero] at hSchwartzZippel
      exact hSchwartzZippel
    rw [one_le_div hpos] at h1
    have h2 : D + 2 ≤ (map (Int.castRingHom L) (bind₁ (leadingSubstitution j) (homogeneousComponent D G)) *
        affineLinearForm j relativeMass l1).totalDegree := by exact_mod_cast h1
    omega
  have hCoordLift : ∀ i, ∃ a, a < D + 2 ∧ (a : L) = f i := by
    intro i
    have := Fintype.mem_piFinset.mp hf i
    rw [hSDef, Finset.mem_image] at this
    obtain ⟨a, ha, hCastEq⟩ := this
    exact ⟨a, Finset.mem_range.mp ha, hCastEq⟩
  choose c0 hc0 hcf using hCoordLift
  rw [map_mul, mul_ne_zero_iff] at hfp
  obtain ⟨hEvalNeZero, hfl⟩ := hfp
  refine ⟨fun i => if i < j then c0 i else 0, ?_, ?_, ?_, ?_⟩
  · intro i; dsimp only; split_ifs
    · have := hc0 i; omega
    · omega
  · intro i hi; dsimp only; rw [if_neg (not_lt.mpr hi)]
  · rw [eval_affineLinearForm] at hfl
    convert hfl using 2
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_filter] at hi
    dsimp only
    rw [if_pos hi.2, hcf i]
  · refine ⟨?_, ?_⟩
    · intro k hk
      have := vars_bind₁ (shearMap j _) G hk
      rw [Finset.mem_biUnion] at this
      obtain ⟨i, hi, hk'⟩ := this
      have hi' := hG hi
      simp only [indicesLe, Finset.mem_filter, Finset.mem_univ, true_and] at hi' ⊢
      rcases vars_shear_entry j _ i k hk' with rfl | rfl
      · exact hi'
      · exact le_rfl
    · rw [totalDegree_shear, ← hD, coeff_single_bind_shear]
      intro hz
      apply hEvalNeZero
      rw [eval_bind_truncation]
      have hWitness : truncatedPoint j f = fun i => (((fun i => eval (Pi.single j 1)
          (shearMap j (fun i => if i < j then c0 i else 0) i)) i : ℤ) : L) := by
        funext i
        simp only [truncatedPoint, shearMap]
        by_cases h1 : i < j
        · simp [h1, Pi.single_apply, h1.ne, hcf i]
        · by_cases h2 : i = j
          · simp [h1, h2, Pi.single_apply]
          · simp [h1, h2, Pi.single_apply]
      rw [hWitness, ← intCast_eval, hz, map_zero]

end Auxiliary29

open Auxiliary29 in
theorem leading_in_var_after_shear : ShearMakesLeading := by
  intro n j G hGNeZero2 hG L _ _ relativeMass l1 hl
  exact exists_shear_making_leading j G hGNeZero2 hG L relativeMass l1 hl

end CyclicIsogenyBounds.E
