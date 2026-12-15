/- Reading edition
Iterates the extension of invariant homogeneous families along basis directions and uses
translation invariance to express a surviving form as a power of one coordinate.
-/

module

public import P.AdditionalResults.F.FourModulePublicInterface

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2

namespace CoordinateBoundFromElimination

open MvPolynomial

variable {L A : Type} [Field L]

theorem eval_aeval4 {J : Type} (x : J → L) (g : A → MvPolynomial J L) (R : MvPolynomial A L) :
    eval x (aeval g R) = eval (fun a => eval x (g a)) R := by
  induction R using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p b hp => rw [map_mul, map_mul, hp, aeval_X, map_mul, eval_X]

theorem eval_smul_of_homogeneous8 [Fintype A] {m : ℕ} {R : MvPolynomial A L} (hR : R.IsHomogeneous m) (t : L) (y : A → L) :
    eval (t • y) R = t ^ m * eval y R := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hIndexWeightEq : ∑ i, d i = m := by
    rw [← Finsupp.degree_eq_sum]
    by_contra h
    exact (mem_support_iff.mp hd) (hR.coeff_eq_zero h)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hIndexWeightEq]
  ring

theorem coeff_single_eq_eval_basis_vector {J : Type} [Fintype J] [DecidableEq J] {m : ℕ} {P : MvPolynomial J L}
    (hP : P.IsHomogeneous m) (i : J) : P.coeff (Finsupp.single i m) = eval (Pi.single i 1) P := by
  rw [eval_eq', Finset.sum_eq_single (Finsupp.single i m)]
  · rw [Finset.prod_eq_one, mul_one]
    intro k _
    by_cases hk : k = i
    · subst hk; simp
    · simp [hk]
  · intro d hd hNonzero
    have hIndexWeightEq : Finsupp.degree d = m := by
      by_contra h
      exact (mem_support_iff.mp hd) (hP.coeff_eq_zero h)
    obtain ⟨k, hki, hk⟩ : ∃ k, k ≠ i ∧ d k ≠ 0 := by
      by_contra! h
      apply hNonzero
      ext k
      by_cases hk : k = i
      · subst hk
        rw [Finsupp.single_eq_same, ← hIndexWeightEq, Finsupp.degree_eq_sum,
          Finset.sum_eq_single k (fun b _ hb => h b hb) (by simp)]
      · simp [h k hk, Ne.symm hk]
    rw [Finset.prod_eq_zero (Finset.mem_univ k), mul_zero]
    simp [hki, hk]
  · intro h
    simp [notMem_support_iff.mp h]

theorem segmentPoint_isHomogeneous {J : Type} [Fintype J] (u : J → A → L) {m : ℕ} {R : MvPolynomial A L}
    (hR : R.IsHomogeneous m) : (segmentPoint u R).IsHomogeneous m := by
  have h := hR.aeval (fun a => ∑ j, C (u j a) * X j) fun a =>
    IsHomogeneous.sum Finset.univ _ _ fun j _ => isHomogeneous_C_mul_X (u j a) j
  rwa [one_mul] at h

theorem eval_single_segmentPoint {J : Type} [Fintype J] [DecidableEq J] (u : J → A → L) (R : MvPolynomial A L) (i : J) :
    eval (Pi.single i 1) (segmentPoint u R) = eval (u i) R := by
  rw [segmentPoint, eval_aeval4]
  congr 2
  funext a
  simp [Pi.single_apply]

theorem eval_eq_mul_repr_pow_of_invariant [Fintype A] [DecidableEq A] {m : ℕ} {R : MvPolynomial A L} (v : Module.Basis A L (A → L))
    (a : A) (hR : R.IsHomogeneous m)
    (hinv : ∀ w ∈ Submodule.span L (v '' ↑(Finset.univ.erase a)),
      aeval (fun c => X c + C (w c)) R = R) (x : A → L) :
    eval x R = eval (v a) R * v.repr x a ^ m := by
  set w := ∑ b ∈ Finset.univ.erase a, v.repr x b • v b with hwInv
  have hw : w ∈ Submodule.span L (v '' ↑(Finset.univ.erase a)) :=
    Submodule.sum_mem _ fun b hb => Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, hb, rfl⟩)
  have hx : x = v.repr x a • v a + w := by
    rw [hwInv, Finset.add_sum_erase Finset.univ (fun b => v.repr x b • v b) (Finset.mem_univ a)]
    exact (v.sum_repr x).symm
  calc eval x R = eval (v.repr x a • v a + w) R := by rw [← hx]
    _ = eval (v.repr x a • v a) (aeval (fun c => X c + C (w c)) R) := by
        rw [eval_aeval4]
        congr 2
        funext c
        simp
    _ = eval (v.repr x a • v a) R := by rw [hinv w hw]
    _ = eval (v a) R * v.repr x a ^ m := by rw [eval_smul_of_homogeneous8 hR, mul_comm]

theorem exists_eval_basis_ne_zero [Fintype A] [DecidableEq A] {N : ℕ} {ℋ : Finset (MvPolynomial A L)}
    (v : Module.Basis A L (A → L)) (a : A)
    (h : InvariantHomogeneousSystem (Submodule.span L (v '' ↑(Finset.univ.erase a))) N ℋ) : ∃ R ∈ ℋ, eval (v a) R ≠ 0 := by
  by_contra! imported_bound_spec
  let ℓ : A → L := fun c => v.repr (fun j => if c = j then 1 else 0) a
  have hℓ : ∀ y : A → L, ∑ c, ℓ c * y c = v.repr y a := by
    intro y
    conv_rhs => rw [pi_eq_sum_univ y]
    simp [ℓ, map_sum, map_smul, mul_comm]
  have hW : ∀ w ∈ Submodule.span L (v '' ↑(Finset.univ.erase a)), v.repr w a = 0 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨b, hb, rfl⟩ := hy
      simp [Finset.ne_of_mem_erase hb]
    | zero => simp
    | add y z _ _ hy hz => simp [hy, hz]
    | smul c y _ hy => simp [hy]
  have hSpan : ∀ y ∈ Submodule.span (AlgebraicClosure L) ((fun w c => algebraMap L (AlgebraicClosure L) (w c)) ''
      (Submodule.span L (v '' ↑(Finset.univ.erase a)) : Set (A → L))),
      ∑ c, algebraMap L (AlgebraicClosure L) (ℓ c) * y c = 0 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨w, hw, rfl⟩ := hy
      simp only [← map_mul, ← map_sum, hℓ, hW w hw, map_zero]
    | zero => simp
    | add y z _ _ hy hz => simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hy, hz, add_zero]
    | smul c y _ hy =>
      simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← Finset.mul_sum, hy, mul_zero]
  have hmem := h.zeros (fun c => algebraMap L (AlgebraicClosure L) (v a c)) fun R hR => by
    rw [show (fun c => algebraMap L (AlgebraicClosure L) (v a c)) = algebraMap L _ ∘ v a from rfl,
      aeval_algebraMap_apply]
    have h0 : aeval (v a) R = 0 := imported_bound_spec R hR
    rw [h0, map_zero]
  have h1 := hSpan _ hmem
  simp only [← map_mul, ← map_sum, hℓ, Module.Basis.repr_self, Finsupp.single_eq_same, map_one] at h1
  exact one_ne_zero h1

theorem exists_filtered_elimination_on_basis_span [Fintype A] [DecidableEq A] [CharZero L] (hE :
    FilteredSubspaceElimination) (n : ℕ) (hn : 0 < n)
    (ℋ : Finset (MvPolynomial A L)) (v : Module.Basis A L (A → L)) (h₀ : InvariantHomogeneousSystem ⊥ n ℋ) (s : Finset A) :
    ∃ (N : ℕ) (hLevel13 : Finset (MvPolynomial A L)) (e : A → ℕ), 0 < N ∧
      InvariantHomogeneousSystem (Submodule.span L (v '' ↑s)) N hLevel13 ∧ (∀ b, e b + N ≤ 2 ^ s.card * N) ∧
      ∀ (M J : Type) [Fintype J] (S : WeightedFiltration L M) (wt : J → M → ℤ) (u : J → A → L) (j : A → J) (η : ℝ),
        (∀ b, u (j b) = v b) → (∀ H ∈ ℋ, S.Poly wt (segmentPoint u H) 0 (η * n)) →
          ∀ H ∈ hLevel13, S.Poly wt (segmentPoint u H) (∑ b, e b • wt (j b)) (2 ^ s.card * η * N) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨n, ℋ, 0, hn, by simpa using h₀, fun b => by simp, ?_⟩
    intro M J _ S wt u j η _ hEta14 H hH
    simpa using hEta14 H hH
  | insert b s hb ih =>
    obtain ⟨N, hLevel13, e, hN, hComponents, he, hsize⟩ := ih
    obtain ⟨correction2, hSystemEq, hsize'⟩ := hE L A _ N hLevel13 (v b) hComponents
      (v.linearIndependent.notMem_span_image (by simpa using hb))
    refine ⟨N ^ 2, correction2, fun c => 2 * N * e c + if c = b then N ^ 2 else 0, by positivity, ?_, ?_, ?_⟩
    · have hSpan : Submodule.span L (v '' ↑(insert b s)) =
          Submodule.span L (v '' ↑s) ⊔ Submodule.span L {v b} := by
        rw [Finset.coe_insert, Set.image_insert_eq, Submodule.span_insert, sup_comm]
      rw [hSpan]
      exact hSystemEq
    · intro c
      rw [Finset.card_insert_of_notMem hb, pow_succ 2 s.card]
      dsimp only
      have h2 := Nat.mul_le_mul_left (2 * N) (he c)
      split_ifs <;> nlinarith
    · intro M J _ S wt u j η hu hEta14 H hH
      have h := hsize' M J S wt u (j b) _ _ (hu b) (hsize M J S wt u j η hu hEta14) H hH
      have hα : (2 * N) • ∑ c, e c • wt (j c) + N ^ 2 • wt (j b) =
          ∑ c, (2 * N * e c + if c = b then N ^ 2 else 0) • wt (j c) := by
        simp only [add_smul, Finset.sum_add_distrib, Finset.smul_sum, mul_smul, ite_smul, zero_smul,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have hρ : 2 * (N : ℝ) * (2 ^ s.card * η * N) = 2 ^ (insert b s).card * η * ((N ^ 2 : ℕ) : ℝ) := by
        rw [Finset.card_insert_of_notMem hb]
        push_cast
        ring
      rwa [hα, hρ] at h

end CoordinateBoundFromElimination

open CoordinateBoundFromElimination MvPolynomial in
theorem coordinate_bounds_of_family_extension : CoordinateBoundFromElimination := by
  classical
  intro hE L A _ _ _ _ n ℋ v a hn h₀
  obtain ⟨m, hLevel13, e, hm, hComponents, he, hsize⟩ := exists_filtered_elimination_on_basis_span hE n hn ℋ v h₀ (Finset.univ.erase a)
  obtain ⟨R, hR, hBallMem⟩ := exists_eval_basis_ne_zero v a hComponents
  have hcard : (Finset.univ.erase a).card ≤ Fintype.card A := Finset.card_erase_le
  refine ⟨eval (v a) R, m, e, hBallMem, hm, fun b => ?_, ?_⟩
  · calc e b ≤ 2 ^ (Finset.univ.erase a).card * m := by have := he b; omega
      _ ≤ 2 ^ Fintype.card A * m := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos hcard)
  · intro M J _ S wt u j η hη hu hEta14 i
    have h := hsize M J S wt u j η hu hEta14 R hR (Finsupp.single i m)
    rw [Finsupp.sum_single_index (zero_smul ℕ (wt i)),
      coeff_single_eq_eval_basis_vector (segmentPoint_isHomogeneous u (hComponents.homogeneous R hR)), eval_single_segmentPoint,
      eval_eq_mul_repr_pow_of_invariant v a (hComponents.homogeneous R hR) (hComponents.invariant R hR)] at h
    refine S.mono _ _ _ ?_ h
    have h2 : (2 : ℝ) ^ (Finset.univ.erase a).card ≤ 2 ^ Fintype.card A :=
      pow_le_pow_right₀ (by norm_num) hcard
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have := mul_le_mul_of_nonneg_right h2 (mul_nonneg hη hm0)
    nlinarith

end ArithmeticResults.Curves2
