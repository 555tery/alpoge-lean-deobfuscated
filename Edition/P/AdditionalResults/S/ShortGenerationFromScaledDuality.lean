/- Reading edition
Constructs a norm-decreasing embedding with a short independent spanning family and uses
scaled duality to place nonzero multiples of every element in a boundedly generated
subgroup.
-/

import P.AdditionalResults.B.BoundedIdempotentAdjointSums

namespace Independence4

open RealInnerProductSpace Module

variable {M V : Type} [AddCommGroup M] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {t d : ℕ}

open private contraction4 contraction_add contract_toward_one contraction_of_mem mem_of_small_dist contraction_formula norm_contraction_le
  exists_far_point norm_le_of_sq_le from P.AdditionalResults.E.EquivariantContractionAndShortBases P.AdditionalResults.B.BoundedIdempotentAdjointSums

private theorem exists_rescaled_short_new_vector {ι : M →+ V} (hι : IsSeparated3 ι) {r ρ : ℕ} {x : Fin r → M}
    (hx : ∀ k, ‖ι (x k)‖ ≤ ρ) {W : Submodule ℝ V} (hW : W = Submodule.span ℝ (Set.range fun k => ι (x k)))
    (out : ∃ m, ι m ∉ W) : ∃ (ι' : M →+ V) (y : M), (∀ m, ‖ι' m‖ ≤ ‖ι m‖) ∧ IsSeparated3 ι' ∧
      (∀ k, ι' (x k) = ι (x k)) ∧ ι' y ∉ W ∧ ‖ι' y‖ ≤ r * ρ + 2 := by
  classical
  have ex : ∃ n : ℕ, ∃ y, ι y ∉ W ∧ ‖contraction4 W ((1 / 2) ^ n) (ι y)‖ ≤ r * ρ + 2 := by
    obtain ⟨y, hy, hn⟩ := exists_far_point hx hW out
    have h0 : 0 < ‖ι y - W.starProjection (ι y)‖ + 1 := by positivity
    obtain ⟨n, h⟩ := exists_pow_lt_of_lt_one (inv_pos.2 h0) (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨n, y, hy, (norm_add_le _ _).trans (add_le_add hn ?_)⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [← one_div, lt_div_iff₀ h0] at h
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n]
  obtain ⟨y, hy, hn⟩ := Nat.find_spec ex
  refine ⟨AddMonoidHom.mk' (fun m => contraction4 W ((1 / 2) ^ Nat.find ex) (ι m)) fun a b => by rw [map_add, contraction_add],
    y, fun m => ?_, fun m hm => ?_, fun k => contraction_of_mem _ (hW ▸ Submodule.subset_span ⟨k, rfl⟩),
    fun h => hy (mem_of_small_dist (by positivity) h), hn⟩
  · refine le_of_sq_le_sq ?_ (norm_nonneg _)
    have h := contraction_formula W 1 (ι m)
    rw [contract_toward_one, one_pow, one_mul] at h
    rw [AddMonoidHom.mk'_apply, contraction_formula, h]
    exact add_le_add_right (mul_le_of_le_one_left (sq_nonneg _)
      (pow_le_one₀ (by positivity) (pow_le_one₀ (by positivity) (by norm_num)))) _
  · rw [AddMonoidHom.mk'_apply]
    by_cases hmMem5 : ι m ∈ W
    · rw [contraction_of_mem _ hmMem5]; exact hι m hm
    rcases hk : Nat.find ex with _ | k
    · rw [pow_zero, contract_toward_one]; exact hι m hm
    · have h2 : r * ρ + 2 < ‖contraction4 W ((1 / 2) ^ k) (ι m)‖ :=
        lt_of_not_ge fun h => Nat.find_min ex (m := k) (by omega) ⟨m, hmMem5, h⟩
      have h3 := norm_contraction_le W ((1 / 2) ^ k) (ι m)
      have h4 : (0 : ℝ) ≤ r * ρ := by positivity
      rw [pow_succ]
      linarith

theorem exists_rescaled_short_basis (ht : finrank ℝ V ≤ t) {ι : M →+ V} (hι : IsSeparated3 ι) :
    ∃ (ι' : M →+ V) (r : ℕ) (x : Fin r → M), r ≤ t ∧ (∀ m, ‖ι' m‖ ≤ ‖ι m‖) ∧ IsSeparated3 ι' ∧
      ShortSpanningFamily ι' x ((t + 2) ^ t) := by
  by_contra H
  have key : ∀ r ≤ t + 1, ∃ (ι' : M →+ V) (x : Fin r → M), (∀ m, ‖ι' m‖ ≤ ‖ι m‖) ∧ IsSeparated3 ι' ∧
      (LinearIndependent ℝ fun k => ι' (x k)) ∧ ∀ k, ‖ι' (x k)‖ ≤ ((t + 2) ^ r : ℕ) := by
    intro r
    induction r with
    | zero => exact fun _ => ⟨ι, Fin.elim0, fun _ => le_rfl, hι, linearIndependent_empty_type, fun k => k.elim0⟩
    | succ r ih =>
      intro hr
      obtain ⟨ι', x, h1, h2, h3, h4⟩ := ih (by omega)
      obtain ⟨j, y, hjProp, hyProp, hFamProp, hExtProp, hAux⟩ := exists_rescaled_short_new_vector h2 h4 rfl (by
        by_contra! h
        exact H ⟨ι', r, x, by omega, h1, h2, h3, h, fun k => (h4 k).trans
          (Nat.cast_le.2 (Nat.pow_le_pow_right (by omega) (by omega)))⟩)
      have e : (fun k => j ((Fin.cons y x : Fin (r + 1) → M) k)) = Fin.cons (j y) fun k => ι' (x k) :=
        funext (Fin.cases rfl hFamProp)
      refine ⟨j, Fin.cons y x, fun m => (hjProp m).trans (h1 m), hyProp, e ▸ linearIndependent_finCons.2 ⟨h3, hExtProp⟩,
        Fin.cases (hAux.trans ?_) fun k => ?_⟩
      · have := Nat.one_le_pow r (t + 2) (by omega)
        have := Nat.mul_le_mul_right ((t + 2) ^ r) (show r ≤ t by omega)
        exact_mod_cast (by rw [pow_succ']; linarith : r * (t + 2) ^ r + 2 ≤ (t + 2) ^ (r + 1))
      · rw [Fin.cons_succ, hFamProp]
        exact (h4 k).trans (Nat.cast_le.2 (Nat.pow_le_pow_right (by omega) (by omega)))
  obtain ⟨ι', x, -, -, h, -⟩ := key (t + 1) le_rfl
  have := h.fintype_card_le_finrank
  rw [Fintype.card_fin] at this
  omega

open Matrix in
theorem exists_nsmul_mem_short_span_of_dual (ht : finrank ℝ V ≤ t) {ι : M →+ V} (hι : IsSeparated3 ι) (d₀ : d ≠ 0)
    (dual : ∀ φ : M →+ ℤ, ∃ χ, ∀ m, ⟪ι m, ι χ⟫ = d * φ m) (m : M) :
    ∃ n : ℕ, n ≠ 0 ∧ n • m ∈ AddSubgroup.closure {b | ‖ι b‖ ≤ (d * approximationBound t : ℕ)} := by
  obtain ⟨j, r, x, hr, le, hj, basis⟩ := exists_rescaled_short_basis ht hι
  obtain ⟨c, c1, c2, hcSpec⟩ := basis.exists_factorial_coordinates hj (K := shortBasisBound t) <| by
    rw [Fintype.card_fin, shortBasisBound]
    gcongr
    omega
  have inj : Function.Injective c := (injective_iff_map_eq_zero c).2 fun m hm => by_contra fun m₀ => by
    have e := congrArg j (c1 m)
    simp only [hm, Pi.zero_apply, zero_smul, Finset.sum_const_zero, map_zero, map_nsmul] at e
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_eq_zero_iff_right (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))] at e
    exact (hj m m₀).not_gt (by simp [e])
  choose χ hχ using fun l => dual ((Pi.evalAddMonoidHom _ l).comp c)
  replace hχ : ∀ l m, ⟪ι m, ι (χ l)⟫ = d * c m l := hχ
  have linear : ∀ z : Fin r → ℤ, c (∑ l, z l • χ l) = z ᵥ* of fun l => c (χ l) := fun z => by
    simp only [map_sum, map_zsmul, vecMul_eq_sum]
    rfl
  have det : (of fun l => c (χ l)).det ≠ 0 := fun e => by
    obtain ⟨z, z₀, hz⟩ := exists_vecMul_eq_zero_iff.2 e
    refine z₀ (funext fun k => ?_)
    have q : ⟪ι (x k), ι (∑ l, z l • χ l)⟫ = d * (z ⬝ᵥ c (x k) : ℤ) := by
      rw [map_sum, inner_sum, dotProduct, Int.cast_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by
        rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right, hχ, Int.cast_mul, mul_left_comm]
    rw [(map_eq_zero_iff c inj).1 ((linear z).trans hz), map_zero, inner_zero_right, c2, dotProduct_single] at q
    simpa [d₀, Nat.factorial_ne_zero] using q
  obtain ⟨G, hG⟩ := exists_mul_eq_factorial_smul_one det (X := ∑ p : Fin r × Fin r, (c (χ p.1) p.2).natAbs)
    (fun i k => by
      rw [Int.abs_eq_natAbs, Nat.cast_le]
      exact Finset.single_le_sum (f := fun p : Fin r × Fin r => (c (χ p.1) p.2).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ (i, k))) le_rfl
  have key := linear (c m ᵥ* G)
  rw [vecMul_vecMul, hG, vecMul_smul, vecMul_one, ← map_nsmul] at key
  refine ⟨_, Nat.factorial_ne_zero _, inj key ▸ sum_mem fun l _ => zsmul_mem (AddSubgroup.subset_closure ?_) _⟩
  refine norm_le_of_sq_le (Nat.cast_nonneg _) ?_
  rw [← real_inner_self_eq_norm_sq, hχ, Nat.cast_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((hcSpec _ l).trans
    (mul_le_mul_of_nonneg_left (le _) (Nat.cast_nonneg _)))) (Nat.cast_nonneg _)

end Independence4
