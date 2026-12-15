/- Reading edition
Contracts orthogonal complements of invariant subspaces to construct an equivariant
embedding with a short independent spanning family while preserving the unit lower norm
bound.
-/

import P.AdditionalResults.I.IntegralRingAndShortBasisStructures

namespace Independence4

open RealInnerProductSpace Module

variable {M V σ : Type} [AddCommGroup M] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {A : σ → M → M} {B : σ → V →ₗ[ℝ] V}

private noncomputable def scaleOrthComplement (W : Submodule ℝ V) (s : ℝ) (v : V) : V :=
  W.starProjection v + s • (v - W.starProjection v)

private theorem scaleOrth_add (W : Submodule ℝ V) (s : ℝ) (u v : V) :
    scaleOrthComplement W s (u + v) = scaleOrthComplement W s u + scaleOrthComplement W s v := by
  simp only [scaleOrthComplement, map_add]; module

private theorem scaleOrth_one (W : Submodule ℝ V) (v : V) : scaleOrthComplement W 1 v = v := by
  simp [scaleOrthComplement]

private theorem scaleOrth_of_mem {W : Submodule ℝ V} (s : ℝ) {v : V} (h : v ∈ W) : scaleOrthComplement W s v = v := by
  simp [scaleOrthComplement, Submodule.starProjection_eq_self_iff.2 h]

private theorem mem_of_scaleOrth_mem {W : Submodule ℝ V} {s : ℝ} (hs : s ≠ 0) {v : V} (h : scaleOrthComplement W s v ∈ W) :
    v ∈ W := by
  have hP := W.starProjection_apply_mem v
  have h1 := (W.smul_mem_iff hs).1 ((W.add_mem_iff_right hP).1 h)
  simpa using W.add_mem h1 hP

private theorem norm_sq_scaleOrth (W : Submodule ℝ V) (s : ℝ) (v : V) :
    ‖scaleOrthComplement W s v‖ ^ 2 = ‖W.starProjection v‖ ^ 2 + s ^ 2 * ‖v - W.starProjection v‖ ^ 2 := by
  have h := W.starProjection_inner_eq_zero v _ (W.starProjection_apply_mem v)
  rw [scaleOrthComplement, norm_add_sq_real, real_inner_smul_right, real_inner_comm, h, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs]
  ring

private theorem norm_scaleOrth_le_two_mul_half (W : Submodule ℝ V) (s : ℝ) (v : V) :
    ‖scaleOrthComplement W s v‖ ≤ 2 * ‖scaleOrthComplement W (s * (1 / 2)) v‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, norm_sq_scaleOrth, norm_sq_scaleOrth]
  nlinarith [sq_nonneg ‖W.starProjection v‖]

private theorem scaleOrth_comm_action (adjoint : ∀ a, ∃ a', ∀ u v, ⟪B a u, v⟫ = ⟪u, B a' v⟫) {W : Submodule ℝ V}
    (bounded_images_form_sublattice : ∀ a, ∀ v ∈ W, B a v ∈ W) (s : ℝ) (a : σ) (v : V) : scaleOrthComplement W s (B a v) = B a (scaleOrthComplement W s v) := by
  obtain ⟨a', ha⟩ := adjoint a
  have h : W.starProjection (B a v) = B a (W.starProjection v) :=
    Submodule.eq_starProjection_of_mem_of_inner_eq_zero (bounded_images_form_sublattice a _ (W.starProjection_apply_mem v)) fun w hw => by
      rw [← map_sub, ha]
      exact W.starProjection_inner_eq_zero v _ (bounded_images_form_sublattice a' w hw)
  simp only [scaleOrthComplement, h, map_add, map_smul, map_sub]

private theorem exists_outside_vector_short_projection {ι : M →+ V} {r ρ : ℕ} {x : Fin r → M} (hx : ∀ k, ‖ι (x k)‖ ≤ ρ)
    {W : Submodule ℝ V} (hW : W = Submodule.span ℝ (Set.range fun k => ι (x k))) (out : ∃ m, ι m ∉ W) :
    ∃ y, ι y ∉ W ∧ ‖W.starProjection (ι y)‖ ≤ r * ρ := by
  obtain ⟨m, hm⟩ := out
  have hk : ∀ k, ι (x k) ∈ W := fun k => hW ▸ Submodule.subset_span ⟨k, rfl⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (hW ▸ W.starProjection_apply_mem (ι m) :
    W.starProjection (ι m) ∈ Submodule.span ℝ (Set.range fun k => ι (x k)))
  have e : ι (∑ k, ⌊c k⌋ • x k) = ∑ k, (⌊c k⌋ : ℝ) • ι (x k) := by
    simp only [map_sum, map_zsmul, Int.cast_smul_eq_zsmul]
  have hs : ∑ k, (⌊c k⌋ : ℝ) • ι (x k) ∈ W := W.sum_mem fun k _ => W.smul_mem _ (hk k)
  refine ⟨m - ∑ k, ⌊c k⌋ • x k, fun h => hm ?_, ?_⟩
  · rw [map_sub, e] at h
    simpa using W.add_mem h hs
  · rw [map_sub, e, map_sub, Submodule.starProjection_eq_self_iff.2 hs, ← hc, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (ρ : ℝ) fun k _ => ?_).trans (by simp))
    rw [← sub_smul, norm_smul, Int.self_sub_floor, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Int.fract_lt_one _).le).trans (hx k)

theorem exists_equivariant_short_extension (adjoint : ∀ a, ∃ a', ∀ u v, ⟪B a u, v⟫ = ⟪u, B a' v⟫) {ι : M →+ V}
    (hA : ∀ a m, ι (A a m) = B a (ι m)) (hι : IsSeparated3 ι) {r ρ : ℕ} {x : Fin r → M} (hx : ∀ k, ‖ι (x k)‖ ≤ ρ)
    {W : Submodule ℝ V} (hW : W = Submodule.span ℝ (Set.range fun k => ι (x k))) (bounded_images_form_sublattice : ∀ a, ∀ v ∈ W, B a v ∈ W)
    (out : ∃ m, ι m ∉ W) : ∃ (ι' : M →+ V) (y : M), (∀ a m, ι' (A a m) = B a (ι' m)) ∧ IsSeparated3 ι' ∧
      (∀ k, ι' (x k) = ι (x k)) ∧ ι' y ∉ W ∧ ‖ι' y‖ ≤ r * ρ + 2 := by
  classical
  have ex : ∃ n : ℕ, ∃ y, ι y ∉ W ∧ ‖scaleOrthComplement W ((1 / 2) ^ n) (ι y)‖ ≤ r * ρ + 2 := by
    obtain ⟨y, hy, hn⟩ := exists_outside_vector_short_projection hx hW out
    have h0 : 0 < ‖ι y - W.starProjection (ι y)‖ + 1 := by positivity
    obtain ⟨n, h⟩ := exists_pow_lt_of_lt_one (inv_pos.2 h0) (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨n, y, hy, (norm_add_le _ _).trans (add_le_add hn ?_)⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [← one_div, lt_div_iff₀ h0] at h
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n]
  obtain ⟨y, hy, hn⟩ := Nat.find_spec ex
  refine ⟨AddMonoidHom.mk' (fun m => scaleOrthComplement W ((1 / 2) ^ Nat.find ex) (ι m)) fun a b => by rw [map_add, scaleOrth_add],
    y, fun a m => ?_, fun m hm => ?_, fun k => scaleOrth_of_mem _ (hW ▸ Submodule.subset_span ⟨k, rfl⟩),
    fun h => hy (mem_of_scaleOrth_mem (by positivity) h), hn⟩
  · simp only [AddMonoidHom.mk'_apply, hA, scaleOrth_comm_action adjoint bounded_images_form_sublattice]
  · rw [AddMonoidHom.mk'_apply]
    by_cases hmMem5 : ι m ∈ W
    · rw [scaleOrth_of_mem _ hmMem5]; exact hι m hm
    rcases hk : Nat.find ex with _ | k
    · rw [pow_zero, scaleOrth_one]; exact hι m hm
    · have h1 := Nat.find_min ex (m := k) (by omega)
      have h2 : r * ρ + 2 < ‖scaleOrthComplement W ((1 / 2) ^ k) (ι m)‖ := lt_of_not_ge fun h => h1 ⟨m, hmMem5, h⟩
      have h3 := norm_scaleOrth_le_two_mul_half W ((1 / 2) ^ k) (ι m)
      have h4 : (0 : ℝ) ≤ r * ρ := by positivity
      rw [pow_succ]
      linarith

private theorem exists_equivariant_shrink_new_short_vector (adjoint : ∀ a, ∃ a', ∀ u v, ⟪B a u, v⟫ = ⟪u, B a' v⟫) {t : ℕ}
    (generate : ∀ W : Submodule ℝ V, (∀ a, (∀ v, ‖B a v‖ ≤ t * ‖v‖) → ∀ v ∈ W, B a v ∈ W) → ∀ a, ∀ v ∈ W, B a v ∈ W)
    {ι : M →+ V} (hA : ∀ a m, ι (A a m) = B a (ι m)) (hι : IsSeparated3 ι) {r ρ : ℕ} (hr : r ≤ t) (hρ : 1 ≤ ρ)
    {x : Fin r → M} (hx : ∀ k, ‖ι (x k)‖ ≤ ρ)
    (out : ∃ m, ι m ∉ Submodule.span ℝ (Set.range fun k => ι (x k))) :
    ∃ (ι' : M →+ V) (y : M), (∀ a m, ι' (A a m) = B a (ι' m)) ∧ IsSeparated3 ι' ∧ (∀ k, ι' (x k) = ι (x k)) ∧
      ι' y ∉ Submodule.span ℝ (Set.range fun k => ι (x k)) ∧ ‖ι' y‖ ≤ (t + 2) * ρ := by
  have hr' : (r : ℝ) ≤ t := by exact_mod_cast hr
  have hOneLeRho : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  by_cases h : ∀ a, (∀ v, ‖B a v‖ ≤ t * ‖v‖) → ∀ k, B a (ι (x k)) ∈ Submodule.span ℝ (Set.range fun k => ι (x k))
  · obtain ⟨ι', y, h1, h2, h3, h4, h5⟩ := exists_equivariant_short_extension adjoint hA hι hx rfl
      (generate _ fun a ha v hv => Submodule.mem_comap.1 (Submodule.span_le.2
        (Set.range_subset_iff.2 fun k => Submodule.mem_comap.2 (h a ha k)) hv)) out
    exact ⟨ι', y, h1, h2, h3, h4, h5.trans (by nlinarith)⟩
  · push Not at h
    obtain ⟨a, ha, k, hk⟩ := h
    refine ⟨ι, A a (x k), hA, hι, fun _ => rfl, hA a _ ▸ hk, ?_⟩
    rw [hA]
    refine (ha _).trans ((mul_le_mul_of_nonneg_left (hx k) (Nat.cast_nonneg t)).trans ?_)
    nlinarith

theorem exists_equivariant_short_basis (adjoint : ∀ a, ∃ a', ∀ u v, ⟪B a u, v⟫ = ⟪u, B a' v⟫) {t : ℕ} (ht : finrank ℝ V ≤ t)
    (generate : ∀ W : Submodule ℝ V, (∀ a, (∀ v, ‖B a v‖ ≤ t * ‖v‖) → ∀ v ∈ W, B a v ∈ W) → ∀ a, ∀ v ∈ W, B a v ∈ W)
    {ι : M →+ V} (hA : ∀ a m, ι (A a m) = B a (ι m)) (hι : IsSeparated3 ι) :
    ∃ (ι' : M →+ V) (r : ℕ) (x : Fin r → M), r ≤ t ∧ (∀ a m, ι' (A a m) = B a (ι' m)) ∧ IsSeparated3 ι' ∧
      ShortSpanningFamily ι' x ((t + 2) ^ t) := by
  by_contra H
  have key : ∀ r ≤ t + 1, ∃ (ι' : M →+ V) (x : Fin r → M), (∀ a m, ι' (A a m) = B a (ι' m)) ∧ IsSeparated3 ι' ∧
      (LinearIndependent ℝ fun k => ι' (x k)) ∧ ∀ k, ‖ι' (x k)‖ ≤ ((t + 2) ^ r : ℕ) := by
    intro r
    induction r with
    | zero => exact fun _ => ⟨ι, Fin.elim0, hA, hι, linearIndependent_empty_type, fun k => k.elim0⟩
    | succ r ih =>
      intro hr
      obtain ⟨ι', x, h1, h2, h3, h4⟩ := ih (by omega)
      have out : ∃ m, ι' m ∉ Submodule.span ℝ (Set.range fun k => ι' (x k)) := by
        by_contra h
        push Not at h
        exact H ⟨ι', r, x, by omega, h1, h2, h3, h, fun k => (h4 k).trans
          (Nat.cast_le.2 (Nat.pow_le_pow_right (by omega) (by omega)))⟩
      obtain ⟨j, y, hAdjointPairs, hkAddTwo, hLower, hWeightedMul, hDiffMem⟩ :=
        exists_equivariant_shrink_new_short_vector adjoint generate h1 h2 (by omega) (Nat.one_le_pow _ _ (by omega)) h4 out
      have e : (fun k => j ((Fin.cons y x : Fin (r + 1) → M) k)) = Fin.cons (j y) fun k => ι' (x k) := by
        funext k
        refine Fin.cases rfl (fun k => hLower k) k
      refine ⟨j, Fin.cons y x, hAdjointPairs, hkAddTwo, e ▸ linearIndependent_finCons.2 ⟨h3, hWeightedMul⟩, fun k => ?_⟩
      refine Fin.cases (hDiffMem.trans_eq (by push_cast; ring)) (fun k => ?_) k
      rw [Fin.cons_succ, hLower]
      exact (h4 k).trans (Nat.cast_le.2 (Nat.pow_le_pow_right (by omega) (by omega)))
  obtain ⟨ι', x, -, -, h, -⟩ := key (t + 1) le_rfl
  have := h.fintype_card_le_finrank
  rw [Fintype.card_fin] at this
  omega

end Independence4
