/- Reading edition
Defines a lattice basis with integrality and norm bounds governed by M. It shows any
reduced family has minima between M⁻² and Q²M², with change-of-basis matrices of
logarithmically bounded height.
-/

module
public import P.Arithmetic.L.LocalIntegralSpanAndBasisBounds
public import P.Arithmetic.N.NumberFieldHeightsAndLocalBounds

@[expose] public section

noncomputable section

open Module NumberField IsDedekindDomain StatementData

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

structure BoundedLatticeBasis {m : ℕ} (E : Submodule F K) (Λ : Submodule (𝓞 F) K) (N : InfinitePlace F → K → ℝ) (M : ℕ)
    (b : Fin m → K) : Prop where
  pos : 0 < M
  linearIndependent : LinearIndependent F b
  span_eq : Submodule.span F (Set.range b) = E
  subset : ∀ s ∈ Λ, s ∈ E
  smul_mem : ∀ a, (M : F) • b a ∈ Λ
  integral : ∀ x : Fin m → F, ∑ a, x a • b a ∈ Λ → ∀ a, ∃ z : 𝓞 F, (z : F) = M * x a
  norm_le : ∀ v a, N v (b a) ≤ M
  abs_le_inv_diag_add : ∀ (v : InfinitePlace F) (x : Fin m → F) a, v (x a) ≤ M * N v (∑ i, x i • b i)

variable {m M : ℕ} {E : Submodule F K} {Λ : Submodule (𝓞 F) K} {N : InfinitePlace F → K → ℝ} {Q : ℝ}
  {b f : Fin m → K} {lam : Fin m → ℝ}

omit [NumberField F] in
private theorem exists_sum_smul_of_mem_span {u : Fin m → K} (hu : Submodule.span F (Set.range u) = E) {s : K} (hs : s ∈ E) :
    ∃ x : Fin m → F, s = ∑ i, x i • u i := by
  rw [← hu, Submodule.mem_span_range_iff_exists_fun] at hs
  obtain ⟨x, hx⟩ := hs
  exact ⟨x, hx.symm⟩

omit [NumberField F] in
private theorem coeff_eq_of_sum_smul_eq {u : Fin m → K} (hu : LinearIndependent F u) {x y : Fin m → F}
    (h : ∑ i, x i • u i = ∑ i, y i • u i) (i : Fin m) : x i = y i :=
  Fintype.linearIndependent_iffₛ.mp hu x y h i

omit [NumberField F] in
private theorem lattice_coeff_eq_scaled (hf : LinearIndependent F f) {s : K} {x : Fin m → F} (hs : s = ∑ c, x c • f c)
    {N₀ : ℕ} {d : Fin m → 𝓞 F} (hd : (N₀ : F) • (M : F) • s = ∑ c, (d c : F) • f c) (c : Fin m) :
    (d c : F) = ((N₀ * M : ℕ) : F) * x c := by
  refine coeff_eq_of_sum_smul_eq hf (x := fun c => (d c : F)) (y := fun c => ((N₀ * M : ℕ) : F) * x c) (hd.symm.trans ?_) c
  rw [hs, Finset.smul_sum, Finset.smul_sum]
  simp only [smul_smul, Nat.cast_mul, mul_assoc]

private theorem height_le_of_integral_scaled {x : F} (z : 𝓞 F) {D : ℕ} (hD : 0 < D) (hz : (z : F) = D * x) {C : ℝ}
    (hC : 1 ≤ C) (hWitness : ∀ v : InfinitePlace F, v (z : F) ≤ C) : ht x ≤ Real.log C + Real.log D := by
  have hD' : (D : F) ≠ 0 := by exact_mod_cast hD.ne'
  have hx : x = (z : F) / D := by rw [hz]; field_simp
  rw [hx]
  exact (ht_div_le _ _).trans (add_le_add (ht_integer_le_log z hC hWitness) (ht_nat_cast_le_log4 D))

omit [NumberField F] in
private theorem BoundedLatticeBasis.exists_change_of_basis_matrices (h : BoundedLatticeBasis E Λ N M b) (hf :
    IsReducedBasis E Λ N Q f lam) :
    ∃ P P' : Matrix (Fin m) (Fin m) F, (∀ a, f a = ∑ i, P a i • b i) ∧ (∀ i, b i = ∑ c, P' i c • f c) ∧
      P * P' = 1 := by
  have hfE : ∀ a, ∃ x : Fin m → F, f a = ∑ i, x i • b i := fun a =>
    exists_sum_smul_of_mem_span h.span_eq (h.subset _ (hf.mem a))
  have hMul3 : ∀ i, ∃ x : Fin m → F, b i = ∑ c, x c • f c := fun i =>
    exists_sum_smul_of_mem_span hf.span_eq (h.span_eq ▸ Submodule.subset_span ⟨i, rfl⟩)
  choose P hP using hfE
  choose P' hP' using hMul3
  refine ⟨Matrix.of P, Matrix.of P', hP, hP', Matrix.ext fun a c => ?_⟩
  simp only [Matrix.mul_apply, Matrix.of_apply]
  refine coeff_eq_of_sum_smul_eq hf.linearIndependent (u := f) (x := fun c => ∑ i, P a i * P' i c) (y :=
      fun c => (1 : Matrix (Fin m) (Fin m) F) a c) ?_ c
  calc ∑ c, (∑ i, P a i * P' i c) • f c = f a := by
        rw [hP a]
        simp_rw [hP', Finset.smul_sum, smul_smul, Finset.sum_smul]
        exact Finset.sum_comm
    _ = _ := by simp [Matrix.one_apply]

private theorem BoundedLatticeBasis.one_le_sq_mul_minimum (h : BoundedLatticeBasis E Λ N M b) (hf :
    IsReducedBasis E Λ N Q f lam) (a : Fin m) :
    1 ≤ (M : ℝ) ^ 2 * lam a := by
  obtain ⟨x, hx⟩ := exists_sum_smul_of_mem_span h.span_eq (h.subset _ (hf.mem a))
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! H
    exact hf.linearIndependent.ne_zero a (by simp [hx, H])
  obtain ⟨z, hz⟩ := h.integral x (by rw [← hx]; exact hf.mem a) i
  have hM : (M : F) ≠ 0 := by exact_mod_cast h.pos.ne'
  have hZNeZero : z ≠ 0 := by
    rintro rfl
    exact mul_ne_zero hM hi (by simpa using hz.symm)
  obtain ⟨v, hWitness⟩ := exists_infinite_place_one_le hZNeZero
  have h1 := h.abs_le_inv_diag_add v x i
  rw [← hx] at h1
  rw [hz, map_mul, InfinitePlace.map_natCast] at hWitness
  calc (1 : ℝ) ≤ M * v (x i) := hWitness
    _ ≤ M * (M * lam a) := by gcongr; exact h1.trans (by gcongr; exact hf.norm_le v a)
    _ = _ := by ring

theorem BoundedLatticeBasis.inv_sq_le_minimum (h : BoundedLatticeBasis E Λ N M b) (hf : IsReducedBasis E Λ N Q f lam) (a : Fin m) :
    ((M : ℝ) ^ 2)⁻¹ ≤ lam a := by
  have hM : (0 : ℝ) < M := by exact_mod_cast h.pos
  rw [inv_le_iff_one_le_mul₀' (by positivity)]
  exact h.one_le_sq_mul_minimum hf a

theorem BoundedLatticeBasis.lam_le_sq_mul_sq (h : BoundedLatticeBasis E Λ N M b) (hf : IsReducedBasis E Λ N Q f lam) (a : Fin m) :
    lam a ≤ Q ^ 2 * (M : ℝ) ^ 2 := by
  obtain ⟨P, P', -, hP', hPP'⟩ := h.exists_change_of_basis_matrices hf
  obtain ⟨N₀, hN₀, hIndexBound13, hΛ⟩ := hf.index
  obtain ⟨i, hi⟩ : ∃ i, P' i a ≠ 0 := by
    by_contra! H
    have := congrFun (congrFun hPP' a) a
    simp [Matrix.mul_apply, H] at this
  obtain ⟨d, hd⟩ := hΛ _ (h.smul_mem i)
  have hda := lattice_coeff_eq_scaled hf.linearIndependent (hP' i) hd a
  have hNM : ((N₀ * M : ℕ) : F) ≠ 0 := by exact_mod_cast (Nat.mul_pos hN₀ h.pos).ne'
  have hdNonneg : d a ≠ 0 := by
    intro h0
    rw [h0] at hda
    exact mul_ne_zero hNM hi (by simpa using hda.symm)
  obtain ⟨v, hWitness⟩ := exists_infinite_place_one_le hdNonneg
  rw [hda, map_mul, InfinitePlace.map_natCast] at hWitness
  have h1 := hf.abs_le_inv_diag_add v (P' i) a
  rw [← hP' i] at h1
  have hM : (0 : ℝ) ≤ M := by positivity
  have hQ : (0 : ℝ) ≤ Q := le_trans (by positivity) hIndexBound13
  have hLamBound : 0 ≤ lam a := le_trans (by positivity) (h.inv_sq_le_minimum hf a)
  push_cast at hWitness
  calc lam a ≤ (N₀ * M * v (P' i a)) * lam a := le_mul_of_one_le_left hLamBound hWitness
    _ = N₀ * M * (v (P' i a) * lam a) := by ring
    _ ≤ Q * M * (Q * M) :=
      mul_le_mul (by gcongr) (h1.trans (by gcongr; exact h.norm_le v i)) (by positivity) (by positivity)
    _ = _ := by ring

theorem BoundedLatticeBasis.exists_bounded_change_of_basis (h : BoundedLatticeBasis E Λ N M b) (hf : IsReducedBasis E Λ N Q f lam) :
    ∃ P P' : Matrix (Fin m) (Fin m) F, (∀ a, f a = ∑ i, P a i • b i) ∧ P' * P = 1 ∧
      (∀ a i, ht (P a i) ≤ 5 * Real.log M + 3 * Real.log Q) ∧
      ∀ a i, ht (P' a i) ≤ 5 * Real.log M + 3 * Real.log Q := by
  obtain ⟨P, P', hP, hP', hPP'⟩ := h.exists_change_of_basis_matrices hf
  obtain ⟨N₀, hN₀, hIndexBound13, hΛ⟩ := hf.index
  have hM : (1 : ℝ) ≤ M := by exact_mod_cast h.pos
  have hN : (1 : ℝ) ≤ N₀ := by exact_mod_cast hN₀
  have hQ : (1 : ℝ) ≤ Q := hN.trans hIndexBound13
  have hLogM2 := Real.log_nonneg hM
  have hLogQ2 := Real.log_nonneg hQ
  have hLogNormBound := Real.log_le_log (by positivity) hIndexBound13
  have hC : Real.log ((M : ℝ) ^ 4 * Q ^ 2) = 4 * Real.log M + 2 * Real.log Q := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hOneLe2 : (1 : ℝ) ≤ (M : ℝ) ^ 4 * Q ^ 2 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hM) (one_le_pow₀ hQ)
  refine ⟨P, P', hP, mul_eq_one_comm.mp hPP', fun a i => ?_, fun i c => ?_⟩
  · obtain ⟨z, hz⟩ := h.integral (P a) (by rw [← hP a]; exact hf.mem a) i
    refine (height_le_of_integral_scaled z h.pos hz hOneLe2 fun v => ?_).trans (by linarith)
    have h1 := h.abs_le_inv_diag_add v (P a) i
    rw [← hP a] at h1
    have h2 := (hf.norm_le v a).trans (h.lam_le_sq_mul_sq hf a)
    rw [hz, map_mul, InfinitePlace.map_natCast]
    calc (M : ℝ) * v (P a i) ≤ M * (M * (Q ^ 2 * M ^ 2)) := by gcongr; exact h1.trans (by gcongr)
      _ = _ := by ring
  · obtain ⟨d, hd⟩ := hΛ _ (h.smul_mem i)
    have hdc := lattice_coeff_eq_scaled hf.linearIndependent (hP' i) hd c
    refine (height_le_of_integral_scaled (d c) (Nat.mul_pos hN₀ h.pos) hdc hOneLe2 fun v => ?_).trans ?_
    · have h1 := hf.abs_le_inv_diag_add v (P' i) c
      rw [← hP' i] at h1
      have h4 := h.one_le_sq_mul_minimum hf c
      have h5 : v (P' i c) ≤ M ^ 2 * (Q * M) := calc
        v (P' i c) ≤ v (P' i c) * (M ^ 2 * lam c) := le_mul_of_one_le_right (by positivity) h4
        _ = M ^ 2 * (v (P' i c) * lam c) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (h1.trans (by gcongr; exact h.norm_le v i)) (by positivity)
      rw [hdc, map_mul, InfinitePlace.map_natCast]
      push_cast
      calc (N₀ * M : ℝ) * v (P' i c) ≤ (Q * M) * (M ^ 2 * (Q * M)) := by gcongr
        _ = _ := by ring
    · push_cast
      rw [hC, Real.log_mul (by positivity) (by positivity)]
      linarith

end ArithmeticCore.FrobeniusProjectiveFiltration
