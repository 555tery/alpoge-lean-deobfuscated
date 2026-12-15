/- Reading edition
Uses bounds on pairwise differences and basis weights to choose uniform scaling parameters
bounded by one growth jump for data of sufficiently small relative size.
-/

module
public import P.Arithmetic.B.BoundedRationalBasisRepresentations
public import P.Arithmetic.W.WeightedBasisCombinatorialBounds
public import P.Vojta.C.ComputableGrowthJumps
public import P.Arithmetic.U.UniformScalingAndDifferenceBounds

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module StatementData Polynomial IntermediateField coordinateData.V FunctionFields
open ArithmeticCore.V.Vojta
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {G : ℕ → ℕ} {hT : ChartTreeHypotheses} {s : WeightedBasisSetup} {d b : ℕ} {Ω : Type}

private theorem exists_scaling_of_explicit_bounds (V : ReducedBasisFamily hT s d Ω) {δ M : ℝ} {C R A : ℕ} (hδ : 0 < δ)
    (hC : ∀ o (i j : Fin s.β.r), (scaledHeightSize (V.X o).F (V.J o)).size ((V.C o).a j - (V.C o).a i) ≤ C)
    (hM : V.patchState ≤ M) (hSizePos2 : 0 < R)
    (hCastEq : 2 * ((s.β.r * s.β.r : ℕ) : ℝ) * (d * C) * (192 * ((8 * s.σ.g - 8 : ℕ) : ℝ)) ≤ R * δ)
    (hA : 16 * ((8 * s.σ.g - 8 : ℕ) : ℝ) * M / δ ≤ A) (o : Ω)
    (hsize : (V.X o).size ≤ δ / (192 * ((8 * s.σ.g - 8 : ℕ) : ℝ)) / (d + 2) * V.J o) :
    ∃ U q : ℕ, (V.C o).ScaleParameterBounds (V.lam o) (δ * V.J o) R A U q := by
  classical
  set n : ℕ := 8 * s.σ.g - 8 with hnDef
  have hEightLe3 : (8 : ℝ) ≤ n := by
    have := s.σ.two_le
    exact_mod_cast (by omega : 8 ≤ n)
  have hn : (0 : ℝ) < n := by linarith
  have hnN : 8 ≤ n := by exact_mod_cast hEightLe3
  let μ := {p : Fin s.β.r × Fin s.β.r // p.1 ≠ p.2}
  obtain ⟨D, hDDef2⟩ : ∃ D : ℝ, D = δ / (192 * n) := ⟨_, rfl⟩
  have hD : 0 < D := by rw [hDDef2]; positivity
  rw [← hDDef2] at hsize
  obtain ⟨K, hKDef7⟩ : ∃ K : ℝ, K = 2 * Fintype.card μ * (d * C) := ⟨_, rfl⟩
  have hK : 0 ≤ K := by rw [hKDef7]; positivity
  have hR : (0 : ℝ) < R := by exact_mod_cast hSizePos2
  have hCastEq : K ≤ R * D := by
    have hμ : (Fintype.card μ : ℝ) ≤ ((s.β.r * s.β.r : ℕ) : ℝ) := by
      exact_mod_cast (Fintype.card_subtype_le _).trans (by simp)
    rw [hKDef7, hDDef2, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    calc 2 * (Fintype.card μ : ℝ) * (d * C) * (192 * n)
        ≤ 2 * ((s.β.r * s.β.r : ℕ) : ℝ) * (d * C) * (192 * n) := by gcongr
      _ ≤ R * δ := hCastEq
  have hJ1 : 1 ≤ V.J o := V.one_le_bound3 o
  have hLamBound := V.valuePos o
  generalize hJDef3 : V.J o = J at *
  have hRhoLe4 : 1 ≤ D / (d + 2) * J := (V.X o).one_le_size.trans hsize
  have hd : (0 : ℝ) < d := by
    have := finrank_rat_cast_pos6 (F := (V.X o).F)
    rwa [(V.X o).finrank_eq] at this
  have hJNonneg : (0 : ℝ) ≤ J := by linarith
  have h2D : 2 * (D / (d + 2)) ≤ D := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith [mul_nonneg hd.le hD.le]
  let y : μ → (V.X o).F := fun m => (V.C o).a m.1.2 - (V.C o).a m.1.1
  have hy0 : ∀ m, y m ≠ 0 := fun m => sub_ne_zero.mpr ((V.C o).injective.ne (Ne.symm m.2))
  have hyh : ∀ m, Height.logHeight₁ (y m) ≤ d * C * J := by
    intro m
    have h := scaled_height_size_le_iff.mp (hC o m.1.1 m.1.2)
    rw [hJDef3, max_eq_right hJ1] at h
    change Height.logHeight₁ (y m) / (Module.finrank ℚ (V.X o).F : ℝ) ≤ C * J at h
    rw [(V.X o).finrank_eq, div_le_iff₀ hd] at h
    linarith
  set S' := (V.X o).S.image FinitePlace.mk with hPlaces
  obtain ⟨U, hU3, -, hUS, hHeightBound34, hNormBound5⟩ :=
    hT.heightCase (V.X o).F μ y S' (d * (C : ℝ)) J R 1 hSizePos2 one_pos hy0 hyh
  have hsum : ∑ w ∈ S', Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ d * (D / (d + 2)) * J := by
    refine (Finset.sum_image_le_of_nonneg fun _ _ => Real.log_natCast_nonneg _).trans ?_
    simp only [FinitePlace.maximalIdeal_mk]
    have hdisc : 0 ≤ Real.log |(discr (V.X o).F : ℝ)| := by
      apply Real.log_nonneg
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (discr_ne_zero (V.X o).F)
    have hAtomCount2 := hsize
    simp only [Datum3.size, conductorSize2, (V.X o).finrank_eq] at hAtomCount2
    have hS : (∑ l ∈ (V.X o).S, Real.log (Ideal.absNorm l.asIdeal)) / d ≤ D / (d + 2) * J := by
      linarith
    rw [div_le_iff₀ hd] at hS
    linarith
  have hLog2 : Real.log U ≤ δ * J / (64 * n) := by
    have h1 : 2 * Fintype.card μ * (d * (C : ℝ)) * J / R ≤ D * J := by
      rw [div_le_iff₀ hR, ← hKDef7]
      linarith [mul_le_mul_of_nonneg_right hCastEq hJNonneg]
    have h2 : d * (D / (d + 2)) * J ≤ D * J := by
      have : d * (D / (d + 2)) ≤ D := by
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
        linarith
      exact mul_le_mul_of_nonneg_right this hJNonneg
    have h3 : Real.log 3 ≤ D * J := by
      have hLogThreeLeTwo : Real.log 3 ≤ 2 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
      linarith [mul_le_mul_of_nonneg_right h2D hJNonneg]
    have h4 : δ * J / (64 * n) = 3 * (D * J) := by
      rw [hDDef2]; field_simp; ring
    simp only [Nat.cast_one, Real.log_one] at hNormBound5
    linarith
  have hCompare : 4 * ((4 * n : ℕ) : ℝ) * Real.log 2 ≤ δ * J := by
    have hLogTwoLe : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hDJ : 2 ≤ D * J := by
      linarith [mul_le_mul_of_nonneg_right h2D hJNonneg]
    have hDeltaJ : δ * J = 192 * n * (D * J) := by
      rw [hDDef2]; field_simp
    push_cast
    rw [hDeltaJ]
    linarith [mul_le_mul_of_nonneg_left hLogTwoLe hn.le, mul_le_mul_of_nonneg_left hDJ hn.le]
  obtain ⟨q, hTwoLe7, hQLeExp, hqPow, -⟩ := hT.depthCase.2 (4 * n) δ J (by omega) hCompare
  have hLogQBound : δ * J / (16 * n) ≤ Real.log q := by
    have := Real.log_le_log (Real.exp_pos _) hQLeExp
    rw [Real.log_exp] at this
    convert this using 2
    push_cast; ring
  refine ⟨U, q, ?_⟩
  obtain ⟨v⟩ := (inferInstance : Nonempty (InfinitePlace (V.X o).F))
  refine
    { hUGe3 := ?_
      hqGe3 := hTwoLe7
      small := fun l hl => ?_
      injective10 := fun w i j hij => ?_
      pow_le := ?_
      lam_four_le_exp := fun i => ?_
      auxiliary_structure_of_components := ?_ }
  · have h := (hHeightBound34 v).1
    rw [InfinitePlace.map_natCast] at h
    have : 1 < U := by exact_mod_cast h
    omega
  · obtain ⟨h1, h2⟩ := hUS _ (Finset.mem_image_of_mem _ hl)
    exact ⟨h1, fun i j hij => h2 ⟨(i, j), hij⟩⟩
  · have h := (hHeightBound34 w).2 ⟨(i, j), hij⟩
    rwa [InfinitePlace.map_natCast] at h
  · have h : 2 * (4 * n) = 8 * (8 * s.σ.g - 8) := by omega
    rw [← h]
    exact hqPow
  · have hl := V.coeffMem2 o i
    have hqPos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    rw [← Real.exp_log hl, ← Real.exp_log (pow_pos hqPos A), Real.log_pow, Real.exp_le_exp]
    have h1 : Real.log (V.lam o i) ≤ M * J :=
      (le_abs_self _).trans ((hLamBound i).trans (mul_le_mul_of_nonneg_right hM (by linarith)))
    have h3 : 0 ≤ δ * J / (16 * n) := by positivity
    have h4 : M * J = 16 * n * M / δ * (δ * J / (16 * n)) := by
      field_simp
    calc Real.log (V.lam o i) ≤ M * J := h1
      _ = 16 * n * M / δ * (δ * J / (16 * n)) := h4
      _ ≤ A * Real.log q := mul_le_mul hA hLogQBound h3 (by positivity)
  · have h : δ * J / (32 * n) = δ * J / (16 * n) - 2 * (δ * J / (64 * n)) := by
      field_simp; ring
    linarith

theorem ReducedBasisFamily.PolynomialSizeBound.exists_uniform_scaling_parameters (hG : Good G) (hs : s.PolynomialSizeBound b) (hd : d ≤ b)
    {V : ReducedBasisFamily hT s d Ω} (hV : V.PolynomialSizeBound b) {m : ℕ} (hm : 0 < m) (hmb : m ≤ b) :
    ∃ R A : ℕ, R ≤ jump2 G b ∧ A ≤ jump2 G b ∧ ∀ o, (jump2 G b : ℕ) * (V.X o).size ≤ V.J o →
      ∃ U q : ℕ, (V.C o).ScaleParameterBounds (V.lam o) ((m : ℝ)⁻¹ * V.J o) R A U q := by
  set n : ℕ := 8 * s.σ.g - 8 with hnDef
  set r : ℕ := s.β.r with hrDef
  have hg2 := s.σ.two_le
  have hgb := hs.model.genus2
  have computable_bound_principle : r ≤ b := hs.branch.values
  have hb2 : b + 2 ≤ G^[2] b := hG.add_one_le_iterate_succ (hG.add_one_le_iterate_succ (hG.of_le2 0 le_rfl))
  set c : ℕ := G^[3] b with hcDef
  have hc : 1000 * (b + 2) ≤ c := hG.val_prod_le_add (hG.thousand_le_iterate b) hb2
  have h4 : c ^ 4 ≤ G^[4] b := hG.twice_pow_le le_rfl (by omega)
  obtain ⟨R, hRDef2⟩ : ∃ R : ℕ, R = 384 * (r * r) * d * (2 * b + 1) * n * m + 1 := ⟨_, rfl⟩
  obtain ⟨A, hADef2⟩ : ∃ A : ℕ, A = 16 * n * b * m := ⟨_, rfl⟩
  have hRBound3 : R ≤ jump2 G b := by
    have h7 : c ^ 7 ≤ G^[4] b := hG.twice_pow_le le_rfl (by omega)
    refine hG.le_jump_of_billion_iterates (n := 5) (by norm_num) (hRDef2 ▸ hG.add_one_le_iterate_succ (h7.trans' ?_))
    calc 384 * (r * r) * d * (2 * b + 1) * n * m ≤ c * (c * c) * c * c * c * c := by
          gcongr <;> omega
      _ = c ^ 7 := by ring
  have hUpper3 : A ≤ jump2 G b := by
    refine hG.le_jump_of_billion_iterates (n := 4) (by norm_num) (hADef2 ▸ h4.trans' ?_)
    calc 16 * n * b * m ≤ c * c * c * c := by gcongr <;> omega
      _ = c ^ 4 := by ring
  have hNLeMul : 192 * n * m * (d + 2) ≤ jump2 G b := by
    refine hG.le_jump_of_billion_iterates (n := 4) (by norm_num) (h4.trans' ?_)
    calc 192 * n * m * (d + 2) ≤ c * c * c * c := by gcongr <;> omega
      _ = c ^ 4 := by ring
  refine ⟨R, A, hRBound3, hUpper3, fun o ho => ?_⟩
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hnNonneg : 0 < n := by omega
  refine exists_scaling_of_explicit_bounds V (C := b + b + 1) (M := b) (inv_pos.mpr hm0)
    (fun o i j => ((scaledHeightSize _ _).size_sub_le _ _).trans
      (by have := hV.hProjModel.value o i; have := hV.hProjModel.value o j; omega))
    hV.patchState (by omega) ?_ ?_ o ?_
  · rw [le_mul_inv_iff₀ hm0, hRDef2]
    push_cast
    linarith
  · rw [div_inv_eq_mul, hADef2]
    push_cast
    exact le_of_eq (by ring)
  · have hs0 : 0 ≤ (V.X o).size := zero_le_one.trans (V.X o).one_le_size
    have hNPos : 0 < 192 * n * m * (d + 2) :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) hnNonneg) hm) (by omega)
    have hN : ((192 * n * m * (d + 2) : ℕ) : ℝ) ≤ (jump2 G b : ℕ) := by exact_mod_cast hNLeMul
    have e : (m : ℝ)⁻¹ / (192 * n) / (d + 2) * V.J o = V.J o / ((192 * n * m * (d + 2) : ℕ) : ℝ) := by
      push_cast
      field_simp
    rw [e, le_div_iff₀ (by exact_mod_cast hNPos)]
    linarith [mul_le_mul_of_nonneg_right hN hs0]

end ArithmeticCore.FrobeniusProjectiveFiltration
