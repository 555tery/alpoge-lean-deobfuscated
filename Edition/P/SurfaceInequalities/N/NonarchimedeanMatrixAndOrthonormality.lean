/- Reading edition
Proves nonarchimedean bounds for matrix entries, determinants and inverses near the
identity, norm rules for unit-ball subspaces, and criteria guaranteeing that a family is
orthonormal for an ultrametric norm.
-/

import P.Arithmetic.N.NegLogAndOrthonormalSpanLemmas

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly.AdaptedBasisExistence

open Module ValuedFunctionFields
open scoped NNReal

section Matrix

variable {Ω : Type} [Field Ω] (b : Valuation Ω ℝ≥0)

theorem map_int_unit_smul (u : ℤˣ) (z : Ω) : b (u • z) = b z := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · simp [Units.smul_def]

theorem prod_sub_prod_lt_one {ι : Type} (s : Finset ι) (x y : ι → Ω) (hy : ∀ i, b (y i) ≤ 1) (hx : ∀ i, b (x i) ≤ 1)
    (h : ∀ i, b (x i - y i) < 1) : b (∏ i ∈ s, x i - ∏ i ∈ s, y i) < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have e : x a * ∏ i ∈ s, x i - y a * ∏ i ∈ s, y i =
        x a * (∏ i ∈ s, x i - ∏ i ∈ s, y i) + (x a - y a) * ∏ i ∈ s, y i := by ring
    have hp : b (∏ i ∈ s, y i) ≤ 1 := by
      rw [map_prod]
      exact Finset.prod_le_one fun i _ => hy i
    rw [e]
    refine b.map_add_lt ?_ ?_
    · rw [map_mul]
      exact (mul_le_of_le_one_left (zero_le) (hx a)).trans_lt ih
    · rw [map_mul]
      exact (mul_le_of_le_one_right (zero_le) hp).trans_lt (h a)

theorem det_le_one_of_entries_le_one {n : ℕ} (G : Matrix (Fin n) (Fin n) Ω) (h : ∀ i j, b (G i j) ≤ 1) : b G.det ≤ 1 := by
  rw [Matrix.det_apply]
  refine b.map_sum_le fun σ _ => ?_
  rw [map_int_unit_smul, map_prod]
  exact Finset.prod_le_one fun i _ => h _ _

theorem val_one_matrix_entry_le_one {n : ℕ} (i j : Fin n) : b ((1 : Matrix (Fin n) (Fin n) Ω) i j) ≤ 1 := by
  rw [Matrix.one_apply]
  split_ifs <;> simp

theorem det_eq_one_of_near_identity {n : ℕ} (G : Matrix (Fin n) (Fin n) Ω)
    (h : ∀ i j, b (G i j - (1 : Matrix (Fin n) (Fin n) Ω) i j) < 1) : b G.det = 1 := by
  have hG : ∀ i j, b (G i j) ≤ 1 := fun i j => by
    have := b.map_add (G i j - (1 : Matrix (Fin n) (Fin n) Ω) i j) ((1 : Matrix (Fin n) (Fin n) Ω) i j)
    rw [sub_add_cancel] at this
    exact this.trans (max_le (h i j).le (val_one_matrix_entry_le_one b i j))
  have key : b (G.det - (1 : Matrix (Fin n) (Fin n) Ω).det) < 1 := by
    rw [Matrix.det_apply, Matrix.det_apply, ← Finset.sum_sub_distrib]
    refine b.map_sum_lt one_ne_zero fun σ _ => ?_
    rw [← smul_sub, map_int_unit_smul]
    exact prod_sub_prod_lt_one b _ _ _ (fun i => val_one_matrix_entry_le_one b _ _) (fun i => hG _ _) fun i => h _ _
  rw [Matrix.det_one] at key
  rw [b.map_eq_of_sub_lt (by rwa [map_one]), map_one]

theorem inv_entry_le_one_of_det_eq_one {n : ℕ} (G : Matrix (Fin n) (Fin n) Ω) (h : ∀ i j, b (G i j) ≤ 1) (hd : b G.det = 1)
    (i j : Fin n) : b (G⁻¹ i j) ≤ 1 := by
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, map_mul, Ring.inverse_eq_inv, map_inv₀, hd, inv_one,
    one_mul, Matrix.adjugate_apply]
  refine det_le_one_of_entries_le_one b _ fun k l => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs <;> simp
  · exact h _ _

end Matrix

section Norm

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] (b : Valuation Ω ℝ≥0) {ν : V → ℝ≥0}
  {W : Submodule Ω V}

theorem norm_sum_le_sup (hW : ValuedFunctionFields.HasOrthogonalBasis b ν W) {ι : Type} (s : Finset ι) (v : ι → V) (hWitness : ∀ i, v i ∈ W) :
    ν (∑ i ∈ s, v i) ≤ s.sup fun i => ν (v i) := by
  classical
  obtain ⟨r, f, hs, hf⟩ := hW
  subst hs
  induction s using Finset.induction_on with
  | empty => simp [hf.apply_zero2]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact (hf.norm_add_le_max6 (hWitness a) (Submodule.sum_mem _ fun i _ => hWitness i)).trans (max_le_max le_rfl ih)

theorem norm_smul_of_mem (hW : ValuedFunctionFields.HasOrthogonalBasis b ν W) (c : Ω) {v : V} (hWitness : v ∈ W) : ν (c • v) = b c * ν v := by
  obtain ⟨r, f, hs, hf⟩ := hW
  subst hs
  exact hf.smul c hWitness

theorem norm_sub_le_max4 (hW : ValuedFunctionFields.HasOrthogonalBasis b ν W) {v w : V} (hWitness : v ∈ W) (hw : w ∈ W) : ν (v - w) ≤ max (ν v) (ν w) := by
  obtain ⟨r, f, hs, hf⟩ := hW
  subst hs
  have hn : ν (-w) = ν w := by
    rw [← neg_one_smul Ω w, hf.smul _ hw, Valuation.map_neg, map_one, one_mul]
  rw [sub_eq_add_neg, ← hn]
  exact hf.norm_add_le_max6 hWitness (Submodule.neg_mem _ hw)

theorem coeff_le_norm_sum {n : ℕ} {h : Fin n → V} (hh : IsOrthonormal2 b ν h) (a : Fin n → Ω) (i : Fin n) :
    b (a i) ≤ ν (∑ j, a j • h j) := by
  rw [hh]
  exact Finset.le_sup (f := fun j => b (a j)) (Finset.mem_univ i)

theorem orthonormal_of_coeff_bound (hW : ValuedFunctionFields.HasOrthogonalBasis b ν W) {n : ℕ} (h : Fin n → V) (hW' : ∀ i, h i ∈ W) (hle : ∀ i, ν (h i) ≤ 1)
    (hControl4 : ∀ (a : Fin n → Ω) i, b (a i) ≤ ν (∑ j, a j • h j)) : IsOrthonormal2 b ν h := by
  intro a
  apply le_antisymm
  · refine (norm_sum_le_sup b hW _ _ fun j => W.smul_mem _ (hW' j)).trans (Finset.sup_le fun j _ => ?_)
    rw [norm_smul_of_mem b hW _ (hW' j)]
    exact (mul_le_of_le_one_right (zero_le) (hle j)).trans
      (Finset.le_sup (f := fun j => b (a j)) (Finset.mem_univ j))
  · exact Finset.sup_le fun i _ => hControl4 a i

theorem orthonormal_of_append_left2 {r s : ℕ} {e : Fin r → V} {e' : Fin s → V} (h : IsOrthonormal2 b ν (Fin.append e e')) : IsOrthonormal2 b ν e := by
  intro a
  have hs : ∑ i, a i • e i = ∑ i, Fin.append a 0 i • Fin.append e e' i := by
    simp [Fin.sum_univ_add]
  rw [hs, h]
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    induction i using Fin.addCases with
    | left j => simpa using Finset.le_sup (f := fun j => b (a j)) (Finset.mem_univ j)
    | right j => simp
  · refine Finset.sup_le fun j _ => ?_
    simpa using Finset.le_sup (f := fun i => b (Fin.append a 0 i)) (Finset.mem_univ (Fin.castAdd s j))

end Norm

section Gauge

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] (b : Valuation Ω ℝ≥0)

theorem orthonormal_of_integral_cover {n : ℕ} (A : Set V) (h : Fin n → V) (hind : LinearIndependent Ω h) (hA : ∀ i, h i ∈ A)
    (hcov : ∀ q ∈ A, ∃ d : Fin n → Ω, (∀ i, b (d i) ≤ 1) ∧ q = ∑ i, d i • h i) : IsOrthonormal2 b (spanGauge b A) h := by
  intro a
  have hmem : (Finset.univ.sup fun i => b (a i)) ∈ {s | ∃ (m : ℕ) (c : Fin m → Ω) (q : Fin m → V),
      (∀ i, q i ∈ A) ∧ (∀ i, b (c i) ≤ s) ∧ ∑ i, a i • h i = ∑ i, c i • q i} :=
    ⟨n, a, h, hA, fun i => Finset.le_sup (f := fun j => b (a j)) (Finset.mem_univ i), rfl⟩
  apply le_antisymm
  · exact csInf_le (OrderBot.bddBelow _) hmem
  · refine le_csInf ⟨_, hmem⟩ ?_
    rintro s ⟨m, c, q, hq, hc, hWitness⟩
    choose d hd hqBound using fun k => hcov (q k) (hq k)
    have hsum : ∑ k, c k • q k = ∑ i, (∑ k, c k * d k i) • h i := by
      simp_rw [Finset.sum_smul, mul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hqBound k, Finset.smul_sum]
    have h0 : ∑ i, (a i - ∑ k, c k * d k i) • h i = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib]
      rw [hWitness, hsum, sub_self]
    refine Finset.sup_le fun i _ => ?_
    rw [sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hind _ h0 i)]
    refine b.map_sum_le fun k _ => ?_
    rw [map_mul]
    exact (mul_le_of_le_one_right (zero_le) (hd k i)).trans (hc k)

end Gauge

section Change

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V]

theorem exists_transition_matrix_of_span {n : ℕ} (η η' : Fin n → V) (hind : LinearIndependent Ω η) (hIndep2 : LinearIndependent Ω η')
    (hsub : ∀ i, η' i ∈ Submodule.span Ω (Set.range η)) :
    ∃ m : Matrix (Fin n) (Fin n) Ω, m.det ≠ 0 ∧ (fun i => ∑ j, m i j • η j) = η' := by
  classical
  let B := Basis.span hind
  let v : Fin n → Submodule.span Ω (Set.range η) := fun i => ⟨η' i, hsub i⟩
  have hWitness : LinearIndependent Ω v := LinearIndependent.of_comp (Submodule.span Ω (Set.range η)).subtype hIndep2
  refine ⟨Matrix.of fun i j => B.equivFun (v i) j, ?_, ?_⟩
  · have hrows : LinearIndependent Ω fun i => B.equivFun (v i) := hWitness.map' B.equivFun.toLinearMap B.equivFun.ker
    have hu := Matrix.linearIndependent_rows_iff_isUnit.1 hrows
    exact ((Matrix.isUnit_iff_isUnit_det _).1 hu).ne_zero
  · funext i
    have := congrArg Subtype.val (B.sum_repr (v i))
    simpa [B, v, Basis.span_apply, Submodule.coe_sum] using this

end Change

end ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly.AdaptedBasisExistence
