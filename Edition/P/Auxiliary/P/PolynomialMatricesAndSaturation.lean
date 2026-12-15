/- Reading edition
Establishes composition and truncation identities for polynomial multiplication matrices
and derives preimage equalities for products of linear factors from saturation.
-/

module

public import P.Auxiliary.C.CoordinateBlockSubmoduleDimensions

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace LocalModels
namespace PolynomialTruncation
open SubmoduleModel.Sub FiniteRankModel
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {ι : Type}

def sigmaMatrices (f : ι → K[X]) (n : ℕ) : Matrix (Fin n) ι K := fun i j => (f j).coeff i

theorem mulMatrix_mul_coeffMatrix (p : K[X]) {f : ι → K[X]} {n : ℕ} (hf : ∀ j, (f j).natDegree < n) (n' : ℕ) :
    multMatrix p n n' * sigmaMatrices f n = sigmaMatrices (fun j => p * f j) n' := by
  ext i j
  simp only [Matrix.mul_apply, multMatrix, sigmaMatrices]
  conv_rhs => rw [(f j).as_sum_range_C_mul_X_pow' (hf j), Finset.mul_sum, finsetSum_coeff]
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_left_comm, coeff_C_mul, mul_comm]

theorem natDegree_mul_X_pow_le (p : K[X]) (j : ℕ) : (p * X ^ j).natDegree ≤ p.natDegree + j :=
  natDegree_mul_le.trans (by simp)

theorem mulMatrix_mul_mulMatrix (p' : K[X]) {p : K[X]} {e e' : ℕ} (hp : p.natDegree + e ≤ e') (e'' : ℕ) :
    multMatrix p' e' e'' * multMatrix p e e' = multMatrix (p' * p) e e'' := by
  refine (mulMatrix_mul_coeffMatrix p' (f := fun j : Fin e => p * X ^ (j : ℕ)) (fun j => ?_) e'').trans ?_
  · have := natDegree_mul_X_pow_le p j
    omega
  · simp only [← mul_assoc]
    rfl

theorem trunc_eq_mulMatrix_one (q e : ℕ) : trunc K q e = multMatrix 1 e q := by
  ext i j
  simp [trunc, multMatrix, coeff_X_pow]

theorem mulMatrix_one (e : ℕ) : multMatrix (1 : K[X]) e e = 1 := by
  ext i j
  simp [multMatrix, coeff_X_pow, Matrix.one_apply, Fin.ext_iff]

theorem trunc_mul_coeffMatrix {f : ι → K[X]} {n : ℕ} (hf : ∀ j, (f j).natDegree < n) (q : ℕ) :
    trunc K q n * sigmaMatrices f n = sigmaMatrices f q := by
  simp only [trunc_eq_mulMatrix_one, mulMatrix_mul_coeffMatrix 1 hf, one_mul]

theorem trunc_mul_mulMatrix {p : K[X]} {e e' : ℕ} (hp : p.natDegree + e ≤ e') (q : ℕ) :
    trunc K q e' * multMatrix p e e' = multMatrix p e q := by
  rw [trunc_eq_mulMatrix_one, mulMatrix_mul_mulMatrix 1 hp, one_mul]

theorem mulMatrix_mul_X_pow_mul_trunc (r : K[X]) {i q n : ℕ} (hn : n ≤ q + i) (e : ℕ) :
    multMatrix (r * X ^ i) q n * trunc K q e = multMatrix (r * X ^ i) e n := by
  ext m j
  simp only [Matrix.mul_apply, trunc, mul_ite, mul_one, mul_zero]
  by_cases hj : (j : ℕ) < q
  · rw [Finset.sum_eq_single ⟨j, hj⟩ (fun k _ hk => ite_eq_right fun h => hk (Fin.ext h)) (by simp), ite_eq_left rfl]
    rfl
  · rw [Finset.sum_eq_zero fun k _ => ite_eq_right (by omega), multMatrix, mul_assoc, ← pow_add, coeff_mul_X_pow',
      ite_eq_right]
    omega

theorem trunc_mul_trunc {q q' : ℕ} (h : q ≤ q') (e : ℕ) : trunc K q q' * trunc K q' e = trunc K q e := by
  simpa [← trunc_eq_mulMatrix_one] using mulMatrix_mul_X_pow_mul_trunc (1 : K[X]) (i := 0) h e

theorem ker_trunc_eq_range_X_pow (i q : ℕ) :
    comap2 (trunc K i (q + i)) (⊥ : M.Sub _) = (⊤ : M.Sub _).map (multMatrix (X ^ i) q (q + i)) := by
  apply le_antisymm
  · intro x hx
    refine ⟨fun k => x ⟨k + i, by omega⟩, mem_top2 _, funext fun r => ?_⟩
    simp only [arithmeticAction_apply, multMatrix, ← pow_add, coeff_X_pow, ite_smul, one_smul, zero_smul]
    by_cases hr : (r : ℕ) < i
    · have h := congrFun (mem_bot2.1 (mem_comap2.1 hx)) ⟨r, hr⟩
      rw [arithmeticAction_apply, Finset.sum_eq_single r (fun k _ hk => by simp [trunc, Fin.ext_iff.not.1 hk.symm])
        (by simp)] at h
      rw [Finset.sum_eq_zero fun k _ => ite_eq_right (by omega)]
      simpa [trunc] using h.symm
    · rw [Finset.sum_eq_single ⟨r - i, by omega⟩ (fun k _ hk => ite_eq_right fun h => hk (Fin.ext (by simp; omega)))
        (by simp), ite_eq_left (by simp; omega)]
      congr 1
      exact Fin.ext (by simp; omega)
  · rw [← map_le_iff_le_comap2, SubmoduleModel.Sub.map_map2, trunc_mul_mulMatrix (by simp [add_comm])]
    have : multMatrix (X ^ i : K[X]) q i = 0 := by
      ext r k
      rw [multMatrix, ← pow_add, coeff_X_pow, ite_eq_right (by omega), Matrix.zero_apply]
    rw [this, map_zero2]

theorem comap_X_pow_bot (i q : ℕ) : comap2 (multMatrix (X ^ i : K[X]) q (q + i)) (⊥ : M.Sub _) = ⊥ :=
  comap_multMatrix_bot (pow_ne_zero i X_ne_zero) q i (by simp)

theorem natDegree_linear_le_one (α β : K) : (C α * X + C β).natDegree ≤ 1 := natDegree_linear_le

theorem natDegree_coordChange_column_lt (g : Matrix (Fin 2) (Fin 2) K) {e : ℕ} (j : Fin e) :
    (linearForm g 0 ^ (j : ℕ) * linearForm g 1 ^ (e - 1 - j)).natDegree < e := by
  have h : ∀ i n, (linearForm g i ^ n).natDegree ≤ n := fun i n =>
    natDegree_pow_le.trans ((Nat.mul_le_mul_left n (natDegree_linear_le_one (g i 0) (g i 1))).trans_eq (mul_one n))
  have := natDegree_mul_le.trans (add_le_add (h 0 j) (h 1 (e - 1 - j)))
  omega

theorem trunc_mul_coordChange (g : Matrix (Fin 2) (Fin 2) K) (n e : ℕ) : trunc K n e * symPowMatrix g e =
    sigmaMatrices (fun j : Fin e => linearForm g 0 ^ (j : ℕ) * linearForm g 1 ^ (e - 1 - j)) n :=
  trunc_mul_coeffMatrix (natDegree_coordChange_column_lt g) n

variable {a : StructuralData M}

theorem stable_of_isSaturated (h : a.IsSaturated2) : a.IsShiftStable := fun α β e => by
  by_cases h₀ : (α, β) = 0
  · obtain ⟨rfl, rfl⟩ := Prod.mk_eq_zero.1 h₀
    have : shiftMatrix (0 : K) 0 e = 0 := by
      ext i j
      simp [shiftMatrix]
    rw [this, map_zero2]
    exact bot_le
  · exact map_le_iff_le_comap2.2 (h α β e h₀).ge

theorem map_X_pow_le_of_stable (h : a.IsShiftStable) (e d : ℕ) : ∀ k ≤ d, (a e).map (multMatrix (X ^ k) e (e + d)) ≤ a (e + d) := by
  induction d with
  | zero =>
    intro k hk
    rw [Nat.le_zero.1 hk, pow_zero]
    exact le_of_eq (by rw [show multMatrix (1 : K[X]) e (e + 0) = 1 from mulMatrix_one e, SubmoduleModel.Sub.map_one2]; rfl)
  | succ d ih =>
    have step : ∀ (α β : K) (k : ℕ), k ≤ d →
        (a e).map (multMatrix ((C α * X + C β) * X ^ k) e (e + d + 1)) ≤ a (e + d + 1) := fun α β k hk => by
      rw [← mulMatrix_mul_mulMatrix _ (e' := e + d) (by simp; omega), ← SubmoduleModel.Sub.map_map2, ← shiftMatrix_eq_multMatrix]
      exact (map_mono2 _ (ih k hk)).trans (h α β _)
    intro k hk
    rw [← add_assoc]
    rcases hk.eq_or_lt with rfl | hk
    · simpa [pow_succ'] using step 1 0 d le_rfl
    · simpa using step 0 1 k (by omega)

theorem map_poly_le_of_stable (h : a.IsShiftStable) {p : K[X]} {e e' : ℕ} (hp : ∀ j < e, p.natDegree + j < e') :
    (a e).map (multMatrix p e e') ≤ a e' := by
  rcases e.eq_zero_or_pos with rfl | he
  · rw [Subsingleton.elim (multMatrix p 0 e') 0, map_zero2]
    exact bot_le
  obtain ⟨d, rfl⟩ : ∃ d, e' = e + d := ⟨e' - e, by have := hp (e - 1) (by omega); omega⟩
  have hd : p.natDegree ≤ d := by
    have := hp (e - 1) (by omega)
    omega
  have : multMatrix p e (e + d) = ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k • multMatrix (X ^ k) e (e + d) := by
    ext i j
    conv_lhs => rw [multMatrix, p.as_sum_range_C_mul_X_pow, Finset.sum_mul, finsetSum_coeff]
    simp only [Matrix.sum_apply, Matrix.smul_apply, multMatrix, mul_assoc, coeff_C_mul, smul_eq_mul]
  rw [this]
  exact map_sum_le2 _ _ fun k hk => (map_smul_matrix_le _ _ _).trans
    (map_X_pow_le_of_stable h e d k (by have := Finset.mem_range.1 hk; omega))

structure ExactPolynomialComap (a : StructuralData M) (p : K[X]) (d : ℕ) : Prop where
  deg : p.natDegree ≤ d
  comap_eq : ∀ e e', e' = e + d → (a e').comap2 (multMatrix p e e') = a e

theorem ExactPolynomialComap.one2 : ExactPolynomialComap a 1 0 :=
  ⟨by simp, fun e e' h => by rw [h.trans (add_zero e), mulMatrix_one, SubmoduleModel.Sub.comap_one]⟩

theorem ExactPolynomialComap.ratio_scalar_descends (h : a.IsSaturated2) {α β : K} (h₀ : (α, β) ≠ 0) :
    ExactPolynomialComap a (C α * X + C β) 1 :=
  ⟨natDegree_linear_le_one α β, by rintro e _ rfl; rw [← shiftMatrix_eq_multMatrix]; exact h α β e h₀⟩

theorem ExactPolynomialComap.mul {p p' : K[X]} {d d' : ℕ} (h : ExactPolynomialComap a p d) (h' :
    ExactPolynomialComap a p' d') : ExactPolynomialComap a (p * p') (d + d') where
  deg := natDegree_mul_le.trans (add_le_add h.deg h'.deg)
  comap_eq e e' he := by
    rw [← mulMatrix_mul_mulMatrix p (e' := e + d') (by have := h'.deg; omega), ← comap_comap2,
      h.comap_eq _ _ (by omega), h'.comap_eq _ _ rfl]

theorem ExactPolynomialComap.pow {p : K[X]} (h : ExactPolynomialComap a p 1) (n : ℕ) : ExactPolynomialComap a (p ^ n) n := by
  induction n with
  | zero => simpa using ExactPolynomialComap.one2
  | succ n ih => exact pow_succ p n ▸ ih.mul h

theorem ExactPolynomialComap.abelianProd {J : Type} (s : Finset J) {p : J → K[X]} {d : J → ℕ} (h : ∀ j,
    ExactPolynomialComap a (p j) (d j)) :
    ExactPolynomialComap a (∏ j ∈ s, p j) (∑ j ∈ s, d j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ExactPolynomialComap.one2
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact (h j).mul ih

theorem ExactPolynomialComap.X_pow2 (h : a.IsSaturated2) (n : ℕ) : ExactPolynomialComap a (X ^ n) n := by
  simpa using (ExactPolynomialComap.ratio_scalar_descends h (α := 1) (β := 0) (by simp)).pow n

end PolynomialTruncation
end LocalModels
end AuxiliaryTheory
