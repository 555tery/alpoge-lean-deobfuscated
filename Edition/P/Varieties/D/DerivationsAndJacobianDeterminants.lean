/- Reading edition
Establishes closure properties for derivations and valuation subrings, solves derivative
constraints using invertible Jacobian minors, and proves determinant identities for
normalized derivations and block matrices.
-/

import Mathlib
set_option autoImplicit false

namespace ProjectiveVarieties2.JacobianTools
open MvPolynomial Set
variable {k A L σ : Type} [Field k] [CommRing A] [Field L] [Algebra k L]

theorem eval2_smul_of_isHomogeneous2 (φ : A →+* L) {P : MvPolynomial σ A} {m : ℕ} (h : P.IsHomogeneous m) (c : L) (x : σ → L) :
    eval₂ φ (c • x) P = c ^ m * eval₂ φ x P := by
  rw [eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α a => ?_
  have : ∑ i ∈ α.support, α i = m := by_contra fun e => mem_support_iff.1 a (h.coeff_eq_zero e)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, this]
  ring

theorem diagonal_equalizer_stable (δ : Derivation k L L) {W : Set L} {B : Subalgebra k L} (l : W ⊆ B) (h : ∀ w ∈ W, δ w ∈ B) :
    ∀ w ∈ Algebra.adjoin k W, δ w ∈ B := fun w m => by
  induction m using Algebra.adjoin_induction with
  | mem w m => exact h w m
  | algebraMap c => rw [δ.map_algebraMap]; exact zero_mem _
  | add _ _ _ _ p q => rw [map_add]; exact add_mem p q
  | mul _ _ a b p q => rw [δ.leibniz]; exact add_mem (mul_mem (Algebra.adjoin_le l a) q) (mul_mem (Algebra.adjoin_le l b) p)

theorem derivation_eq_zero_on_adjoin4 (δ : Derivation k L L) {W : Set L} (h : ∀ w ∈ W, δ w = 0) : ∀ w ∈ Algebra.adjoin k W, δ w = 0 := fun _ m =>
  Derivation.eqOn_adjoin (D2 := 0) h m

theorem ne_zero_and_inv_mem_of_unit {O : ValuationSubring L} {w : O} (h : IsUnit w) : (w : L) ≠ 0 ∧ (w : L)⁻¹ ∈ O := by
  obtain ⟨v, e⟩ := h.exists_right_inv
  have e' : (w : L) * v = 1 := congrArg Subtype.val e
  exact ⟨left_ne_zero_of_mul_eq_one e', eq_inv_of_mul_eq_one_right e' ▸ v.2⟩

theorem mem_valuationSubring_of_isIntegral {O : ValuationSubring L} {B : Subalgebra k L} (l : ∀ w ∈ B, w ∈ O) {w : L} (h : IsIntegral B w) : w ∈ O := by
  have u : IsIntegral O w := h.map_of_comp_eq ((algebraMap B L).codRestrict O fun b => l b b.2) (RingHom.id L) (RingHom.ext fun _ => rfl)
  obtain ⟨v, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 u
  exact v.2

theorem rescaleUnit {W : Set L} (h : IntermediateField.adjoin k W = ⊤) : IsFractionRing (Algebra.adjoin k W) L :=
  IsFractionRing.of_field _ _ fun z => by
    obtain ⟨r, a, s, b, e⟩ := IntermediateField.mem_adjoin_iff_div.1 (h.ge (IntermediateField.mem_top (x := z)))
    exact ⟨⟨r, a⟩, ⟨s, b⟩, e⟩

variable [Fintype σ] [DecidableEq σ]

theorem derivation_eval2_sub_chain_mem (δ : Derivation k L L) {B : Subalgebra k L} (φ : A →+* L) {x : σ → L} (hφ : ∀ c, δ (φ c) ∈ B) (hx : ∀ j, x j ∈ B)
    (f : MvPolynomial σ A) : δ (eval₂ φ x f) - ∑ j, eval₂ φ x (pderiv j f) * δ (x j) ∈ B := by
  induction f using MvPolynomial.induction_on with
  | C c => simpa using hφ c
  | add p q a b =>
    convert add_mem a b using 1
    simp only [eval₂_add, map_add, add_mul, Finset.sum_add_distrib]
    ring
  | mul_X p j a =>
    convert mul_mem (hx j) a using 1
    simp only [eval₂_mul, eval₂_X, Derivation.leibniz, smul_eq_mul, eval₂_add, add_mul, Finset.sum_add_distrib, pderiv_X, Pi.single_apply,
      apply_ite (eval₂ φ x), eval₂_one, eval₂_zero, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      mul_sub, Finset.mul_sum, mul_assoc]
    ring

theorem derivation_mem_of_jacobian_unit (δ : Derivation k L L) {B : Subalgebra k L} (φ : A →+* L) {x : σ → L} (h0 : ∀ c, φ c ∈ B) (hφ : ∀ c, δ (φ c) ∈ B) (hx : ∀ j, x j ∈ B)
    {c : ℕ} (F : Fin c → MvPolynomial σ A) (κ : Fin c → σ) (hF : ∀ i, eval₂ φ x (F i) = 0) {μ : L}
    (e : μ = eval₂ φ x (Matrix.of fun i j => pderiv (κ j) (F i)).det) (hMuNeZero2 : μ ≠ 0) (hμ : μ⁻¹ ∈ B) (off : ∀ j, j ∉ range κ → δ (x j) ∈ B) :
    (∀ j, δ (x j) ∈ B) ∧ δ μ⁻¹ ∈ B := by
  have ev : ∀ f, eval₂ φ x f ∈ B := fun f => eval₂_mem (fun _ _ => h0 _) hx
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = Matrix.of fun i j => pderiv (κ j) (F i) := ⟨_, rfl⟩
  rw [← hQ] at e
  have inj : Function.Injective κ := fun i j u => by_contra fun n => hMuNeZero2 (by
    rw [e, Matrix.det_zero_of_column_eq n fun r => by simp [hQ, u], eval₂_zero])
  have row : ∀ i, ∑ j, eval₂ φ x (Q i j) * δ (x (κ j)) ∈ B := fun i => by
    have u := derivation_eval2_sub_chain_mem δ φ hφ hx (F i)
    rw [hF, map_zero, zero_sub, neg_mem_iff, ← Finset.sum_add_sum_compl (Finset.univ.image κ), Finset.sum_image fun _ _ _ _ h => inj h] at u
    rw [hQ]
    exact (add_mem_cancel_right (sum_mem fun j m => mul_mem (ev _) (off j fun ⟨r, v⟩ =>
      Finset.mem_compl.1 m (Finset.mem_image.2 ⟨r, Finset.mem_univ _, v⟩)))).1 u
  have all : ∀ j, δ (x j) ∈ B := fun j => by
    by_cases m : j ∈ range κ
    swap
    · exact off j m
    obtain ⟨j, rfl⟩ := m
    have u := mul_mem hμ (sum_mem (t := Finset.univ) fun i _ => mul_mem (ev (Q.adjugate j i)) (row i))
    have v : ∀ r, ∑ i, eval₂ φ x (Q.adjugate j i) * eval₂ φ x (Q i r) = if j = r then μ else 0 := fun r => by
      have w := congrArg (eval₂Hom φ x) (congrFun (congrFun Q.adjugate_mul j) r)
      rw [Matrix.mul_apply, map_sum, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, apply_ite (eval₂Hom φ x), map_zero] at w
      simpa only [map_mul, coe_eval₂Hom, e] using w
    simp only [Finset.mul_sum _ _ (eval₂ φ x _), ← mul_assoc] at u
    rw [Finset.sum_comm] at u
    simp only [← Finset.sum_mul, v, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at u
    rwa [inv_mul_cancel_left₀ hMuNeZero2] at u
  refine ⟨all, ?_⟩
  rw [Derivation.leibniz_inv]
  refine mul_mem (neg_mem (pow_mem hμ 2)) ?_
  have u := add_mem (derivation_eval2_sub_chain_mem δ φ hφ hx Q.det) (sum_mem (t := Finset.univ) fun j _ => mul_mem (ev (pderiv j Q.det)) (all j))
  rwa [sub_add_cancel, ← e] at u

theorem exists_dual_derivations_det_factor (D : σ → Derivation k L L) (z : σ → L) (h : (Matrix.of fun a b => D a (z b)).det ≠ 0) :
    ∃ (D' : σ → Derivation k L L) (M : Matrix σ σ L), (∀ a w, D' a w = ∑ c, M a c * D c w) ∧ (∀ a b, D' a (z b) = if a = b then 1 else 0) ∧
      ∀ u : σ → L, (Matrix.of fun a b => D a (u b)).det = (Matrix.of fun a b => D a (z b)).det * (Matrix.of fun a b => D' a (u b)).det := by
  have s : ∀ (s : Finset σ) (f : σ → Derivation k L L) w, (∑ c ∈ s, f c) w = ∑ c ∈ s, f c w := fun s f w => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert _ _ n i => rw [Finset.sum_insert n, Finset.sum_insert n, Derivation.add_apply, i]
  obtain ⟨M, hM⟩ : ∃ M, M * (Matrix.of fun a b => D a (z b)) = 1 := ⟨_, Matrix.nonsing_inv_mul _ h.isUnit⟩
  have e : ∀ u : σ → L, (Matrix.of fun a b => (∑ c, M a c • D c) (u b)) = M * Matrix.of fun a b => D a (u b) := fun u =>
    Matrix.ext fun a b => s _ _ _
  refine ⟨fun a => ∑ c, M a c • D c, M, fun a w => s _ _ _, fun a b => congrFun (congrFun ((e z).trans hM) a) b, fun u => ?_⟩
  rw [e, Matrix.det_mul, ← mul_assoc, mul_comm _ M.det, ← Matrix.det_mul, hM, Matrix.det_one, one_mul]

theorem det_eq_prod_of_identity_and_blocks {T I : Type} [Fintype T] [DecidableEq T] [Fintype I] [DecidableEq I] (M : Matrix (T ⊕ I × σ) (T ⊕ I × σ) L)
    (h1 : ∀ a v, M a (.inl v) = if a = .inl v then 1 else 0) (h2 : ∀ i j i' j', i ≠ i' → M (.inr (i, j)) (.inr (i', j')) = 0) :
    M.det = ∏ i, (Matrix.of fun j j' => M (.inr (i, j)) (.inr (i, j'))).det := by
  have e : M = Matrix.fromBlocks 1 M.toBlocks₁₂ 0 ((Matrix.blockDiagonal fun i => Matrix.of fun j j' => M (.inr (i, j)) (.inr (i, j'))).submatrix
      (Equiv.prodComm _ _) (Equiv.prodComm _ _)) := by
    ext (a | ⟨i, j⟩) (b | ⟨i', j'⟩)
    · simp [h1, Matrix.one_apply]
    · rfl
    · simp [h1]
    · by_cases n : i = i'
      · simp [n]
      · simp [Matrix.blockDiagonal_apply, n, h2 i j i' j' n]
  rw [← Matrix.det_blockDiagonal, ← Matrix.det_submatrix_equiv_self (Equiv.prodComm _ _)]
  exact (congrArg Matrix.det e).trans (by rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul])

end ProjectiveVarieties2.JacobianTools
