/- Reading edition
Relates Jacobian matrix multiplication to zero-extended tangent sums, characterizes
nonvanishing Jacobian determinants via trivial orthogonal kernels, and proves the relation
extension step.
-/

import P.Arithmetic.W.WeightedMinorHeightReductions

namespace ArithmeticCore.WeightedCopyFamily

open MvPolynomial HeightFunctions

namespace RelationExtension

variable {τ F : Type} [Fintype τ] [DecidableEq τ] [Field F]

def extendByZero6 (D : Finset τ) (u : D → F) (l : τ) : F := if h : l ∈ D then u ⟨l, h⟩ else 0

theorem jacobian_mulVec_eq_sum_extend (x : τ → F) (D : Finset τ) (P : τ → MvPolynomial τ ℤ) (u : D → F) (i : D) :
    (Matrix.mulVec (Matrix.of fun i j : D => aeval x (pderiv j.1 (P i.1))) u) i =
      ∑ l, aeval x (pderiv l (P i.1)) * extendByZero6 D u l := by
  rw [← Finset.sum_subset (Finset.subset_univ D) (fun l _ hl => by simp [extendByZero6, hl]),
    ← Finset.sum_coe_sort D]
  simp [Matrix.mulVec, dotProduct, extendByZero6]

theorem det_ne_zero_of_orthogonal_eq_zero (x : τ → F) (D : Finset τ) (P : τ → MvPolynomial τ ℤ)
    (h : ∀ w : τ → F, (∀ l ∉ D, w l = 0) → (∀ i ∈ D, ∑ l, aeval x (pderiv l (P i)) * w l = 0) → w = 0) :
    (Matrix.of fun i j : D => aeval x (pderiv j.1 (P i.1))).det ≠ 0 := by
  intro hDetAux4
  obtain ⟨u, hu, hMAux3⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hDetAux4
  apply hu
  have hw := h (extendByZero6 D u) (fun l hl => by simp [extendByZero6, hl]) (fun i hi => by
    rw [← jacobian_mulVec_eq_sum_extend x D P u ⟨i, hi⟩, hMAux3]; rfl)
  funext j
  simpa [extendByZero6] using congrFun hw j.1

theorem eq_zero_of_supported_jacobian_kernel (x : τ → F) (D : Finset τ) (P : τ → MvPolynomial τ ℤ)
    (hDetAux4 : (Matrix.of fun i j : D => aeval x (pderiv j.1 (P i.1))).det ≠ 0) (w : τ → F)
    (hw0 : ∀ l ∉ D, w l = 0) (hAction4 : ∀ i ∈ D, ∑ l, aeval x (pderiv l (P i)) * w l = 0) : w = 0 := by
  have hLimit4 : extendByZero6 D (fun j => w j.1) = w := by
    funext l
    by_cases hl : l ∈ D <;> simp [extendByZero6, hl, hw0]
  have hM : Matrix.mulVec (Matrix.of fun i j : D => aeval x (pderiv j.1 (P i.1))) (fun j : D => w j.1) = 0 := by
    funext i
    rw [jacobian_mulVec_eq_sum_extend, hLimit4]
    exact hAction4 i.1 i.2
  by_contra hNonzero
  apply hDetAux4
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨fun j => w j.1, fun h0 => hNonzero ?_, hM⟩
  rw [← hLimit4, h0]
  funext l
  simp [extendByZero6]

omit [Fintype τ] [DecidableEq τ] in
theorem small_mono21 {β : τ → Bool} {n n' : ℕ} {G : MvPolynomial τ ℤ} (h : Small2 β n G) (hn : n ≤ n') :
    Small2 β n' G :=
  ⟨h.1, h.2.1.trans hn, fun α => (h.2.2 α).trans hn⟩

end RelationExtension

open RelationExtension in
theorem relation_extension_holds : RelationExtension := by
  intro τ F _ _ _ β x n n' S v H s hWitness hn hH hx hs hderiv hbase
  have hvs := hWitness s hs
  have hNonzero : ∀ l ∈ S.D, l ≠ s := fun l hl h => hs (h ▸ hl)
  refine ⟨⟨insert s S.D, Function.update S.R s H, ?_, ?_, ?_, ?_⟩, rfl⟩
  · intro l hl
    rcases Finset.mem_insert.mp hl with rfl | hl
    · simpa using hH
    · rw [Function.update_of_ne (hNonzero l hl)]
      exact small_mono21 (S.small l hl) hn
  · intro l hl
    rcases Finset.mem_insert.mp hl with rfl | hl
    · simpa using hx
    · rw [Function.update_of_ne (hNonzero l hl)]
      exact S.zero l hl
  · apply det_ne_zero_of_orthogonal_eq_zero
    intro w hw0 hAction4
    have hw' : (fun l => w l - w s * v s l) = 0 := by
      refine eq_zero_of_supported_jacobian_kernel x S.D S.R S.jacobian _ (fun l hl => ?_) (fun i hi => ?_)
      · by_cases hls : l = s
        · subst hls
          simp [hvs.1 l hs]
        · have hl' : l ∉ insert s S.D := by simp [hls, hl]
          simp [hw0 l hl', hvs.1 l hl, Ne.symm hls]
      · have h1 := hAction4 i (Finset.mem_insert_of_mem hi)
        rw [Function.update_of_ne (hNonzero i hi)] at h1
        have h2 := hvs.2 i hi
        simp only [mul_sub, Finset.sum_sub_distrib, h1, zero_sub, neg_eq_zero]
        rw [show ∑ l, aeval x (pderiv l (S.R i)) * (w s * v s l) =
            w s * ∑ l, v s l * aeval x (pderiv l (S.R i)) by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ => by ring, h2, mul_zero]
    have hw : ∀ l, w l = w s * v s l := fun l => sub_eq_zero.mp (congrFun hw' l)
    have hs0 : w s = 0 := by
      have h1 := hAction4 s (Finset.mem_insert_self s S.D)
      simp only [Function.update_self] at h1
      have h2 : w s * ∑ l, v s l * aeval x (pderiv l H) = 0 := by
        rw [← h1, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by rw [hw l]; ring
      exact (mul_eq_zero.mp h2).resolve_right hderiv
    funext l
    rw [hw l, hs0, zero_mul]
    rfl
  · intro l hl hβ l' hl'
    rcases Finset.mem_insert.mp hl with rfl | hl
    · simp only [Function.update_self] at hl'
      exact hbase hβ l' hl'
    · rw [Function.update_of_ne (hNonzero l hl)] at hl'
      exact S.base l hl hβ l' hl'

end ArithmeticCore.WeightedCopyFamily
