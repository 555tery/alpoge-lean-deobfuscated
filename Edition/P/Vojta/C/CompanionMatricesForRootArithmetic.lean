/- Reading edition
Uses Kronecker sums and products of companion matrices to construct bounded polynomial
relations for sums and products of roots of monic polynomials.
-/

module
public import P.Vojta.A.AlgebraicSizeArithmeticReduction
import P.Arithmetic.S.SmallPolynomialClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.Size2
open MvPolynomial

namespace MonicRootAddMulBound

def companionMatrix {R : Type} [Ring R] (q : Polynomial R) : Matrix (Fin q.natDegree) (Fin q.natDegree) R :=
  fun i k => if (i : ℕ) + 1 = k then 1 else if (i : ℕ) + 1 = q.natDegree then -q.coeff k else 0

theorem companion_row_sum_eq_pow_succ {R K : Type} [CommRing R] [Field K] (φ : R →+* K) (q : Polynomial R) (hq : q.Monic)
    (α : K) (hα : q.eval₂ φ α = 0) (i : Fin q.natDegree) :
    ∑ k : Fin q.natDegree, φ (companionMatrix q i k) * α ^ (k : ℕ) = α ^ ((i : ℕ) + 1) := by
  by_cases hd : (i : ℕ) + 1 = q.natDegree
  · have hk : ∀ k : Fin q.natDegree, φ (companionMatrix q i k) * α ^ (k : ℕ) = -(φ (q.coeff k) * α ^ (k : ℕ)) := by
      intro k
      have hNonzero : (i : ℕ) + 1 ≠ k := by omega
      simp only [companionMatrix, hNonzero, eq_true hd, ↓reduceIte, map_neg, neg_mul]
    rw [Finset.sum_congr rfl fun k _ => hk k, Finset.sum_neg_distrib,
      Fin.sum_univ_eq_sum_range (fun k => φ (q.coeff k) * α ^ k)]
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, Polynomial.Monic.coeff_natDegree hq, map_one,
      one_mul] at hα
    rw [hd]
    linear_combination -hα
  · have hlt : (i : ℕ) + 1 < q.natDegree := by omega
    rw [Finset.sum_eq_single ⟨(i : ℕ) + 1, hlt⟩]
    · simp [companionMatrix]
    · intro k _ hk
      have hNonzero : (i : ℕ) + 1 ≠ k := fun h => hk (Fin.ext h.symm)
      simp [companionMatrix, hNonzero, hd]
    · simp

theorem charpoly_eval_eq_zero_of_eigenvector {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι] (M : Matrix ι ι K) (u : ι → K)
    (hu : u ≠ 0) (μ : K) (hM : M.mulVec u = μ • u) : M.charpoly.eval μ = 0 := by
  rw [Matrix.eval_charpoly]
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨u, hu, ?_⟩
  rw [Matrix.sub_mulVec, hM]
  funext x
  simp [Matrix.scalar_apply]

theorem bounded_add2 {σ : Type} {g : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 g P) (hQ : Bounded2 g Q) :
    Bounded2 (g + 1) (P + Q) := by
  refine ⟨(totalDegree_add P Q).trans (max_le (hP.1.trans (Nat.le_succ g)) (hQ.1.trans (Nat.le_succ g))), ?_⟩
  have h := ArithmeticCore.UniformSelection.PolyNorms.coeff_l1_norm_add_le P Q
  have h' : ArithmeticCore.UniformSelection.PolyNorms.coeffNatAbsSum5 P + ArithmeticCore.UniformSelection.PolyNorms.coeffNatAbsSum5 Q ≤ 2 ^ (g + 1) := by
    have := Nat.add_le_add hP.2 hQ.2
    rw [pow_succ]
    unfold ArithmeticCore.UniformSelection.PolyNorms.coeffNatAbsSum5
    omega
  exact h.trans h'

theorem bounded_mul26 {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 g P) (hQ : Bounded2 g' Q) :
    Bounded2 (g + g') (P * Q) := by
  refine ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1), ?_⟩
  refine (ArithmeticCore.UniformSelection.PolyNorms.coeff_l1_norm_mul_le P Q).trans ?_
  rw [pow_add]
  exact Nat.mul_le_mul hP.2 hQ.2

theorem bounded_mono92 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) :
    Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem bounded_zero {σ : Type} (g : ℕ) : Bounded2 g (0 : MvPolynomial σ ℤ) := by
  simp [Bounded2]

theorem bounded_one {σ : Type} (g : ℕ) : Bounded2 g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [MvPolynomial.support_one]
  simpa using Nat.one_le_two_pow

theorem bounded_companion_entry {σ : Type} {n : ℕ} (q : Polynomial (MvPolynomial σ ℤ)) (hq : ∀ k, Bounded2 n (q.coeff k))
    (i k : Fin q.natDegree) : Bounded2 n (companionMatrix q i k) := by
  unfold companionMatrix
  split_ifs
  · exact bounded_one n
  · refine ⟨by rw [totalDegree_neg]; exact (hq k).1, ?_⟩
    have h := ArithmeticCore.UniformSelection.PolyNorms.coeff_l1_norm_neg (q.coeff k)
    unfold ArithmeticCore.UniformSelection.PolyNorms.coeffNatAbsSum5 at h
    rw [h]
    exact (hq k).2
  · exact bounded_zero n

def kroneckerSum {R ι κ : Type} [Semiring R] [DecidableEq ι] [DecidableEq κ] (A : Matrix ι ι R) (B : Matrix κ κ R) :
    Matrix (ι × κ) (ι × κ) R :=
  fun p q => (if p.2 = q.2 then A p.1 q.1 else 0) + if p.1 = q.1 then B p.2 q.2 else 0

def kroneckerProduct {R ι κ : Type} [Semiring R] (A : Matrix ι ι R) (B : Matrix κ κ R) : Matrix (ι × κ) (ι × κ) R :=
  fun p q => A p.1 q.1 * B p.2 q.2

theorem kronecker_sum_mul_vec_eigenvector {R K ι κ : Type} [CommRing R] [Field K] [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (φ : R →+* K) (A : Matrix ι ι R) (B : Matrix κ κ R) (a : ι → K) (b : κ → K) (l m : K)
    (hA : ∀ i, ∑ k, φ (A i k) * a k = l * a i) (hB : ∀ j, ∑ k, φ (B j k) * b k = m * b j) :
    ((kroneckerSum A B).map φ).mulVec (fun p => a p.1 * b p.2) = (l + m) • fun p => a p.1 * b p.2 := by
  funext p
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, kroneckerSum, Fintype.sum_prod_type, map_add, add_mul,
    Finset.sum_add_distrib, apply_ite φ, map_zero, ite_mul, zero_mul, Pi.smul_apply, smul_eq_mul]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  have e₁ : ∑ x, φ (A p.1 x) * (a x * b p.2) = (∑ x, φ (A p.1 x) * a x) * b p.2 := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  have e₂ : ∑ x, φ (B p.2 x) * (a p.1 * b x) = a p.1 * ∑ x, φ (B p.2 x) * b x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [e₁, e₂, hA, hB]
  ring

theorem kronecker_product_mul_vec_eigenvector {R K ι κ : Type} [CommRing R] [Field K] [Fintype ι] [Fintype κ] (φ : R →+* K)
    (A : Matrix ι ι R) (B : Matrix κ κ R) (a : ι → K) (b : κ → K) (l m : K)
    (hA : ∀ i, ∑ k, φ (A i k) * a k = l * a i) (hB : ∀ j, ∑ k, φ (B j k) * b k = m * b j) :
    ((kroneckerProduct A B).map φ).mulVec (fun p => a p.1 * b p.2) = (l * m) • fun p => a p.1 * b p.2 := by
  funext p
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, kroneckerProduct, Fintype.sum_prod_type, map_mul,
    Pi.smul_apply, smul_eq_mul]
  have e : ∑ x : ι, ∑ y : κ, φ (A p.1 x) * φ (B p.2 y) * (a x * b y) =
      (∑ x : ι, φ (A p.1 x) * a x) * ∑ y : κ, φ (B p.2 y) * b y := by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [e, hA, hB]
  ring

end MonicRootAddMulBound

theorem monic_root_add_mul_bound : MonicRootAddMulBound := by
  intro τ K _ y n V W α β hV hW hVn hWn hα hβ
  classical
  have hpos : ∀ q : Polynomial (MvPolynomial τ ℤ), q.Monic → ∀ x : K, q.eval₂ (aeval y).toRingHom x = 0 →
      0 < q.natDegree := by
    intro q hq x hx
    refine Nat.pos_of_ne_zero fun h0 => ?_
    simp [Polynomial.eq_one_of_monic_natDegree_zero hq h0] at hx
  have hd₁ := hpos V hV α hα
  have hd₂ := hpos W hW β hβ
  have hn : 1 ≤ n := hd₁.trans_le hVn.1
  have hu : (fun p : Fin V.natDegree × Fin W.natDegree => α ^ (p.1 : ℕ) * β ^ (p.2 : ℕ)) ≠ 0 := by
    intro h
    have := congrFun h (⟨0, hd₁⟩, ⟨0, hd₂⟩)
    simp at this
  have h₁ : ∀ i, ∑ k, (aeval y).toRingHom (MonicRootAddMulBound.companionMatrix V i k) * α ^ (k : ℕ) = α * α ^ (i : ℕ) :=
    fun i => by rw [MonicRootAddMulBound.companion_row_sum_eq_pow_succ _ V hV α hα i, pow_succ']
  have h₂ : ∀ j, ∑ k, (aeval y).toRingHom (MonicRootAddMulBound.companionMatrix W j k) * β ^ (k : ℕ) = β * β ^ (j : ℕ) :=
    fun j => by rw [MonicRootAddMulBound.companion_row_sum_eq_pow_succ _ W hW β hβ j, pow_succ']
  have hMatrixProperty : ∀ (M : Matrix (Fin V.natDegree × Fin W.natDegree) (Fin V.natDegree × Fin W.natDegree)
      (MvPolynomial τ ℤ)) (μ : K),
      (M.map (aeval y).toRingHom).mulVec (fun p => α ^ (p.1 : ℕ) * β ^ (p.2 : ℕ)) =
        μ • (fun p => α ^ (p.1 : ℕ) * β ^ (p.2 : ℕ)) →
      (Matrix.reindex finProdFinEquiv finProdFinEquiv M).charpoly.eval₂ (aeval y).toRingHom μ = 0 := by
    intro M μ hM
    rw [Matrix.charpoly_reindex, ← Polynomial.eval_map, ← Matrix.charpoly_map]
    exact MonicRootAddMulBound.charpoly_eval_eq_zero_of_eigenvector _ _ hu μ hM
  have hC₁ := MonicRootAddMulBound.bounded_companion_entry V hVn.2
  have hC₂ := MonicRootAddMulBound.bounded_companion_entry W hWn.2
  have hz := MonicRootAddMulBound.bounded_zero (σ := τ) n
  refine ⟨V.natDegree * W.natDegree,
    Matrix.reindex finProdFinEquiv finProdFinEquiv
      (MonicRootAddMulBound.kroneckerSum (MonicRootAddMulBound.companionMatrix V) (MonicRootAddMulBound.companionMatrix W)),
    Matrix.reindex finProdFinEquiv finProdFinEquiv
      (MonicRootAddMulBound.kroneckerProduct (MonicRootAddMulBound.companionMatrix V) (MonicRootAddMulBound.companionMatrix W)),
    ?_, fun i j => ⟨?_, ?_⟩,
    hMatrixProperty _ _ (MonicRootAddMulBound.kronecker_sum_mul_vec_eigenvector _ _ _ _ _ α β h₁ h₂),
    hMatrixProperty _ _ (MonicRootAddMulBound.kronecker_product_mul_vec_eigenvector _ _ _ _ _ α β h₁ h₂)⟩
  · rw [pow_two]
    exact Nat.mul_le_mul hVn.1 hWn.1
  · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, MonicRootAddMulBound.kroneckerSum]
    refine MonicRootAddMulBound.bounded_mono92 (g := n + 1) (by omega) (MonicRootAddMulBound.bounded_add2 ?_ ?_)
    · split_ifs
      · exact hC₁ _ _
      · exact hz
    · split_ifs
      · exact hC₂ _ _
      · exact hz
  · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, MonicRootAddMulBound.kroneckerProduct]
    rw [two_mul]
    exact MonicRootAddMulBound.bounded_mul26 (hC₁ _ _) (hC₂ _ _)

end ArithmeticCore.V.Vojta.Size2
