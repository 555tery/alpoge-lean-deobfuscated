/- Reading edition
Describes elements of the rational adjoin and orders spanned over it, defines a relative
trace to the parameter field, computes it through a power basis, and bounds its algebraic
size.
-/

module
public import P.Arithmetic.B.BoundedPolynomialAndAlgebraicSizeLemmas

@[expose] public section

noncomputable section
namespace ArithmeticCore.Specialization12.Order
open MvPolynomial ArithmeticCore.V.Vojta

section Ring
variable {K ι : Type} [Field K] [CharZero K] {y : ι → K}

theorem aeval_mem_rationalAdjoin (a : MvPolynomial ι ℚ) : aeval y a ∈ rationalAdjoin y := by
  rw [rationalAdjoin, Algebra.adjoin_range_eq_range_aeval]; exact ⟨a, rfl⟩

theorem exists_aeval_eq_of_mem_rational_adjoin {r : K} (hr : r ∈ rationalAdjoin y) : ∃ a : MvPolynomial ι ℚ, aeval y a = r := by
  rw [rationalAdjoin, Algebra.adjoin_range_eq_range_aeval] at hr; exact hr

theorem aeval_int_mem_rationalAdjoin (a : MvPolynomial ι ℤ) : aeval y a ∈ rationalAdjoin y := by
  have h := aeval_map_algebraMap (R := ℤ) (A := ℚ) y a
  rw [← h]; exact aeval_mem_rationalAdjoin _

theorem mem_gen_of_mem_rationalAdjoin {r : K} (hr : r ∈ rationalAdjoin y) : r ∈ gen y :=
  IntermediateField.algebra_adjoin_le_adjoin ℚ _ hr

variable {g : ℕ} {z : Fin g → K} {O : Subring K}

theorem mem_order_of_mem_rationalAdjoin (hO : (O : Set K) = Submodule.span (rationalAdjoin y) (Set.range z)) {r : K}
    (hr : r ∈ rationalAdjoin y) : r ∈ O := by
  have h1 : (1 : K) ∈ Submodule.span (rationalAdjoin y) (Set.range z) := by
    rw [← SetLike.mem_coe, ← hO]; exact O.one_mem
  have h2 := Submodule.smul_mem _ (⟨r, hr⟩ : rationalAdjoin y) h1
  rw [← SetLike.mem_coe, hO]
  simpa [Subalgebra.smul_def] using h2

theorem mem_order_iff_sum (hO : (O : Set K) = Submodule.span (rationalAdjoin y) (Set.range z)) {x : K} :
    x ∈ O ↔ ∃ a : Fin g → K, (∀ k, a k ∈ rationalAdjoin y) ∧ x = ∑ k, a k * z k := by
  rw [← SetLike.mem_coe, hO, SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨fun k => c k, fun k => (c k).2, by rw [← hc]; simp [Subalgebra.smul_def]⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨fun k => ⟨a k, ha k⟩, by simp [Subalgebra.smul_def]⟩

end Ring

section Trace
variable (E : IndependentParameterField) (θ : E.K)

open Classical in
def relTrace (x : E.K) : E.K :=
  if h : x ∈ IntermediateField.adjoin (gen E.y) {θ} then
    ((Algebra.trace (gen E.y) (IntermediateField.adjoin (gen E.y) {θ}) ⟨x, h⟩ : gen E.y) : E.K)
  else 0

theorem relTrace_apply (v : IntermediateField.adjoin (gen E.y) {θ}) :
    relTrace E θ v = ((Algebra.trace (gen E.y) (IntermediateField.adjoin (gen E.y) {θ}) v : gen E.y) : E.K) := by
  simp [relTrace, v.2]

theorem relTrace_linear_sum {g : ℕ} (a w : Fin g → E.K) (ha : ∀ k, a k ∈ gen E.y)
    (hw : ∀ k, w k ∈ IntermediateField.adjoin (gen E.y) {θ}) :
    relTrace E θ (∑ k, a k * w k) = ∑ k, a k * relTrace E θ (w k) := by
  have hmem : ∑ k, a k * w k = ((∑ k, (⟨a k, ha k⟩ : gen E.y) •
      (⟨w k, hw k⟩ : IntermediateField.adjoin (gen E.y) {θ}) : IntermediateField.adjoin (gen E.y) {θ}) : E.K) := by
    push_cast; rfl
  rw [hmem, relTrace_apply, map_sum]
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, smul_eq_mul]
  push_cast
  exact congrArg _ (relTrace_apply E θ ⟨w k, hw k⟩).symm

end Trace


section LocalBounds2
variable (E : IndependentParameterField) {G : ℕ → ℕ}

theorem relTrace_eq_sum_repr {θ : E.K} (hθ : IsIntegral (gen E.y) θ) (v : IntermediateField.adjoin (gen E.y) {θ}) :
    relTrace E θ v = ∑ j, (((IntermediateField.adjoin.powerBasis hθ).basis.repr
      (v * (IntermediateField.adjoin.powerBasis hθ).basis j) j : gen E.y) : E.K) := by
  classical
  rw [relTrace_apply, Algebra.trace_eq_matrix_trace (IntermediateField.adjoin.powerBasis hθ).basis, Matrix.trace]
  push_cast
  simp only [Matrix.diag, Algebra.leftMulMatrix_eq_repr_mul]

theorem powerBasis_basis_eq_pow {θ : E.K} (hθ : IsIntegral (gen E.y) θ) (i : Fin (IntermediateField.adjoin.powerBasis hθ).dim) :
    (((IntermediateField.adjoin.powerBasis hθ).basis i : IntermediateField.adjoin (gen E.y) {θ}) : E.K) =
      θ ^ (i : ℕ) := by
  rw [(IntermediateField.adjoin.powerBasis hθ).basis_eq_pow]
  push_cast
  rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.AdjoinSimple.coe_gen]

theorem mem_span_powers_of_mem_adjoin2 {θ : E.K} (hθ : IsIntegral (gen E.y) θ) (v : IntermediateField.adjoin (gen E.y) {θ}) :
    (v : E.K) ∈ Submodule.span (gen E.y)
      (Set.range fun i : Fin (IntermediateField.adjoin.powerBasis hθ).dim => θ ^ (i : ℕ)) := by
  rw [← (IntermediateField.adjoin.powerBasis hθ).basis.sum_repr v]
  push_cast
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [powerBasis_basis_eq_pow]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem repr_eq_of_sum_pow {θ : E.K} (hθ : IsIntegral (gen E.y) θ) (v : IntermediateField.adjoin (gen E.y) {θ})
    (a : Fin (IntermediateField.adjoin.powerBasis hθ).dim → E.K) (ha : ∀ i, a i ∈ gen E.y)
    (hWitness : (v : E.K) = ∑ i, a i * θ ^ (i : ℕ)) (j : Fin (IntermediateField.adjoin.powerBasis hθ).dim) :
    (((IntermediateField.adjoin.powerBasis hθ).basis.repr v j : gen E.y) : E.K) = a j := by
  have hv' : v = (IntermediateField.adjoin.powerBasis hθ).basis.equivFun.symm fun i => ⟨a i, ha i⟩ := by
    apply Subtype.ext
    rw [Module.Basis.equivFun_symm_apply, hWitness]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [powerBasis_basis_eq_pow, Algebra.smul_def]
    rfl
  rw [← Module.Basis.equivFun_apply, hv', LinearEquiv.apply_symm_apply]

theorem alg_of_size_relTrace (hG : Good G) (hS : TranscendenceBasisAlgSize G) {θ : E.K} (hθ : IsIntegral (gen E.y) θ) {s : ℕ}
    (hs1 : 1 ≤ s) (hτ : Fintype.card E.τ ≤ s) (hθs : AlgOfSize2 s E.y θ)
    (hDegLe57 : (minpoly (gen E.y) θ).natDegree ≤ s) {x : E.K} (hx : x ∈ IntermediateField.adjoin (gen E.y) {θ})
    (hxs : AlgOfSize2 s E.y x) : AlgOfSize2 (G^[5] s) E.y (relTrace E θ x) := by
  classical
  obtain ⟨⟨hMAux8, hR, -, -, -, hSp, -⟩, -⟩ := hS
  have hn : (IntermediateField.adjoin.powerBasis hθ).dim ≤ s := by
    rw [IntermediateField.adjoin.powerBasis_dim]; exact hDegLe57
  have hsG : ∀ i j, i ≤ j → G^[i] s ≤ G^[j] s := fun i j hij => hG.iterate_growth_le_tower hij le_rfl
  have hPowBound8 : ∀ j : ℕ, j ≤ s → AlgOfSize2 (G s) E.y (θ ^ j) := fun j hj => by
    have h := alg_of_size_aeval hR E (w := fun _ : Unit => θ) (fun _ => hθs)
      (bounded_mono178 (bounded_X_pow () j) hj)
    simpa using h
  have hYAlgOfSize : ∀ i, AlgOfSize2 (G s) E.y (E.y i) := (hMAux8 E s θ θ hθs hθs).2.2.2.2.1
  have hGOne : s ≤ G s := (hG.lowerTail s).le
  have hCoeffBound : ∀ j : Fin (IntermediateField.adjoin.powerBasis hθ).dim, ∃ a : Fin (IntermediateField.adjoin.powerBasis hθ).dim → E.K, (∀ i, a i ∈ gen E.y ∧ AlgOfSize2 (G^[3] s) E.y (a i)) ∧
      x * θ ^ (j : ℕ) = ∑ i, a i * θ ^ (i : ℕ) := fun j => by
    have hxj : AlgOfSize2 (G^[2] s) E.y (x * θ ^ (j : ℕ)) :=
      (hMAux8 E (G s) x _ (alg_of_size_mono2 hxs hGOne) (hPowBound8 j (j.2.le.trans hn))).2.1
    have hfy : E.StructuralData (G^[2] s) E.y := ⟨hτ.trans (hsG 0 2 (by norm_num)), hτ.trans (hsG 0 2 (by norm_num)),
      fun i => alg_of_size_mono2 (hYAlgOfSize i) (hsG 1 2 (by norm_num))⟩
    have hfp : E.StructuralData (G^[2] s) (fun i : Fin (IntermediateField.adjoin.powerBasis hθ).dim => θ ^ (i : ℕ)) :=
      ⟨hτ.trans (hsG 0 2 (by norm_num)), by simpa using hn.trans (hsG 0 2 (by norm_num)),
        fun i => alg_of_size_mono2 (hPowBound8 i (i.2.le.trans hn)) (hsG 1 2 (by norm_num))⟩
    have hmem : x * θ ^ (j : ℕ) ∈ Submodule.span (gen E.y) (Set.range fun i : Fin (IntermediateField.adjoin.powerBasis hθ).dim => θ ^ (i : ℕ)) := by
      have := mem_span_powers_of_mem_adjoin2 E hθ (⟨x, hx⟩ * (IntermediateField.adjoin.powerBasis hθ).basis j)
      rwa [MulMemClass.coe_mul, powerBasis_basis_eq_pow] at this
    obtain ⟨a, ha, hxa⟩ := hSp E (G^[2] s) E.τ (Fin (IntermediateField.adjoin.powerBasis hθ).dim) E.y _ _ hfy hfp hxj hmem
    exact ⟨a, fun i => ⟨(ha i).1, by simpa [Function.iterate_succ_apply'] using (ha i).2⟩, hxa⟩
  choose a ha hxa using hCoeffBound
  have hStepError : relTrace E θ x = ∑ j, a j j := by
    have h := relTrace_eq_sum_repr E hθ ⟨x, hx⟩
    simp only at h
    rw [h]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine repr_eq_of_sum_pow E hθ _ (a j) (fun i => (ha j i).1) ?_ j
    push_cast
    rw [powerBasis_basis_eq_pow]
    exact hxa j
  rw [hStepError]
  have h := alg_of_size_sum hR E (fun j : Fin (IntermediateField.adjoin.powerBasis hθ).dim => (ha j j).2) (hs1.trans (hG.le_growth_iterate 3 s))
  refine alg_of_size_mono2 h ?_
  rw [show G^[5] s = G (G^[4] s) from Function.iterate_succ_apply' G 4 s]
  refine hG.1 ?_
  rw [Fintype.card_fin]
  exact hG.val_add_le le_rfl (hn.trans (hG.le_growth_iterate 3 s))

end LocalBounds2

end ArithmeticCore.Specialization12.Order
