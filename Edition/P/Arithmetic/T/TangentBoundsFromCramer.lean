/- Reading edition
Constructs ambient and restricted polynomial tangent systems, proves their homogeneous
kernels are trivial and applies Cramer bounds to their solutions.
-/

module
public import P.Arithmetic.T.TransferCertificateBoundPrerequisites

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.TransferCertificate
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.FourPointHypotheses ArithmeticCore.One
open ArithmeticCore.V.Main7.SubstMap (subst)
open Fintype (card)

namespace ImplicitDerivativeBoundReduction

theorem eval_params_vars_eq_aeval {γ ι : Type} (c : γ → ℚ) (x : ι → ℚ) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    evaluationHom2 c x P = aeval (Sum.elim c x) P := by
  rw [evaluationHom2, coe_eval₂Hom, aeval_def, algebraMap_int_eq]

theorem aeval_subst_eq_aeval_sum_elim2 {γ ι : Type} (c : γ → ℚ) (x : ι → ℚ) (q : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (subst c q) = aeval (Sum.elim c x) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add q q' hq hq' => simp only [subst, map_add] at hq hq' ⊢; rw [hq, hq']
  | mul_X q n hq =>
    simp only [subst, map_mul, aeval_X] at hq ⊢
    rw [hq]
    rcases n with j | i <;> simp

theorem pderiv_subst {γ ι : Type} (c : γ → ℚ) (l : ι) (q : MvPolynomial (γ ⊕ ι) ℤ) :
    pderiv l (subst c q) = subst c (pderiv (Sum.inr l) q) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add q q' hq hq' => simp only [subst, map_add] at hq hq' ⊢; rw [hq, hq']
  | mul_X q n hq =>
    simp only [subst] at hq ⊢
    rcases n with j | i
    · simp [hq]
    · by_cases h : i = l <;> simp [hq, h]

theorem aeval_pderiv_subst {γ ι : Type} (c : γ → ℚ) (x : ι → ℚ) (l : ι) (q : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (pderiv l (subst c q)) = aeval (Sum.elim c x) (pderiv (Sum.inr l) q) := by
  rw [pderiv_subst, aeval_subst_eq_aeval_sum_elim2]

theorem quot_of_size_mono (hB : PolynomialBoundProperties) {g g' : ℕ} (h : g ≤ g') {τ : Type} {w : τ → ℚ} {y : ℚ}
    (hy : QuotOfSize2 g w y) : QuotOfSize2 g' w y := by
  obtain ⟨a, b, ha, hb, h0, hab⟩ := hy
  exact ⟨a, b, (hB τ τ g g' a a).1 h ha, (hB τ τ g g' b b).1 h hb, h0, hab⟩

theorem bounded_zero (hB : PolynomialBoundProperties) {τ : Type} (g : ℕ) : Bounded2 g (0 : MvPolynomial τ ℤ) :=
  (hB τ τ g g 0 0).2.1

theorem bounded_pderiv (hB : PolynomialBoundProperties) {τ : Type} {g : ℕ} {P : MvPolynomial τ ℤ} (h : Bounded2 g P) (i : τ) :
    Bounded2 (2 * g) (pderiv i P) :=
  (hB τ τ g g P P).2.2.2.2.2.2.2.2.1 h i

theorem bounded_rename28 (hB : PolynomialBoundProperties) {τ τ' : Type} {g : ℕ} {P : MvPolynomial τ ℤ} (h : Bounded2 g P)
    (f : τ → τ') : Bounded2 g (rename f P) :=
  (hB τ τ' g g P P).2.2.2.2.2.2.2.2.2.1 h f

theorem bounded_ite_one_zero (hB : PolynomialBoundProperties) {τ : Type} (g : ℕ) (p : Prop) [Decidable p] :
    Bounded2 g (if p then 1 else 0 : MvPolynomial τ ℤ) := by
  split_ifs
  · simpa using (hB τ τ g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  · exact bounded_zero hB g

variable {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ} (𝓛 : RationalPolynomialData σ r)

def coordinateTangentMatrix : Matrix (σ ⊕ Fin r) (σ ⊕ Fin r) (MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ) :=
  Matrix.of fun a l => Sum.elim (fun j => if l = .inl j then 1 else 0) (fun i => pderiv (.inr l) (𝓛.ρ i)) a

def coordinateTangentRhs (i : σ) : σ ⊕ Fin r → MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ :=
  Sum.elim (fun j => if i = j then 1 else 0) 0

def adaptedTangentMatrix : Matrix (σ ⊕ Fin r) (σ ⊕ Fin r) (MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ) :=
  Matrix.of fun a l => Sum.elim
    (fun j => if j ∈ Finset.univ.map 𝓛.e then (if l = .inl j then 1 else 0) else
      Sum.elim (fun l' => rename (Sum.map id Sum.inl) (pderiv (.inr l') (𝓛.R j))) 0 l)
    (fun i => pderiv (.inr l) (𝓛.ρ i)) a

def adaptedTangentRhs (k : Fin 𝓛.s) : σ ⊕ Fin r → MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ :=
  Sum.elim (fun j => if j = 𝓛.e k then 1 else 0) 0

theorem eq_zero_of_inl_zero_of_tangent {x : σ ⊕ Fin r → ℚ} {V : Matrix σ (σ ⊕ Fin r) ℚ} {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ}
    (hHeight24 : 𝓛.FieldInequalityAt x V A) (u : σ ⊕ Fin r → ℚ) (hσ : ∀ j, u (.inl j) = 0)
    (htan : ∀ i, ∑ l, aeval (Sum.elim 𝓛.c x) (pderiv (.inr l) (𝓛.ρ i)) * u l = 0) : u = 0 := by
  set J : Matrix (Fin r) (Fin r) ℚ :=
    Matrix.of fun i m => aeval (Sum.elim 𝓛.c x) (pderiv (.inr (.inr m)) (𝓛.ρ i)) with hIndexJ
  have hDetJNeZero : J.det ≠ 0 := by
    have h := hHeight24.isGood2
    rw [jacobian5, ← AlgHom.coe_toRingHom, RingHom.map_det] at h
    convert h using 2
    ext i m
    simp only [hIndexJ, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, AlgHom.coe_toRingHom]
    rw [aeval_pderiv_subst]
  have hMulVecInrZero : J.mulVec (u ∘ Sum.inr) = 0 := by
    funext i
    have h := htan i
    rw [Fintype.sum_sum_type] at h
    simpa [hσ, hIndexJ, Matrix.mulVec, dotProduct] using h
  have h0 := Matrix.eq_zero_of_mulVec_eq_zero hDetJNeZero hMulVecInrZero
  funext l
  rcases l with j | m
  · exact hσ j
  · exact congrFun h0 m

variable {𝓛} {x : σ ⊕ Fin r → ℚ} {V : Matrix σ (σ ⊕ Fin r) ℚ} {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ}

omit [Fintype σ] in
theorem bounded_coordinate_tangent_matrix (hB : PolynomialBoundProperties) {g : ℕ} (hS : 𝓛.Size2 g) (a l : σ ⊕ Fin r) :
    Bounded2 (2 * g) (coordinateTangentMatrix 𝓛 a l) := by
  rcases a with j | i
  · simp only [coordinateTangentMatrix, Matrix.of_apply, Sum.elim_inl]
    exact bounded_ite_one_zero hB _ _
  · exact bounded_pderiv hB (hS.2.2 i) (.inr l)

omit [Fintype σ] in
theorem bounded_coordinate_tangent_rhs (hB : PolynomialBoundProperties) (g : ℕ) (i : σ) (a : σ ⊕ Fin r) : Bounded2 (2 * g) (coordinateTangentRhs 𝓛 i a) := by
  rcases a with j | i'
  · exact bounded_ite_one_zero hB _ _
  · exact bounded_zero hB _

omit [Fintype σ] in
theorem bounded_adapted_tangent_matrix (hB : PolynomialBoundProperties) {g : ℕ} (hS : 𝓛.Size2 g) (a l : σ ⊕ Fin r) :
    Bounded2 (2 * g) (adaptedTangentMatrix 𝓛 a l) := by
  rcases a with j | i
  · by_cases hj : j ∈ Finset.univ.map 𝓛.e
    · simp only [adaptedTangentMatrix, Matrix.of_apply, Sum.elim_inl, hj, ↓reduceIte]
      exact bounded_ite_one_zero hB _ _
    · simp only [adaptedTangentMatrix, Matrix.of_apply, Sum.elim_inl, hj, ↓reduceIte]
      rcases l with l' | m
      · exact bounded_rename28 hB (bounded_pderiv hB (hS.2.1 j) (.inr l')) _
      · exact bounded_zero hB _
  · exact bounded_pderiv hB (hS.2.2 i) (.inr l)

omit [Fintype σ] in
theorem bounded_adapted_tangent_rhs (hB : PolynomialBoundProperties) (g : ℕ) (k : Fin 𝓛.s) (a : σ ⊕ Fin r) :
    Bounded2 (2 * g) (adaptedTangentRhs 𝓛 k a) := by
  rcases a with j | i'
  · exact bounded_ite_one_zero hB _ _
  · exact bounded_zero hB _

theorem coordinate_tangent_matrix_mul_row_eq_rhs (hHeight24 : 𝓛.FieldInequalityAt x V A) (i : σ) (a : σ ⊕ Fin r) :
    ∑ l, aeval (Sum.elim 𝓛.c x) (coordinateTangentMatrix 𝓛 a l) * V i l = aeval (Sum.elim 𝓛.c x) (coordinateTangentRhs 𝓛 i a) := by
  rcases a with j | i'
  · simp [coordinateTangentMatrix, coordinateTangentRhs, apply_ite, hHeight24.dual i j]
  · simpa [coordinateTangentMatrix, coordinateTangentRhs, eval_params_vars_eq_aeval] using hHeight24.tangent i i'

theorem coordinate_tangent_matrix_kernel_eq_zero (hHeight24 : 𝓛.FieldInequalityAt x V A) (u : σ ⊕ Fin r → ℚ)
    (hu : ∀ a, ∑ l, aeval (Sum.elim 𝓛.c x) (coordinateTangentMatrix 𝓛 a l) * u l = 0) : u = 0 := by
  refine eq_zero_of_inl_zero_of_tangent 𝓛 hHeight24 u (fun j => ?_) (fun i => ?_)
  · simpa [coordinateTangentMatrix, apply_ite] using hu (.inl j)
  · simpa only [coordinateTangentMatrix, Matrix.of_apply, Sum.elim_inr] using hu (.inr i)

theorem adapted_tangent_matrix_mul_row_eq_rhs (hHeight24 : 𝓛.FieldInequalityAt x V A) (k : Fin 𝓛.s) (a : σ ⊕ Fin r) :
    ∑ l, aeval (Sum.elim 𝓛.c x) (adaptedTangentMatrix 𝓛 a l) * A k l = aeval (Sum.elim 𝓛.c x) (adaptedTangentRhs 𝓛 k a) := by
  rcases a with j | i'
  · by_cases hj : j ∈ Finset.univ.map 𝓛.e
    · obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hj
      simp [adaptedTangentMatrix, adaptedTangentRhs, apply_ite, hHeight24.A_inl k i, 𝓛.e.injective.eq_iff, eq_comm]
    · have hJNeImage : j ≠ 𝓛.e k := fun h => hj (h ▸ Finset.mem_map_of_mem _ (Finset.mem_univ k))
      have h := (hHeight24.hSolutions2 k).2 j hj
      simp only [eval_params_vars_eq_aeval] at h
      simp only [adaptedTangentMatrix, Matrix.of_apply, Sum.elim_inl, hj, ↓reduceIte]
      simp [adaptedTangentRhs, hJNeImage, Fintype.sum_sum_type, aeval_rename, Sum.elim_comp_map, h]
  · simpa [adaptedTangentMatrix, adaptedTangentRhs, eval_params_vars_eq_aeval] using (hHeight24.hSolutions2 k).1 i'

theorem adapted_tangent_matrix_kernel_eq_zero (hHeight24 : 𝓛.FieldInequalityAt x V A) (u : σ ⊕ Fin r → ℚ)
    (hu : ∀ a, ∑ l, aeval (Sum.elim 𝓛.c x) (adaptedTangentMatrix 𝓛 a l) * u l = 0) : u = 0 := by
  have hσ : u ∘ Sum.inl = 0 := by
    refine hHeight24.etale.2 _ (fun l hl => ?_) (fun i hi => ?_)
    · have h := hu (.inl l)
      simp only [adaptedTangentMatrix, Matrix.of_apply, Sum.elim_inl, hl, ↓reduceIte] at h
      simpa [apply_ite] using h
    · have h := hu (.inl i)
      simp only [adaptedTangentMatrix, Matrix.of_apply, Sum.elim_inl, hi, ↓reduceIte, Fintype.sum_sum_type, Sum.elim_inr,
        Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero, add_zero, aeval_rename, Sum.elim_comp_map] at h
      simp only [aeval_pderiv_subst, Function.comp_apply]
      rw [← h]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [mul_comm]
      rfl
  exact eq_zero_of_inl_zero_of_tangent 𝓛 hHeight24 u (fun j => congrFun hσ j)
    (fun i => by simpa only [adaptedTangentMatrix, Matrix.of_apply, Sum.elim_inr] using hu (.inr i))

end ImplicitDerivativeBoundReduction

open ImplicitDerivativeBoundReduction in
theorem tangent_bound_from_cramer : ImplicitDerivativeBoundReduction := by
  intro hB hC σ _ _ r g 𝓛 x V A hS hHeight24 l
  have hsize : (card (σ ⊕ Fin r) + 1) * (2 * g + card (σ ⊕ Fin r) + 1) ≤ liftedSizeBound2 (card σ + r) g := by
    rw [Fintype.card_sum, Fintype.card_fin, liftedSizeBound2]
    exact Nat.mul_le_mul le_rfl (by omega)
  refine ⟨fun i => ?_, fun k => ?_⟩
  · exact quot_of_size_mono hB hsize (hC hB (2 * g) (σ ⊕ Fin r) _ ℚ (Sum.elim 𝓛.c x) (coordinateTangentMatrix 𝓛) (coordinateTangentRhs 𝓛 i)
      (V i) (bounded_coordinate_tangent_matrix hB hS) (bounded_coordinate_tangent_rhs hB g i) (coordinate_tangent_matrix_kernel_eq_zero hHeight24) (coordinate_tangent_matrix_mul_row_eq_rhs hHeight24 i) l)
  · exact quot_of_size_mono hB hsize (hC hB (2 * g) (σ ⊕ Fin r) _ ℚ (Sum.elim 𝓛.c x) (adaptedTangentMatrix 𝓛) (adaptedTangentRhs 𝓛 k)
      (A k) (bounded_adapted_tangent_matrix hB hS) (bounded_adapted_tangent_rhs hB g k) (adapted_tangent_matrix_kernel_eq_zero hHeight24) (adapted_tangent_matrix_mul_row_eq_rhs hHeight24 k) l)

end ArithmeticCore.ExtendedVars.PrimeDefects.TransferCertificate
