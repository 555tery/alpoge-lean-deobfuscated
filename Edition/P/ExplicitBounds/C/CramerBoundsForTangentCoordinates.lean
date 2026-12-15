/- Reading edition
Constructs two polynomial linear systems for tangent coordinates, proves their evaluated
kernels are trivial, and applies Cramer bounds to their solutions.
-/

import P.ExplicitBounds.T.TransferCertificateBoundStatements

section

noncomputable section
namespace ArithBounds.ProjectiveEstimates.TransferCertificate
open ArithmeticCore MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ProjectiveEstimates.OrderedLevels ProjectiveEstimates.LevelBounds
open Fintype (card)

namespace TangentBoundFromCramer

theorem evalSplit_eq_aeval {γ ι : Type} (c : γ → ℚ) (x : ι → ℚ) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    evalParamsAndVars c x P = aeval (Sum.elim c x) P := by
  rw [evalParamsAndVars, coe_eval₂Hom, aeval_def, algebraMap_int_eq]

theorem aeval_subst {γ ι : Type} (c : γ → ℚ) (x : ι → ℚ) (q : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (DifferentialSpecialization.RationalExtensions.subst c q) = aeval (Sum.elim c x) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [DifferentialSpecialization.RationalExtensions.subst]
  | add q q' hq hq' => simp only [DifferentialSpecialization.RationalExtensions.subst, map_add] at hq hq' ⊢; rw [hq, hq']
  | mul_X q n hq =>
    simp only [DifferentialSpecialization.RationalExtensions.subst, map_mul, aeval_X] at hq ⊢
    rw [hq]
    rcases n with j | i <;> simp

theorem pderiv_subst {γ ι : Type} (c : γ → ℚ) (l : ι) (q : MvPolynomial (γ ⊕ ι) ℤ) :
    pderiv l (DifferentialSpecialization.RationalExtensions.subst c q) =
        DifferentialSpecialization.RationalExtensions.subst c (pderiv (Sum.inr l)
        q) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a => simp [DifferentialSpecialization.RationalExtensions.subst]
  | add q q' hq hq' => simp only [DifferentialSpecialization.RationalExtensions.subst, map_add] at hq hq' ⊢; rw [hq, hq']
  | mul_X q n hq =>
    simp only [DifferentialSpecialization.RationalExtensions.subst] at hq ⊢
    rcases n with j | i
    · simp [hq]
    · by_cases h : i = l <;> simp [hq, h]

theorem aeval_pderiv_subst {γ ι : Type} (c : γ → ℚ) (x : ι → ℚ) (l : ι)
    (q : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (pderiv l (DifferentialSpecialization.RationalExtensions.subst c q)) = aeval (Sum.elim c x) (pderiv (Sum.inr l)
        q) := by
  rw [pderiv_subst, aeval_subst]

theorem quotOfSize_mono (hB : PolynomialBoundProperties) {g g' : ℕ} (h : g ≤ g') {τ : Type} {w : τ → ℚ} {y : ℚ}
    (hy : QuotOfSize2 g w y) : QuotOfSize2 g' w y := by
  obtain ⟨a, b, ha, hb, h0, hab⟩ := hy
  exact ⟨a, b, (hB τ τ g g' a a).1 h ha, (hB τ τ g g' b b).1 h hb, h0, hab⟩

theorem bounded_zero (hB : PolynomialBoundProperties) {τ : Type} (g : ℕ) : Bounded2 g (0 : MvPolynomial τ ℤ) :=
  (hB τ τ g g 0 0).2.1

theorem bounded_pderiv (hB : PolynomialBoundProperties) {τ : Type} {g : ℕ} {P : MvPolynomial τ ℤ}
    (h : Bounded2 g P) (i : τ) :
    Bounded2 (2 * g) (pderiv i P) :=
  (hB τ τ g g P P).2.2.2.2.2.2.2.2.1 h i

theorem bounded_rename2 (hB : PolynomialBoundProperties) {τ τ' : Type} {g : ℕ} {P : MvPolynomial τ ℤ}
    (h : Bounded2 g P)
    (f : τ → τ') : Bounded2 g (rename f P) :=
  (hB τ τ' g g P P).2.2.2.2.2.2.2.2.2.1 h f

theorem bounded_ite_one_zero (hB : PolynomialBoundProperties) {τ : Type} (g : ℕ) (p : Prop) [Decidable p] :
    Bounded2 g (if p then 1 else 0 : MvPolynomial τ ℤ) := by
  split_ifs
  · simpa using (hB τ τ g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  · exact bounded_zero hB g

variable {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ} (𝓛 : RationalTangentSystem σ r)

def ambientTangentMatrix : Matrix (σ ⊕ Fin r) (σ ⊕ Fin r) (MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ) :=
  Matrix.of fun a l => Sum.elim (fun j => if l = .inl j then 1 else 0)
      (fun i => pderiv (.inr l) (𝓛.ρ i)) a

def ambientTangentRhs (i : σ) : σ ⊕ Fin r → MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ :=
  Sum.elim (fun j => if i = j then 1 else 0) 0

def restrictedTangentMatrix : Matrix (σ ⊕ Fin r) (σ ⊕ Fin r) (MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ) :=
  Matrix.of fun a l => Sum.elim
    (fun j => if j ∈ Finset.univ.map 𝓛.e then (if l = .inl j then 1 else 0) else
      Sum.elim (fun l' => rename (Sum.map id Sum.inl) (pderiv (.inr l') (𝓛.R j))) 0 l)
    (fun i => pderiv (.inr l) (𝓛.ρ i)) a

def restrictedTangentRhs (k : Fin 𝓛.s) : σ ⊕ Fin r → MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ :=
  Sum.elim (fun j => if j = 𝓛.e k then 1 else 0) 0

theorem tangent_eq_zero_of_base_eq_zero {x : σ ⊕ Fin r → ℚ} {V : Matrix σ (σ ⊕ Fin r) ℚ}
    {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ}
    (hHeightConductor2 : 𝓛.FieldInequalityAt x V A) (u : σ ⊕ Fin r → ℚ) (hσ : ∀ j, u (.inl j) = 0)
    (htan : ∀ i, ∑ l, aeval (Sum.elim 𝓛.c x) (pderiv (.inr l) (𝓛.ρ i)) * u l = 0) : u = 0 := by
  set J : Matrix (Fin r) (Fin r) ℚ :=
    Matrix.of fun i m => aeval (Sum.elim 𝓛.c x) (pderiv (.inr (.inr m)) (𝓛.ρ i)) with hIndexJ
  have hDetJNeZero : J.det ≠ 0 := by
    have h := hHeightConductor2.evalNeZero
    rw [dependentJacobianDet, ← AlgHom.coe_toRingHom, RingHom.map_det] at h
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
theorem bounded_ambient_tangent_matrix (hB : PolynomialBoundProperties) {g : ℕ} (hS : 𝓛.IsBounded3 g) (a l : σ ⊕ Fin r) :
    Bounded2 (2 * g) (ambientTangentMatrix 𝓛 a l) := by
  rcases a with j | i
  · simp only [ambientTangentMatrix, Matrix.of_apply, Sum.elim_inl]
    exact bounded_ite_one_zero hB _ _
  · exact bounded_pderiv hB (hS.2.2 i) (.inr l)

omit [Fintype σ] in
theorem bounded_ambient_tangent_rhs (hB : PolynomialBoundProperties) (g : ℕ) (i : σ) (a : σ ⊕ Fin r) :
    Bounded2 (2 * g) (ambientTangentRhs 𝓛 i a) := by
  rcases a with j | i'
  · exact bounded_ite_one_zero hB _ _
  · exact bounded_zero hB _

omit [Fintype σ] in
theorem bounded_restricted_tangent_matrix (hB : PolynomialBoundProperties) {g : ℕ} (hS : 𝓛.IsBounded3 g) (a l : σ ⊕ Fin r) :
    Bounded2 (2 * g) (restrictedTangentMatrix 𝓛 a l) := by
  rcases a with j | i
  · by_cases hj : j ∈ Finset.univ.map 𝓛.e
    · simp only [restrictedTangentMatrix, Matrix.of_apply, Sum.elim_inl, hj, ↓reduceIte]
      exact bounded_ite_one_zero hB _ _
    · simp only [restrictedTangentMatrix, Matrix.of_apply, Sum.elim_inl, hj, ↓reduceIte]
      rcases l with l' | m
      · exact bounded_rename2 hB (bounded_pderiv hB (hS.2.1 j) (.inr l')) _
      · exact bounded_zero hB _
  · exact bounded_pderiv hB (hS.2.2 i) (.inr l)

omit [Fintype σ] in
theorem bounded_restricted_tangent_rhs (hB : PolynomialBoundProperties) (g : ℕ) (k : Fin 𝓛.s) (a : σ ⊕ Fin r) :
    Bounded2 (2 * g) (restrictedTangentRhs 𝓛 k a) := by
  rcases a with j | i'
  · exact bounded_ite_one_zero hB _ _
  · exact bounded_zero hB _

theorem ambient_tangent_system_eq (hHeightConductor2 : 𝓛.FieldInequalityAt x V A) (i : σ) (a : σ ⊕ Fin r) :
    ∑ l, aeval (Sum.elim 𝓛.c x) (ambientTangentMatrix 𝓛 a l) * V i l =
        aeval (Sum.elim 𝓛.c x) (ambientTangentRhs 𝓛 i a) := by
  rcases a with j | i'
  · simp [ambientTangentMatrix, ambientTangentRhs, apply_ite, hHeightConductor2.dual i j]
  · simpa [ambientTangentMatrix, ambientTangentRhs, evalSplit_eq_aeval] using hHeightConductor2.tangent i i'

theorem ambient_tangent_kernel_trivial (hHeightConductor2 : 𝓛.FieldInequalityAt x V A) (u : σ ⊕ Fin r → ℚ)
    (hu : ∀ a, ∑ l, aeval (Sum.elim 𝓛.c x) (ambientTangentMatrix 𝓛 a l) * u l = 0) : u = 0 := by
  refine tangent_eq_zero_of_base_eq_zero 𝓛 hHeightConductor2 u (fun j => ?_) (fun i => ?_)
  · simpa [ambientTangentMatrix, apply_ite] using hu (.inl j)
  · simpa only [ambientTangentMatrix, Matrix.of_apply, Sum.elim_inr] using hu (.inr i)

theorem restricted_tangent_system_eq (hHeightConductor2 : 𝓛.FieldInequalityAt x V A) (k : Fin 𝓛.s) (a : σ ⊕ Fin r) :
    ∑ l, aeval (Sum.elim 𝓛.c x) (restrictedTangentMatrix 𝓛 a l) * A k l =
        aeval (Sum.elim 𝓛.c x) (restrictedTangentRhs 𝓛 k a) := by
  rcases a with j | i'
  · by_cases hj : j ∈ Finset.univ.map 𝓛.e
    · obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hj
      simp [restrictedTangentMatrix, restrictedTangentRhs, apply_ite, hHeightConductor2.entryDelta k i, 𝓛.e.injective.eq_iff, eq_comm]
    · have hJNeImage : j ≠ 𝓛.e k := fun h => hj (h ▸ Finset.mem_map_of_mem _ (Finset.mem_univ k))
      have h := (hHeightConductor2.tangentRelations k).2 j hj
      simp only [evalSplit_eq_aeval] at h
      simp only [restrictedTangentMatrix, Matrix.of_apply, Sum.elim_inl, hj, ↓reduceIte]
      simp [restrictedTangentRhs, hJNeImage, Fintype.sum_sum_type, aeval_rename, Sum.elim_comp_map, h]
  · simpa [restrictedTangentMatrix, restrictedTangentRhs, evalSplit_eq_aeval] using (hHeightConductor2.tangentRelations k).1 i'

theorem restricted_tangent_kernel_trivial (hHeightConductor2 : 𝓛.FieldInequalityAt x V A) (u : σ ⊕ Fin r → ℚ)
    (hu : ∀ a, ∑ l, aeval (Sum.elim 𝓛.c x) (restrictedTangentMatrix 𝓛 a l) * u l = 0) : u = 0 := by
  have hσ : u ∘ Sum.inl = 0 := by
    refine hHeightConductor2.etale.2 _ (fun l hl => ?_) (fun i hi => ?_)
    · have h := hu (.inl l)
      simp only [restrictedTangentMatrix, Matrix.of_apply, Sum.elim_inl, hl, ↓reduceIte] at h
      simpa [apply_ite] using h
    · have h := hu (.inl i)
      simp only [restrictedTangentMatrix, Matrix.of_apply, Sum.elim_inl, hi, ↓reduceIte, Fintype.sum_sum_type,
        Sum.elim_inr, Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero, add_zero,
        aeval_rename, Sum.elim_comp_map] at h
      simp only [aeval_pderiv_subst, Function.comp_apply]
      rw [← h]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [mul_comm]
      rfl
  exact tangent_eq_zero_of_base_eq_zero 𝓛 hHeightConductor2 u (fun j => congrFun hσ j)
    (fun i => by simpa only [restrictedTangentMatrix, Matrix.of_apply, Sum.elim_inr] using hu (.inr i))

end TangentBoundFromCramer

open TangentBoundFromCramer in
theorem tangent_bound_of_cramer : TangentBoundFromCramer := by
  intro hB hC σ _ _ r g 𝓛 x V A hS hHeightConductor2 l
  have hsize : (card (σ ⊕ Fin r) + 1) * (2 * g + card (σ ⊕ Fin r) + 1) ≤
      detQuotSizeBound (card σ + r) g := by
    rw [Fintype.card_sum, Fintype.card_fin, detQuotSizeBound]
    exact Nat.mul_le_mul le_rfl (by omega)
  refine ⟨fun i => ?_, fun k => ?_⟩
  · exact quotOfSize_mono hB hsize (hC hB (2 * g) (σ ⊕ Fin r) _ ℚ (Sum.elim 𝓛.c x) (ambientTangentMatrix 𝓛)
      (ambientTangentRhs 𝓛 i) (V i) (bounded_ambient_tangent_matrix hB hS) (bounded_ambient_tangent_rhs hB g i)
          (ambient_tangent_kernel_trivial hHeightConductor2)
          (ambient_tangent_system_eq hHeightConductor2 i) l)
  · exact quotOfSize_mono hB hsize (hC hB (2 * g) (σ ⊕ Fin r) _ ℚ (Sum.elim 𝓛.c x) (restrictedTangentMatrix 𝓛)
      (restrictedTangentRhs 𝓛 k) (A k) (bounded_restricted_tangent_matrix hB hS) (bounded_restricted_tangent_rhs hB g k)
          (restricted_tangent_kernel_trivial hHeightConductor2)
          (restricted_tangent_system_eq hHeightConductor2 k) l)

end ArithBounds.ProjectiveEstimates.TransferCertificate
