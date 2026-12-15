/- Reading edition
Uses matrix changes of derivation families and closure under Lie brackets to construct
commuting frames and transfer bounded row transforms between families with equal spans.
-/

module
public import P.Vojta.F.FirstIntegralsFromBoundedRowsAssembly

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AbcCriteria.Main9.ProjectionCompatibleFamily
open Matrix Module ArithmeticCore.V.AbcCriteria

theorem exists_nonsingular_row_minor_of_ker_eq_bot2 {F ι μ : Type} [Field F] [Fintype ι] [Fintype μ] [DecidableEq μ]
    (X : Matrix ι μ F) (hX : ∀ x, X *ᵥ x = 0 → x = 0) : ∃ f : μ → ι, (X.submatrix f id).det ≠ 0 := by
  have hinj : Function.Injective X.mulVecLin :=
    (injective_iff_map_eq_zero X.mulVecLin).mpr fun x hx => hX x hx
  have hrank : finrank F (Submodule.span F (Set.range X.row)) = finrank F (μ → F) := by
    rw [← rank_eq_finrank_span_row, Matrix.rank, LinearMap.finrank_range_of_inj hinj]
  have htop : Submodule.span F (Set.range X.row) = ⊤ := Submodule.eq_top_of_finrank_eq hrank
  obtain ⟨κ', a, -, hSpan, hli⟩ := exists_linearIndependent' F X.row
  let b : Basis κ' F (μ → F) := Basis.mk hli (hSpan.trans htop).ge
  let e : κ' ≃ μ := b.indexEquiv (Pi.basisFun F μ)
  refine ⟨a ∘ e.symm, ?_⟩
  have hLinIndep : LinearIndependent F fun i => (X.submatrix (a ∘ e.symm) id) i := hli.comp e.symm e.symm.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp hLinIndep)).ne_zero

variable {K : Type} [Field K] [CharZero K]

theorem sum_derivations_apply4 {τ : Type} (t : Finset τ) (f : τ → Derivation ℚ K K) (x : K) :
    (∑ k ∈ t, f k) x = ∑ k ∈ t, f k x := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih]

def transformDerivations {r : ℕ} (B : Matrix (Fin r) (Fin r) K) (v : Fin r → Derivation ℚ K K) : Fin r → Derivation ℚ K K :=
  fun a => ∑ c, B a c • v c

theorem transform_derivations_apply {r : ℕ} (B : Matrix (Fin r) (Fin r) K) (v : Fin r → Derivation ℚ K K) (a : Fin r) (x : K) :
    transformDerivations B v a x = ∑ c, B a c * v c x := by
  simp only [transformDerivations, sum_derivations_apply4, Derivation.smul_apply, smul_eq_mul]

theorem transform_derivations_mul {r : ℕ} (A B : Matrix (Fin r) (Fin r) K) (v : Fin r → Derivation ℚ K K) :
    transformDerivations A (transformDerivations B v) = transformDerivations (A * B) v := by
  funext a
  simp only [transformDerivations, Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
  exact Finset.sum_comm

theorem transform_derivations_one {r : ℕ} (v : Fin r → Derivation ℚ K K) : transformDerivations 1 v = v := by
  funext a
  simp [transformDerivations, Matrix.one_apply, ite_smul]

theorem span_transform_derivations_le {r : ℕ} (B : Matrix (Fin r) (Fin r) K) (v : Fin r → Derivation ℚ K K) :
    Submodule.span K (Set.range (transformDerivations B v)) ≤ Submodule.span K (Set.range v) := by
  rw [Submodule.span_le]
  rintro _ ⟨a, rfl⟩
  exact Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩)

theorem span_transform_eq_of_left_inverse {r : ℕ} (A B : Matrix (Fin r) (Fin r) K) (hAB : A * B = 1) (v : Fin r → Derivation ℚ K K) :
    Submodule.span K (Set.range (transformDerivations B v)) = Submodule.span K (Set.range v) := by
  refine le_antisymm (span_transform_derivations_le B v) ?_
  have h := span_transform_derivations_le A (transformDerivations B v)
  rwa [transform_derivations_mul, hAB, transform_derivations_one] at h

theorem lie_smul_smul_derivation (f g : K) (u w : Derivation ℚ K K) :
    ⁅f • u, g • w⁆ = (f * g) • ⁅u, w⁆ + (f * u g) • w - (g * w f) • u := by
  ext x
  simp only [Derivation.commutator_apply, Derivation.smul_apply, smul_eq_mul, Derivation.leibniz,
    Derivation.add_apply, Derivation.sub_apply]
  ring

theorem lie_mem_span_of_generators {r : ℕ} (v : Fin r → Derivation ℚ K K)
    (hWitness : ∀ a b, ⁅v a, v b⁆ ∈ Submodule.span K (Set.range v)) {u w : Derivation ℚ K K}
    (hu : u ∈ Submodule.span K (Set.range v)) (hw : w ∈ Submodule.span K (Set.range v)) :
    ⁅u, w⁆ ∈ Submodule.span K (Set.range v) := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hu
  obtain ⟨d, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hw
  rw [sum_lie]
  refine Submodule.sum_mem _ fun a _ => ?_
  rw [lie_sum]
  refine Submodule.sum_mem _ fun b _ => ?_
  rw [lie_smul_smul_derivation]
  exact Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (hWitness a b))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩))) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩))

end ArithmeticCore.V.AbcCriteria.Main9.ProjectionCompatibleFamily

namespace ArithmeticCore.V.AbcCriteria.Main9
open Matrix Module ArithmeticCore.V.AbcCriteria ArithmeticCore.V.AbcCriteria.Assumptions2 ArithmeticCore.V.AbcCriteria.Main9.ProjectionCompatibleFamily

theorem lift_of_expansion_and_residues : CommutingFrameStep := by
  intro expansion 𝒮 X r v hWitness
  classical
  obtain ⟨⟨hκ, hli⟩, hSumBound⟩ := hWitness
  have hDual : LogJacobianBounds.IsDualDerivationFamily X.κ X.D X.T := ⟨fun i x hx => X.vertical i x hx, X.dual⟩
  let M : Matrix (Fin X.s) (Fin r) X.K := Matrix.of fun j a => v a (X.T j)
  have hM : ∀ x, M *ᵥ x = 0 → x = 0 := by
    intro x hx
    let E : Derivation ℚ X.K X.K := ∑ a, x a • v a
    have hESpec3 : ∀ y, E y = ∑ a, x a * v a y := fun y => by
      simp only [E, sum_derivations_apply4, Derivation.smul_apply, smul_eq_mul]
    have hVanish2 : ∀ y ∈ X.κ, E y = 0 := fun y hy => by
      rw [hESpec3]
      exact Finset.sum_eq_zero fun a _ => by rw [hκ a y hy, mul_zero]
    have hE : E = 0 := by
      rw [expansion X.K X.κ X.s X.T X.D X.basis hDual E hVanish2]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hj := congrFun hx j
      simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hj
      rw [hESpec3, show ∑ a, x a * v a (X.T j) = ∑ a, v a (X.T j) * x a from
        Finset.sum_congr rfl fun a _ => mul_comm _ _, hj, zero_smul]
    funext a
    exact Fintype.linearIndependent_iff.1 hli x hE a
  obtain ⟨f, hf⟩ := exists_nonsingular_row_minor_of_ker_eq_bot2 M hM
  let A : Matrix (Fin r) (Fin r) X.K := Matrix.of fun a b => v a (X.T (f b))
  have hA : IsUnit A.det := by
    have hMAux8 : A = (M.submatrix f id)ᵀ := by
      ext a b
      rfl
    rw [hMAux8, det_transpose]
    exact isUnit_iff_ne_zero.2 hf
  let v' := transformDerivations A⁻¹ v
  have hDualBasis2 : ∀ a b, v' a (X.T (f b)) = if a = b then 1 else 0 := by
    intro a b
    rw [transform_derivations_apply]
    have h1 := congrFun (congrFun (Matrix.nonsing_inv_mul A hA) a) b
    rw [Matrix.mul_apply, Matrix.one_apply] at h1
    exact h1
  have hCoeffBound : ∀ (β : Fin r → X.K) b, (∑ c, β c • v' c) (X.T (f b)) = β b := by
    intro β b
    simp only [sum_derivations_apply4, Derivation.smul_apply, smul_eq_mul, hDualBasis2, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hSpan : Submodule.span X.K (Set.range v') = Submodule.span X.K (Set.range v) :=
    span_transform_eq_of_left_inverse A A⁻¹ (Matrix.mul_nonsing_inv A hA) v
  have hZeroTerm : ∀ E ∈ Submodule.span X.K (Set.range v'), (∀ b, E (X.T (f b)) = 0) → E = 0 := by
    intro E hE hT
    obtain ⟨β, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun X.K).1 hE
    have hβ : β = 0 := funext fun b => (hCoeffBound β b).symm.trans (hT b)
    simp [hβ]
  have hmem : ∀ a, v' a ∈ Submodule.span X.K (Set.range v) := fun a =>
    hSpan ▸ Submodule.subset_span ⟨a, rfl⟩
  refine ⟨v', ⟨fun a x hx => ?_, ?_⟩, hSpan, fun a b => hZeroTerm _ ?_ fun d => ?_⟩
  · rw [transform_derivations_apply]
    exact Finset.sum_eq_zero fun c _ => by rw [hκ c x hx, mul_zero]
  · rw [Fintype.linearIndependent_iff]
    intro g hg b
    rw [← hCoeffBound g b, hg, Derivation.zero_apply]
  · rw [hSpan]
    exact lie_mem_span_of_generators v hSumBound (hmem a) (hmem b)
  · rw [Derivation.commutator_apply, hDualBasis2, hDualBasis2]
    split_ifs <;> simp

theorem row_transform_span_invariance : RowTransformSpanInvariance := by
  intro 𝒮 X Φ r v v' μ hWitness hSpan hLatticeNorm
  classical
  obtain ⟨e, he, hs⟩ := hLatticeNorm
  have hg : ∀ a, ∃ c : Fin r → X.K, ∑ b, c b • v' b = v a := fun a =>
    (Submodule.mem_span_range_iff_exists_fun X.K).1 (hSpan ▸ Submodule.subset_span ⟨a, rfl⟩)
  choose g hg using hg
  have hDetAux4 : (Matrix.of g).det ≠ 0 := by
    intro h0
    obtain ⟨c, hc0, hc⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
    apply hc0
    have hsum : ∑ a, c a • v a = 0 := by
      calc ∑ a, c a • v a = ∑ b, (c ᵥ* Matrix.of g) b • v' b := by
            simp only [← hg, Finset.smul_sum, smul_smul, Matrix.vecMul, dotProduct, Matrix.of_apply, Finset.sum_smul]
            exact Finset.sum_comm
        _ = 0 := by simp [hc]
    funext a
    exact Fintype.linearIndependent_iff.1 hWitness.2 c hsum a
  refine ⟨e * (Matrix.of g).map X.ι, ?_, fun a => ?_⟩
  · have hMapEq12 : ((Matrix.of g).map X.ι).det = X.ι (Matrix.of g).det := (RingHom.map_det X.ι _).symm
    rw [det_mul, hMapEq12]
    exact mul_ne_zero he ((map_ne_zero X.ι).2 hDetAux4)
  · have hFun : (fun f => (e * (Matrix.of g).map X.ι) *ᵥ X.logDerivVector v' f) = fun f => e *ᵥ X.logDerivVector v f := by
      funext f
      rw [← Matrix.mulVec_mulVec]
      congr 1
      funext a
      simp only [ScaledEmbedding.logDerivVector, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply]
      rw [← hg a, sum_derivations_apply4, Finset.sum_div, map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Derivation.smul_apply, smul_eq_mul, mul_div_assoc, map_mul]
    rw [hFun]
    exact hs a

end ArithmeticCore.V.AbcCriteria.Main9
