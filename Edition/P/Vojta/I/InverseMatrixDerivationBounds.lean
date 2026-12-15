/- Reading edition
Uses a determinant formula for inverse matrix combinations of derivations to control their
algebraic size under a change of basis.
-/

module
public import P.Vojta.P.PreliminaryHeightHypothesisStatements
public import P.Vojta.C.CommutingFramesAndRowTransformInvariance
public import P.Vojta.G.GrowthIterationAndJumpClosure
public import P.Arithmetic.L.LocalPointEvaluationArithmetic

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Main7.Main9
open StatementData Module Matrix ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.Field ArithmeticCore.V.AbcCriteria ArithmeticCore.V.Main7
open ArithmeticCore.V.AbcCriteria.Main9.ProjectionCompatibleFamily

private theorem bounded_mono55 {σ : Type} {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) :
    Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem alg_of_size_mono2 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize2 g y x) : AlgOfSize2 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, bounded_mono55 h hb, hz⟩

private theorem size_mono19 (X : GaussianRayAgreement) {g g' : ℕ} (h : g ≤ g') (hX : X.Size2 g) : X.Size2 g' := by
  have hX' : Sized2 g X.toDerivationFrame X.y X.c X.w := hX
  exact ⟨hX'.indep, hX'.base, hX'.top, hX'.card_le.trans h,
    ⟨fun j => alg_of_size_mono2 h (hX'.size.1 j), fun l => alg_of_size_mono2 h (hX'.size.2.1 l),
      fun i => alg_of_size_mono2 h (hX'.size.2.2 i)⟩⟩

private theorem locally_realizable_mono (X : GaussianRayAgreement) {g g' e e' : ℕ} {J : ℝ} (hg : g ≤ g') (he : e' ≤ e)
    (hX : X.Admissible4 g e J) : X.Admissible4 g' e' J := by
  obtain ⟨hS, ⟨hT₁, hT₂⟩, ⟨hL₁, hL₂⟩, hG⟩ := hX
  have hIndexJ : (0 : ℝ) ≤ J := le_trans (Nat.cast_nonneg _) hL₁
  have hgg : (g : ℝ) * J ≤ g' * J := mul_le_mul_of_nonneg_right (by exact_mod_cast hg) hIndexJ
  refine ⟨size_mono19 X hg hS, ⟨fun l => (hT₁ l).trans hgg, fun i => (hT₂ i).trans hgg⟩,
    ⟨le_trans (by exact_mod_cast he) hL₁, fun k => ?_⟩, fun f hf => hG f (alg_of_size_mono2 he hf)⟩
  rcases le_or_gt 0 (ht (X.z.val (X.c k))) with h0 | h0
  · exact le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast he) h0) (hL₂ k)
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h0.le) hIndexJ

private def toIndependentFamily3 (X : GaussianRayAgreement) (hy : AlgebraicIndependent ℚ X.y) : IndependentParameterField :=
  { K := X.K, τ := Fin X.m ⊕ Fin X.s, y := X.y, indep := hy }

private theorem inverse_derivation_eq_det_ratio {K : Type} [Field K] [CharZero K] {r : ℕ} (A : Matrix (Fin r) (Fin r) K)
    (v : Fin r → Derivation ℚ K K) (b : Fin r) (x : K) :
    transformDerivations A⁻¹ v b x = (A.det)⁻¹ * (A.updateCol b fun c => v c x).det := by
  rw [transform_derivations_apply, Matrix.inv_def, ← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec]
  simp [Matrix.mulVec, dotProduct, Matrix.smul_apply, Ring.inverse_eq_inv', Finset.mul_sum, mul_assoc]

private theorem alg_of_size_inverse_derivation {G : ℕ → ℕ} (hS : Size2.BoxEstimates G) (hG : Good G) (E : IndependentParameterField) {r h : ℕ}
    (A : Matrix (Fin r) (Fin r) E.K) (v : Fin r → Derivation ℚ E.K E.K) (b : Fin r) (x : E.K) (hr : r ≤ h)
    (hA : ∀ c d, AlgOfSize2 h E.y (A c d)) (hx : ∀ c, AlgOfSize2 h E.y (v c x)) :
    AlgOfSize2 (G^[3] h) E.y (transformDerivations A⁻¹ v b x) := by
  classical
  rw [inverse_derivation_eq_det_ratio]
  have hcard : Fintype.card (Fin r) ≤ h := by simpa using hr
  have hDetAux4 : AlgOfSize2 (G h) E.y A.det := (hS.2.1 E h (Fin r)).2 A hcard hA
  have hUpdate : AlgOfSize2 (G h) E.y (A.updateCol b fun c => v c x).det := by
    refine (hS.2.1 E h (Fin r)).2 _ hcard fun c d => ?_
    rw [Matrix.updateCol_apply]
    split_ifs
    · exact hx c
    · exact hA c d
  have hinv : AlgOfSize2 (G (G h)) E.y (A.det)⁻¹ := (hS.1 E (G h) _ _ hDetAux4 hDetAux4).2.2.2.1
  have hDetSize2 : AlgOfSize2 (G (G h)) E.y (A.updateCol b fun c => v c x).det :=
    alg_of_size_mono2 (hG.lowerTail (G h)).le hUpdate
  exact (hS.1 E (G (G h)) _ _ hinv hDetSize2).2.1

theorem bounded_basis_change_of_expansion : CommutingFrameStep := by
  intro expansion G G' hL hS hV hD X r g e v J hControl4 hR hWitness
  classical
  obtain ⟨⟨hκ, hli, hAtomCount2⟩, hSumBound⟩ := hWitness
  have hGrowth9 : Good G := hL.1
  have hXs : X.Size2 g := hR.1
  have hXSpec8 : Sized2 g X.toDerivationFrame X.y X.c X.w := hXs
  let E : IndependentParameterField := toIndependentFamily3 X hXSpec8.indep
  have hr : r ≤ g := by
    have h1 := (hD X g (Fin r) v hXs ⟨hκ, hli, hAtomCount2⟩).1
    have h2 := hXSpec8.card_le
    rw [Fintype.card_fin] at h1
    omega
  have hDual : LogJacobianBounds.IsDualDerivationFamily X.κ X.D X.T := ⟨fun i x hx => X.vertical i x hx, X.dual⟩
  let M : Matrix (Fin X.s) (Fin r) X.K := Matrix.of fun j a => v a (X.T j)
  have hM : ∀ x, M *ᵥ x = 0 → x = 0 := by
    intro x hx
    let D : Derivation ℚ X.K X.K := ∑ a, x a • v a
    have hESpec3 : ∀ y, D y = ∑ a, x a * v a y := fun y => by
      simp only [D, sum_derivations_apply4, Derivation.smul_apply, smul_eq_mul]
    have hVanish2 : ∀ y ∈ X.κ, D y = 0 := fun y hy => by
      rw [hESpec3]
      exact Finset.sum_eq_zero fun a _ => by rw [hκ a y hy, mul_zero]
    have hD0 : D = 0 := by
      rw [expansion X.K X.κ X.s X.T X.D X.basis hDual D hVanish2]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hj := congrFun hx j
      simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hj
      rw [hESpec3, show ∑ a, x a * v a (X.T j) = ∑ a, v a (X.T j) * x a from
        Finset.sum_congr rfl fun a _ => mul_comm _ _, hj, zero_smul]
    funext a
    exact Fintype.linearIndependent_iff.1 hli x hD0 a
  obtain ⟨f, hf⟩ := exists_nonsingular_row_minor_of_ker_eq_bot2 M hM
  let A : Matrix (Fin r) (Fin r) X.K := Matrix.of fun a b => v a (X.T (f b))
  have hA : IsUnit A.det := by
    have hMAux8 : A = (M.submatrix f id)ᵀ := by
      ext a b
      rfl
    rw [hMAux8, det_transpose]
    exact isUnit_iff_ne_zero.2 hf
  have hASize : ∀ c d, AlgOfSize2 g X.y (A c d) := fun c d => hAtomCount2 c (f d)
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
  have hZeroTerm : ∀ D ∈ Submodule.span X.K (Set.range v'), (∀ b, D (X.T (f b)) = 0) → D = 0 := by
    intro D hD hT
    obtain ⟨β, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun X.K).1 hD
    have hβ : β = 0 := funext fun b => (hCoeffBound β b).symm.trans (hT b)
    simp [hβ]
  have hmem : ∀ a, v' a ∈ Submodule.span X.K (Set.range v) := fun a =>
    hSpan ▸ Submodule.subset_span ⟨a, rfl⟩
  have hInvSmul : transformDerivations A v' = v := by
    rw [transform_derivations_mul, Matrix.mul_nonsing_inv A hA, transform_derivations_one]
  refine ⟨v', ⟨fun a x hx => ?_, ?_, fun a i => ?_⟩, hSpan, fun a b => hZeroTerm _ ?_ fun d => ?_, ?_⟩
  · rw [transform_derivations_apply]
    exact Finset.sum_eq_zero fun c _ => by rw [hκ c x hx, mul_zero]
  · rw [Fintype.linearIndependent_iff]
    intro β hβ b
    rw [← hCoeffBound β b, hβ, Derivation.zero_apply]
  · have h3 : AlgOfSize2 (G^[3] g) X.y (v' a (X.T i)) :=
      alg_of_size_inverse_derivation hS hGrowth9 E A v a (X.T i) hr hASize fun c => hAtomCount2 c i
    exact alg_of_size_mono2 (hL.le (i := 3) le_rfl (by norm_num)) h3
  · rw [hSpan]
    exact lie_mem_span_of_generators v hSumBound (hmem a) (hmem b)
  · rw [Derivation.commutator_apply, hDualBasis2, hDualBasis2]
    split_ifs <;> simp
  · intro E₀ Φ Λ hΦ hLatticeNorm
    obtain ⟨e₀, he₀, hs⟩ := hLatticeNorm
    have hgen := hR.2.2.2
    have hGDivE : ∀ x, AlgOfSize2 (G^[6] e) X.y x → x ∈ X.z.A := fun x hx =>
      hgen x (alg_of_size_mono2 (hL.le (i := 6) le_rfl (by norm_num)) hx)
    have hMemA7 : ∀ c d, A c d ∈ X.z.A := fun c d =>
      hGDivE _ (alg_of_size_mono2 (hControl4.trans (hGrowth9.le_growth_iterate 6 e)) (hASize c d))
    have hDetSize : AlgOfSize2 (G g) X.y A.det :=
      (hS.2.1 E g (Fin r)).2 A (by simpa using hr) hASize
    have hAct : X.Admissible4 (G g) (G (G g)) J :=
      locally_realizable_mono X (hGrowth9.lowerTail g).le (hL.le (x := G (G g)) (i := 2) (b := e)
        (hGrowth9.iterate_growth_le_tower (i := 2) (j := 2) le_rfl hControl4) (by norm_num)) hR
    have hValZero : X.z.val A.det ≠ 0 := ((hV X (G g) J).2 hAct A.det hDetSize).1 hA.ne_zero
    have hXe : X.Size2 e := size_mono19 X hControl4 hXs
    have hVanish : X.IndependentVerticalDerivations e v := ⟨hκ, hli, fun a i => alg_of_size_mono2 hControl4 (hAtomCount2 a i)⟩
    have hq : ∀ x ∈ Φ, ∀ b, v' b x / x ∈ X.z.A := by
      intro x hx b
      have hxe : AlgOfSize2 e X.y x := hΦ.1.2 x hx
      have hvx : ∀ c, AlgOfSize2 (G e) X.y (v c x) := fun c => (hD X e (Fin r) v hXe hVanish).2.1 c x hxe
      have hle : e ≤ G e := (hGrowth9.lowerTail e).le
      have h3 : AlgOfSize2 (G^[3] (G e)) X.y (v' b x) :=
        alg_of_size_inverse_derivation hS hGrowth9 E A v b x (hr.trans (hControl4.trans hle))
          (fun c d => alg_of_size_mono2 (hControl4.trans hle) (hASize c d)) hvx
      have h4 : e ≤ G^[3] (G e) := hGrowth9.le_growth_iterate 4 e
      have hInvVal := (hS.1 E (G^[3] (G e)) _ _ (alg_of_size_mono2 h4 hxe) (alg_of_size_mono2 h4 hxe)).2.2.2.1
      have hTLe := alg_of_size_mono2 (hGrowth9.lowerTail _).le h3
      have h6 := (hS.1 E (G (G^[3] (G e))) _ _ hTLe hInvVal).2.1
      rw [div_eq_mul_inv]
      refine hGDivE _ (alg_of_size_mono2 ?_ h6)
      simp only [← Function.iterate_succ_apply' G, ← Function.iterate_succ_apply G]
      exact le_rfl
    have hAction4 : ∀ x ∈ Φ, X.row v x = (A.map X.z.val) *ᵥ X.row v' x := by
      intro x hx
      funext c
      have hvc : v c x / x = ∑ b, A c b * (v' b x / x) := by
        rw [← hInvSmul, transform_derivations_apply, Finset.sum_div]
        exact Finset.sum_congr rfl fun b _ => mul_div_assoc _ _ _
      simp only [GaussianRayAgreement.row, Matrix.mulVec, dotProduct, Matrix.map_apply]
      rw [hvc, ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.HeightBoundAssembly.val_sum7 X.z _ _ fun b _ => X.z.A.mul_mem (hMemA7 c b) (hq x hx b)]
      exact Finset.sum_congr rfl fun b _ =>
        ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.HeightBoundAssembly.mem_and_val_mul X.z (hMemA7 c b) (hq x hx b)
    refine ⟨e₀ * A.map X.z.val, ?_, fun w x hx hw a => ?_⟩
    · rw [det_mul, ← ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.HeightBoundAssembly.val_det8 X.z A hMemA7]
      exact mul_ne_zero he₀ hValZero
    · rw [← Matrix.mulVec_mulVec, ← hAction4 x hx]
      exact hs w x hx hw a

end ArithmeticCore.V.Main7.Main9
