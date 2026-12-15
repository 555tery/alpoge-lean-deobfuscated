/- Reading edition
Factors local kernels through fiber contractions and combines this factorization with
tensor additivity to bound valuations of nonzero graded restrictions.
-/

module

public import P.Auxiliary.G.GradedLabelCostsAndBinaryCopies

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.GradedValuationTheory
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] {G : ℝ}
variable {P₀ J : Type} [Fintype J]

def to_combined_input (p₀ : P₀) (y : V → P₀ ⊕ J) (v : V) : P₀ := (y v).elim id fun _ => p₀

theorem primary_of_inl (p₀ : P₀) {y : V → P₀ ⊕ J} {v : V} {p : P₀} (h : y v = .inl p) : to_combined_input p₀ y v = p := by
  rw [to_combined_input, h]; rfl

open Classical in
theorem contractFibers_eq_kernel_apply (y : V → P₀ ⊕ J) (φ : J → (∀ v, X v) → ℚ) (S : (∀ v, X v) → ℚ) :
    contractFibers y φ S = applyKernel (fun x x' => (∏ v, if (y v).isLeft → x' v = x v then 1 else 0) * ∏ j, φ j x') S := by
  funext x
  refine sum_congr rfl fun x' _ => ?_
  simp only [prod_ite_zero, prod_const_one, mem_univ, forall_const, ite_mul, one_mul, zero_mul]

theorem contractFibers_restricts (p₀ : P₀) {y : V → P₀ ⊕ J} {φ : J → (∀ v, X v) → ℚ} (hφ : DependsOnFibers y φ)
    (S : (∀ v, X v) → ℚ) :
    LocallyRestricts (StructuralData.trivialGrading B (contractFibers y φ S)) (Sum.inl ∘ to_combined_input p₀ y)
        (StructuralData.trivialGrading B S) y := by
  classical
  rw [contractFibers_eq_kernel_apply]
  refine LocallyRestricts.of_local_kernel (T := StructuralData.trivialGrading B S) (Loc.mul (Loc.abelianProd _ fun v _ =>
      DependsOnlyOnLabel.compare_of_coordinate_dependence (p := y v) ?_)
    (Loc.abelianProd _ fun j _ => DependsOnlyOnLabel.compare_of_coordinate_dependence (p := .inr j) fun _ _ b b' _ hb => hφ j b b' hb))
  intro a a' b b' ha hb
  refine ite_eq_of_iff (imp_congr_right fun hWitness => ?_)
  obtain ⟨p, hp⟩ := Sum.isLeft_iff.1 hWitness
  rw [hb v rfl, ha v (by rw [Function.comp, primary_of_inl p₀ hp, hp])]

theorem local_kernel_factors_contractFibers (p₀ : P₀) {y' : V' → P₀} {y : V → P₀ ⊕ J} {K : (∀ v, X' v) → (∀ v, X v) → ℚ}
    (hK : Loc (Sum.inl ∘ y') y K) (a₀ : ∀ v, X' v) (x₀ : ∀ v, X v) :
    ∃ φ K', DependsOnFibers y φ ∧ Loc y' (to_combined_input p₀ y) K' ∧ ∀ S, applyKernel K S = applyKernel K' (contractFibers y φ S) := by
  classical
  obtain ⟨s, k, hs, hk, hK⟩ := hK.exists_extended_factorization (univ.image Sum.inr)
  have hr : s.toRight = univ := eq_univ_of_forall fun j => mem_toRight.2 (hs (mem_image_of_mem _ (mem_univ j)))
  refine ⟨fun j => k (.inr j) a₀, fun a b => (∏ p ∈ s.toLeft, k (.inl p) a b) *
    ∏ v, if ¬(y v).isLeft → b v = x₀ v then 1 else 0, fun j x x' h => hk _ _ _ _ _ (fun _ _ => rfl) h,
    Loc.mul (Loc.abelianProd _ fun p _ => DependsOnlyOnLabel.compare_of_coordinate_dependence (p := p) fun a a' b b' ha hb => ?_)
      (Loc.abelianProd _ fun v _ => DependsOnlyOnLabel.compare_of_coordinate_dependence (p :=
          to_combined_input p₀ y v) fun _ _ b b' _ hb => by simp only [hb v rfl]),
    fun S => funext fun a => ?_⟩
  · exact hk _ _ _ _ _ (fun v hWitness => ha v (Sum.inl_injective hWitness)) fun v hWitness => hb v (primary_of_inl p₀ hWitness)
  simp only [applyKernel, contractFibers, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single (fun v => if (y v).isLeft then x v else x₀ v) (fun b _ hb => ?_) (by simp)]
  · rw [ite_eq_left fun v hWitness => (ite_eq_left hWitness).symm, prod_eq_one (s := univ) fun v _ =>
      ite_eq_left fun hWitness => ite_eq_right hWitness, mul_one, hK s subset_rfl,
      prod_sum_eq_prod_toLeft_mul_prod_toRight, hr, mul_assoc]
    congr 1
    · exact prod_congr rfl fun p _ => hk _ _ _ _ _ (fun _ _ => rfl) fun v hWitness => by simp [hWitness]
    · congr 1
      exact prod_congr rfl fun j _ => hk _ _ _ _ _ (fun v hWitness => absurd hWitness Sum.inl_ne_inr) fun _ _ => rfl
  · obtain ⟨v, hWitness⟩ := Function.ne_iff.1 hb
    by_cases h : (y v).isLeft
    · rw [ite_eq_right fun H => hWitness (by rw [ite_eq_left h, H v h]), mul_zero]
    · rw [prod_eq_zero (mem_univ v) (ite_eq_right fun H => hWitness (by rw [ite_eq_right h, H h])), mul_zero, zero_mul]

theorem exists_contraction_val_ge (F : TensorValuation P₀) (p₀ : P₀) {R : (∀ v, X' v) → ℚ} {y' : V' → P₀} {T : StructuralData B Z W V X}
    {y : V → P₀ ⊕ J} (h : LocallyRestricts (StructuralData.trivialGrading B R) (Sum.inl ∘ y') T y) (h0 : R ≠ 0) :
    ∃ u θ φ, DependsOnFibers y φ ∧ contractFibers y φ (T.weightedContraction u θ) ≠ 0 ∧
      F.val (mkLabeled R y') ≤ F.val (mkLabeled (contractFibers y φ (T.weightedContraction u θ)) (to_combined_input p₀ y)) := by
  obtain ⟨-, -, x₀, -⟩ := graded_ne_zero_iff.1 (h.ne_zero_of_ne_zero (trivialGrading_ne_zero_iff.2 h0))
  obtain ⟨a₀, -⟩ := Function.ne_iff.1 h0
  obtain ⟨f, κ, c, K, hK, h⟩ := h.resolve_left (trivialGrading_ne_zero_iff.2 h0)
  obtain ⟨φ, K', hφ, hK', H⟩ := local_kernel_factors_contractFibers p₀ hK a₀ x₀
  rw [weightedGradeMap_unit] at h
  have hR : R = _ := (congrFun (congrFun h default) default).trans (H _)
  refine ⟨_, _, φ, hφ, fun hz => h0 ?_, (congrArg (fun R => F.val (mkLabeled R y')) hR).trans_le (val_applyKernel_le F hK' _)⟩
  rw [hR]
  exact (congrArg (applyKernel K') hz).trans (applyKernel_zero _)

theorem contractFibers_vectorTimesRow {yPrime3 : V' → P₀} {y : V → P₀ ⊕ J} {φ : J → (∀ p, sumFamily X' X p) → ℚ}
    (hφ : DependsOnFibers (Sum.elim (Sum.inl ∘ yPrime3) y) φ) (a₀ : ∀ v, X' v) (U : (∀ v, X' v) → ℚ) (S : (∀ v, X v) → ℚ) :
    contractFibers (Sum.elim (Sum.inl ∘ yPrime3) y) φ (tensorProduct U S) = tensorProduct U (contractFibers y (fun j x =>
        φ j (exists_pow_eval_lower_bound a₀ x)) S) := by
  classical
  funext x
  simp only [contractFibers, tensorProduct, sum_appendCoordinates, mul_sum]
  rw [sum_eq_single (fun v => x (.inl v)) (fun a _ ha => sum_eq_zero fun b _ => ?_) (by simp)]
  · refine sum_congr rfl fun b _ => ?_
    have e : ∀ j, φ j (exists_pow_eval_lower_bound (fun v => x (.inl v)) b) = φ j (exists_pow_eval_lower_bound a₀ b) :=
        fun j => hφ j _ _ fun v hWitness => by
      rcases v with v | v
      exacts [absurd hWitness Sum.inl_ne_inr, rfl]
    simp only [e, appendCoordinates_inl, appendCoordinates_inr, Sum.forall, implies_true, true_and, Sum.elim_inr, mul_ite, mul_zero]
    rw [mul_left_comm]
  · exact ite_eq_right fun h => ha (funext fun v => h (.inl v) rfl)

theorem val_vectorTimesRow (F : TensorValuation P) {S : (∀ v, X v) → ℚ} {T : (∀ v, X' v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0) (y : V → P)
    (y' : V' → P) : F.val (mkLabeled (tensorProduct S T) (Sum.elim y y')) = F.val (mkLabeled S y) + F.val (mkLabeled T y') :=
  F.val_disjoint_prod_eq_add (W := sumFamily X X') S T hS hT (fun _ => .refl _) (fun _ => .refl _) (Sum.elim y y')

theorem exists_restriction_val_le_add (F : TensorValuation P₀) (p₀ : P₀) {E : Type} {Y : E → Type} [Fintype E] [DecidableEq E]
    [∀ v, Fintype (Y v)] {R : (∀ v, Y v) → ℚ} {yR : E → P₀} {U : (∀ v, X' v) → ℚ} {yPrime3 : V' → P₀}
    {T : StructuralData B Z W V X} {y : V → P₀ ⊕ J}
    (h : LocallyRestricts (StructuralData.trivialGrading B R) (Sum.inl ∘ yR) (gradedOuterProduct
        (StructuralData.trivialGrading B U) T) (Sum.elim (Sum.inl ∘ yPrime3) y)) (h0 : R ≠ 0) :
    ∃ R' : (∀ v, X v) → ℚ, R' ≠ 0 ∧ LocallyRestricts (StructuralData.trivialGrading B R') (Sum.inl ∘ to_combined_input p₀ y) T y ∧
      F.val (mkLabeled R yR) ≤ F.val (mkLabeled U yPrime3) + F.val (mkLabeled R' (to_combined_input p₀ y)) := by
  have h' : LocallyRestricts (gradedOuterProduct (StructuralData.trivialGrading B U) T) (Sum.elim (Sum.inl ∘ yPrime3) y)
      (fun z w => tensorProduct U (T z w) : StructuralData B Z W _ _) (Sum.elim (Sum.inl ∘ yPrime3) y) :=
    LocallyRestricts.reindex_pullback (Equiv.punitProd Z) Prod.snd (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => rfl
  obtain ⟨u, θ, φ, hφ, hBound, hle⟩ := exists_contraction_val_ge F p₀ (h.trans h') h0
  have hc : StructuralData.weightedContraction (fun z w => tensorProduct U (T z w) : StructuralData B Z W _ _) u θ =
      tensorProduct U (T.weightedContraction u θ) := by
    funext x
    simp only [StructuralData.weightedContraction, tensorProduct, mul_sum, mul_left_comm]
  obtain ⟨x₀, -⟩ := Function.ne_iff.1 hBound
  rw [hc, contractFibers_vectorTimesRow hφ fun v => x₀ (.inl v)] at hBound hle
  have hU : U ≠ 0 := fun hz => hBound (by funext x; simp [tensorProduct, hz])
  have hR' : contractFibers y (fun j x => φ j (exists_pow_eval_lower_bound (fun v => x₀ (.inl v)) x)) (T.weightedContraction u θ) ≠ 0 :=
    fun hz => hBound (by funext x; simp [tensorProduct, hz])
  refine ⟨_, hR', (contractFibers_restricts p₀ (fun j x x' H => hφ j _ _ fun v hWitness =>
      ?_) _).trans (LocallyRestricts.weightedContraction u θ), ?_⟩
  · rcases v with v | v
    exacts [rfl, H v hWitness]
  · rw [← val_vectorTimesRow F hU hR']
    refine hle.trans_eq (congrArg (fun y => F.val (mkLabeled _ y)) (funext fun v => ?_))
    rcases v with v | v <;> rfl

end AuxiliaryTheory.PlanarValuation.GradedValuationTheory
