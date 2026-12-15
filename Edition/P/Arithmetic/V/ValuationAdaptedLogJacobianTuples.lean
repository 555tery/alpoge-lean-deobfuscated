/- Reading edition
Selects a tuple with nonzero logarithmic Jacobian whose dual logarithmic derivatives on a
given finite set belong to the valuation subring.
-/

module
public import P.Arithmetic.I.IdealSheafHeightTransferStatements
public import P.Arithmetic.L.LogJacobianChangeOfCoordinates
public import P.Arithmetic.A.AlgebraicClosureBaseChange

@[expose] public section

noncomputable section
namespace ArithmeticCore.Complete2.IdealSheafHeightBounds.DeriveValuationJacobianWitness
open StatementData ArithmeticCore.V ArithmeticCore.V.Vojta

theorem exists_valuation_adapted_tuple (P : Pair) (O : ValuationSubring P.K) {S : Set P.K} (hS : S.Finite)
    {τ : Fin P.n → P.K} (hScaledLe2 : ∀ c, τ c ∈ S) (hτ : P.logJacobian2 τ ≠ 0) :
    ∃ u : Fin P.n → P.K, (∀ l, u l ∈ S) ∧ P.logJacobian2 u ≠ 0 ∧
      ∀ l, ∀ a ∈ S, EffectiveDerivationBounds.HasBoundedGaussianWitness.dualLogDerivation P u l a / a ∈ O := by
  have : Finite S := hS.to_subtype
  have : Nonempty (Fin P.n → S) := ⟨fun c => ⟨τ c, hScaledLe2 c⟩⟩
  obtain ⟨w, hw⟩ := Finite.exists_max fun w : Fin P.n → S =>
    O.valuation (P.logJacobian2 fun l => (w l : P.K))
  have hNonzero : P.logJacobian2 (fun l => (w l : P.K)) ≠ 0 := by
    intro h0
    have h₁ := hw fun c => ⟨τ c, hScaledLe2 c⟩
    rw [h0, map_zero, le_zero_iff, Valuation.zero_iff] at h₁
    exact hτ h₁
  refine ⟨fun l => w l, fun l => (w l).2, hNonzero, fun l a ha => ?_⟩
  have h := EffectiveDerivationBounds.HasBoundedGaussianWitness.log_jacobian_update P (fun l => (w l : P.K)) hNonzero l a
  have hmax := hw (Function.update w l ⟨a, ha⟩)
  have hInd2 : (fun m => ((Function.update w l ⟨a, ha⟩ m : S) : P.K)) =
      Function.update (fun m => (w m : P.K)) l a := by
    funext m
    by_cases hm : m = l
    · subst hm
      simp
    · simp [hm]
  rw [hInd2] at hmax
  rw [← O.valuation_le_one_iff, eq_div_of_mul_eq hNonzero h.symm, map_div₀]
  exact div_le_one_of_le₀ hmax zero_le

theorem log_jacobian_coords_eq_prod_inv {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (hT : ExplicitBoundsAndTwoVarietyInputs.IsAdmissiblePair2 P T) :
    P.logJacobian2 (P.x ∘ T) = ∏ c, (P.x (T c))⁻¹ := by
  have h : (Matrix.of fun i j => P.shiftDerivation j ((P.x ∘ T) i) / (P.x ∘ T) i) =
      Matrix.diagonal fun c => (P.x (T c))⁻¹ := by
    ext i j
    simp only [Matrix.of_apply, Function.comp_apply, Matrix.diagonal_apply, hT i j]
    split_ifs <;> simp
  rw [Pair.logJacobian2, h, Matrix.det_diagonal]

theorem transcendence_basis_of_pair_bounded {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    (h : PairBounded2 g P T) : IsTranscendenceBasis ℚ (P.x ∘ T) := by
  obtain ⟨-, hind, halg, -⟩ := h
  set F := IntermediateField.adjoin ℚ (Set.range (P.x ∘ T))
  have hF : ∀ b, IsAlgebraic F (P.x b) := fun b =>
    EffectiveDerivationBounds.HasBoundedGaussianWitness.isAlgebraic_of_algOfSize7 hind (halg b)
  have htop : algebraicClosure F P.K = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hle : IntermediateField.adjoin ℚ (Set.range P.x) ≤
        (algebraicClosure F P.K).restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 fun b =>
        mem_algebraicClosure_iff.2 (hF b))
    exact hle (P.auxProof ▸ IntermediateField.mem_top)
  have : Algebra.IsAlgebraic F P.K := (algebraicClosure.eq_top_iff F P.K).1 htop
  have : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range (P.x ∘ T))) P.K :=
    IntermediateField.isAlgebraic_adjoin_iff_top.1 this
  exact hind.isTranscendenceBasis_iff_isAlgebraic.2 this

theorem fg_top_intermediateField (P : Pair) : (⊤ : IntermediateField ℚ P.K).FG :=
  ⟨(Set.finite_range P.x).toFinset, by rw [Set.Finite.coe_toFinset, P.auxProof]⟩

end ArithmeticCore.Complete2.IdealSheafHeightBounds.DeriveValuationJacobianWitness
