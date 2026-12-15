/- Reading edition
Shows that simultaneous composition of two embeddings with a Galois automorphism preserves
the existence of an affine compatible matrix between their frame parameters.
-/

module
public import P.Consequences.U.UniqueMatrixOfLatticeMultiplier
public import P.Consequences.F.FramePeriodLatticeHomothety
public import P.Consequences.C.ConjugationOfPeriodLatticeInvariants
public import P.Consequences.C.ComplexEmbeddingsAreConjugate
public import P.Consequences.P.PeriodLatticeUniquenessFromInvariants
public import P.Consequences.C.ComplexWeierstrassPeriodExistence
public import P.Consequences.W.WeierstrassPSurjectiveEvenFibers

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] [NumberField F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type}
  [Field L] [NumberField L]

omit [NumberField F] in
theorem exists_affine_compatible_comp_aut (f : Frame W p L) (hΔ : W.Δ ≠ 0) (s : L ≃ₐ[ℚ] L) (a b : F →+* L)
    (h : ∃ X, IsMobiusTransform X (f.τ a) (f.τ b)) :
    ∃ X', IsMobiusTransform X' (f.τ ((s : L →+* L).comp a)) (f.τ ((s : L →+* L).comp b)) := by
  obtain ⟨X, hX⟩ := h
  have hBeta := det_automorphy_quotient_ne_zero hX
  have hβ := det_quotient_mem_multipliers hX
  obtain ⟨sourceLattice, hAgreement2, hLambdaAux2, hca, haMem7⟩ := exists_compatible_scaled_period_pair f hΔ a
  obtain ⟨hDimLe2, finalCost, hBInv, hcb, hRingMem2⟩ := exists_compatible_scaled_period_pair f hΔ b
  have hDiscAux : ∀ c : F →+* L, (W.map c).Δ ≠ 0 := fun c => by
    rw [WeierstrassCurve.map_Δ]; exact (map_ne_zero _).2 hΔ
  have hmul : HasLatticeMultiplier (W.map a) (W.map b) f.ι (finalCost * detAutomorphyQuotient X (f.τ a) / hAgreement2) := by
    refine ⟨sourceLattice, hDimLe2, by rwa [WeierstrassCurve.map_map], by rwa [WeierstrassCurve.map_map], ?_⟩
    intro z hz
    obtain ⟨ω, hω, rfl⟩ := (haMem7 z).1 hz
    refine (hRingMem2 _).2 ⟨detAutomorphyQuotient X (f.τ a) * ω, hβ ω hω, ?_⟩
    field_simp
  obtain ⟨σ, hσ⟩ := complex_embeddings_conjugate f.ι (f.ι.comp (s : L →+* L))
  obtain ⟨M₁, M₂, hM₁, hM₂, hM⟩ :=
    conjugate_period_relation_of_fibers exists_complex_weierstrass_periods weierstrassP_surjective_and_fibers L (W.map a)
        (W.map b) f.ι _ σ
      (hDiscAux a) (hDiscAux b) hmul
  have hcomp : ∀ c : F →+* L,
      (W.map c).map ((σ : ℂ →+* ℂ).comp f.ι) = W.map (f.ι.comp ((s : L →+* L).comp c)) := fun c => by
    rw [WeierstrassCurve.map_map]
    congr 1
    ext x
    exact hσ (c x)
  rw [hcomp] at hM₁ hM₂
  obtain ⟨Λ₁, c₁, hDeriv5, hc₁, hXiMem10⟩ := exists_compatible_scaled_period_pair f hΔ ((s : L →+* L).comp a)
  obtain ⟨Λ₂, c₂, hBetaPowLeLambda, hc₂, hSecondProp⟩ := exists_compatible_scaled_period_pair f hΔ ((s : L →+* L).comp b)
  have h₁ : M₁.lattice = Λ₁.lattice :=
    lattice_eq_of_invariants_eq (hM₁.1.trans hDeriv5.1.symm) (hM₁.2.trans hDeriv5.2.symm)
  have h₂ : M₂.lattice = Λ₂.lattice :=
    lattice_eq_of_invariants_eq (hM₂.1.trans hBetaPowLeLambda.1.symm) (hM₂.2.trans hBetaPowLeLambda.2.symm)
  set α := σ (finalCost * detAutomorphyQuotient X (f.τ a) / hAgreement2)
  have hα : α ≠ 0 := (map_ne_zero _).2 (div_ne_zero (mul_ne_zero hcb hBeta) hca)
  have hγ : α * c₁ / c₂ ∈ multiplierSubgroup (periodPairOf (f.τ ((s : L →+* L).comp a)))
      (periodPairOf (f.τ ((s : L →+* L).comp b))) := by
    intro ω hω
    have hz : c₁ * ω ∈ M₁.lattice := h₁ ▸ (hXiMem10 _).2 ⟨ω, hω, rfl⟩
    have hw := hM _ hz
    rw [h₂] at hw
    obtain ⟨ω', hOmega, heq⟩ := (hSecondProp _).1 hw
    have : α * c₁ / c₂ * ω = ω' := by
      rw [div_mul_eq_mul_div, div_eq_iff hc₂, mul_assoc, heq, mul_comm]
    rwa [this]
  obtain ⟨X', hX', -⟩ := exists_matrix_of_multiplier hγ (div_ne_zero (mul_ne_zero hα hc₁) hc₂)
  exact ⟨X', hX'⟩

end ArithmeticResults.DegreeTheory
