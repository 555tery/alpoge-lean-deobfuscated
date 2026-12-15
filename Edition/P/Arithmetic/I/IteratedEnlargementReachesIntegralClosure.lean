/- Reading edition
Combines radical multiplier enlargement with module chain stabilization to show iterated
enlargements reach, within a bounded number of steps, a finite order containing every
integral element.
-/

module
public import P.Arithmetic.E.EffectivePolynomialAlgebraFramework

@[expose] public section

noncomputable section
namespace ArithmeticCore.Specialization12
open MvPolynomial

namespace ModelDiscriminant

variable {τ L : Type} [Fintype τ] [Field L] [Algebra (MvPolynomial τ ℚ) L]
  [Algebra (FractionRing (MvPolynomial τ ℚ)) L]
  [IsScalarTower (MvPolynomial τ ℚ) (FractionRing (MvPolynomial τ ℚ)) L]
  [FiniteDimensional (FractionRing (MvPolynomial τ ℚ)) L]

theorem exists_integrally_closed_after_enlargement (hFinite49 : RadicalMultiplierEnlargement) (hCS : BoundedModuleChainStabilization) (G : ℕ → ℕ)
    (P : ℕ → Subalgebra (MvPolynomial τ ℚ) L → Prop) (m₀ δ : ℕ) (e : Fin δ → L) (D : MvPolynomial τ ℚ)
    (baseOrder : Subalgebra (MvPolynomial τ ℚ) L) (hinj : Function.Injective (algebraMap (MvPolynomial τ ℚ) L))
    (he : LinearIndependent (MvPolynomial τ ℚ) e)
    (hSpanEq39 : Subalgebra.toSubmodule baseOrder = Submodule.span (MvPolynomial τ ℚ) (Set.range e)) (hD : D ≠ 0)
    (hSub6 : ∀ x : L, IsIntegral (MvPolynomial τ ℚ) x → D • x ∈ baseOrder) (hFiniteRank2 : ProofSteps (Subalgebra.toSubmodule baseOrder))
    (hP₀ : P m₀ baseOrder)
    (hStep17 : ∀ k (O O' : Subalgebra (MvPolynomial τ ℚ) L), P (G^[k] m₀) O → baseOrder ≤ O →
      (O' : Set L) = multiplierSet (principalRadical O D) → P (G^[k + 1] m₀) O') :
    ∃ j ≤ δ * D.totalDegree, ∃ O : Subalgebra (MvPolynomial τ ℚ) L, P (G^[j] m₀) O ∧ baseOrder ≤ O ∧
      (Subalgebra.toSubmodule O).FG ∧ ∀ x : L, IsIntegral (MvPolynomial τ ℚ) x → x ∈ O := by
  classical
  let Ok : Subalgebra (MvPolynomial τ ℚ) L → Prop := fun O =>
    (Subalgebra.toSubmodule O).FG ∧ baseOrder ≤ O ∧ ProofSteps (Subalgebra.toSubmodule O)
  have hnext : ∀ O, Ok O → ∃ O' : Subalgebra (MvPolynomial τ ℚ) L, (O' : Set L) = multiplierSet (principalRadical O D) ∧
      O ≤ O' ∧ (Subalgebra.toSubmodule O').FG ∧
      (ProofSteps (Subalgebra.toSubmodule O) → ProofSteps (Subalgebra.toSubmodule O')) ∧
      (O' ≤ O → ∀ x : L, IsIntegral (MvPolynomial τ ℚ) x → x ∈ O) :=
    fun O hO => hFinite49 τ L O D hO.1 hD fun x hx => hO.2.1 (hSub6 x hx)
  let nextStep : {O // Ok O} → {O // Ok O} := fun O =>
    ⟨Classical.choose (hnext O.1 O.2), (Classical.choose_spec (hnext O.1 O.2)).2.2.1,
      O.2.2.1.trans (Classical.choose_spec (hnext O.1 O.2)).2.1,
      (Classical.choose_spec (hnext O.1 O.2)).2.2.2.1 O.2.2.2⟩
  have hFG : (Subalgebra.toSubmodule baseOrder).FG := by
    rw [hSpanEq39]; exact Submodule.fg_span (Set.finite_range e)
  let seq : ℕ → {O // Ok O} := fun k => nextStep^[k] ⟨baseOrder, hFG, le_rfl, hFiniteRank2⟩
  have hseq : ∀ k, seq (k + 1) = nextStep (seq k) := fun k => Function.iterate_succ_apply' _ _ _
  have hmono : Monotone fun k => Subalgebra.toSubmodule (seq k).1 := by
    refine monotone_nat_of_le_succ fun k => ?_
    rw [hseq k]
    exact (Classical.choose_spec (hnext (seq k).1 (seq k).2)).2.1
  have hP : ∀ k, P (G^[k] m₀) (seq k).1 := by
    intro k
    induction k with
    | zero => exact hP₀
    | succ k ih =>
      rw [hseq k]
      exact hStep17 k _ _ ih (seq k).2.2.1 (Classical.choose_spec (hnext (seq k).1 (seq k).2)).1
  obtain ⟨j, hj, hle⟩ := hCS τ L δ e D (fun k => Subalgebra.toSubmodule (seq k).1) hinj he hD hmono
    (fun i => by
      show e i ∈ Subalgebra.toSubmodule (seq 0).1
      exact hSpanEq39 ▸ Submodule.subset_span (Set.mem_range_self i))
    (fun k => (seq k).2.2.2)
    (fun k x hx => by
      have hint : IsIntegral (MvPolynomial τ ℚ) x := IsIntegral.of_mem_of_fg _ (seq k).2.1 x hx
      rw [← hSpanEq39]; exact hSub6 x hint)
  refine ⟨j, hj, (seq j).1, hP j, (seq j).2.2.1, (seq j).2.1, ?_⟩
  have h := (Classical.choose_spec (hnext (seq j).1 (seq j).2)).2.2.2.2
  rw [hseq j] at hle
  exact h hle

end ModelDiscriminant
end ArithmeticCore.Specialization12
