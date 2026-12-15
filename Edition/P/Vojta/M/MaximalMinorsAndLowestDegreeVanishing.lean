/- Reading edition
Selects independent spanning subfamilies and nonsingular maximal minors, then defines a
criterion for vanishing of lowest-degree coefficients under scaled coordinate derivations.
-/

import P.Vojta.E.EffectiveAlgebraicSizePredicates

section

noncomputable section
namespace ArithmeticCore.V.Vojta.Size2
open MvPolynomial

namespace BoundedLinearSolution

theorem exists_linear_independent_subfamily_span_eq2 {K V α : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (u : α → V) :
    ∃ (r : ℕ) (f : Fin r → α), LinearIndependent K (u ∘ f) ∧
      Submodule.span K (Set.range (u ∘ f)) = Submodule.span K (Set.range u) := by
  obtain ⟨s, hs, hSpan, hli⟩ := exists_linearIndependent K (Set.range u)
  have hfin : s.Finite := hli.setFinite
  have := hfin.fintype
  let eqv := (Fintype.equivFin s).symm
  have hpre : ∀ k : Fin (Fintype.card s), ∃ a, u a = (eqv k : V) := fun k => hs (eqv k).2
  choose f hf using hpre
  have hcomp : u ∘ f = Subtype.val ∘ eqv := funext hf
  refine ⟨Fintype.card s, f, ?_, ?_⟩
  · rw [hcomp]
    exact hli.comp eqv eqv.injective
  · have hrange : Set.range (u ∘ f) = s := by
      rw [hcomp, Set.range_comp, eqv.range_eq_univ, Set.image_univ, Subtype.range_coe]
    rw [hrange, hSpan]

theorem exists_nonsingular_minor_spanning_rows2 {K μ ι : Type*} [Field K] [Fintype ι] (A : μ → ι → K) :
    ∃ (r : ℕ) (f : Fin r → μ) (e : Fin r → ι), (Matrix.of fun k k' => A (f k) (e k')).det ≠ 0 ∧
      ∀ m, A m ∈ Submodule.span K (Set.range (A ∘ f)) := by
  obtain ⟨r, f, hli, hSpan⟩ := exists_linear_independent_subfamily_span_eq2 (K := K) A
  let B : Matrix (Fin r) ι K := Matrix.of (A ∘ f)
  obtain ⟨r', e, hColEmbedding, hColProperty⟩ := exists_linear_independent_subfamily_span_eq2 (K := K) B.col
  have hr : r' = r := by
    have h1 := finrank_span_eq_card hColEmbedding
    rw [hColProperty, ← Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_row] at h1
    have h2 := finrank_span_eq_card hli
    simp only [Fintype.card_fin] at h1 h2
    rw [← h1]
    exact h2
  subst hr
  refine ⟨r', f, e, ?_, fun m => ?_⟩
  · have hcols : LinearIndependent K (Matrix.of fun k k' => A (f k) (e k')).col := hColEmbedding
    exact ((Matrix.isUnit_iff_isUnit_det _).mp
        (Matrix.linearIndependent_cols_iff_isUnit.mp hcols)).ne_zero
  · rw [hSpan]
    exact Submodule.subset_span ⟨m, rfl⟩

end BoundedLinearSolution

end ArithmeticCore.V.Vojta.Size2

end

end

section

noncomputable section
namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.Size2
open MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.Size2

variable {ι : Type} [DecidableEq ι]

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.Size2

namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.Size2
open MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.Size2

def DerivativeVanishing : Prop := ∀ (S F N : Type) [CommRing S] [Field F] [CharZero F] [Fintype N]
    [DecidableEq N]
  (φ : S →+* F) (z : N → S) (d : S) (D : N → Derivation ℤ S S) (P : MvPolynomial N S) (β : N →₀ ℕ),
  (∀ j, φ (z j) = 0) → φ d ≠ 0 → (∀ k j, D k (z j) = if k = j then d else 0) → eval z P = 0 →
    (∀ β' ∈ P.support, β.degree ≤ β'.degree) → φ (P.coeff β) = 0

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.Size2

end

end
