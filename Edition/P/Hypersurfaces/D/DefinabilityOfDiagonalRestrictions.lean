/- Reading edition
Expresses diagonal restrictions as formulas by selecting entries and quantifying over a
bounded positive integer and polynomial values witnessing a linear combination.
-/

import P.Hypersurfaces.F.FormulaClosureAndEffectiveFormResults
import P.Hypersurfaces.D.DefinabilityApiReexports

set_option autoImplicit false
noncomputable section
namespace SmoothHypersurfaces2.Vojta
open Complexes.FirstOrder3 Complexes.IndexedDefinability DefinabilityApi
namespace DiagonalRestrictionFormulas
variable (K : GaloisBasis) (V : BoundedValueFormulas) {Γ : EncodedContext} {J κ : Γ.α → Type} [∀ a, NatCoded (J a)] [∀ a, Fintype (J a)] [∀ a, NatCoded (κ a)]
  {b c N : Γ.α → ℕ} {Y : ∀ a, J a → ℂ} {z Q : ∀ a, Fin (c a) → ℂ}
include K

theorem is_vector_diagonal_eval {h : ∀ a, Fin (c a) → κ a → ℂ} {k : ∀ a, Fin (c a) → κ a}
    (hh : Vec2 Γ fun a (q : Fin (c a) × κ a) => h a q.1 q.2) (hk : Datum2 Γ k) : Vec2 Γ fun a j => h a j (k a j) :=
  isVector_of_coords K fun _ _ m _ hj => (definable_comp_apply2 K m hh (hCofWeight K hj (isIndex_fin_apply K (hSizeBound17 K m hk :) hj :) :) :)

include V
theorem is_formula_val_and_weighted_sum_eq (t : IsPrimrecBoundedIndex Γ J) (hb : bigN Γ b) (hc : bigN Γ c) (hN : bigN Γ N) (hY : Vec2 Γ Y) (hz : Vec2 Γ z) (hQ : Vec2 Γ Q) :
    IsFormula Γ fun a => (∀ j, Val (b a) (Y a) (Q a j)) ∧ (N a : ℂ) = ∑ j, z a j * Q a j := by
  have s1 := hActive K (sort_fin2 K hc) (Φ := fun a j => Val (b a) (Y a) (Q a j)) fun Δ σ m j hj =>
    (V Δ (fun e => J (σ e)) (hOrth3 K m t) (fun e => b (σ e)) (fun e => Y (σ e)) (fun e => Q (σ e) (j e)) (is_nat_comp K m hb)
      (isVector_pullback K m hY :) (definable_comp_apply2 K m hQ hj :)).1
  have s2 := eq K (is_scalar_nat_cast K hN) (scaleChain K (sort_fin2 K hc) (segmentProfile K hz hQ))
  exact isFormula_and2 K s1 s2

theorem bounded_linear_combination_is_formula (t : IsPrimrecBoundedIndex Γ J) (hb : bigN Γ b) (hc : bigN Γ c) (hY : Vec2 Γ Y) (hz : Vec2 Γ z) :
    IsFormula Γ fun a => ∃ N ≤ b a, 0 < N ∧ ∃ Q : Fin (c a) → ℂ, (∀ j, Val (b a) (Y a) (Q j)) ∧ (N : ℂ) = ∑ j, z a j * Q j :=
  isFormula_exists_le K hb (Φ := fun a N => 0 < N ∧ ∃ Q : Fin (c a) → ℂ, (∀ j, Val (b a) (Y a) (Q j)) ∧ (N : ℂ) = ∑ j, z a j * Q j)
    fun _ σ m N hN => isFormula_and2 K (hLogNorm3 K (constants6 1) hN :) (is_formula_exists_vector K (sort_fin2 K (is_nat_comp K m hc))
      (Φ := fun e Q => (∀ j, Val (b (σ e)) (Y (σ e)) (Q j)) ∧ (N e : ℂ) = ∑ j, z (σ e) j * Q j) fun _ _ m' _ hQ =>
        (is_formula_val_and_weighted_sum_eq K V (hOrth3 K (computable_comp3 K m m') t :) (is_nat_comp K (computable_comp3 K m m') hb) (is_nat_comp K (computable_comp3 K m m') hc) (is_nat_comp K m' hN) (isVector_pullback K (computable_comp3 K m m') hY :)
          (isVector_pullback K (computable_comp3 K m m') hz :) hQ :))
end DiagonalRestrictionFormulas

theorem diagonal_restriction_is_formula : GaloisBasis → FormulaClosureProperties → BoundedValueFormulas → DiagonalRestrictionFormulas2 := by
  intro K _ V Γ ι _ _ t κ _ _ b c y h h' u hb hc hy hh hh'
  refine hActive K (isType_fin_arrow K u hc) (Φ := fun a k => ∃ N ≤ b a, 0 < N ∧ ∃ Q : Fin (c a) → ℂ,
    (∀ j, Val (b a) (Sum.elim (y a) (Sum.elim (fun j => h a j (k j)) fun j => h' a j (k j))) (Q j)) ∧
      (N : ℂ) = ∑ j, h a j (k j) * Q j) fun Δ σ m k hk => ?_
  have f := sort_fin2 K (is_nat_comp K m hc)
  have z := DiagonalRestrictionFormulas.is_vector_diagonal_eval K (h := fun e => h (σ e)) (isVector_pullback K m hh :) hk
  have z' := DiagonalRestrictionFormulas.is_vector_diagonal_eval K (h := fun e => h' (σ e)) (isVector_pullback K m hh' :) hk
  have s := DiagonalRestrictionFormulas.bounded_linear_combination_is_formula K V (is_index_sum K (hOrth3 K m t) (is_index_sum K f f)) (is_nat_comp K m hb) (is_nat_comp K m hc)
    (isVector_sum_elim K (hOrth3 K m t) (isVector_pullback K m hy :) (isVector_sum_elim K f z z')) z
  exact s

end SmoothHypersurfaces2.Vojta
