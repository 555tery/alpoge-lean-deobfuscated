/- Reading edition
Defines tensors integrally equivalent to canonical diagonal-product tensors, proves
transitivity of integral equivalence, and establishes nonvanishing, integrality, and
closure under tensor products, powers, and diagonal indicators.
-/

module

public import P.Auxiliary.P.PadicTensorDecompositionCosts

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation
variable {V : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ}

private theorem equivalent_trans (h : Equivalent S T) (h' : Equivalent T U) : Equivalent S U := ⟨h.1.trans h'.1, h'.2.trans h.2⟩

def IsDiagonalEquiv (T : (∀ v, Y v) → ℚ) : Prop := ∃ w : DiagonalProductData V, Equivalent w.toTensor2 T

namespace IsDiagonalEquiv

theorem toTensor2 (z : DiagonalProductData V) : IsDiagonalEquiv z.toTensor2 := ⟨z, IntRestricts.refl2 _, IntRestricts.refl2 _⟩

theorem congr (h : IsDiagonalEquiv S) (e : Equivalent S T) : IsDiagonalEquiv T := let ⟨w, hw⟩ := h; ⟨w, equivalent_trans hw e⟩

theorem ne_zero_of_ne_zero (h : IsDiagonalEquiv T) : T ≠ 0 := let ⟨w, hw⟩ :=
    h; hw.1.upper_companion.ne_zero_of_ne_zero w.diagonal_product_ne_zero

theorem curve_coordinates_integral_over_x (h : IsDiagonalEquiv T) : Integral T := let ⟨w, hw⟩ :=
    h; hw.2.curve_coordinates_integral_over_x w.curve_coordinates_integral_over_x

private theorem big_tensor_diagonal_equiv {ι : Type} [Fintype ι] [DecidableEq ι] (S : ι → Finset V) (n : ι → ℕ) :
    IsDiagonalEquiv (bigTensor (X := fun i _ => Fin (n i + 1)) fun i => diagonalIndicator (S i)) := by
  let e := (Fintype.equivFin ι).symm
  refine ⟨⟨_, fun k => S (e k), fun k => n (e k)⟩,
    Equivalent.of_equiv3 (fun _ => Equiv.piCongrLeft (fun i => Fin (n i + 1)) e) fun x => ?_⟩
  rw [bigTensor, ← e.prod_comp]
  simp only [Equiv.piCongrLeft_apply_apply]
  rfl

protected theorem bigTensor {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → V → Type} [∀ i v, Fintype (X i v)]
    {T : ∀ i, (∀ v, X i v) → ℚ} (h : ∀ i, IsDiagonalEquiv (T i)) : IsDiagonalEquiv (bigTensor T) := by
  choose z hz using h
  refine IsDiagonalEquiv.congr ?_ ⟨IntRestricts.bigTensor fun i => (hz i).1, IntRestricts.bigTensor fun i => (hz i).2⟩
  refine (big_tensor_diagonal_equiv (fun p : Σ i, Fin (z i).m => (z p.1).S p.2) fun p => (z p.1).n p.2).congr
    (Equivalent.of_equiv3 (fun _ => Equiv.piCurry fun i j => Fin ((z i).n j + 1)) fun x => ?_)
  rw [bigTensor, Fintype.prod_sigma]
  rfl

protected theorem scale2 (h : IsDiagonalEquiv T) (n : ℕ) : IsDiagonalEquiv (scale2 n T) := IsDiagonalEquiv.bigTensor (X :=
    fun _ : Fin n => Y) fun _ => h

protected theorem tensor2 (hS : IsDiagonalEquiv S) (hT : IsDiagonalEquiv T) : IsDiagonalEquiv (tensor2 S T) := by
  obtain ⟨z, hz⟩ := hS
  obtain ⟨w, hw⟩ := hT
  refine IsDiagonalEquiv.congr ?_ ⟨hz.1.tensor2 hw.1, hz.2.tensor2 hw.2⟩
  exact (IsDiagonalEquiv.bigTensor fun b : Bool => toTensor2 (cond b z w)).congr
    ⟨IntRestricts.sub' (fun _ x => (x true, x false)) fun x => Fintype.prod_bool _,
      IntRestricts.sub' (fun _ x b => match b with | true => x.1 | false => x.2) fun x => by
        rw [AuxiliaryTheory.bigTensor, Fintype.prod_bool]
        rfl⟩

protected theorem diagonalIndicator {M : Type} [Fintype M] [DecidableEq M] [Nonempty M] (S : Finset V) :
    IsDiagonalEquiv (diagonalIndicator (A := M) S) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := M))
  refine IsDiagonalEquiv.congr (S := diagonalIndicator (A := Fin (n + 1)) S) ?_
    ⟨diagonal_le_of_card_le S (by simp [hn]), diagonal_le_of_card_le S (by simp [hn])⟩
  exact ⟨⟨1, fun _ => S, fun _ => n⟩, tensorPow_one _⟩

end IsDiagonalEquiv
end AuxiliaryTheory.PlanarValuation
