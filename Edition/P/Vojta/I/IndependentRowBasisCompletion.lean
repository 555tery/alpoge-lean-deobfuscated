/- Reading edition
Extends independent rows to an invertible square matrix by selecting additional rows from
a second family that together with the first spans the ambient space.
-/

import P.Vojta.S.ScaledTangentGeneratorsAndPlaceBounds

namespace ArithmeticCore.V.AtlasAssembly.TangentMinorPlaceSumAssembly
open Matrix

theorem exists_strict_preserving_rel {F σ : Type} [Field F] [Fintype σ] [DecidableEq σ] {s r : ℕ}
    (P : Matrix (Fin s) σ F) (G : Matrix (Fin r) σ F) (hP : LinearIndependent F fun a => P a)
    (hSpanSum2 : ∀ z : σ → F, ∃ y y', z = y ᵥ* P + y' ᵥ* G) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (g : κ → Fin r) (e : σ ≃ Fin s ⊕ κ),
      ((Matrix.of (Sum.elim (fun a => P a) fun c => G (g c))).submatrix e id).det ≠ 0 := by
  classical
  set v : Fin s ⊕ Fin r → σ → F := Sum.elim (fun a => P a) fun c => G c with hWitness
  have hs : LinearIndepOn F v (Set.range Sum.inl) := by
    rw [linearIndepOn_range_iff Sum.inl_injective]
    exact hP
  obtain ⟨b, -, hsb, hBasisIndep2, hb⟩ := exists_linearIndepOn_extension hs (Set.subset_univ _)
  let κ : Type := {c : Fin r // Sum.inr c ∈ b}
  let f : Fin s ⊕ κ → Fin s ⊕ Fin r := Sum.map id Subtype.val
  have hf : Function.Injective f :=
    Sum.map_injective.2 ⟨Function.injective_id, Subtype.val_injective⟩
  have hrange : Set.range f = b := by
    ext x
    constructor
    · rintro ⟨a | c, rfl⟩
      · exact hsb ⟨a, rfl⟩
      · exact c.2
    · intro hx
      rcases x with a | c
      · exact ⟨Sum.inl a, rfl⟩
      · exact ⟨Sum.inr ⟨c, hx⟩, rfl⟩
  set w : Fin s ⊕ κ → σ → F := Sum.elim (fun a => P a) fun c => G c.1 with hw
  have hwv : w = v ∘ f := by
    funext x
    rcases x with a | c <;> rfl
  have hli : LinearIndependent F w := by
    rw [hwv, ← linearIndepOn_range_iff hf, hrange]
    exact hb
  rw [← hrange, ← Set.range_comp, ← hwv] at hBasisIndep2
  have htop : ⊤ ≤ Submodule.span F (Set.range w) := by
    intro z _
    obtain ⟨y, y', rfl⟩ := hSpanSum2 z
    rw [vecMul_eq_sum, vecMul_eq_sum]
    refine add_mem (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_)
      (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_)
    · exact hBasisIndep2 ⟨Sum.inl i, Set.mem_univ _, rfl⟩
    · exact hBasisIndep2 ⟨Sum.inr i, Set.mem_univ _, rfl⟩
  have hcard : Fintype.card σ = Fintype.card (Fin s ⊕ κ) := by
    rw [← Module.finrank_fintype_fun_eq_card F, Module.finrank_eq_card_basis (Module.Basis.mk hli htop)]
  refine ⟨κ, inferInstance, inferInstance, Subtype.val, Fintype.equivOfCardEq hcard, ?_⟩
  have hunit : IsUnit ((Matrix.of w).submatrix (Fintype.equivOfCardEq hcard) id) := by
    rw [← linearIndependent_rows_iff_isUnit]
    exact hli.comp _ (Fintype.equivOfCardEq hcard).injective
  exact ((isUnit_iff_isUnit_det _).1 hunit).ne_zero

end ArithmeticCore.V.AtlasAssembly.TangentMinorPlaceSumAssembly
