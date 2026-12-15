/- Reading edition
Shows summing a function of restricted complex embeddings over all embeddings of L equals
the degree [L : K] times the sum over embeddings of K, by fibre counting.
-/

module

public import P.AbelianHeights.H.HeightBaseChangeAndDiscriminants

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Module

private theorem card_embeddings_extending_eq_finrank2 (K L : Type) [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] (τ : K →+* ℂ) [DecidablePred
      fun s : L →+* ℂ => s.comp (algebraMap K L) = τ] :
    (Finset.univ.filter fun s : L →+* ℂ => s.comp (algebraMap K L) = τ).card = finrank K L := by
  let _ : Algebra K ℂ := τ.toAlgebra
  have : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  rw [← AlgHom.card K L ℂ, ← Fintype.card_coe]
  exact Fintype.card_congr
    { toFun := fun s =>
        { toRingHom := s.1
          commutes' := fun r => RingHom.congr_fun (Finset.mem_filter.mp s.2).2 r }
      invFun := fun f => ⟨(f : L →+* ℂ), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, RingHom.ext fun r => f.commutes r⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem sum_embeddings_baseChange : sumEmbeddingsBaseChange := by
  intro K L _ _ _ _ _ f
  classical
  rw [← Finset.sum_fiberwise Finset.univ (fun s : L →+* ℂ => s.comp (algebraMap K L))
    (fun s => f (s.comp (algebraMap K L))), Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => f τ) (fun s hs => by rw [(Finset.mem_filter.mp hs).2]),
    Finset.sum_const, card_embeddings_extending_eq_finrank2 K L τ, nsmul_eq_mul]

end ArithmeticCore.AbelianHeights2
