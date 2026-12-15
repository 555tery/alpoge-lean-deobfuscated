/- Reading edition
Shows that an integral basis change implies stability of the local image of every finite
basic element at each prime.
-/

import P.NumberFields.I.IntegralBasisChangeLocalOperationsPart2

open scoped ENNReal
noncomputable section
namespace ArithmeticCore.NumberFields
open AuxiliaryTheory NumberField Module

variable {A : ArithmeticModel} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : ArithmeticModel2 A F}
namespace IntegralBasisChange2

theorem isStable_nu (h : IntegralBasisChange2 (ω := ω) B) (ℓ : Nat.Primes) (y : B.M.F) (hy : B.isFiniteBasic y) :
    B.IsStableUnderIntegers ℓ ((B.pl ℓ).nu2 y) := by
  intro a
  set v := B.pl ℓ
  set t : Matrix Unit Unit (𝓞 F) := Matrix.of fun _ _ => a
  set P := h.pow ℓ
  have hOpLe := v.lubMapSpec y.center2 (Filtration2.finite_range_shift hy.1 _)
  change B.op ℓ t (v.lubMap y.center2).pt.1 ≤ (v.lubMap y.center2).pt.1
  set N := (v.lubMap y.center2).pt.1
  have hS : ∀ S, B.op ℓ t (v.placeImage S) ≤ v.placeImage S := fun S => by
    rw [← B.embeddingEq ℓ S]
    refine (B.op_sub ℓ t S).trans (B.placeImage ℓ |>.monotone ?_)
    have ht : toFieldMatrix t = (algebraMap (𝓞 F) F a) • (1 : Matrix Unit Unit F) := by
      ext i j; simp [t, toFieldMatrix]
    rw [ht]
    exact (SubmoduleModel.Sub.map_smul_matrix_le _ _ S).trans_eq (SubmoduleModel.Sub.map_one2 S)
  have hC : ∀ S, B.op ℓ t (v.placeImage S) ∈ v.T.C Unit := fun S => by
    rw [P.mem, h.e_op]
    exact (A.pl ℓ).T.mapMem _ _ ((P.mem _).1 (v.pure S).1)
  have hX : ∀ β : ℝ, B.op ℓ t (v.T.scale2 (-β) (v.placeImage (y.center2.step β))) ≤ N := fun β => by
    rw [h.op_scaled_rel_le ℓ t (-β) (v.pure _).1]
    exact ((v.T.shift_le_shift_iff (-β) (hC _) (v.pure _).1).2 (hS _)).trans (hOpLe.1 ⟨β, rfl⟩)
  rw [← (P.e Unit).le_iff_le, h.e_op]
  have h1 := ((P.e Unit).isLUB_image' (s := Set.range _)).2 hOpLe
  have h2 := (SubmoduleModel.Sub.gc_map_comap2 (restrictScalarsMatrix ω t)).isLUB_l_image h1
  refine h2.2 ?_
  rintro _ ⟨_, ⟨_, ⟨β, rfl⟩, rfl⟩, rfl⟩
  rw [← h.e_op, (P.e Unit).le_iff_le]
  exact hX β

end IntegralBasisChange2

end ArithmeticCore.NumberFields
