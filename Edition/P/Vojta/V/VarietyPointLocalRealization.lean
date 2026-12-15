/- Reading edition
Realizes a variety point by evaluation on its local ring, proves agreement of values, and
shows that the local ring generates the function field.
-/

import P.Vojta.A.AtlasValuationAndHeightTransfer
import P.Arithmetic.L.LocalRingsAndPointEvaluation

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly
open AlgebraicGeometry ArithmeticCore.Complete2 ArithmeticCore.V.SchemeSetting2

namespace VarietyPointLocalRealization
variable {k : Type} [Field k] {V : Variety2 k} {F : Type} [Field F] [Algebra k F]

def localRingEval (P : V.RationalPoint2 F) : localRing2 P.pt →+* F :=
  P.eval.comp (RingEquiv.ofLeftInverse
    (Function.leftInverse_invFun (stalk_algebraMap_injective P.pt))).symm.toRingHom

theorem local_ring_eval_stalk (P : V.RationalPoint2 F) (a : V.X.presheaf.stalk P.pt)
    (h : algebraMap _ V.K a ∈ localRing2 P.pt) : localRingEval P ⟨_, h⟩ = P.eval a := by
  change P.eval (Function.invFun _ (algebraMap _ V.K a)) = P.eval a
  rw [Function.leftInverse_invFun (stalk_algebraMap_injective P.pt) a]

def localRingPoint (P : V.RationalPoint2 F) : ArithmeticCore.V.RationalPoint2 V.K F := ⟨localRing2 P.pt, localRingEval P⟩

theorem local_ring_point_val_eq (P : V.RationalPoint2 F) : (localRingPoint P).val = P.value2 := by
  funext y
  rw [ArithmeticCore.V.RationalPoint2.val]
  split_ifs with hy
  · obtain ⟨a, rfl⟩ := hy
    rw [Variety2.RationalPoint2.value_algebraMap_stalk]
    exact local_ring_eval_stalk P a _
  · exact (Function.extend_apply' (g := P.eval) (e' := (0 : V.K → F)) _ hy).symm

theorem local_ring_point_is_local (P : V.RationalPoint2 F) : Main7.InvMemOfValNeZero (localRingPoint P) := by
  intro f _ hf
  rw [local_ring_point_val_eq] at hf
  exact (P.value_ne_zero_iff_isUnitAt.1 hf).2.2

theorem local_ring_subfield_closure_eq_top (x : V.X) : Subfield.closure (localRing2 x : Set V.K) = ⊤ := by
  refine eq_top_iff.2 fun f _ => ?_
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := V.X.presheaf.stalk x) f
  exact Subfield.div_mem _ (Subfield.subset_closure ⟨a, rfl⟩) (Subfield.subset_closure ⟨b, rfl⟩)

end VarietyPointLocalRealization

theorem variety_point_local_realization : VarietyPointLocalRealization := by
  intro k _ _ V F _ _ P
  exact ⟨VarietyPointLocalRealization.localRingPoint P, VarietyPointLocalRealization.local_ring_point_val_eq P, fun _ => Iff.rfl,
    VarietyPointLocalRealization.local_ring_point_is_local P, VarietyPointLocalRealization.local_ring_subfield_closure_eq_top P.pt⟩

end ArithmeticCore.V.AtlasAssembly
