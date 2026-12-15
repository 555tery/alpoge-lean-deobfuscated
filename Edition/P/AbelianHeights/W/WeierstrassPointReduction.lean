/- Reading edition
Studies the Weierstrass curve with coefficients a and 1, showing a distinguished nonzero
three torsion point and that compatible integral coordinate lifts respect negation,
addition, and residue reduction.
-/

import Mathlib

noncomputable section
namespace ArithmeticCore.AbelianHeights2.TensorValuationExtension
open WeierstrassCurve WeierstrassCurve.Projective

variable {R F k : Type} [CommRing R] [Field F] [Field k] {a : R} {φ : R →+* F} {ρ : R →+* k}
def model5 (a : R) : Projective R := ⟨a, 0, 1, 0, 0⟩
abbrev CoordinateFamily (a : R) (φ : R →+* F) : Type := ((model5 a).map φ).Point
def Orthogonal2 (y z : Fin 3 → R) : Prop := ∀ i j, y i * z j = y j * z i
variable {P Q : CoordinateFamily a φ} {P' Q' : CoordinateFamily a ρ} {r : Ideal R} {y z : Fin 3 → R}

theorem point_class_eq_iff_orthogonal {u v : Fin 3 → F} (hu : u ≠ 0) (hWitness : v ≠ 0) : (⟦u⟧ : PointClass F) =
    ⟦v⟧ ↔ Orthogonal2 u v := by
  refine ⟨fun h i j => ?_, fun h => ?_⟩
  · obtain ⟨c, rfl⟩ := Quotient.exact h
    simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul]
    ring
  obtain ⟨j, e⟩ := Function.ne_iff.1 hWitness
  have : u = (u j / v j) • v := funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← h, mul_div_cancel_right₀ _ e]
  rw [this]
  exact smul_eq v (Ne.isUnit (left_ne_zero_of_smul (this ▸ hu)))
theorem ne_zero_and_equation_of_point {u : Fin 3 → F} (h : P.point = ⟦u⟧) : u ≠ 0 ∧ ((model5 a).map φ).Equation u := by
  have := (nonsingularLift_iff u).1 (h ▸ P.nonsingular)
  exact ⟨by rintro rfl; simp [nonsingular_iff] at this, this.1⟩
theorem exists_point_of_equation_of_is_unit_delta (hΔ : IsUnit (model5 a).Δ) (e : (model5 a).Equation z) (ne :
    ρ ∘ z ≠ 0) : ∃ P : CoordinateFamily a ρ, P.point
    = ⟦ρ ∘ z⟧ := by
  refine ⟨⟨(nonsingularLift_iff _).2 ?_⟩, rfl⟩
  have e := e.map ρ
  generalize ρ ∘ z = u at e ne
  by_cases h : u 2 = 0
  · have x := X_eq_zero_of_Z_eq_zero e h
    refine (nonsingular_of_Z_eq_zero h).2 ⟨e, .inr fun q => ne (funext fun i => ?_)⟩
    fin_cases i
    exacts [x, by simpa [x] using q, h]
  · exact (nonsingular_of_Z_ne_zero h).2 ((Affine.equation_iff_nonsingular_of_Δ_ne_zero
      (((model5 a).map_Δ ρ).trans_ne (hΔ.map ρ).ne_zero)).1 ((equation_of_Z_ne_zero h).1 e))

def affineOrigin (a : R) (φ : R →+* F) : CoordinateFamily a φ :=
  ⟨(nonsingularLift_iff (φ ∘ ![0, 0, 1])).2 (by simp [nonsingular_iff, equation_iff, model5])⟩
theorem basePoint_ne_zero : affineOrigin a φ ≠ 0 := fun h => by
  obtain ⟨u, hu⟩ := Quotient.exact (congrArg Point.point h)
  simpa using congrFun hu 2
theorem basePoint_add_self_eq_neg : affineOrigin a φ + affineOrigin a φ = -affineOrigin a φ := Point.ext (by
  change (⟦((model5 a).map φ).add _ _⟧ : PointClass F) = ⟦((model5 a).map φ).neg _⟧
  rw [add_self]
  congr 1
  simp [dblXYZ, dblX, dblY, dblZ, negDblY, negY, Projective.neg, model5])

def ShareProjectiveRepresentative (P : CoordinateFamily a φ) (P' : CoordinateFamily a ρ) : Prop := ∃ z : Fin 3 →
    R, P.point = ⟦φ ∘ z⟧ ∧ P'.point = ⟦ρ ∘ z⟧
theorem ShareProjectiveRepresentative.neg2 : ShareProjectiveRepresentative P P' → ShareProjectiveRepresentative (-P)
    (-P') := fun ⟨z, h, h'⟩ => ⟨(model5 a).neg z, by
  rw [Point.neg_point, Point.neg_point, h, h', negMap_eq, negMap_eq, Projective.map_neg, Projective.map_neg]
  exact ⟨rfl, rfl⟩⟩
variable (hφ : Function.Injective φ)
include hφ
theorem orthogonal_of_same_point (h : P.point = ⟦φ ∘ y⟧) (h' : P.point = ⟦φ ∘ z⟧) : Orthogonal2 y z := fun i j => hφ (by
  simpa only [map_mul, Function.comp] using (point_class_eq_iff_orthogonal (ne_zero_and_equation_of_point h).1
      (ne_zero_and_equation_of_point h').1).1 (h.symm.trans h') i j)
theorem ShareProjectiveRepresentative.add_of_ne : ShareProjectiveRepresentative P P' →
    ShareProjectiveRepresentative Q Q' → P' ≠ Q' → ShareProjectiveRepresentative (P + Q) (P' + Q') := by
  rintro ⟨y, h, h'⟩ ⟨z, e, e'⟩ ne
  refine ⟨(model5 a).addXYZ y z, ?_⟩
  rw [Point.add_point, Point.add_point, h, h', e, e', addMap_eq, addMap_eq, add_of_not_equiv,
      add_of_not_equiv, map_addXYZ,
    map_addXYZ]
  · exact ⟨rfl, rfl⟩
  · exact fun q => ne (Point.ext (h'.trans ((Quotient.sound q).trans e'.symm)))
  · exact fun q => ne (Point.ext (h'.trans (((point_class_eq_iff_orthogonal (ne_zero_and_equation_of_point h').1
      (ne_zero_and_equation_of_point e').1).2 fun i j => by
      simpa only [map_mul, Function.comp] using congrArg ρ (orthogonal_of_same_point hφ h (h.trans (Quotient.sound q)) i
          j)).trans e'.symm)))
theorem ShareProjectiveRepresentative.shift (h : ShareProjectiveRepresentative P P') : ShareProjectiveRepresentative (P +
    affineOrigin a φ) (P' + affineOrigin a ρ) := by
  have o : ShareProjectiveRepresentative (affineOrigin a φ) (affineOrigin a ρ) := ⟨_, rfl, rfl⟩
  rcases ne_or_eq P' (affineOrigin a ρ) with e | rfl
  · exact h.add_of_ne hφ o e
  have := (h.add_of_ne hφ o.neg2 fun q => basePoint_ne_zero (add_eq_left.1 (basePoint_add_self_eq_neg.trans
      q.symm))).add_of_ne hφ o.neg2 (by
      simpa using basePoint_ne_zero)
  rwa [add_assoc, add_assoc, ← neg_add, ← neg_add, basePoint_add_self_eq_neg, basePoint_add_self_eq_neg, neg_neg, neg_neg] at this
theorem ShareProjectiveRepresentative.add (h : ShareProjectiveRepresentative P P') (h' :
    ShareProjectiveRepresentative Q Q') : ShareProjectiveRepresentative (P + Q) (P' + Q') := by
  rcases ne_or_eq P' Q' with e | rfl
  · exact h.add_of_ne hφ h' e
  have := ((h.add_of_ne hφ (h'.shift hφ) (by simpa using basePoint_ne_zero)).shift hφ).shift hφ
  simpa only [add_assoc, basePoint_add_self_eq_neg, neg_add_cancel, add_zero] using this

def FieldInequalityAt (r : Ideal R) (P : CoordinateFamily a φ) : Prop := ∃ z : Fin 3 → R, P.point = ⟦φ ∘ z⟧ ∧ ∃ i, z i ∉ r
variable (hΔ : IsUnit (model5 a).Δ) [r.IsPrime]
include hΔ
theorem exists_residue_point_of_coord_not_mem (h : P.point = ⟦φ ∘ z⟧) {i} (m : z i ∉ r) :
    ∃ P' : CoordinateFamily a (algebraMap R r.ResidueField), P'.point = ⟦algebraMap R _ ∘ z⟧ :=
  exists_point_of_equation_of_is_unit_delta hΔ ((map_equation _ hφ z).1 (ne_zero_and_equation_of_point h).2) fun q =>
      m (Ideal.algebraMap_residueField_eq_zero.1 (congrFun q i))
theorem FieldInequalityAt.sub2 : FieldInequalityAt r P → FieldInequalityAt r Q → FieldInequalityAt r (P - Q) := by
  rintro ⟨y, h, _, m⟩ ⟨z, e, _, n⟩
  obtain ⟨_, h'⟩ := exists_residue_point_of_coord_not_mem hφ hΔ h m
  obtain ⟨_, e'⟩ := exists_residue_point_of_coord_not_mem hφ hΔ e n
  obtain ⟨v, p, q⟩ := ShareProjectiveRepresentative.add hφ ⟨y, h, h'⟩ (ShareProjectiveRepresentative.neg2 ⟨z, e, e'⟩)
  exact ⟨v, (sub_eq_add_neg P Q).symm ▸ p, (Function.ne_iff.1 (ne_zero_and_equation_of_point q).1).imp fun i =>
    mt Ideal.algebraMap_residueField_eq_zero.2⟩
theorem exists_sub_coords_of_congruent (h : P.point = ⟦φ ∘ y⟧) (e : Q.point = ⟦φ ∘ z⟧) (c : ∀ i, y i - z i ∈ r) {i} (m : y i ∉ r) :
    ∃ v : Fin 3 → R, (P - Q).point = ⟦φ ∘ v⟧ ∧ v 1 ∉ r := by
  obtain ⟨P', h'⟩ := exists_residue_point_of_coord_not_mem hφ hΔ h m
  obtain ⟨v, p, q⟩ := ShareProjectiveRepresentative.add hφ ⟨y, h, h'⟩ (ShareProjectiveRepresentative.neg2 ⟨z,
      e, h'.trans (congrArg _ (funext fun i => sub_eq_zero.1
    ((map_sub _ _ _).symm.trans (Ideal.algebraMap_residueField_eq_zero.2 (c i)))))⟩)
  rw [add_neg_cancel] at q
  obtain ⟨u, hu⟩ := Quotient.exact q
  exact ⟨v, (sub_eq_add_neg P Q).symm ▸ p, fun s => by
    simpa [Ideal.algebraMap_residueField_eq_zero.2 s] using congrFun hu 1⟩

end ArithmeticCore.AbelianHeights2.TensorValuationExtension
