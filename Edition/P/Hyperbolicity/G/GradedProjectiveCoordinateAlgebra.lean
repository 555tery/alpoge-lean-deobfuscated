/- Reading edition
Constructs the graded algebra of powers of the coordinate span and proves that evaluation
detects zero on each homogeneous component and recovers the original coordinates.
-/

import P.Hyperbolicity.P.ProjectiveHyperbolicityAndValuativeForms

noncomputable section

open DirectSum HomogeneousLocalization ArithmeticCore.V.SchemeSetting2

namespace ArithmeticCore.Hyperbolic2.ProjectiveModelCharts

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def coordinateSpan (Y : ImportedModel k K) : Submodule k K := Submodule.span k (Set.range Y.x)

abbrev GradedCoordinateAlgebra (Y : ImportedModel k K) : Type := ⨁ d : ℕ, ↥(coordinateSpan Y ^ d)

def gradedPiece2 (Y : ImportedModel k K) (d : ℕ) : Submodule k (GradedCoordinateAlgebra Y) :=
  LinearMap.range (DirectSum.lof k ℕ (fun d => ↥(coordinateSpan Y ^ d)) d)

variable (Y : ImportedModel k K)

lemma direct_sum_of_mem_component (d : ℕ) (v : ↥(coordinateSpan Y ^ d)) : DirectSum.of _ d v ∈ gradedPiece2 Y d :=
  ⟨v, rfl⟩

instance instGradedMonoidComponents : SetLike.GradedMonoid (gradedPiece2 Y) where
  one_mem := ⟨1, rfl⟩
  mul_mem := by
    rintro i j _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨⟨(a : K) * b, SetLike.mul_mem_graded a.2 b.2⟩,
      (DirectSum.of_mul_of (A := fun d => ↥(coordinateSpan Y ^ d)) a b).symm⟩

def decomposeHom : GradedCoordinateAlgebra Y →+ ⨁ d, gradedPiece2 Y d :=
  DirectSum.toAddMonoid fun d =>
    (DirectSum.of (fun d => ↥(gradedPiece2 Y d)) d).comp
      (LinearMap.rangeRestrict (DirectSum.lof k ℕ (fun d => ↥(coordinateSpan Y ^ d)) d)).toAddMonoidHom

lemma decompose_direct_sum_of (d : ℕ) (v : ↥(coordinateSpan Y ^ d)) :
    decomposeHom Y (DirectSum.of _ d v) =
      DirectSum.of (fun d => ↥(gradedPiece2 Y d)) d ⟨_, direct_sum_of_mem_component Y d v⟩ := by
  simp [decomposeHom]
  rfl

instance gradedDecomposition : DirectSum.Decomposition (gradedPiece2 Y) where
  decompose' := decomposeHom Y
  left_inv a := by
    induction a using DirectSum.induction_on with
    | zero => simp
    | of d v => rw [decompose_direct_sum_of]; simp
    | add a b ha hb => rw [map_add, map_add, ha, hb]
  right_inv a := by
    induction a using DirectSum.induction_on with
    | zero => simp
    | of d v =>
      obtain ⟨v, w, rfl⟩ := v
      rw [DirectSum.coeAddMonoidHom_of]
      exact decompose_direct_sum_of Y d w
    | add a b ha hb => rw [map_add, map_add, ha, hb]

instance instGradedRingComponents : GradedRing (gradedPiece2 Y) where

lemma exists_direct_sum_of_of_mem {d : ℕ} {a : GradedCoordinateAlgebra Y} (ha : a ∈ gradedPiece2 Y d) :
    ∃ v, a = DirectSum.of _ d v := by
  obtain ⟨v, rfl⟩ := ha
  exact ⟨v, rfl⟩

def value2 : GradedCoordinateAlgebra Y →ₐ[k] K := DirectSum.coeAlgHom (fun d => coordinateSpan Y ^ d)

@[simp] lemma value_direct_sum_of (d : ℕ) (v : ↥(coordinateSpan Y ^ d)) : value2 Y (DirectSum.of _ d v) = v :=
  DirectSum.coeAlgHom_of _ _ _

lemma eq_zero_of_homogeneous_value_zero {d : ℕ} {a : GradedCoordinateAlgebra Y} (ha : a ∈ gradedPiece2 Y d) (h : value2 Y a = 0) :
    a = 0 := by
  obtain ⟨v, rfl⟩ := exists_direct_sum_of_of_mem Y ha
  rw [value_direct_sum_of] at h
  rw [show v = 0 from Subtype.ext h, map_zero]

lemma coord_mem_span_pow_one (b : Fin (Y.M + 1)) : Y.x b ∈ coordinateSpan Y ^ 1 := by
  rw [pow_one]
  exact Submodule.subset_span ⟨b, rfl⟩

def coord2 (b : Fin (Y.M + 1)) : GradedCoordinateAlgebra Y := DirectSum.of _ 1 ⟨Y.x b, coord_mem_span_pow_one Y b⟩

lemma coord_mem_gradedPiece_one (b : Fin (Y.M + 1)) : coord2 Y b ∈ gradedPiece2 Y 1 := direct_sum_of_mem_component Y 1 _

@[simp] lemma value_coord (b : Fin (Y.M + 1)) : value2 Y (coord2 Y b) = Y.x b := value_direct_sum_of Y 1 _

end ArithmeticCore.Hyperbolic2.ProjectiveModelCharts
