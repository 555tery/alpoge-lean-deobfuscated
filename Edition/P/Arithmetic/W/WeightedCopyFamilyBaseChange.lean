/- Reading edition
Constructs the base change of a weighted homogeneous polynomial family to a larger field,
computes its values, characterizes the cone condition via partial derivatives, and
transfers regularity and compatibility.
-/

import P.Arithmetic.L.LogTangentFormHeightReductions
import P.Arithmetic.P.ProjectiveTangentFinitenessCriterion

noncomputable section
namespace ArithmeticCore.EffectiveHeights.reductionToHeightBound
open MvPolynomial AmpleCotangent2

theorem map_weighted_homogeneous_shift {R S σ σ' : Type} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) {p : MvPolynomial (σ ⊕ σ') R} {M m : ℕ}
    (hp : p.IsWeightedHomogeneous (Sum.elim (fun _ => ((1, 0) : ℕ × ℕ)) fun _ => (0, 1)) (M, m)) :
    (map f p).IsWeightedHomogeneous (Sum.elim (fun _ => ((1, 0) : ℕ × ℕ)) fun _ => (1, 1))
      (M + m, m) := by
  have key : ∀ d : σ ⊕ σ' →₀ ℕ,
      Finsupp.weight (Sum.elim (fun _ => ((1, 0) : ℕ × ℕ)) fun _ => (1, 1)) d =
        ((Finsupp.weight (Sum.elim (fun _ => ((1, 0) : ℕ × ℕ)) fun _ => (0, 1)) d).1 +
          (Finsupp.weight (Sum.elim (fun _ => ((1, 0) : ℕ × ℕ)) fun _ => (0, 1)) d).2,
          (Finsupp.weight (Sum.elim (fun _ => ((1, 0) : ℕ × ℕ)) fun _ => (0, 1)) d).2) := by
    intro d
    refine Prod.ext ?_ ?_ <;>
      simp only [Finsupp.weight_apply, Finsupp.sum, Prod.fst_sum, Prod.snd_sum,
        ← Finset.sum_add_distrib] <;>
      refine Finset.sum_congr rfl fun i _ => ?_ <;> rcases i with i | i <;> simp
  intro d hd
  rw [coeff_map] at hd
  rw [key, hp fun h => hd (by rw [h, map_zero])]

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

def baseChangeFamily (s : LogTangentForms ρ) (F : Type) [Field F] [Algebra k F] :
    WeightedCopyFamily.LogTangentForms F (∅ : Set (Fin (r + 1))) where
  m := s.m
  W := s.M + s.m
  k := 1
  N := s.N
  σ p := map (algebraMap k F) (s.σ p.1 p.2)
  pos := s.pos
  homogeneous p := by
    convert map_weighted_homogeneous_shift (algebraMap k F) (s.homogeneous p.1 p.2) using 2
    funext l
    cases l
    all_goals simp

theorem baseChangeFamily_value (s : LogTangentForms ρ) (F : Type) [Field F] [Algebra k F] {L : Type}
    [Field L] [Algebra F L] [Algebra k L] [IsScalarTower k F L] (a : Fin s.N) (b : Fin (r + 1))
    (x y : Fin (r + 1) → L) :
    (baseChangeFamily s F).value2 a b x y = aeval (Sum.elim x y) (s.σ a b) := by
  simp only [WeightedCopyFamily.LogTangentForms.value2, baseChangeFamily, Set.mem_empty_iff_false, ite_false]
  exact aeval_map_algebraMap F _ _

theorem cone_map_iff_pderiv_sum {F L : Type} [Field F] [Algebra k F] [Field L] [Algebra F L] [Algebra k L]
    [IsScalarTower k F L] (x y : Fin (r + 1) → L) :
    WeightedCopyFamily.IsTangentVector (fun i => map (algebraMap k F) (ρ i)) x y ↔
      ∀ i, ∑ l, y l * aeval x (pderiv l (ρ i)) = 0 := by
  simp only [WeightedCopyFamily.IsTangentVector, pderiv_map, aeval_map_algebraMap]

theorem base_change_regular_at_point (s : LogTangentForms ρ) {g : MvPolynomial (Fin (r + 1)) k}
    (hs : s.SeparatesTangentDirections g) {F : Type} [Field F] [Algebra k F] (z : Fin (r + 1) → F) (hz : z ≠ 0)
    (hρ : ∀ i, aeval z (ρ i) = 0)
    (hg : aeval z g ≠ 0) : (baseChangeFamily s F).AdmissibleAt (fun i => map (algebraMap k F) (ρ i)) z := by
  have tan : ∀ y, WeightedCopyFamily.IsTangentVector (fun i => map (algebraMap k F) (ρ i)) z y →
      AmpleCotangent2.IsTangentVectorAt3 ρ z y :=
    fun y hy => ⟨hz, fun i => ⟨hρ i, (cone_map_iff_pderiv_sum z y).1 hy i⟩⟩
  refine ⟨fun y hy a b c => ?_, fun y hy a b t => ?_, fun y hy h => ?_⟩
  · rw [baseChangeFamily_value s F a, baseChangeFamily_value s F a]
    exact s.glue F z y (tan y hy) a b c
  · rw [baseChangeFamily_value s F a, baseChangeFamily_value s F a]
    exact s.pairCondition F z y (tan y hy) a b t
  · have hz' : algebraMap F (AlgebraicClosure F) ∘ z ≠ 0 := fun h =>
      hz (funext fun i =>
        (algebraMap F (AlgebraicClosure F)).injective (by simpa using congrFun h i))
    refine hs (AlgebraicClosure F) _ y
      ⟨hz', fun i =>
        ⟨by rw [aeval_algebraMap_apply, hρ i, map_zero], (cone_map_iff_pderiv_sum _ y).1 hy i⟩⟩
      (by rwa [aeval_algebraMap_apply, ne_eq, map_eq_zero]) fun a b => ?_
    rw [← baseChangeFamily_value s F]
    exact h a b

theorem base_change_compatibility (s : LogTangentForms ρ) (F : Type) [Field F] [Algebra k F] :
    LogTangentHeightBounds.IsCompatibleLogTangentFamily (baseChangeFamily s F) (fun i => map (algebraMap k F) (ρ i)) := by
  intro x y hx _ hρ hy
  have tan : AmpleCotangent2.IsTangentVectorAt3 ρ x y :=
    ⟨hx, fun i => ⟨by simpa [aeval_map_algebraMap] using hρ i, (cone_map_iff_pderiv_sum x y).1 hy i⟩⟩
  refine ⟨fun a b c => ?_, fun a b t => ?_⟩
  · rw [baseChangeFamily_value s F a, baseChangeFamily_value s F a]
    exact s.glue _ x y tan a b c
  · rw [baseChangeFamily_value s F a, baseChangeFamily_value s F a]
    exact s.pairCondition _ x y tan a b t

end ArithmeticCore.EffectiveHeights.reductionToHeightBound
