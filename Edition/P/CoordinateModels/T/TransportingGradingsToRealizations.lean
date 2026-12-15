/- Reading edition
Combines monomial-indexed vector families by evaluation, describes degree matrices through
shifted degrees, and transports a grading and coefficient family to an embedded
realization, producing a compatible lifted structure.
-/

module

public import P.CoordinateModels.B.BoundedWittPolynomialTranslation
public import P.CoordinateModels.S.ScaledEmbeddingsOfSubsystems
public import P.CoordinateModels.S.SetProjectionVectorLemmas

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate.EmbeddedRealization
open FiniteRankModel SubmoduleModel

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {M : FiniteRankModel.{0}
    (PrimeFieldClosure2 p)} {c : ℕ}

section Values
variable {s : B → ℕ}

theorem combine_sub (ξ : WittPolynomials.CoordinateFamily p B (PrimeFieldClosure2 p)) (x x' : BoundedWittIndex p j s →
    M.toSubmoduleModel.W) : evalBounded ξ (x - x') = evalBounded ξ x - evalBounded ξ x' := by
  simp only [evalBounded, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]

theorem ext_of_combine_eq {x x' : BoundedWittIndex p j s → M.toSubmoduleModel.W} (h : ∀ ξ :
    WittPolynomials.CoordinateFamily p B (PrimeFieldClosure2 p), evalBounded ξ x = evalBounded ξ x') : x = x' :=
  sub_eq_zero.1 (eq_zero_of_evalBounded_eq_zero fun ξ => by rw [combine_sub, h, sub_self])

theorem combine_apply_endo (ξ : WittPolynomials.CoordinateFamily p B (PrimeFieldClosure2 p)) (f :
    M.toSubmoduleModel.endomorphismAlgebra) (x : BoundedWittIndex p j s → M.toSubmoduleModel.W) :
    evalBounded ξ (fun I => f.1 (x I)) = f.1 (evalBounded ξ x) := by
  simp only [evalBounded, map_sum, map_smul]

theorem combine_mem2 {S : M.Sub Unit} {x : BoundedWittIndex p j s → M.toSubmoduleModel.W} (h : ∀ I, (fun _ : Unit => x I) ∈ S.1)
    (ξ : WittPolynomials.CoordinateFamily p B (PrimeFieldClosure2 p)) : (fun _ : Unit => evalBounded ξ x) ∈ S.1 := by
  have sum := S.1.sum_mem (t := Finset.univ) fun I _ =>
    S.1.smul_mem (WittPolynomials.ev (PrimeFieldClosure2 p) (slotLengths j) ξ (MvPolynomial.monomial I.1 1)) (h I)
  exact Set.mem_of_eq_of_mem (funext fun _ => by simp only [evalBounded, Finset.sum_apply, Pi.smul_apply]) sum

theorem mem_graded_of_combine_mem {ι : Type} (G : respectsWeights M ι) {H : Set ι} {x : BoundedWittIndex p j s → M.toSubmoduleModel.W}
    (h : ∀ ξ : WittPolynomials.CoordinateFamily p B (PrimeFieldClosure2 p), (fun _ : Unit =>
        evalBounded ξ x) ∈ (G.sub2 H).1) (I : BoundedWittIndex p j s) :
    (fun _ : Unit => x I) ∈ (G.sub2 H).1 :=
  (mem_sub_iff G).2 (congrFun (ext_of_combine_eq fun ξ => (combine_apply_endo ξ (G.prob H) x).trans ((mem_sub_iff G).1 (h ξ))) I)
end Values

section Degree
variable (w : IntervalDimensionModel M j c) {s : B → ℕ}

theorem degree_matrix_apply2 (d : B → ℕ) (x : BoundedWittIndex p j s → M.toSubmoduleModel.W) (I :
    BoundedWittIndex p j s) : endMatrixAction (w.degree4 s d) x I =
    (w.G.prob {h | ∀ β, h β * p ^ j β + s β = d β + WittPolynomials.slotDegree p I.1 β}).1 (x I) := by
  classical
  rw [endMatrixAction_apply, Finset.sum_eq_single I (fun I' _ hI => ?_) fun h => absurd (Finset.mem_univ I) h]
  · rw [IntervalDimensionModel.degree4, Matrix.diagonal_apply_eq]
  · rw [IntervalDimensionModel.degree4, Matrix.diagonal_apply_ne _ hI.symm]
    rfl

def shiftedDegree (I : BoundedWittIndex p j s) (h : B → ℕ) : B → ℕ := fun β => h β * p ^ j β + s β - WittPolynomials.slotDegree p I.1 β

theorem degree_matrix_apply_fiber (d : B → ℕ) (x : BoundedWittIndex p j s → M.toSubmoduleModel.W) (I : BoundedWittIndex p j s) :
    endMatrixAction (w.degree4 s d) x I = (w.G.prob {h | shiftedDegree I h = d}).1 (x I) := by
  have hDegreeFiberEq : {h : B → ℕ | ∀ β, h β * p ^ j β + s β = d β + WittPolynomials.slotDegree p I.1 β} =
      {h | shiftedDegree I h = d} := by
    ext h
    simp only [Set.mem_ofPred_eq, shiftedDegree, funext_iff]
    exact forall_congr' fun β => by have := I.2 β; omega
  rw [degree_matrix_apply2, hDegreeFiberEq]

omit [Fintype B] [Fact p.Prime] in
theorem shifted_degree_bounds (I : BoundedWittIndex p j s) (h : B → ℕ) (β : B) :
    h β * p ^ j β ≤ shiftedDegree I h β ∧ shiftedDegree I h β ≤ h β * p ^ j β + s β := by
  have := I.2 β
  simp only [shiftedDegree]
  omega

variable {A : M.Sub (BoundedWittIndex p j s)} {r : ℝ} (Z : ScaledEmbedding A r)

theorem exists_grading_of_invariant (hA : ∀ d, A.mapEndMatrix (w.degree4 s d) ≤ A) :
    ∃ G : respectsWeights Z.N (B → ℕ), ∀ d y, Z.rep ((G.π d).1 y) = endMatrixAction (w.degree4 s d) (Z.rep y) := by
  classical
  choose g hg using fun d => Z.op (w.degree4 s d) (hA d)
  let D : Finset (B → ℕ) := Finset.image₂ shiftedDegree (Finset.univ : Finset (BoundedWittIndex p j s)) w.G.π.support
  have off : ∀ d, g d ≠ 0 → d ∈ D := fun d => Not.imp_symm fun hd => Z.endo_ext_of_rep fun y => funext fun I => by
    have zero : w.G.prob {h | shiftedDegree I h = d} = 0 := set_proj_eq_zero_of_disjoint w.G fun h hh (e : shiftedDegree I h = d) =>
      hd (e ▸ Finset.mem_image₂_of_mem (Finset.mem_univ I) hh)
    rw [hg, degree_matrix_apply_fiber, zero]
    exact (congrFun Z.rep.map_zero I).symm
  have mul : ∀ d d' y I, Z.rep ((g d * g d').1 y) I =
      (w.G.prob ({h | shiftedDegree I h = d} ∩ {h | shiftedDegree I h = d'})).1 (Z.rep y I) := fun d d' y I => by
    rw [← set_proj_apply_set_proj, ← degree_matrix_apply_fiber, ← degree_matrix_apply_fiber, ← hg, ← hg]
    rfl
  refine ⟨⟨Finsupp.onFinset D g off, fun d => Z.endo_ext_of_rep fun y => funext fun I => ?_,
    fun d d' hd => Z.endo_ext_of_rep fun y => funext fun I => ?_, Z.endo_ext_of_rep fun y => funext fun I => ?_⟩, hg⟩
  · rw [Finsupp.onFinset_apply, mul, Set.inter_self, hg, degree_matrix_apply_fiber]
  · have empty : {h | shiftedDegree I h = d} ∩ {h | shiftedDegree I h = d'} = ∅ :=
      Set.eq_empty_of_forall_notMem fun h hh => hd (hh.1.symm.trans hh.2)
    rw [Finsupp.onFinset_apply, Finsupp.onFinset_apply, mul, empty, set_proj_empty]
    exact (congrFun Z.rep.map_zero I).symm
  · have total := sum_fiber_set_proj_eq_one w.G (shiftedDegree I) (D := D) fun h hh => Finset.mem_image₂_of_mem (Finset.mem_univ I) hh
    rw [Finsupp.onFinset_sum _ fun _ => rfl, AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply, map_sum,
      Finset.sum_apply]
    simp only [hg, degree_matrix_apply_fiber]
    rw [← LinearMap.sum_apply, ← AddSubmonoidClass.coe_finsetSum, total]
    rfl
end Degree

variable {w : IntervalDimensionModel M j c} {s : B → ℕ} (C : GradedTranslationSpace w s) {r : ℝ} (Z : ScaledEmbedding C.𝕄 r)

structure IsCompatibleLift (a : GradedWittRepresentation Z.N j) : Prop where
  repEquivariant : ∀ d y, Z.rep ((a.G.π d).1 y) = endMatrixAction (w.degree4 _ d) (Z.rep y)
  val : ∀ (ξ ε : WittPolynomials.CoordinateFamily p B (PrimeFieldClosure2 p)) y,
    evalBounded ξ (Z.rep ((evaluate2 a.T ε).1 y)) = ((w.U ξ)⁻¹ * w.U (ξ + ε)).1.1 (evalBounded (ξ + ε) (Z.rep y))

theorem exists_coeff_family_realizing : ∃ T : WittPolynomials.WittMultiIndex (slotLengths j) →₀ Z.N.toSubmoduleModel.endomorphismAlgebra,
    (∀ J y, Z.rep ((T J).1 y) = endMatrixAction (C.τ J) (Z.rep y)) ∧ ∀ (ξ ε : WittPolynomials.CoordinateFamily p B
        (PrimeFieldClosure2 p)) y,
      evalBounded ξ (Z.rep ((evaluate2 T ε).1 y)) = ((w.U ξ)⁻¹ * w.U (ξ + ε)).1.1 (evalBounded (ξ + ε) (Z.rep y)) := by
  choose g hg using fun J => Z.op (C.τ J) (C.diagonal_equalizer_stable J)
  have off : ∀ J, g J ≠ 0 → J ∈ C.τ.support := fun J => Not.imp_symm fun hJNotMemSupport => Z.endo_ext_of_rep fun y => by
    rw [hg, Finsupp.notMem_support_iff.1 hJNotMemSupport]
    exact funext fun I => by simp [endMatrixAction_apply]
  refine ⟨Finsupp.onFinset _ g off, hg, fun ξ ε y => ?_⟩
  rw [← C.val _ (Z.rep_mem y), evaluate2, WittPolynomials.val, Finsupp.onFinset_sum _ fun _ => smul_zero _,
    AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply, map_sum, Finsupp.sum]
  refine congrArg _ (Finset.sum_congr rfl fun J _ => ?_)
  rw [← hg, ← map_smul]
  rfl

theorem exists_compatible_lift : ∃ a : GradedWittRepresentation Z.N j, IsCompatibleLift C Z a := by
  obtain ⟨G, hG⟩ := exists_grading_of_invariant w Z C.blockOfSubmodules
  obtain ⟨T, hT, val⟩ := exists_coeff_family_realizing C Z
  refine ⟨⟨G, T, ⟨Z.endo_ext_of_rep fun y => (hT 0 y).trans (C.zero _ (Z.rep_mem y)), fun ε ε' => ?_⟩, fun J d => ?_⟩,
    hG, val⟩
  · refine Z.endo_ext_of_rep fun y => ext_of_combine_eq fun ξ => (val ξ _ y).trans (Eq.symm ?_)
    have cocycle : (w.U ξ)⁻¹ * w.U (ξ + ε) * ((w.U (ξ + ε))⁻¹ * w.U (ξ + ε + ε')) =
        (w.U ξ)⁻¹ * w.U (ξ + ε + ε') := by group
    refine (val ξ ε ((evaluate2 T ε').1 y)).trans ?_
    rw [val, ← add_assoc, ← cocycle]
    rfl
  · refine Z.endo_ext_of_rep fun y => ((hT J _).trans ?_).trans (hG _ _).symm
    rw [hG, hT]
    exact C.hom _ (Z.rep_mem y) J d

end AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate.EmbeddedRealization
