/- Reading edition
Constructs monotone value-preserving maps from the completed lattice to subobjects that
agree with level subobjects on generated elements, and proves such maps are unique,
contracting, and compatible with constants.
-/

module

public import P.Auxiliary.G.GradedJetSpaceCoordinateCompatibility
public import P.Auxiliary.C.CompleteLatticeOfCompatibleFamilies
public import P.Auxiliary.V.ValuedLatticeDistanceComparisons

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace SubmoduleModel SubmoduleModel.Sub
namespace LocalModels.LevelMap
variable {K : Type} [Field K] {Λ : FrobeniusData K} {M : FiniteRankModel.{0} K}

theorem smul_smul_z (c : CellDecomposition M) (a b : ℕ) : ((c.smul a).smul b).z = (c.smul (b * a)).z := by
  rw [smul_fst_filtration, smul_fst_filtration, smul_fst_filtration, ← mul_smul, Nat.cast_mul]
theorem smul_smul_zPrime (c : CellDecomposition M) (a b : ℕ) : ((c.smul a).smul b).z' = (c.smul (b * a)).z' := by
  rw [smul_snd_filtration, smul_snd_filtration, smul_snd_filtration, ← mul_smul, Nat.cast_mul]

def levelSub (Λ : FrobeniusData K) (f : ℕ) (s : OnePoint K) (c : CellDecomposition M) (𝔟 : SaturatedFamily M) : M.Sub Unit :=
  𝔟.gradedJetSpace (chartMatrix (Λ.exists_root_of_pow_eq f s)) c

theorem levelSub_congr {f : ℕ} {s : OnePoint K} {c c' : CellDecomposition M} (𝔟 : SaturatedFamily M) (hz : c'.z =
    c.z) (hz' : c'.z' = c.z') :
    levelSub Λ f s c' 𝔟 = levelSub Λ f s c 𝔟 := gradedJetSpace_congr2 (det_ne_zero2 _) 𝔟 hz hz'

theorem levelSub_smul_pow_zero (f : ℕ) (s : OnePoint K) (c : CellDecomposition M) (𝔟 : SaturatedFamily M) :
    levelSub Λ f s (c.smul (Λ.q ^ 0)) 𝔟 = levelSub Λ f s c 𝔟 :=
  levelSub_congr 𝔟 (by simp [smul_fst_filtration]) (by simp [smul_snd_filtration])

theorem levelSub_succ_pull (f : ℕ) (s : OnePoint K) (c : CellDecomposition M) (𝔟 : SaturatedFamily M) :
    levelSub Λ (f + 1) s (c.smul Λ.q) (𝔟.pull Λ) = levelSub Λ f s c 𝔟 := by
  rw [levelSub, SaturatedFamily.gradedJetSpace_pull, Λ.up_one_down_succ, levelSub]

variable [Infinite K]

theorem nonempty_lift_int (f k : ℕ) (𝔟 : SaturatedFamily M) (h : 𝔟.HasFiniteDegree) : ∃ otherFamily2 h',
    ApproximableFamily.gen Λ (f + k) otherFamily2 h' = ApproximableFamily.gen Λ f 𝔟 h ∧
    ∀ s c, levelSub Λ (f + k) s (c.smul (Λ.q ^ k)) otherFamily2 = levelSub Λ f s c 𝔟 := by
  induction k with
  | zero => exact ⟨𝔟, h, rfl, fun s c => levelSub_smul_pow_zero f s c 𝔟⟩
  | succ k ih =>
    obtain ⟨otherFamily2, h', e, e'⟩ := ih
    rw [← Nat.add_assoc]
    refine ⟨otherFamily2.pull Λ, (otherFamily2.pull_growth_and_degree Λ).2.1.2 h', by rw [ApproximableFamily.gen_succ_pull
        _ h', e], fun s c => ?_⟩
    rw [← e', ← levelSub_succ_pull (f + k) s]
    exact levelSub_congr _ (by rw [smul_smul_z, pow_succ']) (by rw [smul_smul_zPrime, pow_succ'])

def four_point_height_bound (Λ : FrobeniusData K) (M : FiniteRankModel.{0} K) (j : ℕ) : Set (ApproximableFamily Λ M) :=
    {x | ∃ i 𝔟 h, x = ApproximableFamily.gen Λ (j + i) 𝔟 h}

theorem mem_closure_tail (j : ℕ) (x : ApproximableFamily Λ M) : x ∈ ValuedLattice.valClosure (four_point_height_bound Λ M j) :=
    fun ε hε => by
  obtain ⟨f, 𝔟, h, controlled_approx_of_same_point⟩ := x.2 _ (half_pos hε)
  obtain ⟨otherFamily2, h', e, -⟩ := nonempty_lift_int (Λ := Λ) f j 𝔟 h
  rw [Nat.add_comm] at e
  exact ⟨ApproximableFamily.gen Λ f 𝔟 h, ⟨f, otherFamily2, h', e.symm⟩,
    ((ApproximableFamily.dist_le_iff_forall x (ApproximableFamily.gen Λ f 𝔟 h) _).2 controlled_approx_of_same_point).trans_lt
        (half_lt_self hε)⟩

private theorem rel_levelSub_le_rel_gen (f : ℕ) (s : OnePoint K) (c : CellDecomposition M) {𝔟 otherFamily2 :
    SaturatedFamily M} (h : 𝔟.HasFiniteDegree) (h' : otherFamily2.HasFiniteDegree) :
    ValuedLattice.rel (levelSub Λ f s c 𝔟) (levelSub Λ f s c otherFamily2) ≤ ValuedLattice.rel
        (ApproximableFamily.gen Λ f 𝔟 h) (ApproximableFamily.gen Λ f otherFamily2 h') := by
  have le : levelSub Λ f s c (𝔟.inf2 otherFamily2) ≤ levelSub Λ f s c 𝔟 ⊓ levelSub Λ f s c otherFamily2 :=
    le_inf (SaturatedFamily.gradedJetSpace_mono c (SaturatedFamily.le_iff_pointwise.2 fun _ =>
        inf_le_left)) (SaturatedFamily.gradedJetSpace_mono c (SaturatedFamily.le_iff_pointwise.2 fun _ => inf_le_right))
  have := FiniteRankModel.dim_mono le
  rw [levelSub, SaturatedFamily.dim_gradedJetSpace (det_ne_zero2 _)] at this
  rw [ValuedLattice.rel, ValuedLattice.rel, ← ApproximableFamily.gen_inf, ApproximableFamily.val_gen,
      ApproximableFamily.val_gen, FiniteRankModel.val_eq_dim, FiniteRankModel.val_eq_dim]
  rw [levelSub, SaturatedFamily.dim_gradedJetSpace (det_ne_zero2 _), ← levelSub]
  linarith

structure IsLevelExtension (j : ℕ) (s : OnePoint K) (c : CellDecomposition M) (F : ApproximableFamily Λ M →o M.Sub Unit) : Prop where
  val : ∀ x, val (F x) = val x
  gen : ∀ i 𝔟 h, F (ApproximableFamily.gen Λ (j + i) 𝔟 h) = levelSub Λ (j + i) s (c.smul (Λ.q ^ i)) 𝔟

theorem exists_level_extension (j : ℕ) (s : OnePoint K) (c : CellDecomposition M) : ∃ F :
    ApproximableFamily Λ M →o M.Sub Unit, IsLevelExtension j s c F := by
  let P : ApproximableFamily Λ M → M.Sub Unit → Prop := fun x S =>
    ∃ i 𝔟 h, x = ApproximableFamily.gen Λ (j + i) 𝔟 h ∧ S = levelSub Λ (j + i) s (c.smul (Λ.q ^ i)) 𝔟
  have lift : ∀ {i 𝔟 h} (k : ℕ), ∃ otherFamily2 h', ApproximableFamily.gen Λ (j + i) 𝔟 h =
      ApproximableFamily.gen Λ (j + (i + k)) otherFamily2 h' ∧
      levelSub Λ (j + i) s (c.smul (Λ.q ^ i)) 𝔟 = levelSub Λ (j + (i + k)) s (c.smul (Λ.q ^ (i + k))) otherFamily2 := by
    intro i 𝔟 h k
    obtain ⟨otherFamily2, h', e, e'⟩ := nonempty_lift_int (Λ := Λ) (j + i) k 𝔟 h
    refine ⟨otherFamily2, h', by rw [← e, Nat.add_assoc], ?_⟩
    rw [← e', Nat.add_assoc]
    exact levelSub_congr _ (by rw [smul_smul_z, pow_add, mul_comm]) (by rw [smul_smul_zPrime, pow_add, mul_comm])
  refine (ValuedLattice.exists_monotone_extension (P := P) ?_ ?_ ?_).imp fun F hF =>
    ⟨hF.2, fun i 𝔟 h => hF.1 _ _ ⟨i, 𝔟, h, rfl, rfl⟩⟩
  · rintro _ _ _ _ ⟨i, 𝔟, h, rfl, rfl⟩ ⟨k, otherFamily2, h', rfl, rfl⟩
    obtain ⟨𝔠, _, e₁, e₂⟩ := lift (i := i) (h := h) k
    obtain ⟨liftIndex2, _, e₁', e₂'⟩ := lift (i := k) (h := h') i
    rw [e₁, e₂, e₁', e₂', Nat.add_comm k i]
    exact rel_levelSub_le_rel_gen _ _ _ _ _
  · intro x ε hε
    obtain ⟨_, ⟨i, 𝔟, h, rfl⟩, controlled_approx_of_same_point⟩ := mem_closure_tail j x ε hε
    exact ⟨_, ⟨_, i, 𝔟, h, rfl, rfl⟩, controlled_approx_of_same_point⟩
  · rintro _ _ ⟨i, 𝔟, h, rfl, rfl⟩
    rw [ApproximableFamily.val_gen, FiniteRankModel.val_eq_dim, levelSub, SaturatedFamily.dim_gradedJetSpace (det_ne_zero2 _)]

theorem eq_of_monotone_agree_on_gen (j : ℕ) {L : Type*} [CompleteValuedLattice L] {F G : ApproximableFamily Λ M →
    L} (hF : Monotone F) (hG : Monotone G)
    (weightedSlopeSum : ∀ x, val (F x) = val x) (hGPreservesVal : ∀ x, val (G x) = val x)
    (h : ∀ i 𝔟 h, F (ApproximableFamily.gen Λ (j + i) 𝔟 h) = G (ApproximableFamily.gen Λ (j + i) 𝔟 h)) (x :
        ApproximableFamily Λ M) : F x = G x :=
  ValuedLattice.eq_of_agree_on_dense (mem_closure_tail j) (ValuedLattice.valDist_map_le hF weightedSlopeSum)
      (ValuedLattice.valDist_map_le hG hGPreservesVal)
    (by rintro _ ⟨i, 𝔟, h', rfl⟩; exact h i 𝔟 h') x

theorem const_eq_gen (f : ℕ) (S : M.Sub Unit) : ApproximableFamily.constantLift Λ S =
    ApproximableFamily.gen Λ f (SaturatedFamily.const S) (SaturatedFamily.const_finiteDegree_and_degree_zero S).1 :=
  ApproximableFamily.ext fun _ => (SaturatedFamily.eval_const2 S _).symm

namespace IsLevelExtension
variable {j : ℕ} {s : OnePoint K} {c : CellDecomposition M} {F : ApproximableFamily Λ M →o M.Sub Unit} (hF : IsLevelExtension j s c F)
include hF

theorem dist_map_le (x y : ApproximableFamily Λ M) : ValuedLattice.dist2 (F x) (F y) ≤ ValuedLattice.dist2 x y :=
    ValuedLattice.valDist_map_le F.mono hF.val x y

theorem top : F ⊤ = ⊤ := CompleteValuedLattice.eq_top_of_total_le ((hF.val ⊤).trans ApproximableFamily.lattice_unitDim_eq).ge

theorem map_const_bot : F ⊥ = ⊥ := Filtration2.map_bot_of_val_eq F hF.val

theorem map_gen_base (𝔟 : SaturatedFamily M) (h : 𝔟.HasFiniteDegree) : F (ApproximableFamily.gen Λ j 𝔟 h) = levelSub Λ j s c 𝔟 :=
  (hF.gen 0 𝔟 h).trans (levelSub_smul_pow_zero j s c 𝔟)

theorem constantLift (S : M.Sub Unit) : F (ApproximableFamily.constantLift Λ S) = c.cellClosure Unit S := by
  rw [const_eq_gen j, hF.map_gen_base, levelSub, SaturatedFamily.gradedJetSpace_const (det_ne_zero2 _)]

theorem smul_pow_eval_eq (i : ℕ) (S : M.Sub Unit) : (c.smul (Λ.q ^ i)).cellClosure Unit S = c.cellClosure Unit S := by
  rw [← hF.constantLift, const_eq_gen (j + i), hF.gen, levelSub, SaturatedFamily.gradedJetSpace_const (det_ne_zero2 _)]

theorem map_le_of_le_const {A : M.Sub Unit} (hA : Filtration2.IsCellSplit c.z c.z' A) {x : ApproximableFamily Λ M}
    (hx : x ≤ ApproximableFamily.constantLift Λ A) : F x ≤ A :=
  (F.mono hx).trans_eq ((hF.constantLift A).trans (c.cellClosure_of_isCellSplit hA))
end IsLevelExtension

end LocalModels.LevelMap
end AuxiliaryTheory
