/- Reading edition
Combines tagged coordinate renaming, generator transport, and congruence modulo pᵐ⁺¹ to
relate integer transformations of coordinate forms to right multiplication of Witt frames.
-/

import P.NumberFields.W.WittFrameGradingsFromOrbitLines

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates
open ArithmeticCore.NumberFields AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone
    AuxiliaryTheory.CoordinateModels
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector ResidueClosureModel
    WeightedSupportSystem Core)

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

private def reduceCoordinates (v : WittCoordinates3 p) : ℕ →₀ PrimeFieldClosure p := v.mapRange WittVector.constantCoeff (map_zero _)

private def zmodToResidueClosure (p m : ℕ) [Fact p.Prime] : ZMod (p ^ (m + 1)) →+* PrimeFieldClosure p :=
  ZMod.castHom (dvd_pow_self p m.succ_ne_zero) (PrimeFieldClosure p)

private def residueGeneratorAction (g : LinearGroup p m) : (ℕ →₀ PrimeFieldClosure p) →ₗ[PrimeFieldClosure p]
    (ℕ →₀ PrimeFieldClosure p) :=
  Finsupp.linearCombination (PrimeFieldClosure p) fun l => (g.1 (basisVector l)).mapRange (zmodToResidueClosure p m) (map_zero _)

private theorem residueEmbed_apply (x : ZMod (p ^ (m + 1))) : zmodToResidueClosure p m x = (x.val : PrimeFieldClosure p) := by
  rw [zmodToResidueClosure, ZMod.castHom_apply, ZMod.cast_eq_val]

private theorem residueGeneratorAction_mapRange (g : LinearGroup p m) (a : LevelVector p m) :
    residueGeneratorAction g (a.mapRange (zmodToResidueClosure p m) (map_zero _)) =
        (g.1 a).mapRange (zmodToResidueClosure p m) (map_zero _) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [Finsupp.mapRange_add (map_add _), map_add, hx, hy, map_add,
        Finsupp.mapRange_add (map_add _)]
  | single l c =>
    rw [Finsupp.mapRange_single, residueGeneratorAction, Finsupp.linearCombination_single]
    have : (Finsupp.single l c : LevelVector p m) = c • basisVector l := by simp
    rw [this, map_smul]
    ext k
    simp [map_mul]

private theorem residueGeneratorAction_inv_apply (g : LinearGroup p m) (x : ℕ →₀ PrimeFieldClosure p) :
    residueGeneratorAction g⁻¹ (residueGeneratorAction g x) = x := by
  have : (residueGeneratorAction g⁻¹).comp (residueGeneratorAction g) = LinearMap.id := by
    refine Finsupp.lhom_ext fun l c => ?_
    have e : residueGeneratorAction g (Finsupp.single l c) =
        c • (g.1 (basisVector l)).mapRange (zmodToResidueClosure p m) (map_zero _) :=
      Finsupp.linearCombination_single _ _ _
    rw [LinearMap.comp_apply, LinearMap.id_apply, e, map_smul, residueGeneratorAction_mapRange]
    have : (g⁻¹).1 (g.1 (basisVector l)) = basisVector l := by
      rw [← LinearEquiv.mul_apply, ← Subgroup.coe_mul, inv_mul_cancel]
      rfl
    rw [this]
    ext k
    simp [Finsupp.single_apply]
  exact congrArg (fun f : (ℕ →₀ PrimeFieldClosure p) →ₗ[PrimeFieldClosure p] (ℕ →₀ PrimeFieldClosure p) => f x) this

private theorem residue_liftedGeneratorAction (g : LinearGroup p m) (v : WittCoordinates3 p) :
    reduceCoordinates (liftedGeneratorAction g v) =
    residueGeneratorAction g (reduceCoordinates v) := by
  unfold reduceCoordinates
  rw [residueGeneratorAction, Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by intros; simp),
    liftedGeneratorAction]
  ext k
  simp only [Finsupp.mapRange_apply, Finsupp.sum_apply, map_finsuppSum]
  refine Finsupp.sum_congr fun l _ => ?_
  rw [Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, liftLevelVector,
      Finsupp.mapRange_apply,
    Finsupp.mapRange_apply, map_mul, map_natCast, residueEmbed_apply]

private theorem primitive_iff_residue_ne_zero (v : WittCoordinates3 p) : v.IsPrimitive3 ↔ reduceCoordinates v ≠ 0 := by
  constructor
  · rintro ⟨l, hl⟩ h
    have := (hl.map (WittVector.constantCoeff : ResidueClosureWittVectors p →+* PrimeFieldClosure p)).ne_zero
    exact this (by simpa [reduceCoordinates] using DFunLike.congr_fun h l)
  · intro h
    obtain ⟨l, hl⟩ := Finsupp.ne_iff.1 h
    exact ⟨l, WittVector.isUnit_of_coeff_zero_ne_zero _ (by simpa [reduceCoordinates] using hl)⟩

private theorem liftedGeneratorAction_primitive (g : LinearGroup p m) {v : WittCoordinates3 p} (hWitness : v.IsPrimitive3) :
    (liftedGeneratorAction g v).IsPrimitive3 := by
  rw [primitive_iff_residue_ne_zero] at hWitness ⊢
  intro h
  rw [residue_liftedGeneratorAction] at h
  exact hWitness (by rw [← residueGeneratorAction_inv_apply g (reduceCoordinates v), h, map_zero])

private theorem tagNode_ne_zero {A : Type} [Fintype A] (k : A) : positiveIndex A k ≠ 0 := Nat.succ_ne_zero _

private theorem embed_row_positive_index {A : Type} [Fintype A] (r : A → ResidueClosureWittVectors p) (k : A) :
    taggedWittRow r (positiveIndex A k) = r k := by
  classical
  simp [taggedWittRow, Finsupp.finsetSum_apply, Finsupp.single_apply, (positiveIndex A).injective.eq_iff]

private theorem taggedRow_zero_off_tags {A : Type} [Fintype A] (r : A → ResidueClosureWittVectors p) {l : ℕ}
    (hl : ∀ k, positiveIndex A k ≠ l) :
    taggedWittRow r l = 0 := by
  classical
  simp [taggedWittRow, Finsupp.finsetSum_apply, hl]

private theorem is_primitive_embed_row_of_is_frame {A σ : Type} [Fintype A] {w : Matrix σ A (ResidueClosureWittVectors p)}
    (hw : IsFrame2 w) (α : σ) :
    (taggedWittRow (w α)).IsPrimitive3 := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 (hw.ne_zero α)
  exact ⟨positiveIndex A k, by rw [embed_row_positive_index]; exact WittVector.isUnit_of_coeff_zero_ne_zero _ hk⟩

private theorem pow_dvd_zmod_val_sub_intCast (n : ℤ) :
    (p : ResidueClosureWittVectors p) ^ (m + 1) ∣ (((n : ZMod (p ^ (m + 1))).val : ℕ) : ResidueClosureWittVectors p) -
        (n : ResidueClosureWittVectors p) := by
  have e : (((n : ZMod (p ^ (m + 1))).val : ℕ) : ResidueClosureWittVectors p) =
      (((n : ZMod (p ^ (m + 1))).val : ℤ) : ResidueClosureWittVectors p) := by
    norm_cast
  refine ⟨-((n / ((p ^ (m + 1) : ℕ) : ℤ) : ℤ) : ResidueClosureWittVectors p), ?_⟩
  rw [e, ZMod.val_intCast, Int.emod_def]
  push_cast
  ring

omit [Fact p.Prime] in
private theorem tagged_basis_sum_apply_tagNode {A : Type} [Fintype A] (c : A → ZMod (p ^ (m + 1))) (β : A) :
    (∑ γ, c γ • (basisVector (positiveIndex A γ) : LevelVector p m)) (positiveIndex A β) = c β := by
  classical
  simp [Finsupp.finsetSum_apply, Finsupp.single_apply, (positiveIndex A).injective.eq_iff]

omit [Fact p.Prime] in
private theorem tagged_basis_sum_zero_off_tags {A : Type} [Fintype A] (c : A → ZMod (p ^ (m + 1))) {l : ℕ}
    (hl : ∀ β, positiveIndex A β ≠ l) :
    (∑ γ, c γ • (basisVector (positiveIndex A γ) : LevelVector p m)) l = 0 := by
  classical
  simp [Finsupp.finsetSum_apply, hl]

private theorem liftedGeneratorAction_taggedRow (g : LinearGroup p m) {A : Type} [Fintype A] (r : A → ResidueClosureWittVectors p) :
    liftedGeneratorAction g (taggedWittRow r) = ∑ k, r k • liftLevelVector (g.1 (basisVector (positiveIndex A k))) := by
  rw [liftedGeneratorAction, taggedWittRow, ← Finsupp.sum_finsetSum_index (h := fun l x => x • liftLevelVector (g.1 (basisVector l)))
      (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
  exact Finset.sum_congr rfl fun k _ => Finsupp.sum_single_index (zero_smul _ _)

section PairingTheory
variable {A A' σ : Type} [Fintype A] [Fintype A'] (g : LinearGroup p m) (L : Matrix A A' ℤ)
  (hg : ∀ k, g.1 (basisVector (positiveIndex A k)) = ∑ β,
      (L k β : ZMod (p ^ (m + 1))) • (basisVector (positiveIndex A' β) : LevelVector p m))
include hg

private theorem lifted_taggedRow_zero_off_tags (r : A → ResidueClosureWittVectors p) {l : ℕ} (hl : ∀ β, positiveIndex A' β ≠ l) :
    liftedGeneratorAction g (taggedWittRow r) l = 0 := by
  rw [liftedGeneratorAction_taggedRow, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [Finsupp.smul_apply, liftLevelVector, Finsupp.mapRange_apply, hg, tagged_basis_sum_zero_off_tags _ hl]
  simp

private theorem lifted_taggedRow_congr_matrix_mul (w : Matrix σ A (ResidueClosureWittVectors p)) (α : σ) :
    (liftedGeneratorAction g (taggedWittRow (w α))).CompatibleOrder (m + 1) (taggedWittRow ((w * L.map (Int.cast : ℤ →
        ResidueClosureWittVectors p)) α)) := by
  intro l
  by_cases hl : ∃ β, positiveIndex A' β = l
  · obtain ⟨β, rfl⟩ := hl
    rw [embed_row_positive_index, Matrix.mul_apply, liftedGeneratorAction_taggedRow, Finsupp.finsetSum_apply,
        ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun k _ => ?_
    rw [Finsupp.smul_apply, smul_eq_mul, liftLevelVector, Finsupp.mapRange_apply, hg, tagged_basis_sum_apply_tagNode,
        Matrix.map_apply, ← mul_sub]
    exact Dvd.dvd.mul_left (pow_dvd_zmod_val_sub_intCast _) _
  · simp only [not_exists] at hl
    rw [lifted_taggedRow_zero_off_tags g L hg _ hl, taggedRow_zero_off_tags _ hl, sub_zero]
    exact dvd_zero _
end PairingTheory

theorem frame_combination_matrix_pullback : OrbitFramePullbackLaw := by
  intro spec move names p _ _ W _ D S U lam m hU hI ok R A A' σ _ _ _ _ _ Z L w a hZ hLocMap hw
  obtain ⟨g, hGFirst, hGSecond, hg⟩ := names p m Z L hZ hLocMap
  have image : ∀ k, rename2 (chooseBasisRenaming m Z) (coordForm (Function.Embedding.refl ℕ) (g.1 (basisVector (positiveIndex A k)))) =
      fun ω => ∑ β, (L k β : ZMod (p ^ (m + 1))) * Z β ω := by
    intro k
    rw [hg k, coordForm, PrimeCoordinates.MixedLift.direct_sum_transpose_mul_form]
    funext ω
    simp only [rename2, Function.comp_apply, PrimeCoordinates.ratio_scalar_descends]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [← spec p m Z hZ β]
    rfl
  unfold orbitFrameCombination
  rw [PrimeCoordinates.smul_finset_box_sum, PrimeCoordinates.smul_finset_box_sum]
  refine congrArg _ (funext fun α => ?_)
  rw [PrimeCoordinates.smul_finset_box_sum, PrimeCoordinates.smul_finset_box_sum]
  refine congrArg _ (funext fun j => ?_)
  rw [smul_comm _ (a (α, j)), smul_comm _ (a (α, j))]
  congr 1
  have hMapZero : taggedWittRow (w α) 0 = 0 := taggedRow_zero_off_tags _ tagNode_ne_zero
  have hvU := is_primitive_embed_row_of_is_frame hw α
  have hj : (j : ℕ) + 1 ≤ m + 1 := by omega
  have compat : ∀ l, taggedWittRow (w α) l ≠ 0 →
      rename2 (chooseBasisRenaming m fun α ω => ∑ β, (L α β : ZMod (p ^ (m + 1))) * Z β ω)
              (coordForm (Function.Embedding.refl ℕ) (basisVector l : LevelVector p m)) =
        rename2 (chooseBasisRenaming m Z) (coordForm (Function.Embedding.refl ℕ) (g.1 (basisVector l))) := by
    intro l hl
    obtain ⟨k, rfl⟩ : ∃ k, positiveIndex A k = l := by
      by_contra hn
      exact hl (taggedRow_zero_off_tags _ fun k hk => hn ⟨k, hk⟩)
    rw [spec p m _ hLocMap k, image k]
  rw [move p W D S U lam m hU hI ok R (chooseBasisRenaming m Z) _ g (taggedWittRow (w α)) _ hMapZero hvU hj hGFirst hGSecond compat,
    R.Λ.congr _ _ _ (lifted_taggedRow_zero_off_tags g L hg _ tagNode_ne_zero) (taggedRow_zero_off_tags _ tagNode_ne_zero)
      (liftedGeneratorAction_primitive g hvU) hj (lifted_taggedRow_congr_matrix_mul g L hg w α)]

end ArithmeticCore.NumberFields.AuxiliaryEstimates
