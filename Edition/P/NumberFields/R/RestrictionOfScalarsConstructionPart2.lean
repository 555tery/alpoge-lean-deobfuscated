/- Reading edition
Constructs the scalar extension to a number field 𝔽 by flattening 𝔽-submodules of n-tuples
into ℚ-submodules, checking lattice, map, comap, relation and dimension compatibilities,
and proving the existence statement.
-/

import P.NumberFields.A.ArithmeticModelsByRestrictionOfScalarsPart2
import P.Auxiliary.R.RelativeMeasureAndDimensionIdentities

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields
open AuxiliaryTheory Module

namespace BasisModel
variable {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] (b : Basis n ℚ 𝔽) (M : FiniteRankModel.{0} ℚ)

def extendedSpace (_b : Basis n ℚ 𝔽) (M : FiniteRankModel.{0} ℚ) : Type := n → M.W

instance : AddCommGroup (extendedSpace b M) := inferInstanceAs (AddCommGroup (n → M.W))
instance : Module ℚ (extendedSpace b M) := inferInstanceAs (Module ℚ (n → M.W))

def scalarActionHom : 𝔽 →+* Module.End ℚ (extendedSpace b M) where
  toFun a := act2 M.W (Algebra.leftMulMatrix b a)
  map_one' := by rw [map_one, arithmeticAction_one]; rfl
  map_mul' a c := by rw [map_mul, arithmeticAction_mul]; rfl
  map_zero' := by rw [map_zero, arithmeticAction_zero]; rfl
  map_add' a c := by rw [map_add, arithmeticAction_add]; rfl

instance : Module 𝔽 (extendedSpace b M) := Module.compHom _ (scalarActionHom b M)

theorem smul_eq_actOn (a : 𝔽) (w : extendedSpace b M) :
    a • w = (act2 M.W (Algebra.leftMulMatrix b a) w : n → M.W) := rfl

instance : IsScalarTower ℚ 𝔽 (extendedSpace b M) :=
  ⟨fun q a w => by
    change (act2 M.W (Algebra.leftMulMatrix b (q • a))) w = q • (act2 M.W (Algebra.leftMulMatrix b a)) w
    rw [map_smul, arithmeticAction_smul]
    rfl⟩

variable {ι κ : Type}

def uncurryCoords (y : ι → extendedSpace b M) : ι × n → M.W := fun p => y p.1 p.2

def unflatten (x : ι × n → M.W) : ι → extendedSpace b M := fun i k => x (i, k)

def unflattenLinear (ι : Type) : (ι × n → M.W) →ₗ[ℚ] (ι → extendedSpace b M) where
  toFun := unflatten b M
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def flattenSubmodule2 (A : Submodule 𝔽 (ι → extendedSpace b M)) : Submodule ℚ (ι × n → M.W) :=
  (A.restrictScalars ℚ).comap (unflattenLinear b M ι)

theorem mem_flattenSubmodule {A : Submodule 𝔽 (ι → extendedSpace b M)} {x : ι × n → M.W} :
    x ∈ flattenSubmodule2 b M A ↔ unflatten b M x ∈ A := Iff.rfl

theorem flatten_arithmeticAction [Fintype ι] (t : Matrix κ ι 𝔽) (y : ι → extendedSpace b M) :
    uncurryCoords b M (act2 (extendedSpace b M) t y) = act2 M.W (restrictScalarsMatrix b t) (uncurryCoords b M y) := by
  funext p
  calc uncurryCoords b M (act2 (extendedSpace b M) t y) p
      = Pi.evalAddMonoidHom (fun _ : n => M.W) p.2 (∑ i, t p.1 i • y i : extendedSpace b M) := rfl
    _ = ∑ i, ∑ l, restrictScalarsMatrix b t p (i, l) • uncurryCoords b M y (i, l) :=
      (map_sum (Pi.evalAddMonoidHom (fun _ : n => M.W) p.2) (fun i => (t p.1 i • y i : extendedSpace b M))
        Finset.univ).trans rfl
    _ = act2 M.W (restrictScalarsMatrix b t) (uncurryCoords b M y) p :=
      (Fintype.sum_prod_type fun q : ι × n => restrictScalarsMatrix b t p q • uncurryCoords b M y q).symm.trans rfl

theorem flattenSubmodule_le_iff {A B : Submodule 𝔽 (ι → extendedSpace b M)} : flattenSubmodule2 b M A ≤ flattenSubmodule2 b M B ↔ A ≤ B :=
  ⟨fun h y hy => @h (uncurryCoords b M y) hy, fun h _ hx => h hx⟩

theorem flattenSubmodule_bot : flattenSubmodule2 b M (⊥ : Submodule 𝔽 (ι → extendedSpace b M)) = ⊥ := by
  ext x
  rw [mem_flattenSubmodule, Submodule.mem_bot, Submodule.mem_bot]
  refine ⟨fun h => funext fun p => congrFun (congrFun h p.1) p.2, ?_⟩
  rintro rfl
  rfl

theorem flattenSubmodule_top : flattenSubmodule2 b M (⊤ : Submodule 𝔽 (ι → extendedSpace b M)) = ⊤ :=
  eq_top_iff.2 fun _ _ => Submodule.mem_top

theorem flattenSubmodule_inf (A B : Submodule 𝔽 (ι → extendedSpace b M)) :
    flattenSubmodule2 b M (A ⊓ B) = flattenSubmodule2 b M A ⊓ flattenSubmodule2 b M B := by
  ext x
  exact Iff.rfl

theorem flattenSubmodule_sup (A B : Submodule 𝔽 (ι → extendedSpace b M)) :
    flattenSubmodule2 b M (A ⊔ B) = flattenSubmodule2 b M A ⊔ flattenSubmodule2 b M B := by
  ext x
  rw [mem_flattenSubmodule, Submodule.mem_sup, Submodule.mem_sup]
  constructor
  · rintro ⟨y, hy, z, hz, e⟩
    exact ⟨uncurryCoords b M y, hy, uncurryCoords b M z, hz, congrArg (uncurryCoords b M) e⟩
  · rintro ⟨u, hu, v, hv, rfl⟩
    exact ⟨unflatten b M u, hu, unflatten b M v, hv, rfl⟩

theorem flattenSubmodule_map [Fintype ι] [Fintype κ] (t : Matrix κ ι 𝔽) (A : Submodule 𝔽 (ι → extendedSpace b M)) :
    flattenSubmodule2 b M (A.map (act2 (extendedSpace b M) t)) = (flattenSubmodule2 b M A).map (act2 M.W (restrictScalarsMatrix b t)) := by
  ext x
  constructor
  · rintro ⟨y, hy, e⟩
    refine ⟨uncurryCoords b M y, hy, ?_⟩
    rw [← flatten_arithmeticAction, e]
    rfl
  · rintro ⟨z, hz, rfl⟩
    exact ⟨unflatten b M z, hz, congrArg (unflatten b M) (flatten_arithmeticAction b M t (unflatten b M z))⟩

theorem flattenSubmodule_comap [Fintype ι] [Fintype κ] (t : Matrix κ ι 𝔽) (B : Submodule 𝔽 (κ → extendedSpace b M)) :
    flattenSubmodule2 b M (B.comap (act2 (extendedSpace b M) t)) = (flattenSubmodule2 b M B).comap (act2 M.W (restrictScalarsMatrix b t)) := by
  ext x
  have e := congrArg (unflatten b M) (flatten_arithmeticAction b M t (unflatten b M x))
  exact iff_of_eq (congrArg (· ∈ B) e)

def unflattenStableSubmodule [Fintype ι] [DecidableEq ι] (S : Submodule ℚ (ι × n → M.W))
    (hS : ∀ a : 𝔽, S.map (act2 M.W (restrictScalarsMatrix b (a • (1 : Matrix ι ι 𝔽)))) ≤ S) :
    Submodule 𝔽 (ι → extendedSpace b M) where
  carrier := {y | uncurryCoords b M y ∈ S}
  add_mem' hy hz := S.add_mem hy hz
  zero_mem' := S.zero_mem
  smul_mem' a y hy := by
    have h := hS a ⟨_, hy, rfl⟩
    rw [← flatten_arithmeticAction, arithmeticAction_smul_apply, arithmeticAction_one_apply] at h
    exact h

theorem flatten_unflattenStableSubmodule [Fintype ι] [DecidableEq ι] (S : Submodule ℚ (ι × n → M.W))
    (hS : ∀ a : 𝔽, S.map (act2 M.W (restrictScalarsMatrix b (a • (1 : Matrix ι ι 𝔽)))) ≤ S) : flattenSubmodule2 b M (unflattenStableSubmodule b M S hS) = S := by
  ext x
  exact Iff.rfl

theorem isSubmoduleSystem : IsSubmoduleSystem 𝔽 (extendedSpace b M) fun ι => {A | flattenSubmodule2 b M A ∈ M.D (ι × n)} where
  bot_mem ι _ := by
    change flattenSubmodule2 b M ⊥ ∈ M.D (ι × n)
    rw [flattenSubmodule_bot]
    exact M.bot_mem _
  inf_mem hA hB := by
    change flattenSubmodule2 b M _ ∈ M.D _
    rw [flattenSubmodule_inf]
    exact M.inf_mem hA hB
  sup_mem hA hB := by
    change flattenSubmodule2 b M _ ∈ M.D _
    rw [flattenSubmodule_sup]
    exact M.sup_mem hA hB
  map_mem t _ hA := by
    change flattenSubmodule2 b M _ ∈ M.D _
    rw [flattenSubmodule_map]
    exact M.map_mem _ hA
  closedUnderReindexing t _ hB := by
    change flattenSubmodule2 b M _ ∈ M.D _
    rw [flattenSubmodule_comap]
    exact M.closedUnderReindexing _ hB

def extendedSubmoduleSystem3 : SubmoduleModel.{0} 𝔽 := SubmoduleModel.of_dist_le2 (extendedSpace b M) (fun ι => {A | flattenSubmodule2 b M A ∈ M.D (ι × n)}) (isSubmoduleSystem b M)

def flattenSub (A : (extendedSubmoduleSystem3 b M).Sub ι) : M.Sub (ι × n) := ⟨flattenSubmodule2 b M A.1, A.2⟩

variable [Fintype ι] [Fintype κ]

theorem flattenSub_le_iff {A B : (extendedSubmoduleSystem3 b M).Sub ι} : flattenSub b M A ≤ flattenSub b M B ↔ A ≤ B :=
  flattenSubmodule_le_iff b M

theorem flattenSub_monotone : Monotone (flattenSub b M (ι := ι)) := fun _ _ h => (flattenSub_le_iff b M).2 h

theorem flattenSub_sup (A B : (extendedSubmoduleSystem3 b M).Sub ι) :
    flattenSub b M (A ⊔ B) = flattenSub b M A ⊔ flattenSub b M B := Subtype.ext (flattenSubmodule_sup b M A.1 B.1)

theorem flattenSub_inf (A B : (extendedSubmoduleSystem3 b M).Sub ι) :
    flattenSub b M (A ⊓ B) = flattenSub b M A ⊓ flattenSub b M B := Subtype.ext (flattenSubmodule_inf b M A.1 B.1)

theorem flattenSub_bot : flattenSub b M (⊥ : (extendedSubmoduleSystem3 b M).Sub ι) = ⊥ := Subtype.ext (flattenSubmodule_bot b M)

theorem flattenSub_top : flattenSub b M (⊤ : (extendedSubmoduleSystem3 b M).Sub ι) = ⊤ := Subtype.ext (flattenSubmodule_top b M)

theorem flattenSub_map (t : Matrix κ ι 𝔽) (A : (extendedSubmoduleSystem3 b M).Sub ι) :
    flattenSub b M (A.map t) = (flattenSub b M A).map (restrictScalarsMatrix b t) := Subtype.ext (flattenSubmodule_map b M t A.1)

theorem flattenSub_comap (t : Matrix κ ι 𝔽) (B : (extendedSubmoduleSystem3 b M).Sub κ) :
    flattenSub b M (B.comap2 t) = (flattenSub b M B).comap2 (restrictScalarsMatrix b t) := Subtype.ext (flattenSubmodule_comap b M t B.1)

theorem flattenSubmodule_scalar_stable [DecidableEq ι] (A : Submodule 𝔽 (ι → extendedSpace b M)) (a : 𝔽) :
    (flattenSubmodule2 b M A).map (act2 M.W (restrictScalarsMatrix b (a • (1 : Matrix ι ι 𝔽)))) ≤ flattenSubmodule2 b M A := by
  rw [← flattenSubmodule_map]
  refine (flattenSubmodule_le_iff b M).2 ?_
  rintro _ ⟨y, hy, rfl⟩
  rw [arithmeticAction_smul_apply, arithmeticAction_one_apply]
  exact A.smul_mem a hy

theorem flattenSub_scalar_stable [DecidableEq ι] (A : (extendedSubmoduleSystem3 b M).Sub ι) (a : 𝔽) :
    (flattenSub b M A).map (restrictScalarsMatrix b (a • (1 : Matrix ι ι 𝔽))) ≤ flattenSub b M A :=
  flattenSubmodule_scalar_stable b M A.1 a

theorem exists_flattenSub_of_scalar_stable [DecidableEq ι] (S : M.Sub (ι × n))
    (hS : ∀ a : 𝔽, S.map (restrictScalarsMatrix b (a • (1 : Matrix ι ι 𝔽))) ≤ S) : ∃ S', flattenSub b M S' = S :=
  ⟨⟨unflattenStableSubmodule b M S.1 hS, Eq.mpr (congrArg (· ∈ M.D (ι × n)) (flatten_unflattenStableSubmodule b M S.1 hS)) S.2⟩,
    Subtype.ext (flatten_unflattenStableSubmodule b M S.1 hS)⟩

theorem map_le_of_tendsto_rel {r : Matrix ι ι ℚ} {A : ℕ → M.Sub ι} {B : M.Sub ι} (hA : ∀ k, (A k).map r ≤ A k)
    (hB : Tendsto (fun k => M.rel (A k) B + M.rel B (A k)) atTop (𝓝 0)) : B.map r ≤ B := by
  refine M.strict (le_zero_iff.1 (ge_of_tendsto' hB fun k => (M.rel_triangle _ (A k) B).trans ?_))
  rw [add_comm, ← M.toMeasuredSystem.rel_sup_left (B.map r), M.rel_map]
  exact add_le_add le_rfl (M.toMeasuredSystem.rel_anti_right B fun x hx => hA k ⟨x, hx, rfl⟩)

theorem exists_flattenSub_of_tendsto_rel {A : ℕ → (extendedSubmoduleSystem3 b M).Sub ι} {B : M.Sub (ι × n)}
    (hB : Tendsto (fun k => M.rel (flattenSub b M (A k)) B + M.rel B (flattenSub b M (A k))) atTop (𝓝 0)) :
    ∃ B', flattenSub b M B' = B := by
  classical
  exact exists_flattenSub_of_scalar_stable b M B fun a => map_le_of_tendsto_rel M (fun k => flattenSub_scalar_stable b M (A k) a) hB
variable (n) in
omit [DecidableEq n] in
theorem inv_card_ne_zero2 : (Fintype.card n : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)

include b in
omit [DecidableEq n] in
theorem inv_card_ne_top : (Fintype.card n : ℝ≥0∞)⁻¹ ≠ ∞ := by
  have := b.index_nonempty
  exact ENNReal.inv_ne_top.2 (by exact_mod_cast Fintype.card_ne_zero)

variable (n) in
omit [DecidableEq n] in
theorem iSup_ne_top_of_scaled_iSup_ne_top {f : ℕ → ℝ≥0∞} (h : (⨆ k, (Fintype.card n : ℝ≥0∞)⁻¹ * f k) ≠ ∞) : (⨆ k, f k) ≠ ∞ := by
  rw [← ENNReal.mul_iSup] at h
  exact fun e => h (by rw [e, ENNReal.mul_top (inv_card_ne_zero2 n)])

def extendedRel (A B : (extendedSubmoduleSystem3 b M).Sub ι) : ℝ≥0∞ :=
  (Fintype.card n : ℝ≥0∞)⁻¹ * M.rel (flattenSub b M A) (flattenSub b M B)

omit [Fintype ι] [Fintype κ] in
theorem isMeasuredSystem_limLocalRel : IsMeasuredSystem (extendedSubmoduleSystem3 b M) fun A B => extendedRel b M A B where
  rel_eq_zero_of_le h := by rw [extendedRel, M.rel_eq_zero_of_le ((flattenSub_le_iff b M).2 h), mul_zero]
  rel_refl A B := by rw [extendedRel, extendedRel, flattenSub_inf, M.rel_refl]
  rel_add h h' := by
    rw [extendedRel, extendedRel, extendedRel, M.rel_add ((flattenSub_le_iff b M).2 h) ((flattenSub_le_iff b M).2 h'),
      mul_add]
  rel_map t A B := by rw [extendedRel, extendedRel, flattenSub_sup, flattenSub_map, flattenSub_comap, M.rel_map]

def extendedMeasuredSystem2 : MeasuredSystem.{0} 𝔽 := MeasuredSystem.of_dist_le2 (extendedSubmoduleSystem3 b M) (fun A B => extendedRel b M A B) (isMeasuredSystem_limLocalRel b M)

omit [Fintype ι] [Fintype κ] in
theorem extended_isStrictCompleteFinite2 : IsStrictCompleteFinite (extendedMeasuredSystem2 b M) where
  strict h := (flattenSub_le_iff b M).1 (M.strict ((mul_eq_zero.1 h).resolve_left (inv_card_ne_zero2 n)))
  complete :=
    { up := fun A mono fin => by
        obtain ⟨B, hB0, hB⟩ := M.complete.up (fun k => flattenSub b M (A k)) ((flattenSub_monotone b M).comp mono)
          (iSup_ne_top_of_scaled_iSup_ne_top n (f := fun k => M.rel (flattenSub b M (A k)) (flattenSub b M (A 0))) fin)
        obtain ⟨B', rfl⟩ := exists_flattenSub_of_tendsto_rel b M (A := A) (B := B) (by simpa only [hB0, zero_add] using hB)
        have lim := ENNReal.Tendsto.const_mul hB (Or.inr (inv_card_ne_top b))
        rw [mul_zero] at lim
        exact ⟨B', fun k => (congrArg _ (hB0 k)).trans (mul_zero _), lim⟩
      down := fun A anti fin => by
        obtain ⟨B, hB0, hB⟩ := M.complete.down (fun k => flattenSub b M (A k))
          ((flattenSub_monotone b M).comp_antitone anti)
          (iSup_ne_top_of_scaled_iSup_ne_top n (f := fun k => M.rel (flattenSub b M (A 0)) (flattenSub b M (A k))) fin)
        obtain ⟨B', rfl⟩ := exists_flattenSub_of_tendsto_rel b M (A := A) (B := B) (by simpa only [hB0, add_zero] using hB)
        have lim := ENNReal.Tendsto.const_mul hB (Or.inr (inv_card_ne_top b))
        rw [mul_zero] at lim
        exact ⟨B', fun k => (congrArg _ (hB0 k)).trans (mul_zero _), lim⟩ }
  fin := ENNReal.mul_ne_top (inv_card_ne_top b) (FiniteRankModel.rel_ne_top _ _)

def extendedDimensionTheory : FiniteRankModel.{0} 𝔽 := FiniteRankModel.of_dist_le2 (extendedMeasuredSystem2 b M) (extended_isStrictCompleteFinite2 b M)

omit [Fintype κ] in
theorem dim_flattenSub (S : (extendedDimensionTheory b M).Sub ι) :
    FiniteRankModel.size2 (flattenSub b M S) = Fintype.card n * FiniteRankModel.size2 S := by
  have := b.index_nonempty
  change _ = _ * ((Fintype.card n : ℝ≥0∞)⁻¹ * M.rel (flattenSub b M S) (flattenSub b M ⊥)).toReal
  rw [flattenSub_bot, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ← mul_assoc,
    mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_mul]
  rfl

def restrictionOfScalars : RestrictionOfScalars b M (extendedDimensionTheory b M) where
  e _ _ :=
    { toFun := flattenSub b M
      map_sup' := flattenSub_sup b M
      map_inf' := flattenSub_inf b M
      map_top' := flattenSub_top b M
      map_bot' := flattenSub_bot b M }
  size2 S := dim_flattenSub b M S
  map t S := flattenSub_map b M t S
  comap t S := flattenSub_comap b M t S
  jet_block_map_eq_top S hS := exists_flattenSub_of_scalar_stable b M S hS

end BasisModel

open BasisModel in
theorem scalar_extension_exists : ScalarExtensionExistence := fun _ _ _ _ _ _ b M => ⟨extendedDimensionTheory b M, ⟨restrictionOfScalars b M⟩⟩

end ArithmeticCore.NumberFields
