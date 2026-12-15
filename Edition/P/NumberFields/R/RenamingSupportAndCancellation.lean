/- Reading edition
Establishes support and cancellation facts for extended representations of basis lines,
the existence of supported Teichmüller words, renaming compatibility of orbit points, and
injectivity of shifted line cancellation.
-/

import P.NumberFields.O.OrbitLineRenamingAssembly
import P.NumberFields.O.OrbitLinesFromOrbitPointsPart3
import P.NumberFields.W.WittWordExpansionOrbitPoints
import P.PrimeCoordinates.G.GaussianIndependenceAndCenteredIndicators

noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex
open AuxiliaryTheory ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector)

namespace LiftedActionBasicProperties
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

theorem liftedGeneratorAction_eq_linearCombination (g : LinearGroup p m) (v : WittCoordinates3 p) :
    liftedGeneratorAction g v = Finsupp.linearCombination (ResidueClosureWittVectors p) (fun l => liftLevelVector (g.1 (basisVector l))) v :=
  (Finsupp.linearCombination_apply _ _).symm

theorem liftedGeneratorAction_apply_eq_zero (g : LinearGroup p m) (v : WittCoordinates3 p) (i : ℕ)
    (h : ∀ l, v l ≠ 0 → g.1 (basisVector l) i = 0) : liftedGeneratorAction g v i = 0 := by
  unfold liftedGeneratorAction
  rw [Finsupp.sum_apply]
  refine Finset.sum_eq_zero fun l hl => ?_
  simp [liftLevelVector, h l (Finsupp.mem_support_iff.1 hl)]

omit [Fact p.Prime] in
theorem apply_zero_of_mem_hyp_zero {a : LevelVector p m} (ha : a ∈ CoordinateModels.hyp (1 : LinearGroup p m) 0) : a 0 = 0 := by
  have hle : CoordinateModels.hyp (1 : LinearGroup p m) 0 ≤ LinearMap.ker (Finsupp.lapply 0) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨k, hk, rfl⟩
    change (Finsupp.single k (1 : ZMod (p ^ (m + 1)))) 0 = 0
    rw [Finsupp.single_apply]
    exact ite_eq_right_iff.2 fun h => absurd h (Set.mem_compl_singleton_iff.1 hk)
  simpa using hle ha

def residueCastHom (p m : ℕ) [Fact p.Prime] : ZMod (p ^ (m + 1)) →+* PrimeFieldClosure p :=
  ZMod.castHom (dvd_pow_self p m.succ_ne_zero) (PrimeFieldClosure p)

def reduceCoordinates2 : WittCoordinates3 p →+ (ℕ →₀ PrimeFieldClosure p) :=
  Finsupp.mapRange.addMonoidHom (WittVector.constantCoeff (p := p) (R := PrimeFieldClosure p)).toAddMonoidHom

def reduce (g : LinearGroup p m) : (ℕ →₀ PrimeFieldClosure p) →ₗ[PrimeFieldClosure p] (ℕ →₀ PrimeFieldClosure p) :=
  Finsupp.linearCombination (PrimeFieldClosure p) fun l => (g.1 (basisVector l)).mapRange (residueCastHom p m) (map_zero _)

theorem constantCoeff_val_cast (x : ZMod (p ^ (m + 1))) :
    WittVector.constantCoeff ((x.val : ResidueClosureWittVectors p)) = residueCastHom p m x := by
  rw [map_natCast, residueCastHom, ZMod.castHom_apply, ZMod.natCast_val]

theorem reduceMod_smul_liftLevelVector (x : ResidueClosureWittVectors p) (a : LevelVector p m) :
    reduceCoordinates2 (x • liftLevelVector a) = WittVector.constantCoeff x • a.mapRange (residueCastHom p m)
        (map_zero _) := by
  ext i
  show WittVector.constantCoeff (x * ((a i).val : ResidueClosureWittVectors p)) =
      WittVector.constantCoeff x * residueCastHom p m (a i)
  rw [map_mul, constantCoeff_val_cast]

theorem reduce_coordinates_lifted_generator_action (g : LinearGroup p m) (v : WittCoordinates3 p) : reduceCoordinates2 (liftedGeneratorAction g v) =
    reduce g (reduceCoordinates2 v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp [liftedGeneratorAction_eq_linearCombination]
  | add v w hWitness hw =>
    rw [liftedGeneratorAction_eq_linearCombination, map_add, ← liftedGeneratorAction_eq_linearCombination,
      ← liftedGeneratorAction_eq_linearCombination, map_add, hWitness, hw, map_add, map_add]
  | single l x =>
    rw [liftedGeneratorAction, Finsupp.sum_single_index (by rw [zero_smul]), reduceMod_smul_liftLevelVector]
    simp [reduceCoordinates2, reduce, Finsupp.linearCombination_single]

theorem reduce_mapRange (g : LinearGroup p m) (a : LevelVector p m) :
    reduce g (a.mapRange (residueCastHom p m) (map_zero _)) =
        (g.1 a).mapRange (residueCastHom p m) (map_zero _) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [Finsupp.mapRange_add (map_add _), map_add, ha, hb]
  | single l r =>
    have hSingle : (Finsupp.single l r : LevelVector p m) = r • basisVector l := by simp
    rw [Finsupp.mapRange_single, reduce, Finsupp.linearCombination_single, hSingle, map_smul]
    ext i
    simp

theorem reduce_injective (g : LinearGroup p m) : Function.Injective (reduce g) := by
  have hinv : (reduce g⁻¹).comp (reduce g) = LinearMap.id := by
    refine Finsupp.lhom_ext fun l b => ?_
    have hInvApply : (g⁻¹).1 (g.1 (basisVector l)) = basisVector l := by
      rw [← LinearEquiv.mul_apply, ← Subgroup.coe_mul, inv_mul_cancel]
      rfl
    have hSingle : reduce g (Finsupp.single l b) =
        b • (g.1 (basisVector l)).mapRange (residueCastHom p m) (map_zero _) :=
      Finsupp.linearCombination_single _ _ _
    rw [LinearMap.comp_apply, hSingle, map_smul, reduce_mapRange, hInvApply, Finsupp.mapRange_single,
        map_one, Finsupp.smul_single_one, LinearMap.id_apply]
  exact Function.LeftInverse.injective (g := reduce g⁻¹) fun w => LinearMap.congr_fun hinv w

theorem isUnit_iff_constantCoeff_ne_zero (x : ResidueClosureWittVectors p) : IsUnit x ↔ WittVector.constantCoeff x ≠ 0 :=
  ⟨fun h => (h.map _).ne_zero, fun h => WittVector.isUnit_of_coeff_zero_ne_zero x
      (by simpa using h)⟩

theorem is_primitive_lifted_generator_action (g : LinearGroup p m) {v : WittCoordinates3 p} (hWitness : v.IsPrimitive3) :
    (liftedGeneratorAction g v).IsPrimitive3 := by
  obtain ⟨l, hl⟩ := hWitness
  have hNonzero : reduceCoordinates2 v ≠ 0 := fun h =>
    (isUnit_iff_constantCoeff_ne_zero _).1 hl (by simpa [reduceCoordinates2] using DFunLike.congr_fun h l)
  have hne' : reduceCoordinates2 (liftedGeneratorAction g v) ≠ 0 := by
    rw [reduce_coordinates_lifted_generator_action]
    exact fun h => hNonzero (reduce_injective g (h.trans (map_zero _).symm))
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hne'
  exact ⟨i, (isUnit_iff_constantCoeff_ne_zero _).2 (by simpa [reduceCoordinates2] using hi)⟩

end LiftedActionBasicProperties

open LiftedActionBasicProperties in
theorem liftedGeneratorAction_properties : LiftedActionBasicProperties := by
  intro p _ m g v i hDim _ hMapEq hWitness
  refine ⟨liftedGeneratorAction_apply_eq_zero g v 0 fun l hl => ?_, is_primitive_lifted_generator_action g hWitness,
    liftedGeneratorAction_apply_eq_zero g v i, fun c => ?_⟩
  · have hlNeZero : l ≠ 0 := by
      rintro rfl
      exact hl hDim
    have hmem : basisVector l ∈ CoordinateModels.hyp (1 : LinearGroup p m) 0 := Submodule.subset_span ⟨l, hlNeZero, rfl⟩
    refine apply_zero_of_mem_hyp_zero ?_
    rw [← hMapEq]
    exact Submodule.mem_map_of_mem hmem
  · simp only [liftedGeneratorAction_eq_linearCombination, map_smul]

end ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector ResidueClosureModel WeightedSupportSystem Core)

namespace BasisLinesSupported
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {U : Set ℝ}
  {lam : ℝ≥0}

theorem extendedRep_basisLine_eq_G (ok : withinBounds p (indicatorWeight U) lam) {m : ℕ} (ι : ℕ ↪ ℕ) (i : ℕ) {k : ℕ} (hk : k ≤ m + 1) :
    S.extendedRep (indicatorWeight U) lam ι (linearCombo (basisVector i : LevelVector p m) k) = S.G (indicatorWeight U) (m + 1) k (coordForm ι (basisVector i : LevelVector p m)) := by
  rw [S.extendedRep_of_fg (linePoint_fg _ k), S.finiteBlockFiltration_linePoint ok.pf basisVector_is_basis_image hk]

theorem extendedRep_basisLine_supported (ok : withinBounds p (indicatorWeight U) lam) {m : ℕ} (ι : ℕ ↪ ℕ) (i : ℕ) {k : ℕ} (hk : k ≤ m + 1) :
    PrimeCoordinates.SupportedOn {pairIndex p m ι i} (S.extendedRep (indicatorWeight U) lam ι (linearCombo (basisVector i : LevelVector p m) k)) := by
  rw [extendedRep_basisLine_eq_G S ok ι i hk]
  exact ((S.up_symmetric ok.pf hk).eqv.perm_apply_eq_of_fixes_torsion nondegenerate_basis).supported_on_of_depends_on (basis_form_dependsOn_of_mem (Finset.mem_singleton_self _))

end BasisLinesSupported

theorem basis_lines_supported : BasisLinesSupported := by
  intro p _ _ W _ D S U lam m _ _ ok ι i k hk
  refine ⟨BasisLinesSupported.extendedRep_basisLine_supported S ok ι i hk, ?_⟩
  rw [toFamily2, ← linePoint_full]
  exact BasisLinesSupported.extendedRep_basisLine_supported S ok ι i le_rfl

end ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex

end

end

noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels ArithmeticCore.NumberFields ArithmeticCore.NumberFields.AuxiliaryEstimates
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector basisVector)

namespace SupportedWordApproximation

theorem single_eq_smul_basisVector {p m : ℕ} (k : ℕ) (a : ZMod (p ^ (m + 1))) :
    (Finsupp.single k a : LevelVector p m) = a • basisVector k := by
  simp [basisVector, Finsupp.smul_single]

end SupportedWordApproximation

open TeichmullerDigitsGiveWords SupportedWordApproximation in
theorem supported_teichmuller_words_exist : SupportedWordApproximation := by
  intro hD p _ m w
  choose t ht using fun l => hD p (m + 1) (w l)
  refine ⟨w.support.toList.flatMap fun l => basisPrimePowerWord2 l (t l) (m + 1), ?_, ?_⟩
  · intro x hx
    simp only [List.mem_flatMap, Finset.mem_toList, Finsupp.mem_support_iff, basisPrimePowerWord2,
        List.mem_map,
      List.mem_range] at hx
    obtain ⟨l, hl, c, -, rfl⟩ := hx
    exact ⟨l, hl, c, single_eq_smul_basisVector l _⟩
  · intro l
    rw [teichmullerWordSum_flatMap, Finset.sum_map_toList w.support fun i =>
        teichmullerWordSum (basisPrimePowerWord2 (m := m) i (t i) (m + 1))]
    simp only [teichmuller_word_sum_basis_prime_power2 _ _ _ le_rfl, Finsupp.finsetSum_apply, Finsupp.single_apply,
      Finset.sum_ite_eq']
    split_ifs with h
    · rw [← neg_sub]; exact (dvd_neg).2 (ht l)
    · simp [Finsupp.notMem_support_iff.1 h]

end ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex

end

section

open Filter
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector ResidueClosureModel WeightedSupportSystem Core)

namespace RenamingOrbitPointCompatibility

open OrbitPointsOfWordEstimates

theorem controlled_smul {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} (h : finiteRenamingGroup) {x y : W.M.F} {c : ℝ}
    (hn : ControlledApprox x y c) : ControlledApprox (h • x) (h • y) c :=
  (approx_mapFilt_iff (W.hActDim h)).2 hn

theorem renaming_compat_basis_step {p : ℕ} [Fact p.Prime] {m : ℕ} {ι : ℕ ↪ ℕ} {h : finiteRenamingGroup} {g : LinearGroup p m} {i k c : ℕ}
    {w : WittCoordinates3 p}
    (hw0 : w 0 = 0) (hwi : w i = 0) (hk : w k ≠ 0) (hH : modularAction g (hyp 1 0) = hyp 1 0)
    (hgi : g.1 (basisVector k) i = 0)
    (hRenameEq3 : rename2 h (coordForm ι (basisVector k : LevelVector p m)) = coordForm ι (g.1 (basisVector k))) :
    let a : LevelVector p m := (p : ZMod (p ^ (m + 1))) ^ c • basisVector k
    a 0 = 0 ∧ a i = 0 ∧ g.1 a 0 = 0 ∧ g.1 a i = 0 ∧ rename2 h (coordForm ι a) = coordForm ι (g.1 a) := by
  intro a
  have hKNeZero : k ≠ 0 := fun e => hk (e ▸ hw0)
  have hki : k ≠ i := fun e => hk (e ▸ hwi)
  have off : ∀ j, j ≠ k → a j = 0 := fun j hj => by
    simp [a, Ne.symm hj]
  refine ⟨off 0 (Ne.symm hKNeZero), off i (Ne.symm hki), ?_, ?_, ?_⟩
  · exact zero_coord_of_hyperplane_fixed hH (off 0 (Ne.symm hKNeZero))
  · simp only [a, map_smul, Finsupp.smul_apply, hgi, _root_.smul_zero]
  · simp only [a, map_smul, coordForm, PrimeCoordinates.linear_form_smul]
    funext ω
    have e := congrFun hRenameEq3 ω
    simp only [rename2, Function.comp_apply, coordForm] at e ⊢
    rw [e]

end RenamingOrbitPointCompatibility

open RenamingOrbitPointCompatibility OrbitPointsOfWordEstimates in
theorem renaming_orbit_point_compat : RenamingOrbitPointCompatibility := by
  intro lim cmFieldPropertiesProof frobenius_word_estimate hz hWordAux p _ _ W _ D S U lam m hU hI ok ι Ω κ X φ hφ link O h g s i w hs hiBound3
      hw0 hwi hg0 hH
    hMapEq hMap hfix
  obtain ⟨u, hu, huw⟩ := cmFieldPropertiesProof p m w
  have hUProps : ∀ l ∈ u, l.1 0 = 0 ∧ l.1 i = 0 ∧ g.1 l.1 0 = 0 ∧ g.1 l.1 i = 0 ∧
      rename2 h (coordForm ι l.1) = coordForm ι (g.1 l.1) := fun l hl => by
    obtain ⟨k, hk, c, hc⟩ := hu l hl
    rw [hc]
    exact renaming_compat_basis_step hw0 hwi hk hH (hMapEq k hk).1 (hMapEq k hk).2
  set u' := u.map fun l => (g.1 l.1, l.2)
  have hUZero : ∀ l ∈ u', l.1 0 = 0 := fun l hl => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hl
    exact (hUProps y hy).2.2.1
  have hc' : (teichmullerWordSum u').CompatibleOrder (m + 1) (liftedGeneratorAction g w) :=
    compatibleOrder_trans (compatibleOrder_symm (liftedGeneratorAction_word_congr g u)) (liftedGeneratorAction_congr g huw)
  have step : ∀ E, h • mapFilt hφ (X.a s • X.scale2 E (inverseFrobeniusWord E u)) =
      mapFilt hφ (X.a s • X.scale2 E (inverseFrobeniusWord E u')) :=
    fun E => by
      have e := frobenius_word_estimate hz hWordAux p W D S U lam m hU hI ok ι Ω κ X φ hφ link h g s i E
          (inverseFrobeniusWord E u) hs hiBound3
        (fun l hl => by
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hl
          exact hUProps y hy) hMap hfix
      rw [e]
      simp [u', inverseFrobeniusWord, List.map_map, Function.comp_def]
  obtain ⟨c₁, h₁⟩ := O.word u w (fun l hl => (hUProps l hl).1) huw
  obtain ⟨c₂, h₂⟩ := O.word u' (liftedGeneratorAction g w) hUZero hc'
  have t₁ : HasGeometricApproximation p (fun E => mapFilt hφ (X.a s • X.scale2 E (inverseFrobeniusWord E u')))
      (h • mapFilt hφ (X.a s • O.pt w)) :=
    ⟨c₁, h₁.mono fun E hE => by
      dsimp only at hE ⊢
      rw [← step E]
      exact controlled_smul h ((approx_mapFilt_iff hφ).2 (hE.smul _))⟩
  have t₂ : HasGeometricApproximation p (fun E => mapFilt hφ (X.a s • X.scale2 E (inverseFrobeniusWord E u')))
      (mapFilt hφ (X.a s • O.pt (liftedGeneratorAction g w))) :=
    ⟨c₂, h₂.mono fun E hE => (approx_mapFilt_iff hφ).2 (hE.smul _)⟩
  exact (lim p W.M _).2.1 _ _ t₁ t₂

end ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex

end

end

section

open scoped NNReal
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector ResidueClosureModel WeightedSupportSystem Core)

namespace SupportedStepCancellation
open PrimeCoordinates
variable {K : Type} [Field K] {W : EquivariantModel K} [W.IsDense]

private theorem is_cell_split_of_mem_disjoint_generators {I : Finset CoordSlot} {x x' : W.M.F} (h : Filtration2.IsOpposite x x') (hx : SupportedOn I x)
    (hx' : SupportedOn I x') {U : W.M.Sub Unit} (hU : U ∈ disjointGenerators W I) : Filtration2.IsCellSplit x x' U := by
  obtain ⟨I', hd, hU⟩ := hU
  have indep : ∀ {y : W.M.F}, SupportedOn I y → ∀ a, FiniteRankModel.size2 (U ⊓ y.step a) =
      FiniteRankModel.size2 U * FiniteRankModel.size2 (y.step a) := fun hy a => by
    have := dim_inf_eq_mul_of_supported hU (hy.agreeOff hd.symm a)
    rwa [SubmoduleModel.Sub.pow_unit, inf_comm, mul_comm] at this
  rw [Filtration2.IsCellSplit, gram_indicator_of_dim_inf_mul (indep hx), gram_indicator_of_dim_inf_mul (indep hx'), h.mean2]
  ring

private theorem is_cell_split_of_is_disjoint_generated {I : Finset CoordSlot} {x x' : W.M.F} (h : Filtration2.IsOpposite x x') (hx : SupportedOn I x)
    (hx' : SupportedOn I x') {S : W.M.Sub Unit} (hS : IsDisjointGenerated W I S) : Filtration2.IsCellSplit x x' S := by
  have shift : ∀ {U : W.M.Sub Unit},
      Filtration2.IsCellSplit x x' U ↔ Filtration2.IsCellSplit (x.translate2 (-x.mean2)) (x'.translate2 (-(-x.mean2))) U :=
          fun {U} => by
    rw [Filtration2.IsCellSplit, Filtration2.IsCellSplit, Filtration2.inner_translate_right, Filtration2.inner_translate_right]
    constructor <;> intro e <;> linarith
  have mass : mass2 (W.M.Sub Unit) = 1 := W.mass
  refine shift.2 (FiniteRankModel.cell_split_of_mem_generated_closure (h.translate2 _) ?_
      (fun U hU => shift.1 (is_cell_split_of_mem_disjoint_generators h hx hx' hU)) hS)
  rw [Filtration2.degree_translate, mass]
  ring

end SupportedStepCancellation

theorem supported_step_cancellation : SupportedStepCancellation := by
  intro p _ _ W _ D S U lam m _ _ ok ι Ω κ X φ hφ hζ i y n hy up down2
  refine hy W.M φ hφ n fun N hN => ?_
  rw [hζ N hN.is_tame]
  obtain ⟨d, on⟩ := S.exists_supported_outsideOutputs ok hN
  exact fun t => SupportedStepCancellation.is_cell_split_of_is_disjoint_generated n.of_equiv2 up down2 (on.agreeOff disjoint_singleton_outsideOutputs t)

end ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex

end

end

noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (ResidueClosureModel)

theorem renaming_preserves_steps : RenamingPreservesSteps := by
  intro p _ _ W h
  refine ⟨fun x y => EquivariantModel.actOn_add _ h x y, fun n x hu hd hx => ?_⟩
  have hEquivImage := FiniteRankModel.mapFiltration_cancelsOnSteps_iff _ (W.hActDim h Unit) n.of_equiv2 hx
  change Filtration2.CancelsOnSteps (h • n.up) (h • n.down2) (h • x) at hEquivImage
  rwa [hu, hd] at hEquivImage

end ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex

end

noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector ResidueClosureModel WeightedSupportSystem)

namespace ShiftedLineCancellation

theorem eq_of_eventual_prime_pow_approx {L : Type} [CompleteValuedLattice L] {x y : Filtration2 L} (h : ControlledApprox x y 0) : x = y := by
  ext a
  have h₁ := h.1 a
  have h₂ := h.2 a
  rw [sub_zero] at h₁ h₂
  exact le_antisymm h₁ h₂

end ShiftedLineCancellation

theorem shifted_line_cancellation : ShiftedLineCancellation := by
  intro p _ _ W _ D S U lam m _ _ ok ι i k x y hk hXYCond h
  obtain ⟨o₁, opposite, -, hOrthOn, hSupported⟩ := S.exists_supported_basis_opposite (ι := ι) ok i (le_refl (m + 1))
  obtain ⟨o₂, oppositeAtK, -, hOrthOnAtK, -⟩ := S.exists_supported_basis_opposite (ι := ι) ok i hk
  have line : ∀ j ≤ m + 1, S.extendedRep (indicatorWeight U) lam ι (linearCombo (basisVector i : LevelVector p m) j) =
      S.G (indicatorWeight U) (m + 1) j (coordForm ι (basisVector i : LevelVector p m)) :=
    fun j hj => (S.extendedRep_of_fg (linePoint_fg _ _)).trans (S.finiteBlockFiltration_linePoint ok.pf basisVector_is_basis_image hj)
  have hPerm : ∀ j ≤ m + 1, PrimeCoordinates.SupportedOn {pairIndex p m ι i}
      (S.G (indicatorWeight U) (m + 1) j (coordForm ι (basisVector i : LevelVector p m))) := by
    intro j hj
    have := ((S.up_symmetric ok.pf hj).eqv.perm_apply_eq_of_fixes_torsion (nondegenerate_basis (ι := ι) (l := i))).on copySupport_singleton_is_basis_form.ge
    simpa [PrimeCoordinates.SignedDigitExpansion.On2, PrimeCoordinates.SignedDigitExpansion.copySupport] using this
  have top : S.extendedRep (indicatorWeight U) lam ι (toFamily2 (basisVector i : LevelVector p m)) =
      S.G (indicatorWeight U) (m + 1) (m + 1) (coordForm ι (basisVector i : LevelVector p m)) :=
    (congrArg _ (linePoint_full _).symm).trans (line _ le_rfl)
  rw [top, line k hk] at h
  let n₁ : GradingRep W.M := ⟨_, o₁, opposite⟩
  let n₂ : GradingRep W.M := ⟨_, o₂, oppositeAtK⟩
  obtain ⟨x₁, y₁⟩ := hXYCond n₁ (hPerm _ le_rfl) hOrthOn
  obtain ⟨x₂, y₂⟩ := hXYCond n₂ (hPerm _ hk) hOrthOnAtK
  have base : ControlledApprox (x ⊞₂ S.G (indicatorWeight U) (m + 1) k (coordForm ι (basisVector i : LevelVector p m)) ⊞₂ S.G (indicatorWeight U) (m + 1) (m + 1)
      (coordForm ι (basisVector i)))
      (y ⊞₂ S.G (indicatorWeight U) (m + 1) k (coordForm ι (basisVector i : LevelVector p m)) ⊞₂ S.G (indicatorWeight U) (m + 1) (m + 1)
          (coordForm ι (basisVector i))) 0 := by
    rw [h]
    exact ControlledApprox.refl2 _ le_rfl
  have graded_piece_le_lift := ControlledApprox.field_point_ext_of_base_change opposite (opposite.compatible_box x₁ (hSupported k hk))
      (opposite.compatible_box y₁ (hSupported k hk)) base
  exact ShiftedLineCancellation.eq_of_eventual_prime_pow_approx (graded_piece_le_lift.field_point_ext_of_base_change oppositeAtK x₂ y₂)

end ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex

end
