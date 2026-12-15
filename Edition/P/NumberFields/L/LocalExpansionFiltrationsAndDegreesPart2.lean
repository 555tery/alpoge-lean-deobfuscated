/- Reading edition
Defines local expansion data and finite basic filtrations, proves compatibility of
reduction with filtration operations, and constructs integer-step approximations with
controlled distance and integrated degree.
-/

import P.NumberFields.A.ArithmeticModelsAndDegreeAxiomsPart2
import P.Auxiliary.S.SummedFiltrationCertificates

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates
open AuxiliaryTheory MetricCone CompleteCATZeroSpace NumberField AuxiliaryTheory.EffectiveMixedShimuraModelForm

structure LocalExpansionData where
  F : Type
  [kerFixedField : Field F]
  [binaryEquiv : NumberField F]
  A₀ : ArithmeticModel
  d₀ : DegreeTheory A₀
  B : ArithmeticModel2 A₀ F
  dg : ArithmeticDegreeTheory d₀ B
attribute [instance] LocalExpansionData.kerFixedField LocalExpansionData.binaryEquiv

namespace LocalExpansionData
variable (A : LocalExpansionData)
abbrev toEquivariantModel : EquivariantModel A.F := A.B.toEquivariantModel
abbrev M : FiniteRankModel.{0} A.F := A.B.toEquivariantModel.M
abbrev act2 := A.B.toEquivariantModel.act
abbrev CoordPolynomial : Type := 𝓞 A.F
abbrev pairConsistencyIndicator : Type := Pair A.F
def dim : ℝ := Module.finrank ℚ A.F
abbrev upper_companion (P : A.pairConsistencyIndicator) := A.A₀.res P.1
abbrev reduce2 (P : A.pairConsistencyIndicator) : A.M.Sub Unit →o (A.upper_companion P).M.Sub Unit := A.B.red P
abbrev restrictValue (P : A.pairConsistencyIndicator) (y : A.M.F) : (A.upper_companion P).M.F := A.B.restrictValue P y
abbrev bracket2 (q : Nat.Primes) : IndexSet (A.M.Sub Unit) := A.B.pl q
abbrev X (q : Nat.Primes) := A.B.X q
abbrev Generated (S : A.M.Sub Unit) : Prop := A.B.toEquivariantModel.Generated S
def isFiniteBasic (y : A.M.F) : Prop := (Set.range y.step).Finite ∧ ∀ a, A.Generated (y.step a)
abbrev actOnSub (g : finiteRenamingGroup) (T : A.M.Sub Unit) : A.M.Sub Unit := (A.act2.hom g).app Unit T
def indexWeight (S : A.M.Sub Unit) : ℝ := A.dg.deg S
def D (y : A.M.F) : ℝ := -∫ a, A.indexWeight (y.step a)
def constrainedValue (q : Nat.Primes) (n : A.X q) (T : A.M.Sub Unit) : ℝ := A.indexWeight T + Real.log q * A.B.localHeight q T n
def localFiltrationValue (q : Nat.Primes) (n : A.X q) (y : A.M.F) : ℝ := A.D y - Real.log q * (A.bracket2 q).b y n

theorem mass2 : A.M.mass2 = 1 := A.B.mass
theorem one_le_dim2 : 1 ≤ A.dim := Nat.one_le_cast.2 Module.finrank_pos
theorem dim_red (P : A.pairConsistencyIndicator) (S : A.M.Sub Unit) : FiniteRankModel.size2 (M := (A.upper_companion P).M) (A.reduce2 P S) = FiniteRankModel.size2 S := A.B.dim_red P S
theorem reduction_top (P : A.pairConsistencyIndicator) : A.reduce2 P ⊤ = ⊤ := A.B.reduction_top P
theorem map_renaming_eq_action (P : A.pairConsistencyIndicator) (g : finiteRenamingGroup) (S : A.M.Sub Unit) : A.reduce2 P (A.actOnSub g S) = ((A.upper_companion P).act.hom g).app Unit (A.reduce2 P S) :=
  A.B.map_renaming_eq_action P g Unit S
theorem deg_top : A.indexWeight ⊤ = 0 := by
  rw [indexWeight, ← A.B.ext_top, A.dg.deg_ext _ ArithmeticModel.generated_top, A.d₀.deg_top]
theorem deg_bot : A.indexWeight ⊥ = 0 := by
  rw [indexWeight, ← Filtration2.map_bot_of_val_eq (L' := A.M.Sub Unit) A.B.ext A.B.dim_ext2, A.dg.deg_ext _ ArithmeticModel.generated_bot, A.d₀.deg_bot]
theorem score_nonpos_of_limit_norm_zero {S : A.M.Sub Unit} (h : A.Generated S) : A.indexWeight S ≤ 0 := A.dg.nonpos S h
theorem deg_action_of_generated (g : finiteRenamingGroup) {S : A.M.Sub Unit} (h : A.Generated S) : A.indexWeight (A.actOnSub g S) = A.indexWeight S := A.dg.act g S h
theorem height_smul_origin_fixed (ℓ) (g : finiteRenamingGroup) (n : A.X ℓ) :
    (A.bracket2 ℓ).volume3 (g • n) = (A.bracket2 ℓ).volume3 n ∧ g • (ImportedChain.o : A.X ℓ) = ImportedChain.o :=
  ⟨(A.B.localAction ℓ).volume3 g n.pt.2, (A.B.localAction ℓ).actOnChains_origin g⟩
private theorem lub_map_modular_action_of_finite_range (ℓ) (g : finiteRenamingGroup) {y : A.M.F} (hy : (Set.range y.step).Finite) :
    (A.bracket2 ℓ).lubMap (A.toEquivariantModel.modularAction g y) = (A.B.localAction ℓ).actOnChains g ((A.bracket2 ℓ).lubMap y) := by
  have hy' : (Set.range (A.toEquivariantModel.modularAction g y).step).Finite :=
    (hy.image ((A.act2.hom g).app Unit)).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩)
  have hC : ∀ S, (A.bracket2 ℓ).placeImage S ∈ (A.bracket2 ℓ).T.C Unit := fun S => ((A.bracket2 ℓ).pure S).1
  refine ImportedChain.ext (Subtype.ext ((A.B.localAction ℓ).app_isLUB_eq g (fun β => (A.bracket2 ℓ).T.tensorPow_mem _ _ (hC _))
    ((A.bracket2 ℓ).T.closure3 _ ((A.bracket2 ℓ).lubMap y).pt.2) ((A.bracket2 ℓ).T.closure3 _ ((A.bracket2 ℓ).lubMap _).pt.2) ((A.bracket2 ℓ).lubMapSpec y hy) ?_))
  simp only [(A.B.localAction ℓ).scale2 g _ _ (hC _)]
  simpa only [← A.B.embeddingEq, A.B.actionCompat, EquivariantModel.actOn_step] using (A.bracket2 ℓ).lubMapSpec _ hy'
theorem placeData_actOn (ℓ) (g : finiteRenamingGroup) (y z : A.M.F) (n : A.X ℓ) :
    (A.bracket2 ℓ).nu2 (A.toEquivariantModel.modularAction g y) = g • (A.bracket2 ℓ).nu2 y ∧
    (A.bracket2 ℓ).b (A.toEquivariantModel.modularAction g z) (g • n) = (A.bracket2 ℓ).b z n := by
  have key := (A.bracket2 ℓ).center_equivariant _ ((A.B.localAction ℓ).isometry_actOnChains g) (A.toEquivariantModel.modularAction g)
    (A.toEquivariantModel.isometry_actOn g).continuous (A.toEquivariantModel.actOn_smul g)
    (fun y => by rw [Filtration2.center2, Filtration2.center2, A.toEquivariantModel.degree_actOn, A.toEquivariantModel.actOn_shift])
    fun _ hy => A.lub_map_modular_action_of_finite_range ℓ g hy
  exact ⟨(key y n).1, (key z n).2⟩

variable {A}
theorem generated_bot : A.Generated ⊥ := SubmoduleModel.Generated.bot Unit
theorem generated_top : A.Generated ⊤ := SubmoduleModel.Generated.top Unit
theorem generated_inf {S S' : A.M.Sub Unit} (h : A.Generated S) (h' : A.Generated S') : A.Generated (S ⊓ S') := SubmoduleModel.Generated.inf h h'
theorem generated_sup {S S' : A.M.Sub Unit} (h : A.Generated S) (h' : A.Generated S') : A.Generated (S ⊔ S') := SubmoduleModel.Generated.sup h h'
theorem generated_action (g : finiteRenamingGroup) {S : A.M.Sub Unit} (h : A.Generated S) : A.Generated (A.actOnSub g S) := h.act2 g
variable {y z : A.M.F} {δ : ℝ}
theorem isFiniteBasic.of_finite_step_set {s : Set (A.M.Sub Unit)} (fin : s.Finite) (hs : ∀ S ∈ s, A.Generated S)
    (h : ∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ y.step a ∈ s) : A.isFiniteBasic y := by
  refine ⟨((fin.insert ⊥).insert ⊤).subset (Set.range_subset_iff.2 h), fun a => ?_⟩
  rcases h a with e | e | e
  exacts [e ▸ generated_top, e ▸ generated_bot, hs _ e]
theorem isFiniteBasic.of_step_range_subset (hz : A.isFiniteBasic z) (h : ∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, z.step b = y.step a) :
    A.isFiniteBasic y :=
  isFiniteBasic.of_finite_step_set hz.1 (Set.forall_mem_range.2 hz.2) h
theorem isFiniteBasic.topPath : A.isFiniteBasic 0 :=
  isFiniteBasic.of_finite_step_set Set.finite_empty (by simp) fun a => by rw [Filtration2.zero_step]; split_ifs <;> simp
theorem isFiniteBasic.indicator2 {S : A.M.Sub Unit} (h : A.Generated S) : A.isFiniteBasic (Filtration2.indicator2 S) :=
  isFiniteBasic.of_finite_step_set (Set.finite_singleton S) (by simpa using h) fun a => by rw [Filtration2.step_indicator]; split_ifs <;> simp
theorem isFiniteBasic.smul (h : A.isFiniteBasic y) (ξ : ℝ≥0) : A.isFiniteBasic (ξ • y) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [MetricCone.zero_smul']; exact isFiniteBasic.topPath
  · exact h.of_step_range_subset fun a => .inr (.inr ⟨_, (Filtration2.smul_step_of_ne_zero hξ y a).symm⟩)
theorem isFiniteBasic.translate2 (h : A.isFiniteBasic y) (c : ℝ) : A.isFiniteBasic (y.translate2 c) :=
  h.of_step_range_subset fun _ => .inr (.inr ⟨_, rfl⟩)
theorem isFiniteBasic.truncate2 (h : A.isFiniteBasic y) (a : ℝ≥0) : A.isFiniteBasic (y.truncate2 a) :=
  h.of_step_range_subset fun b => by rw [Filtration2.step_truncate]; split_ifs <;> simp
theorem isFiniteBasic.discretize (h : A.isFiniteBasic y) {δ : ℝ} (θ : ℝ) (hδ : 0 < δ) : A.isFiniteBasic (y.discretize δ θ hδ) :=
  h.of_step_range_subset fun _ => .inr (.inr ⟨_, rfl⟩)
theorem isFiniteBasic.modularAction (h : A.isFiniteBasic y) (g : finiteRenamingGroup) : A.isFiniteBasic (A.toEquivariantModel.modularAction g y) :=
  ⟨(h.1.image ((A.act2.hom g).app Unit)).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩),
    fun a => generated_action g (h.2 a)⟩
theorem isFiniteBasic.box (h : A.isFiniteBasic y) (h' : A.isFiniteBasic z) : A.isFiniteBasic (y ⊞₂ z) :=
  ⟨Filtration2.merge_finite_range h.1 h'.1, Filtration2.merge_step_mem (𝒟 := {S | A.Generated S}) (fun _ => FiniteRankModel.generated_sSup)
    (fun _ => FiniteRankModel.generated_sInf) h.1 h'.1 h.2 h'.2⟩

section Reduction
variable (P : A.pairConsistencyIndicator)
theorem step_reduce (y : A.M.F) (a : ℝ) : (A.restrictValue P y).step a = A.reduce2 P (y.step a) := rfl
theorem reduce_smul (ξ : ℝ≥0) (y : A.M.F) : A.restrictValue P (ξ • y) = ξ • A.restrictValue P y := Filtration2.map_smul2 _ _ _ ξ y
theorem reduce_translate (y : A.M.F) (c : ℝ) : A.restrictValue P (y.translate2 c) = (A.restrictValue P y).translate2 c := rfl
theorem reduce_truncate (y : A.M.F) (a : ℝ≥0) : A.restrictValue P (y.truncate2 a) = (A.restrictValue P y).truncate2 a :=
  Filtration2.map_truncate _ _ _ a y
theorem reduce_discretize (y : A.M.F) {δ : ℝ} (θ : ℝ) (hδ : 0 < δ) :
    A.restrictValue P (y.discretize δ θ hδ) = (A.restrictValue P y).discretize δ θ hδ := rfl
theorem reduce_action (g : finiteRenamingGroup) (y : A.M.F) : A.restrictValue P (A.toEquivariantModel.modularAction g y) = (A.upper_companion P).modularAction g (A.restrictValue P y) :=
  Filtration2.ext (funext fun a => A.map_renaming_eq_action P g (y.step a))
theorem reduce_indicator (S : A.M.Sub Unit) : A.restrictValue P (Filtration2.indicator2 S) = Filtration2.indicator2 (A.reduce2 P S) := Filtration2.map_indicator _ _ _ S
theorem measure_reduce (y : A.M.F) : (A.restrictValue P y).extendedGroupLaw = y.extendedGroupLaw := Filtration2.distribution_map _ _ _ y
theorem degree_reduce (y : A.M.F) : (A.restrictValue P y).mean2 = y.mean2 := Filtration2.degree_map2 _ _ _ y
theorem norm_reduce (y : A.M.F) : norm2 (A.restrictValue P y) = norm2 y := (Filtration2.inner_le_map_and_norm_map _ _ _ y y).2
theorem lipschitz_reduce : LipschitzWith 1 (A.restrictValue P) := Filtration2.lipschitz_map _ (A.dim_red P) (A.reduction_top P)
theorem inner_le_inner_reduce (y z : A.M.F) : pairing2 y z ≤ pairing2 (A.restrictValue P y) (A.restrictValue P z) := (Filtration2.inner_le_map_and_norm_map _ _ _ y z).1
theorem bounded_by_reduce {y : A.M.F} {R : ℕ} (h : LocalModels.IsIntegerStep y R) : LocalModels.IsIntegerStep (A.restrictValue P y) R :=
  ⟨fun a => congrArg (A.reduce2 P) (h.1 a), (congrArg (A.reduce2 P) h.2.1).trans (A.reduction_top P),
    (congrArg (A.reduce2 P) h.2.2).trans (Filtration2.map_bot_of_val_eq _ (A.dim_red P))⟩


theorem reduce_filtration_extension (y : A.A₀.M.F) : A.restrictValue P (A.B.extendFiltration y) = A.A₀.restrictValue P.1 y := Filtration2.ext (funext fun _ => A.B.red_ext P _)
end Reduction

section Height
variable (A)
variable {y z : A.M.F}
theorem integrable_deg_step (h : A.isFiniteBasic y) : Integrable fun a => A.indexWeight (y.step a) :=
  Filtration2.integrable_step_of_finite_range h.1 A.indexWeight A.deg_bot A.deg_top
theorem D_nonneg (h : A.isFiniteBasic y) : 0 ≤ A.D y :=
  neg_nonneg.2 (integral_nonpos fun a => A.dg.nonpos _ (h.2 a))
theorem D_zero : A.D 0 = 0 := by
  simp only [D, Filtration2.zero_step, apply_ite A.indexWeight, A.deg_top, A.deg_bot, ite_self, integral_zero, neg_zero]
theorem D_boolIndicator {S : A.M.Sub Unit} : A.D (Filtration2.indicator2 S) = -A.indexWeight S := by
  have e : (fun a => A.indexWeight ((Filtration2.indicator2 S).step a)) = (Set.Ioc 0 1).indicator fun _ => A.indexWeight S := by
    funext a
    rcases le_or_gt a 0 with h₀ | h₀
    · rw [Filtration2.step_indicator_of_nonpos S h₀, A.deg_top, Set.indicator_of_notMem fun h => h.1.not_ge h₀]
    rcases le_or_gt a 1 with h₁ | h₁
    · rw [Filtration2.step_indicator_of_pos_le_one S h₀ h₁, Set.indicator_of_mem (Set.mem_Ioc.2 ⟨h₀, h₁⟩)]
    · rw [Filtration2.step_indicator_of_one_lt S h₁, A.deg_bot, Set.indicator_of_notMem fun h => h.2.not_gt h₁]
  rw [D, e, integral_indicator_const _ measurableSet_Ioc]
  simp
theorem D_modularAction (g : finiteRenamingGroup) (h : A.isFiniteBasic y) : A.D (A.toEquivariantModel.modularAction g y) = A.D y := by
  simp only [D, indexWeight, EquivariantModel.actOn_step, A.dg.act g _ (h.2 _)]
theorem D_smul_translate (ξ : ℝ≥0) (c : ℝ) (y : A.M.F) : A.D ((ξ • y).translate2 c) = ξ * A.D y := by
  have shift : A.D ((ξ • y).translate2 c) = A.D (ξ • y) :=
    congrArg Neg.neg (integral_sub_right_eq_self (fun a => A.indexWeight ((ξ • y).step a)) c)
  rw [shift]
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [MetricCone.zero_smul', A.D_zero, NNReal.coe_zero, zero_mul]
  · simp only [D, Filtration2.smul_step_of_ne_zero hξ]
    rw [Measure.integral_comp_div fun a => A.indexWeight (y.step a), NNReal.abs_eq, smul_eq_mul, mul_neg]
theorem exists_dyadic_approx (h : A.isFiniteBasic y) (hδ : 0 < δ) : ∃ θ ∈ Set.Ico 0 δ, A.D (y.discretize δ θ hδ) ≤ A.D y := by
  simpa only [D, integral_neg] using Filtration2.exists_shift_integral_le h.1 hδ (fun S => -A.indexWeight S) (by rw [A.deg_bot, neg_zero])
    (by rw [A.deg_top, neg_zero]) fun a => neg_nonneg.2 (A.dg.nonpos _ (h.2 a))
theorem D_truncate_le (h : A.isFiniteBasic y) (a : ℝ≥0) : A.D (y.truncate2 a) ≤ A.D y := by
  refine neg_le_neg (integral_mono (A.integrable_deg_step h) (A.integrable_deg_step (h.truncate2 a)) fun b => ?_)
  simp only [Filtration2.step_truncate]
  split_ifs
  · exact (A.dg.nonpos _ (h.2 b)).trans_eq A.deg_top.symm
  · exact le_rfl
  · exact (A.dg.nonpos _ (h.2 b)).trans_eq A.deg_bot.symm
theorem defect_translate (y : A.M.F) (c : ℝ) : A.D (y.translate2 c) = A.D y :=
  congrArg Neg.neg (integral_sub_right_eq_self (fun a => A.indexWeight (y.step a)) c)
theorem exists_scaled_step_approx (compatibility_of_successive_data : A.isFiniteBasic y) {r : ℝ} (hy : y.SupportedIn r) (t : ℝ≥0) :
    ∃ y', A.isFiniteBasic y' ∧ LocalModels.IsIntegerStep y' (⌈(t : ℝ) * r⌉₊ + 1) ∧ A.D y' ≤ t * A.D y ∧ dist y' (t • y) ≤ 2 := by
  have mass : AuxiliaryTheory.mass2 (A.M.Sub Unit) = 1 := A.mass2
  obtain ⟨θ, hθ, hD⟩ := A.exists_dyadic_approx (compatibility_of_successive_data.smul t) one_pos
  refine ⟨((t • y).discretize 1 θ one_pos).translate2 (-θ), ((compatibility_of_successive_data.smul t).discretize θ one_pos).translate2 _,
    FiltrationApproximation.integer_step_discretize_translate (hy.smul t) hθ, ?_, ?_⟩
  · rw [defect_translate, ← A.D_smul_translate t 0 y, Filtration2.translate_zero]
    exact hD
  · have shift := Filtration2.dist_translate_self mass ((t • y).discretize 1 θ one_pos) (-θ)
    have round := Filtration2.dist_discretize_le (θ := θ) one_pos (t • y)
    rw [mass, Real.sqrt_one, dist_comm] at round
    rw [abs_neg, abs_of_nonneg hθ.1] at shift
    linarith [dist_triangle (((t • y).discretize 1 θ one_pos).translate2 (-θ)) ((t • y).discretize 1 θ one_pos) (t • y), hθ.2]
end Height
end LocalExpansionData

end ArithmeticCore.NumberFields.SlopeEstimates
