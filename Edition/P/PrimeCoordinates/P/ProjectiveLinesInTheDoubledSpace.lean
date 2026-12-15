/- Reading edition
Constructs projective lines by evaluation in a doubled dimension theory and proves that
distinct lines intersect trivially, have dimension one half at unit mass, and are
invariant under coordinatewise endomorphisms.
-/

module

public import P.PrimeCoordinates.P.PrimeProjectiveTripleConditions
public import P.PrimeCoordinates.D.DoubledDimensionAndTensorIndependence
public import P.PrimeCoordinates.C.CenteredIndicatorsAndSymmetricLaws

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.ProjectiveTripleExtensions
open MetricCone LocalModels SubmoduleModel FiniteRankModel
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

theorem dim_inf_eq_mul_of_indep {𝒰 𝒰' : Set (M.Sub Unit)} (h : Indep 𝒰 𝒰') {S T : M.Sub Unit} (hS : S ∈ 𝒰) (hT : T ∈ 𝒰') :
    size2 (S ⊓ T) = size2 S * size2 T := by
  have inj : ∀ x, act2 M.W (selectionMatrix K fun _ : Unit × Unit => ()) x = 0 → x = 0 := fun x hx =>
    funext fun _ => congrFun ((arithmeticAction_selection_apply _ x).symm.trans hx) ((), ())
  rw [← h S T (.gen hS) (.gen hT), ← dim_map_of_injective _ inj]
  refine congrArg _ (Sub.ext fun x => Sub.mem_map_reindex.trans (Iff.trans ⟨?_, fun hx => ?_⟩ mem_vectorTimesRow_iff.symm))
  · rintro ⟨y, hy, rfl⟩
    exact ⟨fun _ => hy.1, fun _ => hy.2⟩
  · exact ⟨fun _ => x ((), ()), ⟨hx.1 (), hx.2 ()⟩, rfl⟩

theorem isIntegerStep_indicator (U : M.Sub Unit) : IsIntegerStep (Filtration2.indicator2 U : M.F) 1 := by
  refine ⟨fun a => ?_, Filtration2.step_indicator_of_nonpos U (by norm_num), Filtration2.step_indicator_of_one_lt U (by norm_num)⟩
  have h₀ : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by rw [← Int.ceil_nonpos (a := a)]; norm_cast
  have h₁ : ((⌈a⌉ : ℤ) : ℝ) ≤ 1 ↔ a ≤ 1 := by rw [← Int.cast_one, Int.cast_le, Int.ceil_le]
  simp only [Filtration2.step_indicator, h₀, h₁]

theorem eval_chart_eq_smul_first (v : OnePoint K) : ∃ c : K, c ≠ 0 ∧ ∀ y : Fin 2 → M.W,
    act2 M.W (evalRow (point2 v) 2) (act2 M.W (symPowMatrix (chartMatrix v) 2) y) = fun _ => c • y 0 := by
  refine ⟨v.elim (-1) fun _ => 1, by cases v <;> simp, fun y => funext fun _ => ?_⟩
  rw [arithmeticAction_comp_apply, evalRow_mul_symPowMatrix]
  cases v <;> simp [arithmeticAction_apply, evalRow, chartMatrix, point2]

theorem le_chart_tensor_of_eval_le {X : M.Sub (Fin 2)} {U : M.Sub Unit} {v : OnePoint K} (h : X.map (evalRow (point2 v) 2) ≤ U) :
    X ≤ (productSub fun j : Fin 2 => (Filtration2.indicator2 U).step ((1 : ℕ) - j)).map (symPowMatrix (chartMatrix v) 2) := by
  intro x hx
  obtain ⟨c, hc, ev⟩ := eval_chart_eq_smul_first (M := M) v
  have unit := (det_symPowMatrix_ne_zero (g := chartMatrix v) (by simp [det_chartMatrix]) 2).isUnit
  have e : act2 M.W (symPowMatrix (chartMatrix v) 2) (act2 M.W (symPowMatrix (chartMatrix v) 2)⁻¹ x) = x := by
    rw [arithmeticAction_comp_apply, Matrix.mul_nonsing_inv _ unit, arithmeticAction_one_apply]
  refine ⟨_, (mem_sigmaTensor_iff _ _).2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩), e⟩
  · have := U.1.smul_mem c⁻¹ (h ⟨x, hx, rfl⟩)
    rw [← e, ev] at this
    simpa [Filtration2.step_indicator_one, Pi.smul_def, hc] using this
  · simp [Filtration2.step_indicator_of_nonpos]

variable (p : ℕ) [Fact p.Prime] [CharP K p] [Infinite K] [PerfectRing K p]

theorem eval_le_supportFiberLimit_step (N : Finset (OnePoint K)) (Λ : OnePoint K → M.Sub Unit) {X : M.Sub (Fin 2)}
    (h : ∀ v ∈ N, X.map (evalRow (point2 v) 2) ≤ Λ v) (s : OnePoint K) :
    X.map (evalRow (point2 s) 2) ≤ (supportFiberLimit p N (fun v => Filtration2.indicator2 (Λ v)) s).step (N.card - 1) := by
  set D := chartSupportData N (fun v => Filtration2.indicator2 (Λ v)) 1
  have idx : D.stepIndex (N.card - 1) = 2 := by
    have : D.degree2 = N.card := by simp [D, Data2.degree2, chartSupportData]
    rw [Data2.stepIndex, this, Int.ceil_sub_one, Int.ceil_natCast]
    omega
  rw [supportFiberLimit_eq_truncated p N _ s fun v _ => isIntegerStep_indicator (Λ v), truncatedSupportFiber,
      Data2.supportFiltration_eval_step, idx, D.eval_generatedFamily_eq_diagonal 2 (pointToModel_ne_zero s)]
  refine Sub.map_mono2 _ (le_trans (le_iInf fun v => ?_) (D.sections_le_saturatedFamily le_rfl))
  simpa only [D, chartSupportData, (isIntegerStep_indicator _).normalizeTrunc] using le_chart_tensor_of_eval_le
      (h _ (N.equivFin.symm v).2)

omit [Infinite K] [PerfectRing K p] [CharP K p] [Fact p.Prime]

def diagonalPlane (M : FiniteRankModel.{0} K) : (importedPlaneHeightTheorem M).Sub (Fin 2) :=
  (flat (M := M.toSubmoduleModel)).symm (Sub.mapVector (fun q : Fin 2 × Fin 2 => if q.1 = q.2 then 1 else 0) ⊤)

def joinedRays (M : FiniteRankModel.{0} K) (s : OnePoint K) : (importedPlaneHeightTheorem M).Sub Unit :=
    (diagonalPlane M).map (evalRow (point2 s) 2)

def mul_vec_eq_of_cm_fixed_torsion (s : OnePoint K) : Fin 2 → K := ![(point2 s).2, (point2 s).1]

theorem mem_lineFamily_iff {s : OnePoint K} {x : Unit → Fin 2 → M.W} :
    x ∈ (joinedRays M s).1 ↔ ∃ w : M.W, x = fun _ k => mul_vec_eq_of_cm_fixed_torsion s k • w := by
  have ev : ∀ (y : Fin 2 → Fin 2 → M.W) (w : M.W), ((fun q : Fin 2 × Fin 2 => y q.1 q.2) =
      fun q => (if q.1 = q.2 then (1 : K) else 0) • w) →
      act2 (Fin 2 → M.W) (evalRow (point2 s) 2) y = fun _ k => mul_vec_eq_of_cm_fixed_torsion s k • w := fun y w e => by
    funext _ k
    have := fun i => congrFun e (i, k)
    fin_cases k <;> simp_all [arithmeticAction_apply, evalRow, mul_vec_eq_of_cm_fixed_torsion]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨w, -, e⟩ := Sub.mem_vectorImage.1 (mem_flat_symm.1 hy)
    exact ⟨w, ev y w e⟩
  · rintro ⟨w, rfl⟩
    exact ⟨fun i k => (if i = k then (1 : K) else 0) • w, mem_flat_symm.2 (Sub.mem_vectorImage.2 ⟨w, trivial, rfl⟩),
      ev _ w rfl⟩

theorem line_coordinate_det_ne_zero {s s' : OnePoint K} (h : s ≠ s') : mul_vec_eq_of_cm_fixed_torsion s 0 *
    mul_vec_eq_of_cm_fixed_torsion s' 1 - mul_vec_eq_of_cm_fixed_torsion s 1 *
    mul_vec_eq_of_cm_fixed_torsion s' 0 ≠ 0 := by
  cases s <;> cases s' <;> simp_all [mul_vec_eq_of_cm_fixed_torsion, point2, sub_eq_zero, eq_comm]

theorem lineFamily_inf_eq_bot {s s' : OnePoint K} (h : s ≠ s') : joinedRays M s ⊓ joinedRays M s' = ⊥ := bot_unique fun x hx => by
  obtain ⟨w, rfl⟩ := mem_lineFamily_iff.1 hx.1
  obtain ⟨w', e⟩ := mem_lineFamily_iff.1 hx.2
  have : (mul_vec_eq_of_cm_fixed_torsion s 0 * mul_vec_eq_of_cm_fixed_torsion s' 1 - mul_vec_eq_of_cm_fixed_torsion s 1 *
      mul_vec_eq_of_cm_fixed_torsion s' 0) • w = 0 := by
    rw [sub_smul, mul_comm, mul_comm (mul_vec_eq_of_cm_fixed_torsion s 1), mul_smul, mul_smul, congrFun₂ e () 0, congrFun₂ e () 1,
      smul_comm, sub_self]
  obtain rfl := (smul_eq_zero_iff_right (line_coordinate_det_ne_zero h)).1 this
  exact Sub.mem_bot2.2 (funext fun _ => funext fun _ => smul_zero _)

theorem dim_lineFamily (hM : M.mass2 = 1) (s : OnePoint K) : size2 (joinedRays M s) = 1 / 2 := by
  have e : flat (M := M.toSubmoduleModel) (κ := Fin 2) (joinedRays M s) = Sub.mapVector (fun q =>
      mul_vec_eq_of_cm_fixed_torsion s q.2) ⊤ := Sub.ext fun x => by
    refine mem_flat.trans (mem_lineFamily_iff.trans (Iff.trans ?_ Sub.mem_vectorImage.symm))
    exact exists_congr fun w => ⟨fun h => ⟨trivial, funext fun q => congrFun₂ h q.1 q.2⟩, fun h => by rw [h.2]⟩
  refine (dim_doubled_eq_half_flat (joinedRays M s)).trans ?_
  rw [e, Sub.mapVector, dim_map_of_injective, ← FiniteRankModel.mass2, hM]
  intro x hx
  obtain ⟨k, hk⟩ : ∃ k, mul_vec_eq_of_cm_fixed_torsion s k ≠ 0 := by cases s <;> simp [mul_vec_eq_of_cm_fixed_torsion, point2]
  exact funext fun _ => by simpa [arithmeticAction_apply, hk] using congrFun hx ((), k)

theorem mass_doubled (hM : M.mass2 = 1) : (importedPlaneHeightTheorem M).mass2 = 1 := by
  rw [FiniteRankModel.mass2, ← (doublingHom M).app_top, dim_doublingHom, ← FiniteRankModel.mass2, hM]

theorem lineFamily_invariant_compLeft (f : Module.End K M.W) (s : OnePoint K) : (joinedRays M s).BoundedTensorSublattice
    (f.compLeft (Fin 2)) := by
  intro x hx
  obtain ⟨w, rfl⟩ := mem_lineFamily_iff.1 hx
  exact mem_lineFamily_iff.2 ⟨f w, funext fun _ => funext fun k => f.map_smul _ _⟩
end AuxiliaryTheory.PrimeCoordinates.ProjectiveTripleExtensions
