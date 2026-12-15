/- Reading edition
Proves uniqueness under shrinking filtration bounds, completes Witt frames using residue
independence, compares tensor filtrations across Frobenius depths, and establishes finite
Teichmüller expansions.
-/

import P.NumberFields.W.WittFrameAuxiliaryEstimateAssembly
import P.NumberFields.U.UniversalOddPrimeWordEstimates
import P.CoordinateModels.S.ShearWordFactorizationAndProjection
import P.CoordinateModels.P.PrimeFiltrationFamilyCalculus
import Mathlib.RingTheory.WittVector.TeichmullerSeries

section

open Filter Topology
noncomputable section
namespace ArithmeticCore.NumberFields
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels

namespace FiltrationApproximationLaws
variable {L : Type} [CompleteValuedLattice L]

theorem dist_le_sqrt_of_rel_le {x y : Filtration2 L} {δ : ℝ} (hδ : 0 ≤ δ) (h : ControlledApprox x y δ) : dist x y ≤
    δ * √(mass2 L) :=
  Filtration2.dist_le_of_le_translate hδ (fun a => h.1 a) fun a => h.2 a

theorem isClosed_controlled_approx (x : Filtration2 L) (δ : ℝ) : IsClosed {z : Filtration2 L | ControlledApprox x z δ} := by
  have eq : {z : Filtration2 L | ControlledApprox x z δ} = {z | x.translate2 (-δ) ≤ z} ∩ {z | z ≤ x.translate2 δ} := by
    ext z
    refine ⟨fun h => ⟨fun a => ?_, fun a => h.2 a⟩, fun h => ⟨fun a => ?_, fun a => h.2 a⟩⟩
    · simpa only [Filtration2.step_translate, sub_neg_eq_add, add_sub_cancel_right] using h.1 (a + δ)
    · simpa only [Filtration2.step_translate, sub_neg_eq_add, sub_add_cancel] using h.1 (a - δ)
  rw [eq]
  exact (Filtration2.isClosed_le2.preimage (continuous_const.prodMk continuous_id)).inter
    (Filtration2.isClosed_le2.preimage (continuous_id.prodMk continuous_const))

theorem tendsto_const_div_prime_pow (p : ℕ) [Fact p.Prime] (C : ℝ) :
    Tendsto (fun D : ℕ => C / (p : ℝ) ^ D) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt
      (by exact_mod_cast (Fact.out : p.Prime).one_lt))

theorem eq_of_eventual_prime_pow_approx (p : ℕ) [Fact p.Prime] {y y' : Filtration2 L} {c : ℝ}
    (h : ∀ᶠ D in atTop, ControlledApprox y y' (c / (p : ℝ) ^ D)) : y = y' := by
  have lim := (tendsto_const_div_prime_pow p |c|).mul_const √(mass2 L)
  rw [zero_mul] at lim
  refine dist_le_zero.1 (ge_of_tendsto lim ?_)
  filter_upwards [h] with D hD
  have pos : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) D
  exact dist_le_sqrt_of_rel_le (div_nonneg (abs_nonneg c) pos.le)
    (hD.mono (div_le_div_of_nonneg_right (le_abs_self c) pos.le))

end FiltrationApproximationLaws

open FiltrationApproximationLaws in
theorem filtration_approximation_laws : FiltrationApproximationLaws := by
  intro p _ M x
  refine ⟨fun ⟨c, hc⟩ => ?_, fun y y' ⟨c, hy⟩ ⟨c', hy'⟩ => ?_, fun y y' c hm hc h => ?_⟩
  · have pos : ∀ D : ℕ, (0 : ℝ) < (p : ℝ) ^ D :=
        fun D => pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) D
    have hXCauchy : CauchySeq x := by
      refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
      obtain ⟨D, hD, small⟩ := (hc.and ((tendsto_const_div_prime_pow p |c|).mul_const √(mass2 (M.Sub Unit))
        |>.eventually (gt_mem_nhds (by rwa [zero_mul])))).exists
      refine ⟨D, fun D' hD' => ?_⟩
      rw [dist_comm]
      exact (dist_le_sqrt_of_rel_le (div_nonneg (abs_nonneg c) (pos D).le)
        ((hD D' hD').mono (div_le_div_of_nonneg_right (le_abs_self c) (pos D).le))).trans_lt small
    have := Filtration2.importedComplete (L := M.Sub Unit)
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hXCauchy
    refine ⟨y, c, ?_⟩
    filter_upwards [hc] with D hD
    exact (isClosed_controlled_approx (x D) _).mem_of_tendsto hy ((eventually_ge_atTop D).mono hD)
  · refine eq_of_eventual_prime_pow_approx p (c := c + c') ?_
    filter_upwards [hy, hy'] with D hD hD'
    simpa only [add_div] using hD.symm.trans hD'
  · have bound := dist_le_sqrt_of_rel_le hc h
    rwa [show mass2 (M.Sub Unit) = 1 from hm, Real.sqrt_one, mul_one] at bound

end ArithmeticCore.NumberFields

end

end

noncomputable section
namespace ArithmeticCore.NumberFields
namespace WittFrameCompletion

open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

variable {p : ℕ} [Fact p.Prime]

theorem exists_independent_residue_extension {A σ : Type} [Fintype A] (w : Matrix σ A (ResidueClosureWittVectors p)) (hw : IsFrame2 w) :
    ∃ (i : σ ↪ A) (v : A → A → PrimeFieldClosure p), LinearIndependent (PrimeFieldClosure p) v ∧ ∀ α l, v (i α) l =
        (w α l).coeff 0 := by
  let r : σ → A → PrimeFieldClosure p := fun α l => (w α l).coeff 0
  have hr : LinearIndependent (PrimeFieldClosure p) r := hw
  have hs : LinearIndepOn (PrimeFieldClosure p) id (Set.range r) :=
      (linearIndepOn_id_range_iff hr.injective).mpr hr
  let B := Module.Basis.extend hs
  let e := B.indexEquiv (Pi.basisFun (PrimeFieldClosure p) A)
  let j : σ ↪ hs.extend (Set.subset_univ _) :=
    ⟨fun α => ⟨r α, hs.subset_extend _ (Set.mem_range_self α)⟩, fun a b h =>
        hr.injective (congrArg Subtype.val h)⟩
  refine ⟨j.trans e.toEmbedding, fun a => (e.symm a : A → PrimeFieldClosure p), ?_, fun α l => ?_⟩
  · have hB := B.linearIndependent.comp e.symm e.symm.injective
    rwa [Module.Basis.coe_extend] at hB
  · simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
    rfl

theorem isUnit_det_of_independent_residues {A : Type} [Fintype A] [DecidableEq A] (h : Matrix A A (ResidueClosureWittVectors p))
    (v : A → A → PrimeFieldClosure p)
    (hWitness : LinearIndependent (PrimeFieldClosure p) v) (hh : ∀ a l, (h a l).coeff 0 = v a l) : IsUnit h.det := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  have hMapMatrix : (WittVector.constantCoeff : ResidueClosureWittVectors p →+* PrimeFieldClosure p).mapMatrix h = Matrix.of v := by
    ext a l
    simp [WittVector.constantCoeff_apply, hh]
  have hDetCoeff : h.det.coeff 0 = (Matrix.of v).det := by
    rw [← hMapMatrix, ← RingHom.map_det, WittVector.constantCoeff_apply]
  rw [hDetCoeff]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.linearIndependent_rows_iff_isUnit.mp hWitness)).ne_zero

theorem det_adjoin_inverse_det {A : Type} [Fintype A] [DecidableEq A] (h : Matrix A A (ResidueClosureWittVectors p))
    (hu : IsUnit h.det) :
    Matrix.det (fun x y : Option A => Option.elim x (Option.elim y (↑hu.unit⁻¹ : ResidueClosureWittVectors p) fun _ => 0)
      fun a => Option.elim y 0 (h a)) = 1 := by
  set g : Matrix (Option A) (Option A) (ResidueClosureWittVectors p) := fun x y =>
    Option.elim x (Option.elim y (↑hu.unit⁻¹ : ResidueClosureWittVectors p) fun _ => 0) fun a => Option.elim y 0 (h a)
  let e := Equiv.optionEquivSumPUnit.{0} A
  have hb : Matrix.reindex e e g = Matrix.fromBlocks h 0 0
      (Matrix.of fun _ _ => (↑hu.unit⁻¹ : ResidueClosureWittVectors p)) := by
    refine Matrix.ext fun x y => ?_
    rcases x with a | _ <;> rcases y with l | _ <;> rfl
  rw [← Matrix.det_reindex_self e, hb, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_unique (Matrix.of fun _ _ => (↑hu.unit⁻¹ : ResidueClosureWittVectors p))]
  exact hu.mul_val_inv

end WittFrameCompletion

open WittFrameCompletion in
theorem witt_frame_completion : WittFrameCompletion := by
  intro p _ A σ _ _ _ w hw
  classical
  obtain ⟨i, v, hWitness, hvw⟩ := exists_independent_residue_extension w hw
  let h : Matrix A A (ResidueClosureWittVectors p) := fun a l =>
    if hx : ∃ α, i α = a then w hx.choose l else WittVector.teichmuller p (v a l)
  have hEntryEq : ∀ α l, h (i α) l = w α l := by
    intro α l
    simp only [h]
    split_ifs with hx
    · rw [i.injective hx.choose_spec]
    · exact absurd ⟨α, rfl⟩ hx
  have hres : ∀ a l, (h a l).coeff 0 = v a l := by
    intro a l
    by_cases hx : ∃ α, i α = a
    · obtain ⟨α, rfl⟩ := hx
      rw [hEntryEq, hvw]
    · simp [h, hx]
  have hu := isUnit_det_of_independent_residues h v hWitness hres
  exact ⟨i, _, det_adjoin_inverse_det h hu, fun α => ⟨rfl, fun l => hEntryEq α l⟩⟩

end ArithmeticCore.NumberFields

end

section

open Filter
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates
open ArithmeticCore.NumberFields AuxiliaryTheory AuxiliaryTheory.MetricCone AuxiliaryTheory.CoordinateModels
    AuxiliaryTheory.CoordinateModels.TorusOrbits
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector)

variable {p : ℕ} [Fact p.Prime]

private theorem frobenius_root_add_pow (D e : ℕ) (t : PrimeFieldClosure p) : inverseIterateFrobenius (D + e) t ^ p ^ e =
    inverseIterateFrobenius D t := by
  apply (iterateFrobeniusEquiv (PrimeFieldClosure p) p D).injective
  conv_rhs => rw [inverseIterateFrobenius, RingEquiv.apply_symm_apply,
    ← (iterateFrobeniusEquiv (PrimeFieldClosure p) p (D + e)).apply_symm_apply t]
  simp only [inverseIterateFrobenius, iterateFrobeniusEquiv_apply, iterateFrobenius_def, ← pow_mul, ← pow_add,
      add_comm e D]

private theorem scaledFloor_add_inv_prime_pow (D e : ℕ) (a : ℝ) :
    scaledFloor p (D + e) (a + 1 / (p : ℝ) ^ D) = scaledFloor p (D + e) a + ((p ^ e : ℕ) : ℤ) := by
  have hq : (p : ℝ) ^ D ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  unfold scaledFloor
  rw [← Int.floor_add_natCast]
  congr 1
  rw [pow_add]
  push_cast
  field_simp

private def IsApproxShiftUnit {K : Type} [Field K] {M : FiniteRankModel.{0} K} (N : GradingRep M) (p D : ℕ)
    (u : (Compatibility M)ˣ) : Prop :=
  ∃ φ : ℝ → Kˣ, CountablyValued φ ∧ ApproxPrimeShift p D φ ∧ u.1 = N.subst_computed_inputs fun a => (φ a : K)

section Periodic
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {N : GradingRep M} {D : ℕ}

omit [Fact p.Prime] in
private theorem IsApproxShiftUnit.inv2 {u : (Compatibility M)ˣ} (h : IsApproxShiftUnit N p D u) :
    IsApproxShiftUnit N p D u⁻¹ := by
  obtain ⟨φ, hs, hper, hu⟩ := h
  refine ⟨fun a => (φ a)⁻¹, hs.map _, fun a => by simp only [hper a],
      Units.inv_eq_of_mul_eq_one_right ?_⟩
  beta_reduce
  rw [hu, GradingRep.subst_computed_inputs, GradingRep.subst_computed_inputs, ← funCalc_mul (hs.map Units.val)
      (hs.map fun x : Kˣ => ((x⁻¹ : Kˣ) : K)),
    ← funCalc_one (C := N.gradedFamily)]
  congr 1
  funext a
  simp

omit [Fact p.Prime] in
private theorem IsApproxShiftUnit.controlled_approx_unit_action {u : (Compatibility M)ˣ} (h : IsApproxShiftUnit N p D u) {c : ℝ} {y : M.F}
    (hy : N.PrimeFiltrationFamily p D c y) :
    ControlledApprox (unitAction2 u • y) y (c / (p : ℝ) ^ D) := by
  obtain ⟨φ, hs, hper, hu⟩ := h
  obtain ⟨ψ, hs', hPerPsi, hu'⟩ := IsApproxShiftUnit.inv2 ⟨φ, hs, hper, hu⟩
  refine approx_unitAction_iff.2 ⟨?_, ?_⟩
  · rw [hu]
    exact hy _ (hs.map _) fun a => by simp only [hper a]
  · rw [hu']
    exact hy _ (hs'.map _) fun a => by simp only [hPerPsi a]
end Periodic

section CMFieldProperties2
variable {m : ℕ} {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : TorusOrbits m Ω κ)

private theorem torus_ratio_is_approx_shift_unit (D e : ℕ) (s : (PrimeFieldClosure p)ˣ) :
    IsApproxShiftUnit (X.coordGrading 0) p D (((X.coordGrading 0).tor p D (s ^ p ^ e))⁻¹ * (X.coordGrading 0).tor p (D + e) s) := by
  refine ⟨fun a => s ^ (scaledFloor p (D + e) a - ((p ^ e : ℕ) : ℤ) * scaledFloor p D a),
    ((CountablyValued.of_measurable_int (measurable_id.mul_const _).floor).map₂
        (CountablyValued.of_measurable_int (measurable_id.mul_const _).floor)
      fun k k' : ℤ => s ^ (k - ((p ^ e : ℕ) : ℤ) * k')), fun a => ?_, ?_⟩
  · have h0 := scaledFloor_add_inv_prime_pow (p := p) D 0 a
    rw [add_zero, pow_zero, Nat.cast_one] at h0
    simp only
    rw [scaledFloor_add_inv_prime_pow, h0]
    congr 1
    ring
  · rw [Units.val_mul, ← map_inv, GradingRep.tor_val, GradingRep.tor_val, GradingRep.subst_computed_inputs,
      GradingRep.subst_computed_inputs, ← funCalc_mul]
    · congr 1
      funext a
      simp only [Pi.mul_apply]
      rw [← Units.val_zpow_eq_zpow_val, ← Units.val_zpow_eq_zpow_val, ← Units.val_mul]
      congr 1
      rw [inv_zpow', ← zpow_natCast, ← zpow_mul, ← zpow_add]
      congr 1
      push_cast
      ring
    · exact (CountablyValued.of_measurable_int (measurable_id.mul_const _).floor).map _
    · exact (CountablyValued.of_measurable_int (measurable_id.mul_const _).floor).map _

private theorem exists_depth_change_conjugator (D e : ℕ) (w : LevelVector p m) (t : PrimeFieldClosure p) : ∃ u : (Compatibility Ω)ˣ,
    IsApproxShiftUnit (X.coordGrading 0) p D u ∧
    X.indicatorWeight 0 w (D + e) (inverseIterateFrobenius (D + e) t) =
        unitAction2 u⁻¹ * X.indicatorWeight 0 w D (inverseIterateFrobenius D t) * unitAction2 u := by
  by_cases ht : inverseIterateFrobenius (D + e) t = 0
  · have ht' : inverseIterateFrobenius D t = 0 := by rw [← frobenius_root_add_pow D e, ht,
                                                          zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
    refine ⟨1, ⟨fun _ => 1, CountablyValued.const _, fun _ => rfl, ?_⟩, ?_⟩
    · simp only [Units.val_one]
      exact (funCalc_one (C := (X.coordGrading 0).gradedFamily)).symm
    · rw [ht, ht', torusConjugate_zero, torusConjugate_zero, inv_one, map_one, one_mul, one_mul]
  · set s := Units.mk0 _ ht
    have hr : inverseIterateFrobenius D t ≠ 0 := by
      rw [← frobenius_root_add_pow D e]
      exact pow_ne_zero _ ht
    have hrs : Units.mk0 _ hr = s ^ p ^ e := Units.ext (by simp [s, frobenius_root_add_pow])
    refine ⟨_, torus_ratio_is_approx_shift_unit X D e s, ?_⟩
    simp only [TorusOrbits.indicatorWeight, ht, hr, ↓reduceDIte, hrs, map_mul, map_inv]
    group
    rfl

private theorem tensorPow_frobenius_roots_cons (D : ℕ) (l : LevelVector p m × PrimeFieldClosure p) (u :
    List (LevelVector p m × PrimeFieldClosure p)) :
    X.scale2 D (inverseFrobeniusWord D (l :: u)) = X.indicatorWeight 0 l.1 D (inverseIterateFrobenius D l.2) •
        X.scale2 D (inverseFrobeniusWord D u) := by
  simp only [scale2, levelProduct, inverseFrobeniusWord, List.map_cons, List.prod_cons, mul_smul]

private theorem eventually_tensorPow_prime_filtration (u : List (LevelVector p m × PrimeFieldClosure p)) :
    ∃ c : ℝ, ∀ᶠ D in atTop, (X.coordGrading 0).PrimeFiltrationFamily p D c (X.scale2 D (inverseFrobeniusWord D u)) := by
  obtain ⟨c, hc⟩ := X.word_point_eventual_grading_bound (u.map fun l => (l.1, fun k : ℕ => inverseIterateFrobenius k l.2))
  refine ⟨c, hc.mono fun D hD => ?_⟩
  have e : X.orbitPoint (u.map fun l => (l.1, fun k : ℕ => inverseIterateFrobenius k l.2)) D D =
      X.scale2 D (inverseFrobeniusWord D u) := by
    simp only [orbitPoint, IndexedLevelList.at, inverseFrobeniusWord, List.map_map]
    rfl
  exact e ▸ hD D

private theorem tensorPow_depth_approximation : WordCauchyEstimate X := by
  intro u
  induction u with
  | nil =>
    refine ⟨0, Eventually.of_forall fun D D' _ => ?_⟩
    rw [zero_div]
    exact ControlledApprox.refl2 _ le_rfl
  | cons l u ih =>
    obtain ⟨C, hC⟩ := ih
    obtain ⟨c₁, h₁⟩ := eventually_tensorPow_prime_filtration X u
    obtain ⟨c₂, h₂⟩ := eventually_tensorPow_prime_filtration X (l :: u)
    refine ⟨c₂ + 3 * (c₁ + 3 * C), ?_⟩
    filter_upwards [hC, h₁, h₂] with D hC h₁ h₂ D' hD'
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hD'
    obtain ⟨v, hWitness, hg⟩ := exists_depth_change_conjugator X D e l.1 l.2
    rw [tensorPow_frobenius_roots_cons] at h₂ ⊢
    rw [tensorPow_frobenius_roots_cons, hg, mul_smul, mul_smul]
    have hxy := hC (D + e) hD'
    have n₁ := (hWitness.controlled_approx_unit_action (h₁.controlled_approx_unit_action hxy)).trans hxy.symm
    have n₃ : ControlledApprox (X.indicatorWeight 0 l.1 D (inverseIterateFrobenius D l.2) • unitAction2 v •
        X.scale2 (D + e) (inverseFrobeniusWord (D + e) u))
        (X.indicatorWeight 0 l.1 D (inverseIterateFrobenius D l.2) • X.scale2 D (inverseFrobeniusWord D u))
            ((c₁ + 3 * C) / (p : ℝ) ^ D) :=
      (n₁.smul _).mono (le_of_eq (by ring))
    have n₄ := hWitness.inv2.controlled_approx_unit_action (h₂.controlled_approx_unit_action n₃.symm)
    exact (n₃.symm.trans n₄.symm).mono (le_of_eq (by ring))
end CMFieldProperties2

theorem uniform_tensorPow_depth_approximation : OddPrimeOrbitWordCauchyEstimate := fun _ _ _ _ _ X _ => tensorPow_depth_approximation X

end ArithmeticCore.NumberFields.AuxiliaryEstimates

end

end

noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

def teichmullerExpansionModPow : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (x : ResidueClosureWittVectors p),
    ∃ t : ℕ → PrimeFieldClosure p,
  (p : ResidueClosureWittVectors p) ^ n ∣ x - ∑ c ∈ Finset.range n, (p : ResidueClosureWittVectors p) ^ c * WittVector.teichmuller p (t c)

end ArithmeticCore.NumberFields.AuxiliaryEstimates

end

noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates
open AuxiliaryTheory.CoordinateModels
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

theorem exists_teichmuller_expansion_mod_pow : teichmullerExpansionModPow := by
  intro p _ n x
  cases n with
  | zero => exact ⟨fun _ => 0, by simp⟩
  | succ n =>
    have h := WittVector.dvd_sub_sum_teichmuller_iterateFrobeniusEquiv_coeff x n
    refine ⟨fun i => ((_root_.frobeniusEquiv _ p).symm ^ i) (x.coeff i), ?_⟩
    convert h using 3
    · ext; simp
    · exact mul_comm _ _

end ArithmeticCore.NumberFields.AuxiliaryEstimates

end
