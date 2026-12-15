/- Reading edition
Assembles tower combinations under parameter separation, verifies the required constraint
and recovers each successor tower value by selecting a single coordinate.
-/

module

public import P.PrimeCoordinates.W.WeightedGeneratorLevelFunctions
public import P.PrimeCoordinates.C.CombinationSystemsAndFiberIdentity
import P.PrimeCoordinates.D.DigitCombinationsOfCoordinates

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace DigitCombination
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {D : WeightedSupportSystem W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

variable [W.IsDense] (h : ∀ l ∈ Λ, Orthogonal2 p η l) (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → upperWindow η l ≤ lo η l')
  (T : ∀ l : Λ, IntervalDimensionModel D n η l)
include h hd

omit h hd in
private def towerCombinationSystem [NeZero p] (h : SeparatedWindows p η Λ) (hp : 3 ≤ p) : CombinationSystem W n η Λ where
  comb := trivial_of_quartic_vanish T
  weightedGeneratorSum_add _ a b hE := combination_add2 T h hE a b
  weighted_sum_smul E t a _ := by
    rw [trivial_of_quartic_vanish, trivial_of_quartic_vanish, smul_finset_box_sum2]
    exact finsetBoxSum_congr fun α _ => weighted_sum_smul T t _ _
  gram _ a b hE := gram_combination T h hE a b
  sub _ i _ hE ha := combination_restrict T h hE i ha
  hEquivariant E a g hE := by
    rw [trivial_of_quartic_vanish, smul_finset_box_sum]
    exact finsetBoxSum_congr fun α _ => (weightedGeneratorSum_symmetric T h _).eqv g _ ((nondegenerate_family_iff.1 hE).1 α)
  family_congr _ _ _ _ _ e := finsetBoxSum_congr fun α _ => weightedGeneratorSum_congr_mod T _ (e α)
  shearMatrix _ a _ _ β χ i e hE ha := combination_update_eq T h hE a β χ i e ha
  independent_shift E Z κ a ϱ hE ind ha := by
    rw [combination_unit, combination_unit]
    exact shift_eq_of_le_partition (weightedGeneratorSum_symmetric T h _).eqv (weightedGeneratorSum_le_top T h _ ha) hE ind κ
  mass E a hE := by rw [combination_unit, gram_weightedGeneratorSum_top T hE h]
  independent_combination E Z a hE ind := by
    have x := mem_cone_polar_and_fixed hE h (convex_combination_mem_Icc T E fun q => a ((), q))
    have prod := indep_product_formulas ind x.1 (polar_partitionElement hE.1) (mem_cone_polar_and_fixed hE h
        ((cone_flat T hE h).box _ (convex_combination_mem_Icc T E _) _
      (top_mem2 T E))).1 x.2 (partitionElement_fixedByStabilizer hE.1) (stabilizer_fixed_closed_subcone Z).1.zero
          (partitionElement_fixedByStabilizer ind.2.1)
    rw [combination_unit, (partitionElement_pair_of_indep ind).1, ← gram_weightedGeneratorSum_top T hE h fun q => a ((), q)]
    simpa using prod.2.1
  combination_mem _ _ _ _ := EquivariantModel.IsDense.dense (W := W) Unit ▸ Set.mem_univ _
  prod _ _ a b _ _ hE ind hy hy' := dist_sq_box_of_indep T h hE ind a b hy.2 hy'.2
  pos E Z a y hE hDataZ hy := by
    rw [combination_unit]
    exact gram_nonneg_of_le_self (weightedGeneratorSum_symmetric T h _) (weightedGeneratorSum_le_self T h _) hE
        (hy.2.fixed_by_finite_coord_stabilizer hDataZ)
  moment _ a k hE := combination_hasGaussianMoments T h hE hp a k
  combination_bound E E' a ϱ hE hRenamed ha := by
    rw [combination_unit, combination_unit]
    simpa using AsympMonotone (weightedGeneratorSum_symmetric T h _).eqv (app_le_app_iff.1
        (weightedGeneratorSum_le_top T h _ ha)) hE hRenamed
  mean _ a hE := (combination_inFixedPolar_fixed T h hE a).1.mean2
  unit _ _ β hE := finsetBoxSum_congr fun α _ => weightedGeneratorSum_unit_mul T _ (β α) ((nondegenerate_family_iff.1 hE).1 α)

omit h hd in
private theorem connecting_eq [NeZero p] (h : SeparatedWindows p η Λ) (hp : 3 ≤ p) (l : Λ) (j : Fin n) {E₁ E₂ :
    SampleDomain → ZMod (p ^ n)}
    (hE : Uniform2 (pair2 E₁ E₂)) (s : OnePoint (ZMod p)) :
    (towerCombinationSystem T h hp).constrainedValue l j E₁ E₂ s = component2 ((T l).G (j + 1)) ((T l).G j) E₁ E₂ s := by
  classical
  have line := (nondegenerate_shear hE s).1
  obtain ⟨h₁, h₂, -⟩ := nondegenerate_pair_iff.1 line
  have two : Uniform2 fun ω α => ![projectiveForm E₁ E₂ s, projectiveCompanion E₁ E₂ s] α ω := by
    convert line.comp (uniform_fibers_equiv (finTwoArrowEquiv _).symm) using 3 with ω α
    fin_cases α <;> rfl
  have e : (towerCombinationSystem T h hp).constrainedValue l j E₁ E₂ s =
      trivial_of_quartic_vanish T ![projectiveForm E₁ E₂ s, projectiveCompanion E₁ E₂ s]
      fun q => if q.2.1 = l ∧ (q.2.2 : ℕ) + q.1 = j then 1 else 0 := by cases s <;> rfl
  rw [e, combination_split_pair T h two zero_ne_one, show (Finset.univ.erase (0 : Fin 2)).erase 1 = ∅ by decide, finsetBoxSum_empty,
    box_zero, component2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero]
  congr 1
  · rw [weightedGeneratorSum_single T h₁ h (l, j) fun q hq => ite_eq_right fun e => hq (Prod.ext e.1 (Fin.ext e.2))]
    simp
  · obtain ⟨_ | m, hm⟩ := j
    · rw [(T l).generator_zero_level, ← digit_combination_zero T]
      simp only [Fin.val_one, Nat.succ_ne_zero, and_false, ite_false]
      rfl
    · rw [weightedGeneratorSum_single T h₂ h (l, ⟨m, by omega⟩) fun q hq => ite_eq_right fun e =>
        hq (Prod.ext e.1 (Fin.ext (Nat.succ_injective e.2)))]
      simp

omit h hd in
private theorem tower_combination_satisfies_constraint [NeZero p] (h : SeparatedWindows p η Λ) (hp : 3 ≤ p) :
    (towerCombinationSystem T h hp).SatisfiesFiberIdentity := by
  intro l j E₁ E₂ N s hE hN
  have par := h.par l l.2
  have hLoNonneg : 0 ≤ lo η l := mul_nonneg (by linarith [par.routing_lower_bound]) (by linarith [par.eta_lt_quarter])
  have card : (3 : ℝ) ≤ N.card := by exact_mod_cast hN
  have hLevelAux := (T l).mix_rows_large_set_estimate j j.2 1 le_rfl N E₁ E₂ s hE (by
    rw [NNReal.coe_one]; linarith [par.variance_le_two.2.2, par.eta_lt_quarter])
  have one : mixRows ((T l).G j) ((T l).G (j + 1)) 1 = (T l).G (j + 1) := funext fun E => by simp [mixRows]
  obtain ⟨h₁, h₂, ind⟩ := nondegenerate_pair_iff.1 (nondegenerate_shear hE s).1
  have top := (T l).up_symmetric (j + 1) j.2
  have low := (T l).up_symmetric j j.2.le
  have norm : norm2 (component2 ((T l).G (j + 1)) ((T l).G j) E₁ E₂ s) ^ 2 = (2 * j + 1) * dyadicScale η := by
    rw [component2, normOf_box_sq, gram_eq_zero_of_indep ind (top.outputNode _ h₁)
        (top.eqv.perm_apply_eq_of_fixes_torsion h₁) (low.eqv.perm_apply_eq_of_fixes_torsion h₂),
      ((T l).gram_partition_generator _ j.2 _ h₁).2, ((T l).gram_partition_generator _ j.2.le _ h₂).2]
    push_cast
    ring
  simp only [one, normOf_smul, mul_pow, norm, Real.coe_toNNReal _ hLoNonneg, NNReal.coe_one, mul_one, smul_smul] at hLevelAux
  simp only [connecting_eq T h hp l j hE]
  exact ⟨hLevelAux.1.trans (by ring), hLevelAux.2.1⟩

set_option linter.unusedVariables false in
open Classical in
theorem exists_system_recovering_tower [NeZero p] (hp : 7 ≤ p) (hη : 0 < η ∧ η < 1 / 4) : ∃ 𝒥 : CombinationSystem W n η Λ,
    𝒥.SatisfiesFiberIdentity ∧
    ∀ (l : Λ) (j : Fin n) E, Uniform2 E →
      𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) = (T l).G (j + 1) E := by
  refine ⟨towerCombinationSystem T ⟨h, hd⟩ (by omega), tower_combination_satisfies_constraint T _ _, fun l j E hE => ?_⟩
  simp only [towerCombinationSystem]
  rw [combination_unit, weightedGeneratorSum_single T hE ⟨h, hd⟩ (l, j) fun q hq => ite_eq_right hq, ite_eq_left rfl, one_smul]

end AuxiliaryTheory.PrimeCoordinates
