/- Reading edition
Embeds rational torsion of an abelian variety into the keys of an arithmetic theta system
of bounded index, and constructs compatible projections when theta values fail to separate
fibres.
-/

import P.Periods.R.RootsOfUnityHeightRescalingPublic
import P.Periods.R.RationalizationSubgroupsPublicEdition
import P.Periods.T.TorsionReductionThroughThetaSystems
import P.Periods.B.BlockThetaProductsAndTorsionBounds
import P.Periods.L.LevelThetaEmbeddingLatticeProperties

section

open ArithBounds.EffectiveBounds
namespace Reduction24

open Finset BoundedFourierSystems

private theorem computable_double_range_sum {f : ℕ → ℕ → ℕ} (hf : Computable fun x : ℕ × ℕ => f x.1 x.2) :
    Computable fun t => ∑ g ∈ range (t + 1), ∑ k ∈ range (t + 1), f g k :=
  show Computable fun t => ((List.range (t + 1)).map fun g =>
    ((List.range (t + 1)).map (f g)).sum).sum from
    BasicComputability.computable_list_nat_sum (BasicComputability.computable_list_map (by
      fun_prop) (BasicComputability.computable_list_nat_sum (BasicComputability.computable_list_map (by
        fun_prop) (hf.comp ((Computable.snd.comp .fst).pair .snd)))))

variable {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ}

attribute [local irreducible] Computable in
private theorem computable_separation_and_class_bounds (he : Computable e) (hC : Computable₂ C) :
    Computable (uniformSeparationMultiple e) ∧ Computable (uniformFixedClassBound e C) := by
  obtain ⟨N, hN, hCancel3⟩ : ∃ N : ℕ × ℕ → ℕ, Computable N ∧ ∀ x, N x = 2 * reductionConstant x.1 :=
    ⟨_, by unfold reductionConstant; fun_prop, fun _ => rfl⟩
  obtain ⟨d, hd, productNorm⟩ : ∃ d : ℕ × ℕ → ℕ, Computable d ∧ ∀ x, d x = fixedClassDegreeFactorial x.1 x.2 (N x) :=
    ⟨_, by unfold fixedClassDegreeFactorial; fun_prop, fun _ => rfl⟩
  obtain ⟨n, hn, en⟩ : ∃ n : ℕ × ℕ → ℕ, Computable n ∧ ∀ x, n x = fixedClassDimensionBound x.1 x.2 (N x) (d x) :=
    ⟨_, by unfold fixedClassDimensionBound relationDegree2; fun_prop, fun _ => rfl⟩
  obtain ⟨s, hs, hsEq⟩ : ∃ s : ℕ × ℕ → ℕ, Computable s ∧ ∀ x, s x = dimensionGrowthFactor (n x) :=
    ⟨_, by unfold dimensionGrowthFactor; fun_prop, fun _ => rfl⟩
  obtain ⟨b, hb, hIdentity5⟩ :
    ∃ b : ℕ × ℕ → ℕ, Computable b ∧ ∀ x, b x = iteratedDegreeCutoff e (n x) (s x * d x + 1) :=
    ⟨_, (IteratedDegreeBounds.bound_computable he).comp (by fun_prop), fun _ => rfl⟩
  obtain ⟨u, hu, huEq⟩ : ∃ u : ℕ × ℕ → ℕ, Computable u ∧ ∀ x, u x = ∑ m ∈ range (b x), C m 1 :=
    ⟨fun x => ((List.range (b x)).map fun m => C m 1).sum,
      BasicComputability.computable_list_nat_sum (BasicComputability.computable_list_map
        (BasicComputability.computable_list_range hb) (hC.comp .snd (.const 1))), fun _ => rfl⟩
  obtain ⟨w, hw, hwEq⟩ : ∃ w : ℕ × ℕ → ℕ, Computable w ∧ ∀ x, w x = thetaLogHeightComparisonBound x.1 (N x) :=
    ⟨_, Computable₂.comp (f := thetaLogHeightComparisonBound) (computable_log_height_comparison.comp bound_computable) .fst hN,
      fun _ => rfl⟩
  refine ⟨BasicComputability.computable_nat_mul4 (.const 2) (BasicComputability.computable_factorial2
    (computable_double_range_sum ?_)), computable_double_range_sum ?_⟩
  · simp only [← hCancel3, ← productNorm, ← en, separationFactorialArgument, ← hsEq, ← hIdentity5]
    fun_prop
  · simp only [← hCancel3, ← productNorm, ← en, fixedClassHeightExponent, quadraticFactorialBound, ← hsEq, ← hIdentity5, ← huEq, ← hwEq]
    fun_prop

attribute [local irreducible] Computable uniformSeparationMultiple uniformFixedClassBound in
theorem computable_two (he : Computable e) (hC : Computable₂ C) :
    Computable₂ (torsionDimBound e C) := by
  obtain ⟨hr, hB⟩ := computable_separation_and_class_bounds he hC
  have hz : Computable relationSquareBound := by
    unfold relationSquareBound relationDegree2
    fun_prop
  have k : Computable fun x : ℕ × ℕ × ℕ => x.2.1 := BasicComputability.computable_fst .snd
  have t : Computable fun x : ℕ × ℕ × ℕ => x.1 + x.2.1 := BasicComputability.computable_nat_add4 .fst k
  have a := BasicComputability.computable_factorial2 (hz.comp (BasicComputability.computable_nat_add4 t
    (hr.comp t)))
  have p := BasicComputability.computable_nat_pow4 (BasicComputability.computable_nat_mul4 a k) .fst
  have step : Computable fun G => ((boundStep e C G)^[G + 1] (1, 1)).2 :=
    BasicComputability.computable_snd (BasicComputability.computable_variable_iterate2 (h := boundStep e C)
    ((BasicComputability.computable_nat_mul4 (BasicComputability.computable_nat_mul4 k k) a).pair
      (BasicComputability.computable_nat_mul4 (BasicComputability.computable_snd .snd)
      (BasicComputability.computable_nat_add4 (BasicComputability.computable_nat_add4 (hB.comp t)
      (BasicComputability.computable_nat_mul4 p p)) (.const 1))))
    .succ (.const _))
  exact step.comp (g := fun x : ℕ × ℕ => 8 * x.1 * levelEightFactorialBound (x.1 + x.2)) (by
    unfold levelEightFactorialBound; fun_prop)

end Reduction24

end

section

open ArithBounds ArithBounds.AbelianVariety2 ArithBounds.IsArithmeticSubgroup ArithBounds.Embedding6 ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix Module

theorem exists_arithmetic_theta_system_torsion {t : ℕ} {K : AlgebraicIntermediateField2} [NumberField K] (A : AbelianVariety5 K)
    (ht : dimension6 A + finrank ℚ K ≤ t) :
      ∃ (Γ : _) (X : GaloisThetaSystem (8 * dimension6 A) 1 Γ), Γ.index ≠ 0 ∧
      Γ.index ≤ levelEightFactorialBound t ∧
        {P : GeometricPoints2 A | IsOfFinAddOrder P ∧ ∀ s : absoluteFixingGroup2 K,
          s • P = P}.encard ≤ X.fixedPoints2.encard := by
  have : Algebra.IsAlgebraic ℚ RationalAlgebraicClosure := AlgebraicClosure.isAlgebraic ℚ
  let e := (IsAlgClosed.lift : RationalAlgebraicClosure →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨ε, hε⟩ := oddChar.exists_algebraic_exp_pi_i_lift e
  obtain ⟨_, _, X, π, k⟩ :=
    Abelian2.exists_compatible_torsion_model (g := dimension6 A) (Abelian2.toVariety4 A) hε rfl
  obtain ⟨W, φ, l, ψ, z, lift, factor, inj⟩ := exists_eightfold_theta_embedding (n := Fin (8 * dimension6 A)) k
    (Fintype.equivOfCardEq (by simp))
  obtain ⟨K₁, _, le₁, hζ, hSecondRow, -⟩ :=
    TorsionTower.exists_bounded_extension_root_of_unity (K := K) (ζ := ε (1 / 8)) (N := 16) (by norm_num)
    (e.injective (by
      rw [map_pow, hε, map_one, expPiI, ← Complex.exp_nat_mul]
      exact (congrArg _ (by push_cast; ring)).trans Complex.exp_two_pi_mul_I))
  have hAuxBound : (8 : ℕ) ≠ 0 := by norm_num
  have fin := finite_geometric_torsion2 geometric_division_and_torsion
    (Abelian2.toVariety4 A) hAuxBound
  obtain ⟨L, _, le₂, logGap, fix⟩ := TorsionTower.exists_torsion_field_of_bounded_degree
    ((DistribMulAction.toAddMonoidEnd (absoluteFixingGroup K) (AlgebraicPoints2 (Abelian2.toVariety4 A))).comp
      (transfer15 le₁)) fin
    ((geometric_division_and_torsion _ (Abelian2.toVariety4 A) _ hAuxBound).2.le.trans
      (Nat.pow_le_pow_right hAuxBound.bot_lt
      (Nat.mul_le_mul_left 2 (le_self_add.trans ht))))
        ((exists_finite_fixer_of_finite_set fin).imp fun S k γ => k (transfer15 le₁ γ))
  obtain ⟨Y, -, hY, -⟩ :=
    z.exists_restricted_galois_action (le₁.trans le₂) fun γ => lift _ ⟨(fix (transfer15 le₂ γ)).1 γ.2, γ.2 _ (le₂ hζ)⟩
  obtain ⟨Z, localShiftPoint, hDataZ⟩ := exists_theta_system_fixing_invariants Y
  choose! a ha using k.hSurj28
  refine ⟨_, Z, fixingSubgroup_index_pos_le_finrank.1, fixingSubgroup_index_pos_le_finrank.2.trans (logGap.trans (Nat.mul_le_mul_left _ (hSecondRow.trans
    (Nat.mul_le_mul_right _ (le_add_self.trans ht))))), Set.encard_le_encard_of_injOn (f := fun P =>
      ψ (a P))
      (fun P hP => hDataZ _ fun γ => hY γ _ _ fun i => ?_) fun P hP Q hQ h => ?_⟩
  · rcases factor i (a P) with h | h <;> rw [h]
    exacts [by rw [ha P hP.1]; exact hP.2 _, by rw [map_zero, smul_zero]]
  rw [QuotientAddGroup.eq_iff_sub_mem, localShiftPoint, ← map_sub] at h
  replace h := inj _ h
  rwa [map_sub, sub_eq_zero, ha P hP.1, ha Q hQ.1] at h

end Reduction24

end

namespace Reduction24

open Finset BoundedFourierSystems

variable (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ)

def TorsionBoundOfWeightedTangentHeights : Prop :=
  ∀ e C, HeightFunctions.EliminationBound e C → ∀ g d, IsUniformTorsionBound g d (torsionDimBound e C g d)

end Reduction24

section

open ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix

theorem GaloisThetaSystem.exists_compatible_projection_of_not_separates {g k r t : ℕ} {Γ : Subgroup (RingAut ℂ)}
    (X : GaloisThetaSystem g k Γ)
    (ht : g + k + r ≤ t) (r₀ : r ≠ 0) (hr : Even r) (h : ¬ X.VanishingOnFixedImpliesZero2 r) :
    ∃ p, X.IsAdmissibleProjector p (relationSquareBound t).factorial ∧
      ∀ y ∈ X.fixedPoints2, ∃ a, (relationSquareBound t).factorial • y = (p a : RationalCoordinatePair (Fin g)) := by
  unfold relationSquareBound
  have r₁ : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r₀
  have N₀ := mul_ne_zero r₀ X.ne_zero
  let H := (X.realVanishingSubgroup (r ^ 2)).comap (DistribSMul.toAddMonoidHom _ ((r : ℝ)⁻¹ * 2⁻¹))
  have mem (a) : (2 * r : ℝ) • a ∈ H ↔ a ∈ X.realVanishingSubgroup (r ^ 2) := by
    change ((r : ℝ)⁻¹ * 2⁻¹) • (2 * r : ℝ) • a ∈ X.realVanishingSubgroup (r ^ 2) ↔ _
    rw [← _root_.mul_inv_rev, inv_smul_smul₀ (mul_ne_zero two_ne_zero r₁)]
  obtain ⟨e, he, range, index⟩ := theta_vanishing_subgroup_near_rational g (2 * (r * k)) X.Ω H
    {G | PeriodicThetaForm _ X.Ω 1 G ∧ ∀ x ∈ H, G x = 0} X.isPeriodMatrix
    (even_two_mul _) (mul_ne_zero two_ne_zero N₀) (fun _ => And.left) fun y =>
      ⟨fun hy G hG => hG.2 y hy,
      fun hy F hF x z => by
        obtain ⟨u, u₀, hu⟩ :=
          ((X.toSection2 hF).scale_transfer_props r₀).exists_half_translate X.isPeriodMatrix (hr.mul_right k) N₀ ((r : ℝ) • x) y
        simp only [smul_add, inv_smul_smul₀ r₁, smul_smul (r : ℝ)⁻¹ 2⁻¹] at hu
        exact eq_zero_of_ne_zero_of_mul_right_eq_zero u₀ (hy _ ⟨hu, fun a ha =>
          mul_eq_zero_of_left (ha F hF x z) _⟩)⟩
  obtain ⟨d, hd⟩ := Nat.factorial_dvd_factorial (show relationDegree2 g (2 * (r * k)) ^ 2 ≤
      relationDegree2 t (2 * (t * t)) ^ 2 by
    have : t ≠ 0 := by omega
    unfold relationDegree2
    gcongr <;> first | omega | exact Nat.one_le_iff_ne_zero.2 (by positivity))
  have c₀ := (relationDegree2 t (2 * (t * t)) ^ 2).factorial_ne_zero
  generalize (relationDegree2 t _ ^ 2).factorial = c at hd c₀ ⊢
  have low {a} (ha : a ∈ X.fixedSubgroup) : a ∈ X.vanishingSubgroup3 (r ^ 2) := fun _ _ _ z => z a ha
  have period {a} (ha : a ∈ X.lattice) : a ∈ X.vanishingSubgroup3 (r ^ 2) := low fun σ => by
    rw [(QuotientAddGroup.eq_zero_iff a).2 ha, map_zero]
  replace index {a} (ha : a ∈ X.vanishingSubgroup3 (r ^ 2)) :
    ∃ l, (c : ℝ) • (rationalToRealPair a - e (rationalToRealPair a)) = (k : ℝ) • integerToRealPair l := by
    obtain ⟨l, hl⟩ := index _ ((mem _).2 (X.mem_realVanishing_iff.2 ha))
    refine ⟨(d : ℤ) • l, smul_right_injective _ (mul_ne_zero two_ne_zero r₁) ?_⟩
    rw [← Nat.cast_smul_eq_nsmul ℝ, map_smul] at hl
    simp only [hd, lattice_cast_zsmul, Nat.cast_mul, Nat.cast_ofNat, Int.cast_natCast] at hl ⊢
    linear_combination (norm := module) (d : ℝ) • hl
  obtain ⟨p, hp⟩ := exists_rational_linear_map (e := e) fun l => by
    obtain ⟨a, ha⟩ := exists_rational_pair_of_torsion (lattice_cast_is_torsion l)
    obtain ⟨l', hl'⟩ :=
      index (period (X.exponent a (mem_lattice_iff_real_int_pair.2 ⟨l, ha⟩)))
    rw [show rationalToRealPair (k • a) = k • rationalToRealPair a from map_nsmul rationalToRealLinear k a, ha,
      ← Nat.cast_smul_eq_nsmul ℝ, map_smul, ← smul_sub,
      smul_comm] at hl'
    refine ⟨c, (c : ℤ) • l + (-1 : ℤ) • l', c₀, ?_⟩
    rw [lattice_cast_add, lattice_cast_zsmul, lattice_cast_zsmul,
      ← smul_right_injective _ (Nat.cast_ne_zero.2 X.ne_zero) hl']
    simp [smul_sub]
  replace index {a} (ha : a ∈ X.vanishingSubgroup3 (r ^ 2)) : c • a - p (c • a) ∈ X.lattice := by
    obtain ⟨l, hl⟩ := index ha
    obtain ⟨b, hb⟩ := exists_rational_pair_of_torsion (lattice_cast_is_torsion l)
    convert X.exponent b (mem_lattice_iff_real_int_pair.2 ⟨l, hb⟩) using 1
    refine rational_to_real_injective2 ?_
    rw [← hp, ← hb, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul] at hl
    rw [map_nsmul, ← smul_sub]
    exact (map_nsmul rationalToRealLinear c _).trans (((congrArg _ (map_sub rationalToRealLinear _ _)).trans hl).trans
      (map_nsmul rationalToRealLinear k b).symm)
  replace range (a) : p a ∈ X.vanishingSubgroup3 (r ^ 2) := by
    rw [← X.mem_realVanishing_iff, ← mem, hp, ← map_smul]
    exact range _
  have sym_withTensor_eq_ratSymp (a b : RationalCoordinatePair (Fin g)) :
    symplecticPairing3 (rationalToRealPair a) (rationalToRealPair b) = rationalSymplecticPairing a b := by
      simp [symplecticPairing3, rationalSymplecticPairing, rationalToRealPair, dotProduct]
  refine ⟨p, ⟨he.linear.imp fun A hA a => by
    rw [hp, hA], fun a b => ?_, fun a => rational_to_real_injective2 ?_, ?_, fun l hl => ?_,
    fun σ a => ?_⟩, fun y hy => ?_⟩
  · exact Rat.cast_injective (α := ℝ) (by rw [← sym_withTensor_eq_ratSymp, ← sym_withTensor_eq_ratSymp, hp, hp, he.adjoint])
  · rw [hp, hp, he.idempotent]
  · rintro rfl
    refine h fun F hF z => eq_zero_of_vanishing_rational X.isPeriodMatrix hF.1 fun a => ?_
    simpa using range a _ ⟨F, hF, rfl⟩ 0 fun m hm => by simpa using z m hm
  · simpa only [sub_sub_cancel, map_nsmul] using sub_mem (nsmul_mem hl c) (index (period hl))
  · obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective (X.action σ (p ((c : ℚ)⁻¹ • a)))
    refine ⟨c • b,
      .trans ?_ (QuotientAddGroup.eq_iff_sub_mem.2
      (index (X.action_mem_rationalization r₀ hr (range _) hb.symm)))⟩
    rw [QuotientAddGroup.mk_nsmul, hb, ← map_nsmul, ← QuotientAddGroup.mk_nsmul, ← map_nsmul,
      ← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 c₀)]
  · obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    exact ⟨c • a, QuotientAddGroup.eq_iff_sub_mem.2 (index (low hy))⟩

end Reduction24

end
