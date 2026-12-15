/- Reading edition
Converts a theta height bound with level divisible by eight into uniform height bounds for
abelian varieties, and shows the resulting bound function is computable from computable
inputs.
-/

import P.Periods.C.ComputableFactorialThetaLevels
import P.ExplicitBounds.E.EightfoldPeriodAndHeightTransfer

open ArithBounds.AbelianVariety2 ArithBounds.IsArithmeticSubgroup ArithBounds.EffectiveBounds ArithBounds.Embedding6 ArithBounds.CoordinateBoundParameters
    ArithBounds.TorsionTower
namespace Reduction24

open NumberField Module

variable {g M d m B : ℕ} {C : ℕ → ℕ}

theorem ThetaHeightBound2.to_uniform_height_bound (h : ThetaHeightBound2 (8 * g) M C) (hM : M ≠ 0) (hBound104 : 8 ∣ M)
    (hB : ∀ n ≤ fieldDegreeTowerBound (g + M + d), C n ≤ B) :
    PeriodHeightBound g M d (fieldDegreeTowerBound (g + M + d)) (fieldDegreeTowerBound (g + M + d) * B) := by
  rintro K _ A S σ U t u hK rfl good x
  obtain ⟨e, rfl⟩ : ∃ e : RationalAlgebraicClosure →+* ℂ, e.comp (algebraMap K RationalAlgebraicClosure) = σ := by
    let _ := σ.toAlgebra
    have : Algebra.IsAlgebraic ℚ RationalAlgebraicClosure := AlgebraicClosure.isAlgebraic ℚ
    have : Algebra.IsAlgebraic K RationalAlgebraicClosure := .tower_top (K := ℚ) K
    exact ⟨_, (IsAlgClosed.lift : RationalAlgebraicClosure →ₐ[K] ℂ).comp_algebraMap⟩
  obtain ⟨ε, hε⟩ := oddChar.exists_algebraic_exp_pi_i_lift e
  obtain ⟨_, _, X, ρ, k⟩ :=
    Abelian2.exists_compatible_torsion_model (g := dimension6 A) (Abelian2.toVariety4 A) hε rfl
  obtain ⟨W, φ, l, ψ, χ, z, z₁, z₂, z₃, hmLeZ, hSqLeZ, hTwoPowLe5⟩ :=
    Abelian2.exists_split_eightfold_period_family (n := Fin (8 * dimension6 A)) k
    (Fintype.equivOfCardEq (by simp))
  obtain ⟨N, P, p₁, p₂, p₃⟩ :=
    Abelian2.period_realization_of_split_maps k z.sg z₂ z₃ hSqLeZ hmLeZ hTwoPowLe5 (U := U) (t := t) (u := u)
    ⟨x.1, x.2, x.3, x.4⟩
  obtain ⟨L, _, y, rfl, deg, additional_joint_input_proof⟩ :=
    level_bounds_of_period_model_transport (n := dimension6 A + M + d) (hK.trans (by omega))
    (by omega) hM (by omega) hBound104 good z (by omega) one_ne_zero (by omega) fun γ a b => z₁ γ ⟨b, a⟩
  exact ⟨L, inferInstance, y, N, P, deg.trans le_self_add, p₁, p₂, p₃, h.le hB y deg (by
    positivity) additional_joint_input_proof⟩

theorem ThetaHeightBound2.to_scaled_height_bound (h : ThetaHeightBound2 g M C) (hM : M ≠ 0) (hBound104 : 8 ∣ M) (hm : m ≠ 0)
    (hB : ∀ n ≤ fieldDegreeTowerBound (g + M + d + m), C n ≤ B) :
    GivenPeriodHeightBound g M d m (fieldDegreeTowerBound (g + M + d + m)) (fieldDegreeTowerBound (g + M + d + m) * B) := by
  rintro K _ A S σ U t u Ω N hK rfl good x hOmegaPos hN ker exp
  obtain ⟨e, ε, _, _, X, ρ, b, rfl, -, q⟩ :=
    Abelian2.period_uniformization_of_kernel_data (A := Abelian2.toVariety4 A) (g := dimension6 A)
    (u := u) rfl
    ⟨x.1, x.2, x.3, x.4⟩ hOmegaPos hN hm ker exp
  obtain ⟨L, _, y, e, deg, additional_joint_input_proof⟩ :=
    level_bounds_of_period_model_transport (n := dimension6 A + M + d + m) (hK.trans (by omega))
    (by omega) hM (by omega) hBound104 good (b.identity_period_family hm q) (by omega) hm (by
      omega) fun _ => b.identity_level_eight_action_lift hm q
  exact ⟨L, inferInstance, y, e, deg.trans le_self_add, h.le hB y deg (by positivity) additional_joint_input_proof⟩

attribute [local irreducible] Computable fieldDegreeTowerBound specializedHeightSumBound scaledDegreeFactorial in
theorem computable_bound_function {e : ℕ → ℕ} {C : ℕ → ℕ →
    ℕ} (he : Computable e) (hC : Computable₂ C) :
    Computable (pairedDimensionHeightBound e C) := by
  have hM := computable_scaled_degree_factorial he
  have hP : Computable fun x : ℕ × ℕ => fieldDegreeTowerBound x.2 := degree_discriminant_bound_computable.comp .snd
  have hB : Computable₂ (discriminantWeightedHeightSum e C) :=
    BasicComputability.computable_nat_add4 hP (BasicComputability.computable_nat_mul4 hP
    (BasicComputability.computable_list_nat_sum (BasicComputability.computable_list_map
    (BasicComputability.computable_list_range (Computable.succ.comp hP)) (h := fun x n =>
      specializedHeightSumBound e C x.1 n)
      ((computable_specialized_height_sum he hC).comp (Computable.fst.comp .fst) .snd))))
  exact BasicComputability.computable_nat_add4 (hB.comp (by fun_prop) (by fun_prop)) (hB.comp .fst (by
    fun_prop))

end Reduction24
