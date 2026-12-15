/- Reading edition
Proves that the adic completion of a discrete valuation ring is a faithfully flat discrete
valuation ring admitting approximation modulo every maximal ideal power.
-/

import P.Curves.C.CurveArithmeticDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData

open MilnorWood2

namespace dvr_completion_exists

open IsLocalRing

variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

abbrev MaximalIdealCompletion : Type := AdicCompletion (maximalIdeal O) O

lemma completion_maximal_ideal_eq_map : maximalIdeal (MaximalIdealCompletion O) =
    (maximalIdeal O).map (algebraMap O (MaximalIdealCompletion O)) :=
  AdicCompletion.maximalIdeal_eq_map

lemma inj : Function.Injective (algebraMap O (MaximalIdealCompletion O)) := by
  intro a b h
  rw [AdicCompletion.algebraMap_apply, AdicCompletion.algebraMap_apply] at h
  simpa using AdicCompletion.of_injective (maximalIdeal O) O h

lemma pow_ne_zero2 {ϖ : O} (hϖ : Irreducible ϖ) (k : ℕ) : algebraMap O (MaximalIdealCompletion O) ϖ ^ k ≠ 0 := by
  rw [← map_pow, ← map_zero (algebraMap O (MaximalIdealCompletion O))]
  exact (inj O).ne (pow_ne_zero _ hϖ.ne_zero)

lemma completion_maximal_ideal_eq_span {ϖ : O} (hϖ : Irreducible ϖ) :
    maximalIdeal (MaximalIdealCompletion O) = Ideal.span {algebraMap O (MaximalIdealCompletion O) ϖ} := by
  have e : (Ideal.span {ϖ}).map (algebraMap O (MaximalIdealCompletion O)) =
      Ideal.span {algebraMap O (MaximalIdealCompletion O) ϖ} := by
    rw [Ideal.map_span, Set.image_singleton]
  rw [← e, ← hϖ.maximalIdeal_eq, completion_maximal_ideal_eq_map]

lemma descend_point_through_preimmersion {ϖ : O} (hϖ : Irreducible ϖ) (x : MaximalIdealCompletion O) (hx : x ≠ 0) :
    ∃ (k : ℕ) (u : MaximalIdealCompletion O), IsUnit u ∧ x = u * algebraMap O (MaximalIdealCompletion O) ϖ ^ k := by
  have hPowBound8 : ∀ k, maximalIdeal (MaximalIdealCompletion O) ^ k = Ideal.span {algebraMap O (MaximalIdealCompletion O) ϖ ^ k} := by
    intro k; rw [completion_maximal_ideal_eq_span O hϖ, Ideal.span_singleton_pow]
  have hex : ∃ n, x ∉ maximalIdeal (MaximalIdealCompletion O) ^ n := by
    by_contra h
    simp only [not_exists, not_not] at h
    apply hx
    apply IsHausdorff.haus (I := maximalIdeal (MaximalIdealCompletion O)) inferInstance x
    intro n
    rw [SModEq.zero, Ideal.smul_eq_mul, Ideal.mul_top]
    exact h n
  classical
  obtain ⟨n, hn, hMin2⟩ : ∃ n, x ∉ maximalIdeal (MaximalIdealCompletion O) ^ n ∧
      ∀ m < n, x ∈ maximalIdeal (MaximalIdealCompletion O) ^ m :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => not_not.mp (Nat.find_min hex hm)⟩
  have hnNonneg : n ≠ 0 := by
    rintro rfl; apply hn; rw [pow_zero, Ideal.one_eq_top]; trivial
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hnNonneg
  have hxk := hMin2 k (Nat.lt_succ_self k)
  rw [hPowBound8, Ideal.mem_span_singleton'] at hxk
  obtain ⟨u, rfl⟩ := hxk
  refine ⟨k, u, ?_, rfl⟩
  rw [← IsLocalRing.notMem_maximalIdeal]
  intro hu
  apply hn
  rw [hPowBound8, pow_succ, Ideal.mem_span_singleton]
  rw [completion_maximal_ideal_eq_span O hϖ, Ideal.mem_span_singleton] at hu
  obtain ⟨c, rfl⟩ := hu
  exact ⟨c, by ring⟩

lemma is_domain_completion : IsDomain (MaximalIdealCompletion O) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have : NoZeroDivisors (MaximalIdealCompletion O) := ⟨fun {a b} hab => by
    by_contra h
    obtain ⟨ha, hb⟩ := not_or.mp h
    obtain ⟨i, u, hu, rfl⟩ := descend_point_through_preimmersion O hϖ a ha
    obtain ⟨j, w, hw, rfl⟩ := descend_point_through_preimmersion O hϖ b hb
    have : (u * w) * (algebraMap O (MaximalIdealCompletion O) ϖ ^ (i + j)) = 0 := by rw [← hab]; ring
    exact pow_ne_zero2 O hϖ (i + j) ((hu.mul hw).mul_right_eq_zero.mp this)⟩
  exact NoZeroDivisors.to_isDomain _

lemma completion_is_dvr [IsDomain (MaximalIdealCompletion O)] : IsDiscreteValuationRing (MaximalIdealCompletion O) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  apply IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
  refine ⟨algebraMap O (MaximalIdealCompletion O) ϖ, ?_, fun {x} hx => ?_⟩
  · have h0 : algebraMap O (MaximalIdealCompletion O) ϖ ≠ 0 := by simpa using pow_ne_zero2 O hϖ 1
    have hp : Prime (algebraMap O (MaximalIdealCompletion O) ϖ) := by
      rw [← Ideal.span_singleton_prime h0, ← completion_maximal_ideal_eq_span O hϖ]
      exact (maximalIdeal.isMaximal _).isPrime
    exact hp.irreducible
  · obtain ⟨k, u, hu, rfl⟩ := descend_point_through_preimmersion O hϖ x hx
    exact ⟨k, hu.unit, by rw [IsUnit.unit_spec, mul_comm]⟩

lemma approx (n : ℕ) (y : MaximalIdealCompletion O) :
    ∃ x, y - algebraMap O (MaximalIdealCompletion O) x ∈ maximalIdeal (MaximalIdealCompletion O) ^ n := by
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.eval (maximalIdeal O) O n y)
  refine ⟨x, ?_⟩
  have hfg : (maximalIdeal O).FG := IsNoetherian.noetherian _
  have h : y - algebraMap O (MaximalIdealCompletion O) x ∈ (maximalIdeal O ^ n • ⊤ : Submodule O (MaximalIdealCompletion O)) := by
    rw [AdicCompletion.pow_smul_top_eq_ker_eval hfg, LinearMap.mem_ker, map_sub, ← hx,
      AdicCompletion.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      AdicCompletion.eval_of, Submodule.mkQ_apply, sub_self]
  rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, Ideal.map_pow, ← completion_maximal_ideal_eq_map] at h
  exact h

end dvr_completion_exists

theorem dvr_completion_exists : DvrCompletionExists := by
  intro O _ _ _
  have := dvr_completion_exists.is_domain_completion O
  have := AdicCompletion.flat_of_isNoetherian (IsLocalRing.maximalIdeal O)
  refine ⟨dvr_completion_exists.MaximalIdealCompletion O, inferInstance, inferInstance, dvr_completion_exists.completion_is_dvr O,
    inferInstance, inferInstance, (dvr_completion_exists.completion_maximal_ideal_eq_map O).symm,
    Module.FaithfullyFlat.of_flat_of_isLocalHom, dvr_completion_exists.approx O⟩

end ArithmeticCore.SmoothCurveData
