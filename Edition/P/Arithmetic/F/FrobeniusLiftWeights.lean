/- Reading edition
Shows Frobenius lifts of variables are powers of zeroth Witt coordinates, bounds the
weight of lifted polynomials by degree, and checks that evaluating lifts at integer Witt
points recovers ordinary evaluation.
-/

module
public import P.Arithmetic.W.WittIntegerSpecializationAssembly
public import P.CoordinateModels.M.MonomialPowerSubstitution

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.HasSmallRelation3
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.UniformSelection.Core ArithmeticCore.UniformSelection.SplitGadget

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type}

theorem frobeniusLift_map_eq [CharP K p] (n : ℕ) (F : MvPolynomial ι ℤ) :
    wittFrobeniusSubstitution p (fun _ : ι => n) K (map (Int.castRingHom K) F) =
      (aeval (wittVariables p (fun _ : ι => n) K) F).coeff 0 ^ p ^ (n - 1) := by
  haveI : CharP (CoordPolynomial K fun _ : ι => n) p := charP_of_injective_algebraMap (MvPolynomial.C_injective _ K) p
  haveI : ExpChar (CoordPolynomial K fun _ : ι => n) p := ExpChar.prime (Fact.out : p.Prime)
  have h : (wittFrobeniusSubstitution p (fun _ : ι => n) K).toRingHom.comp (map (Int.castRingHom K)) =
      (iterateFrobenius (CoordPolynomial K fun _ : ι => n) p (n - 1)).comp
        ((WittVector.constantCoeff (p := p)).comp (aeval (wittVariables p (fun _ : ι => n) K)).toRingHom) := by
    have ext : ∀ f g : MvPolynomial ι ℤ →+* CoordPolynomial K (fun _ : ι => n), (∀ l, f (X l) = g (X l)) → f = g :=
      fun f g hfg => MvPolynomial.ringHom_ext (fun a => RingHom.congr_fun (RingHom.ext_int (f.comp C) (g.comp C)) a) hfg
    refine ext _ _ fun l => ?_
    · simp only [RingHom.coe_comp, Function.comp_apply, map_X, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, aeval_X, iterateFrobenius_def, wittFrobeniusSubstitution]
      rfl
  have := RingHom.congr_fun h F
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    iterateFrobenius_def] at this
  exact this

def baseCoord6 (m : ℕ) (l : ι) : CoordIndex fun _ : ι => m + 1 := ⟨(l, 0), Nat.succ_pos m⟩

theorem coeff_zero_wittVariables3 (m : ℕ) (l : ι) :
    (wittVariables p (fun _ : ι => m + 1) K l).coeff 0 = X (baseCoord6 m l) := by
  simp only [wittVariables, WittVector.coeff_mk, dif_pos (Nat.succ_pos m)]
  rfl

theorem frobeniusLift_X7 (m : ℕ) (l : ι) :
    wittFrobeniusSubstitution p (fun _ : ι => m + 1) K (X l) = X (baseCoord6 m l) ^ p ^ m := by
  rw [wittFrobeniusSubstitution, aeval_X, coeff_zero_wittVariables3, Nat.add_sub_cancel]

theorem cast_pow_mul_coordWeight (m : ℕ) (τ : ι → ℝ) (l : ι) :
    ((p ^ m : ℕ) : ℝ) * (τ l * coordWeight p (baseCoord6 m l)) = τ l := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [coordWeight, baseCoord6, Nat.cast_pow, zero_add, pow_one]
  rw [pow_succ]
  field_simp

theorem coeff_zero_pow_mem_relationSpace (m : ℕ) {κ : Type} (r : CoordinateFamily p κ (CoordPolynomial K fun _ : ι => m + 1)) (k : ℕ) (i : κ)
    (hk : 1 ≤ k) : (r i).coeff 0 ^ p ^ m ∈ relationSpace p K (m + 1) k r := by
  have hd : indexWeight p (1 : κ → ℝ)
      (Finsupp.single (baseCoord6 m i) (p ^ m)) = 1 := by
    rw [indexWeight, Finsupp.weight_single, nsmul_eq_mul]
    exact cast_pow_mul_coordWeight m 1 i
  have hs : ∀ a ∈ (X (baseCoord6 m i) ^ p ^ m :
      CoordPolynomial K fun _ : κ => m + 1).support, a = Finsupp.single (baseCoord6 m i) (p ^ m) := by
    intro a ha
    rw [X_pow_eq_monomial] at ha
    exact Finset.mem_singleton.1 (support_monomial_subset ha)
  refine Submodule.mem_map.2 ⟨X (baseCoord6 m i) ^ p ^ m, Submodule.mem_inf.2 ⟨mem_weightedDegGeOne.2 fun a ha => ?_,
    mem_weightAtMost_iff.2 fun a ha => ?_⟩, ?_⟩
  · rw [hs a ha, hd]
  · rw [hs a ha, hd]
    exact_mod_cast hk
  · show ev K (fun _ : κ => m + 1) r (X (baseCoord6 m i) ^ p ^ m) = _
    rw [map_pow, ev, aeval_X]
    rfl

theorem frobeniusLift_mem_weightAtMost8 (m : ℕ) (F : MvPolynomial ι K) (τ : ι → ℝ) (t₀ : ℝ) (ht : 0 ≤ t₀)
    (hτ : ∀ l ∈ F.vars, τ l ≤ t₀) :
    wittFrobeniusSubstitution p (fun _ : ι => m + 1) K F ∈ weightAtMost p _ K τ (t₀ * F.totalDegree) := by
  classical
  refine mem_weightAtMost_iff.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := PolynomialElimination.exists_up_of_mem_map_support
    (f := baseCoord6 m) (e := fun _ => p ^ m)
    (fun l => frobeniusLift_X7 m l) hb
  have hw : indexWeight p τ (PolynomialElimination.up (baseCoord6 m)
      (fun _ => p ^ m) a) = Finsupp.weight τ a :=
    PolynomialElimination.weight_up (fun l => cast_pow_mul_coordWeight m τ l) a
  have hle : ∑ l ∈ a.support, (a l : ℝ) ≤ F.totalDegree := by
    have := le_totalDegree ha
    rw [Finsupp.sum] at this
    exact_mod_cast this
  rw [hw, Finsupp.weight_apply, Finsupp.sum]
  calc ∑ l ∈ a.support, a l • τ l ≤ ∑ l ∈ a.support, (a l : ℝ) * t₀ :=
        Finset.sum_le_sum fun l hl => by
          rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_left (hτ l ((mem_vars l).2 ⟨a, ha, hl⟩)) (Nat.cast_nonneg _)
    _ = t₀ * ∑ l ∈ a.support, (a l : ℝ) := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ t₀ * F.totalDegree := mul_le_mul_of_nonneg_left hle ht

theorem eval_frobeniusLift2 [CharP K p] (m : ℕ) (F : MvPolynomial ι K) (z : ι → ℤ) :
    ev K (fun _ : ι => m + 1) (integerWittPoint p K z) (wittFrobeniusSubstitution p (fun _ : ι => m + 1) K F) = eval (fun l => (z l : K)) F := by
  haveI : ExpChar K p := ExpChar.prime (Fact.out : p.Prime)
  rw [← AlgHom.comp_apply, wittFrobeniusSubstitution, comp_aeval]
  refine (congrArg (fun x => aeval x F) (funext fun l => ?_)).trans rfl
  rw [coeff_zero_wittVariables3, Nat.add_sub_cancel, map_pow, ev, aeval_X]
  show (WittVector.constantCoeff ((z l : WittVector p K))) ^ p ^ m = (z l : K)
  rw [map_intCast, ← iterateFrobenius_def, map_intCast]

end

theorem frobenius_lift_properties : FrobeniusLiftProperties := by
  intro p hp K hK hc ι hι n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨fun F => frobeniusLift_map_eq (m + 1) F, fun κ r k i hk => ?_,
    fun F τ t₀ ht hτ => frobeniusLift_mem_weightAtMost8 m F τ t₀ ht hτ, fun F z => eval_frobeniusLift2 m F z⟩
  rw [Nat.add_sub_cancel]
  exact coeff_zero_pow_mem_relationSpace m r k i hk

end ArithmeticCore.UniformSelection.HasSmallRelation3
