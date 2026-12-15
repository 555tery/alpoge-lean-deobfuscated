/- Reading edition
Defines when an integer power series converges absolutely to a value, proves closure under
products, powers and variable dilation, and combines theta expansions with auxiliary
results for integrality.
-/

module
public import P.Arithmetic.T.ThetaComponentTransformationStatements

public section

namespace ArithmeticCore.ExtendedVars.RationalPlaces

open ArithmeticResults PowerSeries Function.Periodic Real

namespace IntegralQExpansion

def HasAbsolutelyConvergentQExpansion (P : PowerSeries ℤ) (q x : ℂ) : Prop :=
  Summable (fun m => ‖((coeff m P : ℤ) : ℂ) * q ^ m‖) ∧ HasSum (fun m => ((coeff m P : ℤ) : ℂ) * q ^ m) x

theorem expands_X_pow (r : ℕ) (q : ℂ) : HasAbsolutelyConvergentQExpansion (X ^ r) q (q ^ r) := by
  have h : HasSum (fun m => ((coeff m (X ^ r : PowerSeries ℤ) : ℤ) : ℂ) * q ^ m) (q ^ r) := by
    convert hasSum_single (f := fun m => ((coeff m (X ^ r : PowerSeries ℤ) : ℤ) : ℂ) * q ^ m) r
      (fun m hm => by simp [coeff_X_pow, hm]) using 1
    simp [coeff_X_pow]
  refine ⟨?_, h⟩
  exact (hasSum_single (f := fun m => ‖((coeff m (X ^ r : PowerSeries ℤ) : ℤ) : ℂ) * q ^ m‖) r
    (fun m hm => by simp [coeff_X_pow, hm])).summable

theorem HasAbsolutelyConvergentQExpansion.mul {P Q : PowerSeries ℤ} {q x y : ℂ} (hP :
    HasAbsolutelyConvergentQExpansion P q x) (hQ : HasAbsolutelyConvergentQExpansion Q q y) :
    HasAbsolutelyConvergentQExpansion (P * Q) q (x * y) := by
  have key : (fun m => ((coeff m (P * Q) : ℤ) : ℂ) * q ^ m) = fun m =>
      ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal m, (((coeff kl.1 P : ℤ) : ℂ) * q ^ kl.1) * (((coeff kl.2 Q : ℤ) : ℂ) * q ^ kl.2) := by
    funext m
    rw [coeff_mul, Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hCeil => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hCeil
    rw [← hCeil, pow_add]
    push_cast
    ring
  have hs := summable_norm_sum_mul_antidiagonal_of_summable_norm hP.1 hQ.1
  refine ⟨(summable_congr fun m => congrArg norm (congrFun key m)).mpr hs, ?_⟩
  rw [key]
  convert hs.of_norm.hasSum using 1
  rw [← hP.2.tsum_eq, ← hQ.2.tsum_eq]
  exact tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hP.1 hQ.1

theorem HasAbsolutelyConvergentQExpansion.pow {P : PowerSeries ℤ} {q x : ℂ} (hP : HasAbsolutelyConvergentQExpansion P q x) (s : ℕ) :
    HasAbsolutelyConvergentQExpansion (P ^ s) q (x ^ s) := by
  induction s with
  | zero => simpa using expands_X_pow 0 q
  | succ s ih => simpa [pow_succ] using ih.mul hP

noncomputable def dilate (p : ℕ) (P : PowerSeries ℤ) : PowerSeries ℤ :=
  mk fun m => if p ∣ m then coeff (m / p) P else 0

theorem HasAbsolutelyConvergentQExpansion.dilate2 {P : PowerSeries ℤ} {p : ℕ} (hp : 0 < p) {q x : ℂ}
    (hP : HasAbsolutelyConvergentQExpansion P (q ^ p) x) : HasAbsolutelyConvergentQExpansion (dilate p P) q x := by
  have hinj : Function.Injective (fun k : ℕ => p * k) := fun a b h => by
    simpa [hp.ne'] using h
  have hcomp : (fun m => ((coeff m (dilate p P) : ℤ) : ℂ) * q ^ m) ∘ (fun k : ℕ => p * k) =
      fun k => ((coeff k P : ℤ) : ℂ) * (q ^ p) ^ k := by
    funext k
    simp [IntegralQExpansion.dilate, coeff_mk, hp.ne', pow_mul]
  have hZeroTerm : ∀ m ∉ Set.range (fun k : ℕ => p * k),
      ((coeff m (dilate p P) : ℤ) : ℂ) * q ^ m = 0 := by
    intro m hm
    have : ¬ p ∣ m := fun ⟨k, hk⟩ => hm ⟨k, hk.symm⟩
    simp [IntegralQExpansion.dilate, coeff_mk, this]
  refine ⟨?_, ?_⟩
  · rw [← hinj.summable_iff (fun m hm => by simp [hZeroTerm m hm])]
    have : (fun m => ‖((coeff m (dilate p P) : ℤ) : ℂ) * q ^ m‖) ∘ (fun k : ℕ => p * k) =
        fun k => ‖((coeff k P : ℤ) : ℂ) * (q ^ p) ^ k‖ := by
      funext k
      exact congrArg norm (congrFun hcomp k)
    rw [this]
    exact hP.1
  · rw [← hinj.hasSum_iff hZeroTerm, hcomp]
    exact hP.2

theorem twentyfour_dvd_add {p n s k : ℕ} (h : admissibleParams p n s k) : 24 ∣ n + s * p := by
  rcases h with ⟨hn, hAuxBound, ⟨h3, rfl, -⟩ | ⟨h3, rfl, -⟩⟩ <;> omega

end IntegralQExpansion

open IntegralQExpansion in
theorem integral_expansion_of_parts (hWitness : ThetaComponentQExpansion) (he : PentagonalExpansion) :
    SpanCoverAndThetaQExpansions := by
  intro p n s k _ κ hp ht hκ x
  obtain ⟨b, hb, hNonneg6⟩ := hWitness p n κ hp ht.1 hκ x
  obtain ⟨c, -, hc⟩ := he
  obtain ⟨r, hr⟩ := twentyfour_dvd_add ht
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  refine ⟨fun m => coeff m (X ^ r * PowerSeries.mk b * dilate p (PowerSeries.mk c ^ s)), b, fun τ => ⟨?_, (hb τ).2⟩, hNonneg6⟩
  have hCp : (p : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
  have h1 : qParam 1 (τ : ℂ) = qParam p (τ : ℂ) ^ p := by
    simp only [qParam, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  have hE : HasAbsolutelyConvergentQExpansion (PowerSeries.mk c) (qParam p (τ : ℂ) ^ p) (∏' m : ℕ, (1 - qParam 1 (τ : ℂ) ^ (m + 1))) := by
    rw [← h1]
    simpa [HasAbsolutelyConvergentQExpansion, coeff_mk] using hc _ (norm_qParam_lt_one one_pos τ.im_pos)
  have hB : HasAbsolutelyConvergentQExpansion (PowerSeries.mk b) (qParam p (τ : ℂ)) (thetaComponent κ τ x / qParam (24 * p) τ ^ n) := by
    simpa [HasAbsolutelyConvergentQExpansion, coeff_mk] using hb τ
  have imported_bound_spec := ((expands_X_pow r _).mul hB).mul ((hE.pow s).dilate2 hp0)
  convert imported_bound_spec.2 using 1
  have hq : qParam p (τ : ℂ) ^ r = qParam (24 * p) (τ : ℂ) ^ n * qParam 24 (τ : ℂ) ^ s := by
    simp only [qParam, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    have : ((n : ℂ) + s * p) = 24 * r := by exact_mod_cast hr
    push_cast
    field_simp
    linear_combination (-(τ : ℂ)) * this
  have hQ : qParam (24 * p) (τ : ℂ) ^ n ≠ 0 := pow_ne_zero _ (qParam_ne_zero _)
  rw [etaTwist, ModularForm.eta, hq]
  field_simp
  ring

end ArithmeticCore.ExtendedVars.RationalPlaces
