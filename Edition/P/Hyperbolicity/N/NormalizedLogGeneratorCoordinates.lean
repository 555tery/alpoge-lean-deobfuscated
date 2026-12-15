/- Reading edition
Normalizes logarithmic operators and forms by chart coordinates, derives their basis
expansions, and proves local regularity and spanning identities after clearing
denominators.
-/

import P.Hyperbolicity.L.LocalRingEvaluationAndLogForms
import P.Hyperbolicity.A.AdaptedDerivationBasis

noncomputable section

open MvPolynomial ArithmeticCore.V.SchemeSetting2

namespace ArithmeticCore.Hyperbolic2.Log2.LinearEvaluation

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n s d : ℕ} {Y₀ Y : ImportedModel k K}
  {g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k} {b₀ : Fin (Y.M + 1) → Fin (Y₀.M + 1)}

def normalizedNu (D : DualLatticeSpanData Y₀ Y g d b₀) (b : Fin (Y.M + 1)) (i : Fin D.R) : TwistedDerivation k K :=
  (Y.x b ^ (D.e - 1))⁻¹ • D.ν i

def normalizedOmega (D : DualLatticeSpanData Y₀ Y g d b₀) (b : Fin (Y.M + 1)) (a : Fin D.P) :
    Module.Dual K (TwistedDerivation k K) :=
  (Y.x b ^ (D.kf + 1))⁻¹ • D.ω a

variable (D : DualLatticeSpanData Y₀ Y g d b₀) (b : Fin (Y.M + 1))

theorem normalized_nu_mem_operators (i : Fin D.R) : normalizedNu D b i ∈ fieldsOn Y₀ Y g d b₀ b := by
  rw [D.hSpanNu b]
  exact Submodule.subset_span ⟨i, rfl⟩

theorem normalized_omega_mem_forms (a : Fin D.P) : normalizedOmega D b a ∈ dualLatticeAt Y₀ Y g d b₀ b := by
  rw [D.hSpanOmega b]
  exact Submodule.subset_span ⟨a, rfl⟩

theorem nu_eq_smul_normalized_nu (i : Fin D.R) : D.ν i = Y.x b ^ (D.e - 1) • normalizedNu D b i :=
  (smul_inv_smul₀ (pow_ne_zero _ (Y.x_ne b)) _).symm

theorem omega_eq_smul_normalized_omega (a : Fin D.P) : D.ω a = Y.x b ^ (D.kf + 1) • normalizedOmega D b a :=
  (smul_inv_smul₀ (pow_ne_zero _ (Y.x_ne b)) _).symm

theorem operators_eq_span_normalized_nu :
    fieldsOn Y₀ Y g d b₀ b = Submodule.span (Y.chart2 b) (Set.range (normalizedNu D b)) :=
  D.hSpanNu b

theorem forms_eq_span_normalized_omega :
    dualLatticeAt Y₀ Y g d b₀ b = Submodule.span (Y.chart2 b) (Set.range (normalizedOmega D b)) :=
  D.hSpanOmega b

variable {q : PrimeSpectrum (Y.chart2 b)} {v : Module.Basis (Fin (n + 1)) K (TwistedDerivation k K)}

theorem sigma_div_pow_eq_basis_sum (i : Fin D.R) (l : Fin (Y.M + 1)) :
    aeval Y.x (D.σ i l) / Y.x b ^ D.e =
      ∑ m, v.repr (normalizedNu D b i) m * (twistedApply (v m) (Y.x l) / Y.x b) := by
  have hxb := Y.x_ne b
  have h2 : operatorEvalLinear (Y.x l) (normalizedNu D b i) =
      ∑ m, v.repr (normalizedNu D b i) m * twistedApply (v m) (Y.x l) := by
    conv_lhs => rw [← v.sum_repr (normalizedNu D b i)]
    simp only [map_sum, map_smul, operator_eval_linear_apply, smul_eq_mul]
  have he : Y.x b ^ D.e = Y.x b ^ (D.e - 1) * Y.x b := by
    rw [← pow_succ, Nat.sub_add_cancel D.hOneLeE7]
  rw [D.hSigmaEval2, ← operator_eval_linear_apply, nu_eq_smul_normalized_nu D b i, map_smul, h2, he, smul_eq_mul,
    Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ => ?_
  field_simp

theorem theta_div_pow_eq_basis_sum (i : Fin D.R) (a : Fin D.P) :
    aeval Y.x (D.θ i a) / Y.x b ^ (D.e + D.kf) =
      ∑ m, v.repr (normalizedNu D b i) m * normalizedOmega D b a (v m) := by
  have hxb := Y.x_ne b
  have h2 : normalizedOmega D b a (normalizedNu D b i) =
      ∑ m, v.repr (normalizedNu D b i) m * normalizedOmega D b a (v m) := by
    conv_lhs => rw [← v.sum_repr (normalizedNu D b i)]
    simp only [map_sum, map_smul, smul_eq_mul]
  have he : Y.x b ^ (D.e + D.kf) = Y.x b ^ (D.kf + 1) * Y.x b ^ (D.e - 1) := by
    rw [← pow_add]
    congr 1
    have := D.hOneLeE7
    omega
  rw [D.hThetaEval3, omega_eq_smul_normalized_omega D b a, nu_eq_smul_normalized_nu D b i, LinearMap.smul_apply, map_smul, h2, he,
    smul_eq_mul, smul_eq_mul]
  field_simp

variable {z : Fin n → K} {a : Fin n → ℕ} {derivs3 : Fin n → Derivation k K K}

theorem u_div_pow_eq_normalized_omega_zero (hWitness : ⇑v = adaptedFrame (baseOrOne z a) derivs3 (Y.x b)) (c : Fin D.P) :
    aeval Y.x (D.u c) / Y.x b ^ (D.kf + 1) = normalizedOmega D b c (v 0) := by
  have hxb := Y.x_ne b
  rw [D.hUEval3, omega_eq_smul_normalized_omega D b c, hWitness]
  simp only [adaptedFrame, Fin.cons_zero, LinearMap.smul_apply, smul_eq_mul]
  field_simp

theorem basis_zero_eval_div_eq_coord_ratio (hWitness : ⇑v = adaptedFrame (baseOrOne z a) derivs3 (Y.x b)) (l : Fin (Y.M + 1)) :
    twistedApply (v 0) (Y.x l) / Y.x b = Y.x l / Y.x b := by
  rw [hWitness]
  simp [adaptedFrame, twistedApply]

theorem basis_succ_eval_div_eq_smul_deriv (hWitness : ⇑v = adaptedFrame (baseOrOne z a) derivs3 (Y.x b)) (m : Fin n)
    (l : Fin (Y.M + 1)) :
    twistedApply (v m.succ) (Y.x l) / Y.x b = baseOrOne z a m * derivs3 m (Y.x l / Y.x b) := by
  have hxb := Y.x_ne b
  rw [hWitness, Derivation.leibniz_div]
  simp only [adaptedFrame, Fin.cons_succ, twistedApply, Derivation.smul_apply, smul_eq_mul]
  field_simp
  ring

section Regular

variable (ht : ∀ m, ∃ t : Y.chart2 b, t ∉ q.asIdeal ∧ (t : K) • v m ∈ fieldsOn Y₀ Y g d b₀ b)
  (hreg : ∀ w ∈ fieldsOn Y₀ Y g d b₀ b, ∀ m, v.repr w m ∈ Y.localRing2 b q)

include hreg in
theorem normalized_nu_repr_mem_local_ring (i : Fin D.R) (m : Fin (n + 1)) :
    v.repr (normalizedNu D b i) m ∈ Y.localRing2 b q :=
  hreg _ (normalized_nu_mem_operators D b i) m

include ht in
theorem normalized_omega_eval_mem_local_ring (c : Fin D.P) (m : Fin (n + 1)) :
    normalizedOmega D b c (v m) ∈ Y.localRing2 b q := by
  obtain ⟨t, hTNotMem2, htv⟩ := ht m
  refine ⟨t, hTNotMem2, ?_⟩
  have := mem_log_forms_iff2.mp (normalized_omega_mem_forms D b c) _ htv
  simpa only [map_smul, smul_eq_mul] using this

include ht in
theorem basis_eval_div_mem_local_ring (m : Fin (n + 1)) (l : Fin (Y.M + 1)) :
    twistedApply (v m) (Y.x l) / Y.x b ∈ Y.localRing2 b q := by
  obtain ⟨t, hTNotMem2, htv⟩ := ht m
  refine ⟨t, hTNotMem2, ?_⟩
  have := operator_coord_div_mem_chart htv l
  rw [← operator_eval_linear_apply, map_smul, smul_eq_mul, operator_eval_linear_apply, mul_div_assoc] at this
  exact this

include ht in
theorem exists_scaled_nu_coordinate_row (m : Fin (n + 1)) : ∃ t : Y.chart2 b, t ∉ q.asIdeal ∧
    ∃ r : Fin D.R → Y.chart2 b, ∀ m', ∑ i, (r i : K) * v.repr (normalizedNu D b i) m' =
      if m = m' then (t : K) else 0 := by
  obtain ⟨t, hTNotMem2, htv⟩ := ht m
  rw [operators_eq_span_normalized_nu D b] at htv
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun (Y.chart2 b)).mp htv
  refine ⟨t, hTNotMem2, r, fun m' => ?_⟩
  have := congrArg (fun w => v.repr w m') hr
  simp only [map_sum, Subalgebra.smul_def, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.smul_apply, smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply] at this
  rw [this, mul_ite, mul_one, mul_zero]

include hreg in
theorem exists_common_omega_denominator : ∃ t : Y.chart2 b, t ∉ q.asIdeal ∧ ∀ m, ∃ r : Fin D.P → Y.chart2 b,
    ∀ m', ∑ c, (r c : K) * normalizedOmega D b c (v m') = if m' = m then (t : K) else 0 := by
  classical
  have hP := fun i m => normalized_nu_repr_mem_local_ring D b hreg i m
  choose s hsq hsP using hP
  let t : Y.chart2 b := ∏ i, ∏ m, s i m
  have hTNotMem2 : t ∉ q.asIdeal := by
    intro h
    obtain ⟨i, -, hi⟩ := Ideal.IsPrime.prod_mem_iff.mp h
    obtain ⟨m, -, hm⟩ := Ideal.IsPrime.prod_mem_iff.mp hi
    exact hsq i m hm
  have htP : ∀ i m, (t : K) * v.repr (normalizedNu D b i) m ∈ Y.chart2 b := by
    intro i m
    obtain ⟨c, hc⟩ : s i m ∣ t :=
      (Finset.dvd_prod_of_mem (fun m => s i m) (Finset.mem_univ m)).trans
        (Finset.dvd_prod_of_mem (fun i => ∏ m, s i m) (Finset.mem_univ i))
    rw [hc, Subalgebra.coe_mul, mul_comm (s i m : K), mul_assoc]
    exact mul_mem c.2 (hsP i m)
  refine ⟨t, hTNotMem2, fun m => ?_⟩
  have hEvalEq6 : (t : K) • v.coord m ∈ dualLatticeAt Y₀ Y g d b₀ b := by
    rw [mem_log_forms_iff2]
    intro w hw
    rw [operators_eq_span_normalized_nu D b] at hw
    obtain ⟨r, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (Y.chart2 b)).mp hw
    simp only [LinearMap.smul_apply, map_sum, Subalgebra.smul_def, map_smul,
      Module.Basis.coord_apply, smul_eq_mul]
    exact sum_mem fun i _ => mul_mem (r i).2 (htP i m)
  rw [forms_eq_span_normalized_omega D b] at hEvalEq6
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun (Y.chart2 b)).mp hEvalEq6
  refine ⟨r, fun m' => ?_⟩
  have := congrArg (fun f : Module.Dual K (TwistedDerivation k K) => f (v m')) hr
  simp only [LinearMap.sum_apply, Subalgebra.smul_def, LinearMap.smul_apply,
    smul_eq_mul, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply] at this
  rw [this, mul_ite, mul_one, mul_zero]

end Regular

end ArithmeticCore.Hyperbolic2.Log2.LinearEvaluation
