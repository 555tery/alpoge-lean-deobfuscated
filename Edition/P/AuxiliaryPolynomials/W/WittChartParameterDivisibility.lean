/- Reading edition
Constructs an injective exponent lift and a compatible chart substitution to deduce
divisibility by a parameter power from a chart order bound when p does not divide e.
-/

import P.AuxiliaryPolynomials.W.WittPolynomialCertificateChainPart2

open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials

noncomputable section
namespace ArithmeticCore.AuxiliaryPolynomials
namespace LangSupport

section Lift
variable (p m : ℕ)

def auxCoord : CoordIndex (constantDepth 3 (m + 1)) := ⟨(2, 0), Nat.succ_pos m⟩

def liftWeight (l : Fin 3) (v : CoordIndex (constantDepth 3 (m + 1))) : ℕ :=
  if v.1.1 = l ∧ v.1.2 ≠ 0 then p ^ v.1.2 else 0

def lift : WittMultiIndex (constantDepth 3 (m + 1)) →+ WittMultiIndex (constantDepth 3 (m + 1)) :=
  AddMonoidHom.id _ + (Finsupp.singleAddHom (parameterCoord m)).comp (Finsupp.weight (liftWeight p m 1)) +
    (Finsupp.singleAddHom (auxCoord m)).comp (Finsupp.weight (liftWeight p m 2))

theorem lift_apply (a : WittMultiIndex (constantDepth 3 (m + 1))) :
    lift p m a = a + Finsupp.single (parameterCoord m) (Finsupp.weight (liftWeight p m 1) a) +
      Finsupp.single (auxCoord m) (Finsupp.weight (liftWeight p m 2) a) := rfl

theorem liftWeight_parameterCoord (l : Fin 3) : liftWeight p m l (parameterCoord m) = 0 := by simp [liftWeight, parameterCoord]

theorem liftWeight_auxCoord (l : Fin 3) : liftWeight p m l (auxCoord m) = 0 := by simp [liftWeight, auxCoord]

theorem parameterCoord_ne_auxCoord : parameterCoord m ≠ auxCoord m := by
  intro h
  have := congrArg (fun v : CoordIndex (constantDepth 3 (m + 1)) => v.1.1) h
  simp [parameterCoord, auxCoord] at this

theorem weight_lift (l : Fin 3) (a : WittMultiIndex (constantDepth 3 (m + 1))) :
    Finsupp.weight (liftWeight p m l) (lift p m a) = Finsupp.weight (liftWeight p m l) a := by
  simp [lift_apply, Finsupp.weight_single, liftWeight_parameterCoord, liftWeight_auxCoord]

theorem lift_injective2 : Function.Injective (lift p m) := by
  refine Function.LeftInverse.injective (g := fun b => b - Finsupp.single (auxCoord m)
    (Finsupp.weight (liftWeight p m 2) b) - Finsupp.single (parameterCoord m) (Finsupp.weight (liftWeight p m 1) b)) ?_
  intro a
  simp only [weight_lift]
  rw [lift_apply, add_tsub_cancel_right, add_tsub_cancel_right]

variable (K : Type) [Field K]

def liftHom : CoordPolynomial K (constantDepth 3 (m + 1)) →ₐ[K] CoordPolynomial K (constantDepth 3 (m + 1)) :=
  AddMonoidAlgebra.mapDomainAlgHom K K (lift p m)

theorem liftHom_monomial (a : WittMultiIndex (constantDepth 3 (m + 1))) (c : K) :
    liftHom p m K (monomial a c) = monomial (lift p m a) c := by
  simp [MvPolynomial, liftHom, monomial]

theorem coeff_liftHom_lift (F : CoordPolynomial K (constantDepth 3 (m + 1))) (a : WittMultiIndex (constantDepth 3 (m + 1))) :
    (liftHom p m K F).coeff (lift p m a) = F.coeff a := by
  classical
  induction F using MvPolynomial.induction_on' with
  | monomial b r =>
    rw [liftHom_monomial, coeff_monomial, coeff_monomial]
    simp only [(lift_injective2 p m).eq_iff]
  | add F G hF hG => simp [hF, hG]

theorem liftHom_X (v : CoordIndex (constantDepth 3 (m + 1))) : liftHom p m K (X v) =
    X v * X (parameterCoord m) ^ liftWeight p m 1 v * X (auxCoord m) ^ liftWeight p m 2 v := by
  rw [X, liftHom_monomial, lift_apply, Finsupp.weight_single, Finsupp.weight_single]
  simp only [smul_eq_mul, one_mul, X_pow_eq_monomial, monomial_mul_monomial, mul_one]

end Lift

section Witt
variable (p m : ℕ) [Fact p.Prime] (K : Type) [Field K]

omit [Fact p.Prime] in
theorem witt_variable_coeff_of_lt {ι : Type} (dep : ι → ℕ) (l : ι) (j : ℕ) :
    (wittVariables p dep K l).coeff j = (if h : j < dep l then X (σ := CoordIndex dep) ⟨(l, j), h⟩ else 0 : CoordPolynomial K dep) := rfl

theorem map_liftHom_wittVar_zero : WittVector.map (liftHom p m K : CoordPolynomial K (constantDepth 3 (m + 1)) →+* CoordPolynomial K (constantDepth 3 (m + 1)))
    (wittVariables p (constantDepth 3 (m + 1)) K 0) = wittVariables p (constantDepth 3 (m + 1)) K 0 := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff, witt_variable_coeff_of_lt]
  by_cases h : j < m + 1
  · simp only [h, dite_true, RingHom.coe_coe]
    erw [liftHom_X]
    simp [liftWeight]
  · simp [h]

theorem map_liftHom_wittVar_one : WittVector.map (liftHom p m K : CoordPolynomial K (constantDepth 3 (m + 1)) →+* CoordPolynomial K (constantDepth 3 (m + 1)))
    (wittVariables p (constantDepth 3 (m + 1)) K 1) =
      WittVector.teichmuller p (X (parameterCoord m)) * WittAuxiliary.oneUnitWitt p (wittVariables p (constantDepth 3 (m + 1)) K 1).coeff := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff, WittAuxiliary.teichmuller_mul_coeff2]
  simp only [witt_variable_coeff_of_lt, WittAuxiliary.oneUnitWitt, WittVector.coeff_mk]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp only [dite_true, Nat.succ_pos, ite_true, RingHom.coe_coe]
    erw [liftHom_X]
    simp [liftWeight, parameterCoord]
  · by_cases h : j < m + 1
    · simp only [h, dite_true, hj.ne', ite_false, RingHom.coe_coe]
      erw [liftHom_X]
      simp [liftWeight, hj.ne', mul_comm]
    · simp [h, hj.ne']

theorem map_liftHom_wittVar_two : WittVector.map (liftHom p m K : CoordPolynomial K (constantDepth 3 (m + 1)) →+* CoordPolynomial K (constantDepth 3 (m + 1)))
    (wittVariables p (constantDepth 3 (m + 1)) K 2) =
      WittVector.teichmuller p (X (auxCoord m)) * WittAuxiliary.oneUnitWitt p (wittVariables p (constantDepth 3 (m + 1)) K 2).coeff := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff, WittAuxiliary.teichmuller_mul_coeff2]
  simp only [witt_variable_coeff_of_lt, WittAuxiliary.oneUnitWitt, WittVector.coeff_mk]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp only [dite_true, Nat.succ_pos, ite_true, RingHom.coe_coe]
    erw [liftHom_X]
    simp [liftWeight, auxCoord]
  · by_cases h : j < m + 1
    · simp only [h, dite_true, hj.ne', ite_false, RingHom.coe_coe]
      erw [liftHom_X]
      simp [liftWeight, hj.ne', mul_comm]
    · simp [h, hj.ne']

end Witt

section Locus
variable (p m : ℕ) [Fact p.Prime] (K : Type) [Field K]

def unitProduct (f : ℕ) : WittVector p (CoordPolynomial K (constantDepth 3 (m + 1))) :=
  WittAuxiliary.oneUnitWitt p (wittVariables p (constantDepth 3 (m + 1)) K 1).coeff * WittAuxiliary.oneUnitWitt p (wittVariables p (constantDepth 3 (m + 1)) K 2).coeff ^ f

def chartSubst (e f : ℕ) (v : CoordIndex (constantDepth 2 (m + 1))) : CoordPolynomial K (constantDepth 3 (m + 1)) :=
  if v.1.1 = 0 then (if v.1.2 = 0 then X (parameterCoord m) ^ e * X (auxCoord m) else (unitProduct p m K f).coeff v.1.2)
  else X ⟨(0, v.1.2), v.2⟩

theorem unitProduct_coeff_zero (f : ℕ) : (unitProduct p m K f).coeff 0 = 1 := by
  simp [unitProduct, WittVector.mul_coeff_zero, WittAuxiliary.WittChartRepresentation.pow_coeff_zero2, WittAuxiliary.oneUnitWitt]

theorem truncate_chartSubst_eq (e f : ℕ) :
    WittVector.truncate (m + 1) (WittAuxiliary.oneUnitWitt p fun i =>
      aeval (chartSubst p m K e f) ((wittVariables p (constantDepth 2 (m + 1)) K 0).coeff i)) =
      WittVector.truncate (m + 1) (unitProduct p m K f) := by
  refine WittAuxiliary.truncate_eq_iff_coeff.2 fun i hi => ?_
  rcases Nat.eq_zero_or_pos i with rfl | hiBound3
  · simp [WittAuxiliary.oneUnitWitt, unitProduct_coeff_zero]
  · have hiLt : i < m + 1 := by omega
    simp only [WittAuxiliary.oneUnitWitt, WittVector.coeff_mk, hiBound3.ne', ite_false, witt_variable_coeff_of_lt, hiLt, dite_true]
    erw [aeval_X]
    simp [chartSubst, hiBound3.ne']

theorem truncate_teichmuller_pow_mul [CharP K p] (e f : ℕ) (hef : e * f % p ^ m = 1 % p ^ m) :
    WittVector.truncate (m + 1) ((WittVector.teichmuller p (X (parameterCoord m)) *
      WittAuxiliary.oneUnitWitt p (wittVariables p (constantDepth 3 (m + 1)) K 1).coeff) ^ e * (WittVector.teichmuller p (X (auxCoord m)) *
        WittAuxiliary.oneUnitWitt p (wittVariables p (constantDepth 3 (m + 1)) K 2).coeff)) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p (X (parameterCoord m) ^ e * X (auxCoord m)) *
        unitProduct p m K f ^ e) := by
  set a := WittVector.truncate (m + 1) (WittVector.teichmuller p (X (parameterCoord m) : CoordPolynomial K (constantDepth 3 (m + 1))))
  set b := WittVector.truncate (m + 1) (WittVector.teichmuller p (X (auxCoord m) : CoordPolynomial K (constantDepth 3 (m + 1))))
  set c := WittVector.truncate (m + 1) (WittAuxiliary.oneUnitWitt p (wittVariables p (constantDepth 3 (m + 1)) K 1).coeff)
  set d := WittVector.truncate (m + 1) (WittAuxiliary.oneUnitWitt p (wittVariables p (constantDepth 3 (m + 1)) K 2).coeff)
  have h1 : (WittAuxiliary.oneUnitWitt p (wittVariables p (constantDepth 3 (m + 1)) K 2).coeff).coeff 0 = 1 := by simp [WittAuxiliary.oneUnitWitt]
  have h2 : d ^ (e * f) = d := by
    simp only [d, ← map_pow]
    rw [WittAuxiliary.WittChartRepresentation.truncate_pow_eq_pow_mod h1, hef, ← WittAuxiliary.WittChartRepresentation.truncate_pow_eq_pow_mod h1 1, pow_one]
  calc _ = a ^ e * b * c ^ e * d := by simp only [a, b, c, d, map_mul, map_pow]; ring
    _ = a ^ e * b * c ^ e * d ^ (e * f) := by rw [h2]
    _ = _ := by simp only [a, b, c, d, unitProduct, map_mul, map_pow]; ring

theorem liftHom_comp_eval [CharP K p] (e f : ℕ) (hef : e * f % p ^ m = 1 % p ^ m) :
    (liftHom p m K).comp (ev K _ (wittSubstFamily p K m e)) =
      (aeval (chartSubst p m K e f)).comp (chart2 p K m e) := by
  apply MvPolynomial.algHom_ext
  intro v
  simp only [AlgHom.comp_apply, ev, chart2, wittSubstFamily, aeval_X]
  obtain ⟨⟨l, j⟩, hj⟩ := v
  have hjm : j < m + 1 := hj
  fin_cases l
  · simp only [Fin.zero_eta, Matrix.cons_val_zero]
    have e1 := WittVector.map_coeff (liftHom p m K : CoordPolynomial K (constantDepth 3 (m + 1)) →+* CoordPolynomial K (constantDepth 3 (m + 1)))
      (wittVariables p (constantDepth 3 (m + 1)) K 1 ^ e * wittVariables p (constantDepth 3 (m + 1)) K 2) j
    have e2 := WittVector.map_coeff ((aeval (chartSubst p m K e f) : CoordPolynomial K (constantDepth 2 (m + 1)) →ₐ[K] CoordPolynomial K (constantDepth 3 (m + 1))) :
      CoordPolynomial K (constantDepth 2 (m + 1)) →+* CoordPolynomial K (constantDepth 3 (m + 1)))
      (WittVector.teichmuller p ((wittVariables p (constantDepth 2 (m + 1)) K 0).coeff 0) *
        WittAuxiliary.oneUnitWitt p (wittVariables p (constantDepth 2 (m + 1)) K 0).coeff ^ e) j
    have h0 : aeval (chartSubst p m K e f) ((wittVariables p (constantDepth 2 (m + 1)) K 0).coeff 0) = X (parameterCoord m) ^ e * X (auxCoord m) := by
      rw [witt_variable_coeff_of_lt]
      simp only [show 0 < constantDepth 2 (m + 1) 0 from Nat.succ_pos m, dite_true]
      erw [aeval_X]
      simp [chartSubst]
    simp only [RingHom.coe_coe] at e1 e2
    rw [← e1, ← e2, map_mul, map_pow, map_liftHom_wittVar_one, map_liftHom_wittVar_two, map_mul, map_pow, WittVector.map_teichmuller,
      WittAuxiliary.map_oneUnitWitt]
    refine WittAuxiliary.truncate_eq_iff_coeff.1 ?_ j (Nat.lt_succ_iff.mp hjm)
    rw [truncate_teichmuller_pow_mul p m K e f hef]
    simp only [RingHom.coe_coe, h0]
    simp only [map_mul, map_pow, truncate_chartSubst_eq]
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, witt_variable_coeff_of_lt]
    simp only [show j < constantDepth 3 (m + 1) 0 from hjm, dite_true]
    erw [liftHom_X, aeval_X]
    simp [liftWeight, chartSubst]

end Locus

section Weight
variable (p m : ℕ) [Fact p.Prime] (K : Type) [Field K]

omit [Fact p.Prime] in
theorem weight_sub_single {σ : Type} [Fintype σ] [DecidableEq σ] (w : σ → ℕ) (v0 : σ) (c : ℤ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => (w v : ℤ) - if v = v0 then c else 0) a = (Finsupp.weight w a : ℤ) - a v0 * c := by
  rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp),
    Finsupp.sum_fintype _ _ (by simp)]
  simp [mul_sub, Finset.sum_sub_distrib, Nat.cast_sum]

def paramWeight : CoordIndex (constantDepth 3 (m + 1)) → ℤ := fun v => (liftWeight p m 1 v : ℤ) - if v = parameterCoord m then 1 else 0

omit [Fact p.Prime] in
theorem paramWeight_apply (v : CoordIndex (constantDepth 3 (m + 1))) :
    paramWeight p m v = if v.1.1 = 1 then (if v.1.2 = 0 then -1 else (p : ℤ) ^ v.1.2) else 0 := by
  have key : v = parameterCoord m ↔ v.1.1 = 1 ∧ v.1.2 = 0 :=
    ⟨fun h => by subst h; exact ⟨rfl, rfl⟩, fun h => Subtype.ext (Prod.ext h.1 h.2)⟩
  simp only [paramWeight, liftWeight, key]
  split_ifs <;> simp_all

omit [Fact p.Prime] in
theorem weight_paramWeight_lift (a : WittMultiIndex (constantDepth 3 (m + 1))) :
    Finsupp.weight (paramWeight p m) (lift p m a) = -(a (parameterCoord m) : ℤ) := by
  unfold paramWeight
  rw [weight_sub_single, weight_lift, lift_apply]
  simp [(parameterCoord_ne_auxCoord m).symm]

def leadCoord : CoordIndex (constantDepth 2 (m + 1)) := ⟨(0, 0), Nat.succ_pos m⟩

def chartWeight (e : ℕ) : CoordIndex (constantDepth 2 (m + 1)) → ℤ := fun v =>
  ((if v.1.1 = 0 then p ^ v.1.2 else 0 : ℕ) : ℤ) - if v = leadCoord m then (e + 1 : ℤ) else 0

omit [Fact p.Prime] in
theorem chartWeight_apply (e : ℕ) (v : CoordIndex (constantDepth 2 (m + 1))) :
    chartWeight p m e v = if v.1.1 = 0 then (if v.1.2 = 0 then -(e : ℤ) else (p : ℤ) ^ v.1.2) else 0 := by
  have key : v = leadCoord m ↔ v.1.1 = 0 ∧ v.1.2 = 0 :=
    ⟨fun h => by subst h; exact ⟨rfl, rfl⟩, fun h => Subtype.ext (Prod.ext h.1 h.2)⟩
  simp only [chartWeight, key]
  split_ifs <;> simp_all

omit [Fact p.Prime] in
theorem weight_chartWeight (e : ℕ) (a : WittMultiIndex (constantDepth 2 (m + 1))) :
    Finsupp.weight (chartWeight p m e) a = (slotDegree p a 0 : ℤ) - a (leadCoord m) * (e + 1) := by
  unfold chartWeight
  rw [weight_sub_single]
  rfl

theorem unitProduct_degree_bound (f : ℕ) : WittAuxiliary.HasWittDegreeBound (WittAuxiliary.weightFiltration2 K (paramWeight p m)) 1 m (unitProduct p m K f) := by
  have hA : WittAuxiliary.HasWittDegreeBound (WittAuxiliary.weightFiltration2 K (paramWeight p m)) 1 m (WittAuxiliary.oneUnitWitt p (wittVariables p (constantDepth 3 (m + 1)) K 1).coeff) := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp only [WittAuxiliary.oneUnitWitt, WittVector.coeff_mk, ite_true]
      exact WittAuxiliary.weightFiltration_monotone _ (by norm_num) (WittAuxiliary.weightFiltration2 K (paramWeight p m)).one
    · have hjm : j < m + 1 := by omega
      simp only [WittAuxiliary.oneUnitWitt, WittVector.coeff_mk, hj0.ne', ite_false, witt_variable_coeff_of_lt,
        show j < constantDepth 3 (m + 1) 1 from hjm, dite_true]
      convert WittAuxiliary.X_mem_weightFiltration (R := K) (paramWeight p m) (⟨(1, j), hjm⟩ : CoordIndex (constantDepth 3 (m + 1))) using 2
      rw [paramWeight_apply p m ⟨(1,        j), hjm⟩]
      simp [hj0.ne']
  have hB : WittAuxiliary.HasWittDegreeBound (WittAuxiliary.weightFiltration2 K (paramWeight p m)) 0 m (WittAuxiliary.oneUnitWitt p (wittVariables p (constantDepth 3 (m + 1)) K 2).coeff) := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simpa [WittAuxiliary.oneUnitWitt] using (WittAuxiliary.weightFiltration2 K (paramWeight p m)).one
    · have hjm : j < m + 1 := by omega
      simp only [WittAuxiliary.oneUnitWitt, WittVector.coeff_mk, hj0.ne', ite_false, witt_variable_coeff_of_lt,
        show j < constantDepth 3 (m + 1) 2 from hjm, dite_true]
      convert WittAuxiliary.X_mem_weightFiltration (R := K) (paramWeight p m) (⟨(2, j), hjm⟩ : CoordIndex (constantDepth 3 (m + 1))) using 2
      rw [paramWeight_apply p m ⟨(2,        j), hjm⟩]
      simp
  exact (hA.mul (hB.pow f)).of_eq2 (by ring)

theorem chartSubst_mem_filtration (e f : ℕ) (v : CoordIndex (constantDepth 2 (m + 1))) :
    chartSubst p m K e f v ∈ (WittAuxiliary.weightFiltration2 K (paramWeight p m)).F (chartWeight p m e v) := by
  rw [chartWeight_apply]
  by_cases h0 : v.1.1 = 0
  · by_cases hj : v.1.2 = 0
    · have h := (WittAuxiliary.weightFiltration2 K (paramWeight p m)).mul
        (WittAuxiliary.Filtration2.pow _ (WittAuxiliary.X_mem_weightFiltration (R := K) (paramWeight p m) (parameterCoord m)) e)
        (WittAuxiliary.X_mem_weightFiltration (R := K) (paramWeight p m) (auxCoord m))
      convert h using 2
      · rw [paramWeight_apply p m (parameterCoord m), paramWeight_apply p m (auxCoord m)]
        simp [h0, hj, parameterCoord, auxCoord]
      · simp [chartSubst, h0, hj]
    · convert unitProduct_degree_bound p m K f v.1.2 (Nat.lt_succ_iff.mp v.2) using 2
      · simp [h0, hj]
      · simp [chartSubst, h0, hj]
  · convert WittAuxiliary.X_mem_weightFiltration (R := K) (paramWeight p m) (⟨(0, v.1.2), v.2⟩ : CoordIndex (constantDepth 3 (m + 1))) using 2
    · rw [paramWeight_apply p m ⟨(0, v.1.2), v.2⟩]
      simp [h0]
    · simp [chartSubst, h0]

theorem chart_eval_mem_filtration (e f g : ℕ) (Q : CoordPolynomial K (constantDepth 2 (m + 1))) (hQ : chartOrderBound p K m e g Q) :
    aeval (chartSubst p m K e f) (chart2 p K m e Q) ∈ (WittAuxiliary.weightFiltration2 K (paramWeight p m)).F (-(g : ℤ)) := by
  refine WittAuxiliary.Filtration2.aeval_mem_of_weight_le _ (WittAuxiliary.weightFiltration_monotone _) (fun c => ?_) (chartWeight p m e) _ _ _
    (fun v _ => chartSubst_mem_filtration p m K e f v) (fun a ha => ?_)
  · simpa [MvPolynomial.algebraMap_eq] using WittAuxiliary.C_mem_weightFiltration (R := K) (paramWeight p m) c
  · have h := hQ a ha
    rw [weight_chartWeight]
    change g + slotDegree p a 0 ≤ (e + 1) * a (leadCoord m) at h
    zify at h
    linarith

end Weight

end LangSupport

open LangSupport in
theorem supportToDivisibility : chartOrderDivisibility := by
  intro p _ K _ _ m e g Q hpe hQ
  have hp : p.Prime := Fact.out
  have hcop : Nat.Coprime e (p ^ m) :=
    Nat.Coprime.pow_right m ((Nat.Prime.coprime_iff_not_dvd hp).2 hpe).symm
  have : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hef : e * ((e : ZMod (p ^ m))⁻¹).val % p ^ m = 1 % p ^ m := by
    rw [← ZMod.natCast_eq_natCast_iff']
    push_cast
    rw [ZMod.natCast_zmod_val]
    exact ZMod.coe_mul_inv_eq_one e hcop
  set F := ev K _ (wittSubstFamily p K m e) Q with hF
  have hmem : liftHom p m K F ∈ (WittAuxiliary.weightFiltration2 K (paramWeight p m)).F (-(g : ℤ)) := by
    have h := AlgHom.congr_fun (liftHom_comp_eval p m K e _ hef) Q
    simp only [AlgHom.comp_apply] at h
    rw [h]
    exact chart_eval_mem_filtration p m K e _ g Q hQ
  have hgLe : ∀ a ∈ F.support, g ≤ a (parameterCoord m) := by
    intro a ha
    have h1 : lift p m a ∈ (liftHom p m K F).support := by
      rw [mem_support_iff, coeff_liftHom_lift]
      exact mem_support_iff.1 ha
    have h2 := (WittAuxiliary.mem_weightFiltration_iff.1 hmem) _ h1
    rw [weight_paramWeight_lift] at h2
    omega
  rw [as_sum F]
  refine Finset.dvd_sum fun a ha => ⟨monomial (a - Finsupp.single (parameterCoord m) g) (F.coeff a), ?_⟩
  rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul,
    add_tsub_cancel_of_le (Finsupp.single_le_iff.2 (hgLe a ha))]

end ArithmeticCore.AuxiliaryPolynomials
