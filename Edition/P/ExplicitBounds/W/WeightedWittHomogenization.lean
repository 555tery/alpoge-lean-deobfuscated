/- Reading edition
Constructs a homogenization of exact weight nk for truncated Witt polynomials of weight at
most k, proves its evaluation formula and shows it preserves nonvanishing.
-/

import P.ExplicitBounds.W.WittWeightsAndTruncatedTaylorOperators
import P.CoordinateModels.W.WittTaylorOperatorsAndTranslation
import P.CoordinateModels.W.WittAdditionPullbackVariables
import Q.AdditionalResults.S.ShiftedTeichmullerExpansions

open scoped BigOperators
noncomputable section

namespace ArithBounds.WittRegularity

open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

section Grading

variable (p : ℕ) (K : Type) [Field K]

private def varPWeight {ι : Type} (dep : ι → ℕ) (v : CoordIndex dep) : ℤ := (p : ℤ) ^ v.1.2

private def weightedHomogeneousFiltration2 {ι : Type} (dep : ι → ℕ) : WittAuxiliary.Filtration2 (CoordPolynomial K dep) where
  F γ := (weightedHomogeneousSubmodule K (varPWeight p dep) γ).toAddSubgroup
  one := isWeightedHomogeneous_one K _
  mul ha hb := IsWeightedHomogeneous.mul ha hb

private theorem coordinate_weight_eq_perturbation {ι : Type} {dep : ι → ℕ} (a : WittMultiIndex dep) :
    Finsupp.weight (varPWeight p dep) a = (natIndexWeight p a : ℤ) := by
  simp [natIndexWeight, Finsupp.weight_apply, Finsupp.sum, varPWeight]

private theorem witt_variables_degree_bound3 {ι : Type} (dep : ι → ℕ) (l : ι) (m : ℕ) :
    WittAuxiliary.HasWittDegreeBound (weightedHomogeneousFiltration2 p K dep) 1 m (wittVariables p dep K l) := fun j _ => by
  by_cases h : j < dep l
  · rw [AdditionPullback.wittVariables_coeff h, one_mul]
    exact isWeightedHomogeneous_X K _ _
  · have h0 : (wittVariables p dep K l).coeff j = 0 := by simp [wittVariables, WittVector.coeff_mk, h]
    rw [h0]; exact zero_mem _

end Grading

section HeightEstimates11

variable {S : Type} [CommRing S]

private theorem pow_mem_filtration3 (Φ : WittAuxiliary.Filtration2 S) {x : S} {γ : ℤ} (hx : x ∈ Φ.F γ) (e : ℕ) :
    x ^ e ∈ Φ.F (e * γ) := by
  induction e with
  | zero => simpa using Φ.one
  | succ e ih => simpa [pow_succ, add_mul] using Φ.mul ih hx

private theorem prod_pow_mem_filtration2 (Φ : WittAuxiliary.Filtration2 S) {σ : Type*} (s : Finset σ) (f : σ → S)
    (e : σ → ℕ) (γ : σ → ℤ) (h : ∀ i ∈ s, f i ∈ Φ.F (γ i)) :
    ∏ i ∈ s, f i ^ e i ∈ Φ.F (∑ i ∈ s, (e i : ℤ) * γ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Φ.one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact Φ.mul (pow_mem_filtration3 Φ (h i (Finset.mem_insert_self _ _)) _)
      (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

end HeightEstimates11

section Auxiliary21

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K]

omit [Fact p.Prime] in
private theorem ev_monomial_mem_filtration {κ : Type} {dep : κ → ℕ} {S : Type} [CommRing S] [Algebra K S]
    (Φ : WittAuxiliary.Filtration2 S) {γ : ℤ} (z : CoordinateFamily p κ S) (hz : ∀ l j, (z l).coeff j ∈ Φ.F (γ * (p : ℤ) ^ j))
    (a : WittMultiIndex dep) : ev K dep z (monomial a 1) ∈ Φ.F (γ * natIndexWeight p a) := by
  have e : γ * (natIndexWeight p a : ℤ) = ∑ v ∈ a.support, (a v : ℤ) * (γ * (p : ℤ) ^ v.1.2) := by
    simp only [natIndexWeight, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.mul_sum,
      smul_eq_mul, Nat.cast_mul, Nat.cast_pow]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e]
  change aeval (fun v : CoordIndex dep => (z v.1.1).coeff v.1.2) (monomial a 1) ∈ _
  rw [aeval_monomial, map_one, one_mul]
  exact prod_pow_mem_filtration2 Φ a.support _ a _ fun v _ => hz _ _

private theorem eval_teichmuller_mul_monomial2 {ι : Type} {dep : ι → ℕ} {S : Type} [CommRing S]
    [Algebra K S] (c : S) (y : CoordinateFamily p ι S) (a : WittMultiIndex dep) :
    ev K dep (fun l => WittVector.teichmuller p c * y l) (monomial a 1) =
      c ^ natIndexWeight p a * ev K dep y (monomial a 1) := by
  simp only [ev, aeval_monomial, map_one, one_mul, WittAuxiliary.teichmuller_mul_coeff2, mul_pow, Finsupp.prod,
    Finset.prod_mul_distrib]
  congr 1
  rw [natIndexWeight, Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun v _ => by rw [← pow_mul, smul_eq_mul, mul_comm]

variable {n : ℕ}

private theorem exact_weight_of_weighted_homogeneous {ι : Type} {P : Construction6.TruncWittPoly K n ι} {W : ℕ}
    (hP : P ∈ (weightedHomogeneousFiltration2 p K fun _ : ι => n).F (W : ℤ)) :
    P ∈ exactWeight p _ K 1 ((W : ℝ) * ((p : ℝ) / (p : ℝ) ^ n)) := by
  change P ∈ restrictSupport K _
  rw [mem_restrictSupport_iff]
  intro a ha
  have hw : Finsupp.weight (varPWeight p _) a = (W : ℤ) := hP (mem_support_iff.1 ha)
  rw [coordinate_weight_eq_perturbation] at hw
  change indexWeight p 1 a = _
  rw [index_weight_eq_nat_weight_mul_scale, show natIndexWeight p a = W by exact_mod_cast hw]

end Auxiliary21

section Clear

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)

omit [CharP K p] in
private theorem homogenize_witt_weighted_homogeneous {ζ : Type} (k : ℕ) (R : Construction6.TruncWittPoly K n
    ζ) (hn : 0 < n)
    (hR : R ∈ weightAtMost p _ K 1 k) : homogenizeWittPoly p K n k R ∈
      (weightedHomogeneousFiltration2 p K fun _ : Option ζ => n).F ((n * (p ^ (n - 1) * k) : ℕ) : ℤ) := by
  have hR' : ∀ a ∈ R.support, indexWeight p 1 a ≤ k := fun a ha =>
    (mem_restrictSupport_iff K).1 (show R ∈ restrictSupport K {a | indexWeight p 1 a ≤ (k : ℝ)} from hR) ha
  set Φ := weightedHomogeneousFiltration2 p K fun _ : Option ζ => n
  set u := wittVariables p (fun _ : Option ζ => n) K
  have hz : ∀ (w : ζ) (j : ℕ), (u (some w) * teichmullerGeometricFactor n (u none)).coeff j ∈
      Φ.F ((n : ℤ) * (p : ℤ) ^ j) := fun w j => by
    simpa using ((witt_variables_degree_bound3 p K _ (some w) j).mul (geometric_factor_witt_degree_bound n
        (witt_variables_degree_bound3 p K _ none j))) j
      le_rfl
  have h0 : (u none).coeff 0 ∈ Φ.F 1 := by simpa using witt_variables_degree_bound3 p K _ none 0 0 le_rfl
  refine AddSubgroup.sum_mem _ fun a ha => Submodule.smul_mem (weightedHomogeneousSubmodule K _ _)
    _ ?_
  have hL := nat_weight_le_of_index_weight_le hn (hR' a ha)
  have h := Φ.mul (pow_mem_filtration3 Φ h0 (n * (p ^ (n - 1) * k - natIndexWeight p a)))
    (ev_monomial_mem_filtration p K Φ (fun w => u (some w) * teichmullerGeometricFactor n (u none)) hz a)
  have e : ((n * (p ^ (n - 1) * k - natIndexWeight p a) : ℕ) : ℤ) * 1 + n * (natIndexWeight p a : ℤ) =
      ((n * (p ^ (n - 1) * k) : ℕ) : ℤ) := by
    rw [mul_one, ← Nat.cast_mul, ← Nat.cast_add, ← Nat.mul_add, Nat.sub_add_cancel hL]
  rwa [e] at h

omit [CharP K p] in
private theorem eval_homogenize_witt_poly {ζ : Type} (k : ℕ) (R : Construction6.TruncWittPoly K n ζ) (hn : 0 <
    n)
    (hR : R ∈ weightAtMost p _ K 1 k) (S : Type) [CommRing S] [CharP S p] [Algebra K S]
    (x : CoordinateFamily p (Option ζ) S) (y : CoordinateFamily p ζ S) (hxy : ∀ w, x (some w) = x none * y w) :
    ev K _ x (homogenizeWittPoly p K n k R) =
      ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y R := by
  have hR' : ∀ a ∈ R.support, indexWeight p 1 a ≤ k := fun a ha =>
    (mem_restrictSupport_iff K).1 (show R ∈ restrictSupport K {a | indexWeight p 1 a ≤ (k : ℝ)} from hR) ha
  let φ : Construction6.TruncWittPoly K n (Option ζ) →+* S := ev K (fun _ : Option ζ => n) x
  have hu : ∀ l, WittVector.truncate n (WittVector.map φ (wittVariables p (fun _ : Option ζ => n) K l)) =
      WittVector.truncate n (x l) :=
    fun l => truncate_map_ev_genericWitt (K := K) (dep := fun _ : Option ζ => n) x l
  have hEvalCoeffZeroNone : ev K _ x ((wittVariables p (fun _ : Option ζ => n) K none).coeff 0) = (x none).coeff 0 := by
    simpa [φ] using AdditionPullback.truncate_eq_iff_coeff.1 (hu none) 0 hn
  have hz : ∀ w, WittVector.truncate n (CoordinateFamily.map φ
      (fun w => wittVariables p (fun _ : Option ζ => n) K (some w) *
        teichmullerGeometricFactor n (wittVariables p (fun _ : Option ζ => n) K none)) w) =
        WittVector.truncate n (WittVector.teichmuller p ((x none).coeff 0 ^ n) * y w) := by
    intro w
    change WittVector.truncate n (WittVector.map _ (_ * _)) = _
    rw [map_mul, map_teichmuller_geometric_factor, map_mul, hu, truncate_geometric_factor_congr hn n (hu none),
      ← map_mul, hxy, show x none * y w * teichmullerGeometricFactor n (x none) =
        y w * (x none * teichmullerGeometricFactor n (x none)) by ring, map_mul,
      truncate_mul_geometric_factor, ← map_mul, ← map_pow, mul_comm]
  rw [homogenizeWittPoly, map_sum]
  conv_rhs => rw [R.as_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have e : n * (p ^ (n - 1) * k - natIndexWeight p a) + n * natIndexWeight p a =
      p ^ (n - 1) * (n * k) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (nat_weight_le_of_index_weight_le hn (hR' a ha))]; ring
  rw [map_smul, map_mul, map_pow, hEvalCoeffZeroNone, ev_map_eq, ev_eq_of_truncate_eq hz, eval_teichmuller_mul_monomial2, ← pow_mul,
    ← mul_assoc, ← pow_add, e, pow_mul, show monomial a (R.coeff a) =
      R.coeff a • monomial a (1 : K) by rw [smul_monomial, smul_eq_mul, mul_one], map_smul,
    mul_smul_comm]

private theorem homogenize_witt_poly_ne_zero {ζ : Type} (k : ℕ) (R : Construction6.TruncWittPoly K n ζ) (hn :
    0 < n)
    (hR : R ∈ weightAtMost p _ K 1 k) (h0 : R ≠ 0) : homogenizeWittPoly p K n k R ≠ 0 := by
  intro hc
  set F := FractionRing (Construction6.TruncWittPoly K n ζ)
  let : Algebra K F := ((algebraMap (Construction6.TruncWittPoly K n ζ) F).comp (algebraMap K
      (Construction6.TruncWittPoly K n ζ))).toAlgebra
  have : CharP F p := charP_of_injective_algebraMap (algebraMap K F).injective p
  let φ : Construction6.TruncWittPoly K n ζ →ₐ[K] F := { algebraMap (Construction6.TruncWittPoly K n ζ) F with
      commutes' := fun _ => rfl }
  have h := eval_homogenize_witt_poly p K n k R hn hR F
    (fun o => o.elim 1 (CoordinateFamily.map (φ : Construction6.TruncWittPoly K n ζ →+* F) (wittVariables p _ K)))
    (CoordinateFamily.map (φ : Construction6.TruncWittPoly K n ζ →+* F) (wittVariables p _ K)) fun w => (one_mul _).symm
  rw [hc, map_zero, ← ev_map_eq, ev_witt_variables] at h
  simp only [Option.elim, WittVector.one_coeff_zero, one_pow, one_mul] at h
  exact h0 (IsFractionRing.injective (Construction6.TruncWittPoly K n ζ) F
      (by rw [map_zero]; exact h.symm))

end Clear

theorem clear (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) :
    Construction6.homogenizationExists p K n := by
  intro ζ _ k R hn hR
  refine ⟨homogenizeWittPoly p K n k R, ?_, homogenize_witt_poly_ne_zero p K n k R hn hR, ?_⟩
  · have h := exact_weight_of_weighted_homogeneous p K (homogenize_witt_weighted_homogeneous p K n k R hn hR)
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    convert h using 2
    push_cast
    field_simp
    ring
  · intro S _ _ x y _ hxy
    have : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
    exact eval_homogenize_witt_poly p K n k R hn hR S x y hxy

end ArithBounds.WittRegularity
