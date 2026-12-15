/- Reading edition
Uses multiplication matrices to bound traces and characteristic polynomials, then controls
the localization denominator and auxiliary forms to obtain a bounded certificate family.
-/

module
public import P.Arithmetic.L.LocalizedTraceCertificateConstruction
public import P.Arithmetic.R.RingFiltrationsAndPolynomialBounds
public import P.Arithmetic.L.LocalSplittingAndAuxiliaryValueBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.Loc.QuantitativeLocalizedForms
open Polynomial
open LocalizedTraceForms (coeff_weighted_prod_erase_sum eval_divX_inverse_mul coeff_eq_coeff_min_succ eval_derivative_of_map_split
  prod_root_differences_ne_zero map_coeff_zero_ne_zero_of_roots nat_degree_prod_X_sub_C)

section ProdBounds
variable {B : Type} [CommRing B]

open Classical in
def rootValueTrace (m a : B[X]) : B := if hm : m.Monic then (adjoinRootMulMatrix hm a).trace else 0

open Classical in
def rootValueCharpoly (m a : B[X]) : B[X] := if hm : m.Monic then (adjoinRootMulMatrix hm a).charpoly else 0

theorem map_trace_charpoly_of_split {m : B[X]} (hm : m.Monic) (a : B[X]) {R : Type} [CommRing R] [IsDomain R] (χ : B →+* R)
    {ι : Type} [Fintype ι] {ρ : ι → R} (hρ : Function.Injective ρ) (hm' : m.map χ = ∏ i, (X - C (ρ i))) :
    χ (rootValueTrace m a) = ∑ i, a.eval₂ χ (ρ i) ∧ (rootValueCharpoly m a).map χ = ∏ i, (X - C (a.eval₂ χ (ρ i))) := by
  rw [rootValueTrace, rootValueCharpoly, dif_pos hm, dif_pos hm]
  exact map_trace_charpoly_of_split2 hm a χ ρ hρ hm'

theorem coprime_of_charpoly_constant_unit {m : B[X]} (hm : m.Monic) (a : B[X]) {R : Type} [CommRing R] (χ : B →+* R)
    (h : IsUnit (χ ((rootValueCharpoly m a).coeff 0))) : IsCoprime (m.map χ) (a.map χ) := by
  rw [rootValueCharpoly, dif_pos hm] at h
  exact isCoprime_map_of_unit_const_coeff a (dvd_charpoly_comp hm a) χ h

theorem trace_charpoly_size_bounds (Φ : SizeFiltration B) {m a : B[X]} (hm : m.Monic) {b : ℕ} (h₁ : Φ.doubleCoverPoly.F b m) (h₂ : Φ.doubleCoverPoly.F b a) :
    Φ.F (SizeFiltration.powerMatrixInvariantBound b) (rootValueTrace m a) ∧ Φ.doubleCoverPoly.F (SizeFiltration.powerMatrixInvariantBound b) (rootValueCharpoly m a) := by
  rw [rootValueTrace, rootValueCharpoly, dif_pos hm, dif_pos hm]
  exact ⟨Φ.trace_adjoin_root_mul_matrix_mem_filtration hm h₁ h₂, Φ.power_matrix_charpoly_bound hm h₁ h₂⟩

end ProdBounds

section HasCertificate
variable {B η ζ : Type} [CommRing B] [Fintype η] [Fintype ζ] (𝒞 : LocalPolynomialData B η ζ)

def thetaCharpoly (i : ζ) : B[X] := rootValueCharpoly (𝒞.secondaryRate i) (𝒞.θ i)

def thetaDerivativeComp (i : ζ) : B[X] := (derivative (thetaCharpoly 𝒞 i)).comp (𝒞.θ i)

variable (k₂ : ℕ)

def localizationDenominator : B :=
  𝒞.D * 𝒞.vp * 𝒞.β * (rootValueCharpoly 𝒞.W (derivative 𝒞.W)).coeff 0 *
    (∏ i, (rootValueCharpoly (𝒞.secondaryRate i) (derivative (𝒞.secondaryRate i))).coeff 0) *
    (∏ i, (rootValueCharpoly (𝒞.secondaryRate i) (thetaDerivativeComp 𝒞 i)).coeff 0) *
    (∏ i, (rootValueCharpoly (𝒞.secondaryRate i) (𝒞.e' i)).coeff 0) * rootValueTrace 𝒞.W (𝒞.e ^ k₂)

theorem factors_dvd_localization_denominator :
    𝒞.D ∣ localizationDenominator 𝒞 k₂ ∧ 𝒞.vp ∣ localizationDenominator 𝒞 k₂ ∧ 𝒞.β ∣ localizationDenominator 𝒞 k₂ ∧
      (rootValueCharpoly 𝒞.W (derivative 𝒞.W)).coeff 0 ∣ localizationDenominator 𝒞 k₂ ∧
      (∀ i, (rootValueCharpoly (𝒞.secondaryRate i) (derivative (𝒞.secondaryRate i))).coeff 0 ∣ localizationDenominator 𝒞 k₂) ∧
      (∀ i, (rootValueCharpoly (𝒞.secondaryRate i) (thetaDerivativeComp 𝒞 i)).coeff 0 ∣ localizationDenominator 𝒞 k₂) ∧
      (∀ i, (rootValueCharpoly (𝒞.secondaryRate i) (𝒞.e' i)).coeff 0 ∣ localizationDenominator 𝒞 k₂) ∧
      rootValueTrace 𝒞.W (𝒞.e ^ k₂) ∣ localizationDenominator 𝒞 k₂ := by
  unfold localizationDenominator
  refine ⟨?_, ?_, ?_, ?_, fun i => ?_, fun i => ?_, fun i => ?_, dvd_mul_left _ _⟩
  · exact ((((((dvd_mul_right _ _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _
  · exact ((((((dvd_mul_left _ _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _
  · exact (((((dvd_mul_left _ _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _
  · exact ((((dvd_mul_left _ _).mul_right _).mul_right _).mul_right _).mul_right _
  · exact ((((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _).mul_right _).mul_right _).mul_right _
  · exact (((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _).mul_right _).mul_right _
  · exact ((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _).mul_right _

variable {𝒞 k₂} in
theorem units_separable_of_denominator_unit (hW : 𝒞.W.Monic) (hZBound : ∀ i, (𝒞.secondaryRate i).Monic) {R : Type} [CommRing R] (χ : B →+* R)
    (hu : IsUnit (χ (localizationDenominator 𝒞 k₂))) :
    IsUnit (χ 𝒞.D) ∧ IsUnit (χ 𝒞.vp) ∧ (𝒞.W.map χ).Separable ∧ ∀ i, ((𝒞.secondaryRate i).map χ).Separable := by
  obtain ⟨h1, h2, -, h4, h5, -, -, -⟩ := factors_dvd_localization_denominator 𝒞 k₂
  have hd : ∀ x, x ∣ localizationDenominator 𝒞 k₂ → IsUnit (χ x) := fun x hx => isUnit_of_dvd_unit (map_dvd χ hx) hu
  refine ⟨hd _ h1, hd _ h2, ?_, fun i => ?_⟩
  · rw [separable_def, derivative_map]
    exact coprime_of_charpoly_constant_unit hW _ χ (hd _ h4)
  · rw [separable_def, derivative_map]
    exact coprime_of_charpoly_constant_unit (hZBound i) _ χ (hd _ (h5 i))

variable {𝒞 k₂} in
theorem denominator_ne_zero_of_general_pos (hW : 𝒞.W.Monic) (hZBound : ∀ i, (𝒞.secondaryRate i).Monic) {R : Type} [CommRing R] [IsDomain R]
    {χ : B →+* R} {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)]
    (S : 𝒞.SplittingData χ A E) (hg : S.GeneralPosition2 k₂) : χ (localizationDenominator 𝒞 k₂) ≠ 0 := by
  classical
  obtain ⟨hRenameD, hRenameShifted, hInput3, smallWeight, ge, hRest9⟩ := hg
  have h4 : χ ((rootValueCharpoly 𝒞.W (derivative 𝒞.W)).coeff 0) ≠ 0 :=
    map_coeff_zero_ne_zero_of_roots χ (map_trace_charpoly_of_split hW _ χ S.inj.1 S.exists_iterated_contraction.1).2 fun a => by
      rw [eval_derivative_of_map_split χ S.exists_iterated_contraction.1 a]
      exact prod_root_differences_ne_zero S.inj.1 a
  have h5 : ∀ i, χ ((rootValueCharpoly (𝒞.secondaryRate i) (derivative (𝒞.secondaryRate i))).coeff 0) ≠ 0 := fun i =>
    map_coeff_zero_ne_zero_of_roots χ (map_trace_charpoly_of_split (hZBound i) _ χ (S.inj.2 i) (S.exists_iterated_contraction.2 i)).2 fun σ => by
      rw [eval_derivative_of_map_split χ (S.exists_iterated_contraction.2 i) σ]
      exact prod_root_differences_ne_zero (S.inj.2 i) σ
  have h6 : ∀ i, χ ((rootValueCharpoly (𝒞.secondaryRate i) (thetaDerivativeComp 𝒞 i)).coeff 0) ≠ 0 := fun i =>
    map_coeff_zero_ne_zero_of_roots χ (map_trace_charpoly_of_split (hZBound i) _ χ (S.inj.2 i) (S.exists_iterated_contraction.2 i)).2 fun σ => by
      have hd := eval_derivative_of_map_split χ (map_trace_charpoly_of_split (hZBound i) (𝒞.θ i) χ (S.inj.2 i) (S.exists_iterated_contraction.2 i)).2 σ
      rw [thetaDerivativeComp, eval₂_comp]
      exact hd ▸ prod_root_differences_ne_zero (smallWeight i) σ
  have h7 : ∀ i, χ ((rootValueCharpoly (𝒞.secondaryRate i) (𝒞.e' i)).coeff 0) ≠ 0 := fun i =>
    map_coeff_zero_ne_zero_of_roots χ (map_trace_charpoly_of_split (hZBound i) _ χ (S.inj.2 i) (S.exists_iterated_contraction.2 i)).2 (ge i)
  have hAuxBound : χ (rootValueTrace 𝒞.W (𝒞.e ^ k₂)) ≠ 0 := by
    rw [(map_trace_charpoly_of_split hW _ χ S.inj.1 S.exists_iterated_contraction.1).1]
    simpa only [eval₂_pow] using hRest9
  simp only [localizationDenominator, map_mul, map_prod]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hRenameD hRenameShifted) hInput3) h4)
    (Finset.prod_ne_zero_iff.2 fun i _ => h5 i)) (Finset.prod_ne_zero_iff.2 fun i _ => h6 i))
    (Finset.prod_ne_zero_iff.2 fun i _ => h7 i)) hAuxBound

abbrev FormLocalization : Type := Localization.Away (localizationDenominator 𝒞 k₂)

def localizedInverse (x : B) : FormLocalization 𝒞 k₂ := Ring.inverse (algebraMap B (FormLocalization 𝒞 k₂) x)

def inverseValuePoly (m a : B[X]) : (FormLocalization 𝒞 k₂)[X] :=
  C (-localizedInverse 𝒞 k₂ ((rootValueCharpoly m a).coeff 0)) *
    (divX ((rootValueCharpoly m a).map (algebraMap B (FormLocalization 𝒞 k₂)))).comp (a.map (algebraMap B (FormLocalization 𝒞 k₂)))

variable (k₁ : ℕ)

def coordinatePoly2 (j : Fin 3 ⊕ η ⊕ Fin 3 × ζ) : (FormLocalization 𝒞 k₂)[X] :=
  𝒞.e.map (algebraMap B (FormLocalization 𝒞 k₂)) *
    j.elim
      ![1, C (algebraMap B (FormLocalization 𝒞 k₂) 𝒞.vp),
        C (localizedInverse 𝒞 k₂ 𝒞.β * localizedInverse 𝒞 k₂ 𝒞.vp ^ (k₁ + 1) * localizedInverse 𝒞 k₂ 𝒞.D) *
          𝒞.be.map (algebraMap B (FormLocalization 𝒞 k₂))]
      (Sum.elim (fun l => C (localizedInverse 𝒞 k₂ 𝒞.D) * (𝒞.y l).map (algebraMap B (FormLocalization 𝒞 k₂))) fun v =>
        ![((𝒞.θ v.2).comp (𝒞.exceptionRateNNReal v.2)).map (algebraMap B (FormLocalization 𝒞 k₂)),
          C (algebraMap B (FormLocalization 𝒞 k₂) 𝒞.vp) *
            (inverseValuePoly 𝒞 k₂ (𝒞.secondaryRate v.2) (thetaDerivativeComp 𝒞 v.2)).comp
              ((𝒞.exceptionRateNNReal v.2).map (algebraMap B (FormLocalization 𝒞 k₂))),
          C (algebraMap B (FormLocalization 𝒞 k₂) 𝒞.vp) *
            ((inverseValuePoly 𝒞 k₂ (𝒞.secondaryRate v.2) (𝒞.e' v.2)).comp ((𝒞.exceptionRateNNReal v.2).map (algebraMap B (FormLocalization 𝒞 k₂))) *
              (inverseValuePoly 𝒞 k₂ (𝒞.secondaryRate v.2) (thetaDerivativeComp 𝒞 v.2)).comp
                ((𝒞.exceptionRateNNReal v.2).map (algebraMap B (FormLocalization 𝒞 k₂))))] v.1)

def specializedScale {R : Type} [CommRing R] {χ : B →+* R} (φ : FormLocalization 𝒞 k₂ →+* R) {A : Type} {E : ζ → Type}
    [Fintype A] [∀ i, Fintype (E i)] (S : 𝒞.SplittingData χ A E) : LocalFrame R η ζ A E where
  s := S.s
  exceptionRateNNReal i σ := (𝒞.θ i).eval₂ χ (S.ρ i σ)
  ep' i σ := (𝒞.e' i).eval₂ χ (S.ρ i σ)
  z i σ := φ (localizedInverse 𝒞 k₂ 𝒞.D) * (𝒞.extraSets i).eval₂ χ (S.ρ i σ)
  f670928 a := 𝒞.e.eval₂ χ (S.Θ a)
  be a := φ (localizedInverse 𝒞 k₂ 𝒞.D) * 𝒞.be.eval₂ χ (S.Θ a)
  coeff12 a := φ (localizedInverse 𝒞 k₂ 𝒞.β * localizedInverse 𝒞 k₂ 𝒞.vp ^ (k₁ + 1) * localizedInverse 𝒞 k₂ 𝒞.D) * 𝒞.be.eval₂ χ (S.Θ a)
  y j a := φ (localizedInverse 𝒞 k₂ 𝒞.D) * (𝒞.y j).eval₂ χ (S.Θ a)
  ia i a := χ 𝒞.vp * (inverseValuePoly 𝒞 k₂ (𝒞.secondaryRate i) (thetaDerivativeComp 𝒞 i)).eval₂ φ (S.ρ i (S.s i a))
  ib i a := χ 𝒞.vp * ((inverseValuePoly 𝒞 k₂ (𝒞.secondaryRate i) (𝒞.e' i)).eval₂ φ (S.ρ i (S.s i a)) *
    (inverseValuePoly 𝒞 k₂ (𝒞.secondaryRate i) (thetaDerivativeComp 𝒞 i)).eval₂ φ (S.ρ i (S.s i a)))
  vp := χ 𝒞.vp
  β := χ 𝒞.β
  binaryEncode := χ 𝒞.vp * φ (localizedInverse 𝒞 k₂ (rootValueTrace 𝒞.W (𝒞.e ^ k₂)))

abbrev FormIndex (η ζ : Type) (d e : ℕ) : Type :=
  Unit ⊕ (ζ × Fin (d + 2)) ⊕ (ζ × Fin (d + 2)) ⊕ (ζ × Fin (d + 2)) ⊕ ((Fin 3 ⊕ η ⊕ Fin 3 × ζ) × Fin (e + 2)) ⊕
    ((Fin 3 ⊕ η ⊕ Fin 3 × ζ) → Fin e)

def lagrangeTraceCoeff (i : ζ) (u : FormLocalization 𝒞 k₂) (a : B[X]) (k : ℕ) : FormLocalization 𝒞 k₂ :=
  ∑ j ∈ Finset.range ((thetaCharpoly 𝒞 i).natDegree + 1),
    if k < j then algebraMap B (FormLocalization 𝒞 k₂) ((thetaCharpoly 𝒞 i).coeff j) *
      (u * algebraMap B (FormLocalization 𝒞 k₂) (rootValueTrace (𝒞.secondaryRate i) (a * 𝒞.θ i ^ (j - 1 - k)))) else 0

def localizedForm : FormIndex η ζ (∑ i, (𝒞.secondaryRate i).natDegree) 𝒞.W.natDegree → FormLocalization 𝒞 k₂ :=
  Sum.elim (fun _ => algebraMap B (FormLocalization 𝒞 k₂) 𝒞.vp * localizedInverse 𝒞 k₂ (rootValueTrace 𝒞.W (𝒞.e ^ k₂))) <|
  Sum.elim (fun x => algebraMap B (FormLocalization 𝒞 k₂) ((thetaCharpoly 𝒞 x.1).coeff x.2)) <|
  Sum.elim (fun x => lagrangeTraceCoeff 𝒞 k₂ x.1 1 (𝒞.e' x.1) x.2) <|
  Sum.elim (fun x => lagrangeTraceCoeff 𝒞 k₂ x.1 (localizedInverse 𝒞 k₂ 𝒞.D) (𝒞.e' x.1 * 𝒞.extraSets x.1) x.2) <|
  Sum.elim (fun x => (rootValueCharpoly (𝒞.W.map (algebraMap B (FormLocalization 𝒞 k₂))) (coordinatePoly2 𝒞 k₂ k₁ x.1)).coeff x.2)
    fun μ => rootValueTrace (𝒞.W.map (algebraMap B (FormLocalization 𝒞 k₂))) (∏ j, coordinatePoly2 𝒞 k₂ k₁ j ^ (μ j : ℕ))

section Point
variable {𝒞 k₂} {R : Type} [CommRing R] [IsDomain R] {χ : B →+* R} {φ : FormLocalization 𝒞 k₂ →+* R}
  (hφ : φ.comp (algebraMap B (FormLocalization 𝒞 k₂)) = χ)
include hφ

theorem map_localized_base (x : B) : φ (algebraMap B (FormLocalization 𝒞 k₂) x) = χ x := by
  rw [← hφ, RingHom.comp_apply]

theorem map_localized_inverse_mul {x : B} (hx : x ∣ localizationDenominator 𝒞 k₂) : φ (localizedInverse 𝒞 k₂ x) * χ x = 1 := by
  have hu : IsUnit (algebraMap B (FormLocalization 𝒞 k₂) x) :=
    isUnit_of_dvd_unit (map_dvd _ hx) (IsLocalization.Away.algebraMap_isUnit _)
  rw [← map_localized_base hφ, ← map_mul, localizedInverse, Ring.inverse_mul_cancel _ hu, map_one]

theorem eval_inverse_value_poly_mul {m : B[X]} (hm : m.Monic) (a : B[X]) (hd : (rootValueCharpoly m a).coeff 0 ∣ localizationDenominator 𝒞 k₂)
    {ι : Type} [Fintype ι] {ρ : ι → R} (hρ : Function.Injective ρ) (hm' : m.map χ = ∏ i, (X - C (ρ i))) (σ : ι) :
    (inverseValuePoly 𝒞 k₂ m a).eval₂ φ (ρ σ) * a.eval₂ χ (ρ σ) = 1 := by
  have hx : IsUnit (algebraMap B (FormLocalization 𝒞 k₂) ((rootValueCharpoly m a).coeff 0)) :=
    isUnit_of_dvd_unit (map_dvd _ hd) (IsLocalization.Away.algebraMap_isUnit _)
  have hz : eval₂ χ (a.eval₂ χ (ρ σ)) (rootValueCharpoly m a) = 0 := by
    rw [← eval_map, (map_trace_charpoly_of_split hm a χ hρ hm').2, eval_prod]
    exact Finset.prod_eq_zero (f := fun τ => eval (a.eval₂ χ (ρ σ)) (X - C (a.eval₂ χ (ρ τ))))
      (Finset.mem_univ σ) (by simp)
  have key := eval_divX_inverse_mul φ ((rootValueCharpoly m a).map (algebraMap B (FormLocalization 𝒞 k₂)))
    (a.map (algebraMap B (FormLocalization 𝒞 k₂))) (u := localizedInverse 𝒞 k₂ ((rootValueCharpoly m a).coeff 0))
    (by rw [coeff_map, localizedInverse, Ring.inverse_mul_cancel _ hx]) (x := ρ σ)
    (by rw [eval₂_map, eval₂_map, hφ, hz])
  rw [eval₂_map, hφ] at key
  exact key


theorem specialized_scale_admissible {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)] (S : 𝒞.SplittingData χ A E) :
    S.AdmissibleScale (specializedScale 𝒞 k₂ k₁ φ S) := by
  have hD := map_localized_inverse_mul hφ (factors_dvd_localization_denominator 𝒞 k₂).1
  refine ⟨rfl, rfl, rfl, fun i σ => ⟨rfl, rfl, ?_⟩, fun a => ⟨rfl, ?_, fun j => ?_⟩⟩ <;>
    simp only [specializedScale] <;> rw [← mul_assoc, mul_comm (χ 𝒞.D), hD, one_mul]

theorem scale_derivative_eq_eval (hZBound : ∀ i, (𝒞.secondaryRate i).Monic) {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)]
    [∀ i, DecidableEq (E i)] (S : 𝒞.SplittingData χ A E) (i : ζ) (σ : E i) :
    (specializedScale 𝒞 k₂ k₁ φ S).g' i σ = (thetaDerivativeComp 𝒞 i).eval₂ χ (S.ρ i σ) := by
  have hd := eval_derivative_of_map_split χ (map_trace_charpoly_of_split (hZBound i) (𝒞.θ i) χ (S.inj.2 i) (S.exists_iterated_contraction.2 i)).2 σ
  rw [thetaDerivativeComp, eval₂_comp]
  exact hd.symm

theorem specialized_scale_within_bounds (hW : 𝒞.W.Monic) (hZBound : ∀ i, (𝒞.secondaryRate i).Monic) {A : Type} {E : ζ → Type} [Fintype A]
    [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (S : 𝒞.SplittingData χ A E) : (specializedScale 𝒞 k₂ k₁ φ S).withinBounds k₁ k₂ := by
  obtain ⟨hD, hWitness, hβ, -, -, hθ, he, hStepError⟩ := factors_dvd_localization_denominator 𝒞 k₂
  have hD' := map_localized_inverse_mul hφ hD
  have hv' := map_localized_inverse_mul hφ hWitness
  have hβ' := map_localized_inverse_mul hφ hβ
  have hGeneric := map_localized_inverse_mul hφ hStepError
  have hRepr3 : (φ (localizedInverse 𝒞 k₂ 𝒞.vp) * χ 𝒞.vp) ^ (k₁ + 1) = 1 := by rw [hv', one_pow]
  have k1_2 : ∀ {w u y : R}, u * y = 1 → w * u * y = w := fun h => by rw [mul_assoc, h, mul_one]
  have k2 : ∀ {w u v x y : R}, u * x = 1 → v * y = 1 → w * (u * v) * (x * y) = w := fun {w u v x y} h1 h2 => by
    linear_combination (w * v * y) * h1 + w * h2
  refine ⟨fun i a => ⟨?_, ?_⟩, fun a => ?_, ?_⟩
  · rw [scale_derivative_eq_eval k₁ hφ hZBound]
    exact k1_2 (eval_inverse_value_poly_mul hφ (hZBound i) _ (hθ i) (S.inj.2 i) (S.exists_iterated_contraction.2 i) (S.s i a))
  · rw [scale_derivative_eq_eval k₁ hφ hZBound]
    exact k2 (eval_inverse_value_poly_mul hφ (hZBound i) _ (he i) (S.inj.2 i) (S.exists_iterated_contraction.2 i) (S.s i a))
      (eval_inverse_value_poly_mul hφ (hZBound i) _ (hθ i) (S.inj.2 i) (S.exists_iterated_contraction.2 i) (S.s i a))
  · simp only [specializedScale, map_mul, map_pow]
    linear_combination (φ (localizedInverse 𝒞 k₂ 𝒞.D) * 𝒞.be.eval₂ χ (S.Θ a) *
      (φ (localizedInverse 𝒞 k₂ 𝒞.vp) * χ 𝒞.vp) ^ (k₁ + 1)) * hβ' + (φ (localizedInverse 𝒞 k₂ 𝒞.D) * 𝒞.be.eval₂ χ (S.Θ a)) * hRepr3
  · have hs : ∑ a, (specializedScale 𝒞 k₂ k₁ φ S).f670928 a ^ k₂ = χ (rootValueTrace 𝒞.W (𝒞.e ^ k₂)) := by
      rw [(map_trace_charpoly_of_split hW _ χ S.inj.1 S.exists_iterated_contraction.1).1]
      simp only [specializedScale, eval₂_pow]
    rw [hs]
    exact k1_2 hGeneric

theorem coord_function_eq_eval {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)] (S : 𝒞.SplittingData χ A E)
    (j : Fin 3 ⊕ η ⊕ Fin 3 × ζ) (a : A) :
    (specializedScale 𝒞 k₂ k₁ φ S).auxCoord2 j a = (coordinatePoly2 𝒞 k₂ k₁ j).eval₂ φ (S.Θ a) := by
  have h' := map_localized_base hφ
  rcases j with f | l | ⟨f, i⟩
  · fin_cases f <;>
      simp [LocalFrame.auxCoord2, coordinatePoly2, specializedScale, eval₂_map, eval₂_mul, eval₂_pow, eval₂_C, hφ, h', -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff] <;> ring
  · simp [LocalFrame.auxCoord2, coordinatePoly2, specializedScale, eval₂_map, hφ, h']
  · fin_cases f <;> simp [LocalFrame.auxCoord2, coordinatePoly2, specializedScale, eval₂_map, eval₂_comp, hφ, h', S.exceptionRateNNReal]

theorem map_theta_charpoly_coeff (hZBound : ∀ i, (𝒞.secondaryRate i).Monic) {A : Type} {E : ζ → Type} [Fintype A]
    [∀ i, Fintype (E i)] (S : 𝒞.SplittingData χ A E) (i : ζ) (k : ℕ) :
    φ (algebraMap B (FormLocalization 𝒞 k₂) ((thetaCharpoly 𝒞 i).coeff k)) =
      (∏ σ, (X - C ((specializedScale 𝒞 k₂ k₁ φ S).exceptionRateNNReal i σ))).coeff k := by
  rw [map_localized_base hφ, ← coeff_map]
  exact congrArg (coeff · k) (map_trace_charpoly_of_split (hZBound i) (𝒞.θ i) χ (S.inj.2 i) (S.exists_iterated_contraction.2 i)).2

theorem map_lagrange_trace_coeff (hZBound : ∀ i, (𝒞.secondaryRate i).Monic) {A : Type} {E : ζ → Type} [Fintype A]
    [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (S : 𝒞.SplittingData χ A E) (i : ζ) (u : FormLocalization 𝒞 k₂) (a : B[X])
    (b : E i → R) (hb : ∀ σ, b σ = φ u * a.eval₂ χ (S.ρ i σ)) (k : ℕ) :
    φ (lagrangeTraceCoeff 𝒞 k₂ i u a k) = ((specializedScale 𝒞 k₂ k₁ φ S).interpolationNumerator i b).coeff k := by
  have h' := map_localized_base hφ
  have hG : (thetaCharpoly 𝒞 i).map χ = ∏ τ, (X - C ((specializedScale 𝒞 k₂ k₁ φ S).exceptionRateNNReal i τ)) :=
    (map_trace_charpoly_of_split (hZBound i) (𝒞.θ i) χ (S.inj.2 i) (S.exists_iterated_contraction.2 i)).2
  have hn : (∏ τ, (X - C ((specializedScale 𝒞 k₂ k₁ φ S).exceptionRateNNReal i τ))).natDegree <
      (thetaCharpoly 𝒞 i).natDegree + 1 := by
    rw [← hG]
    exact Nat.lt_succ_of_le natDegree_map_le
  rw [LocalFrame.interpolationNumerator, coeff_weighted_prod_erase_sum _ _ hn, lagrangeTraceCoeff, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : k < j
  · simp only [h, ↓reduceIte, map_mul, h', ← hG, coeff_map, Finset.mul_sum, hb,
      (map_trace_charpoly_of_split (hZBound i) (a * 𝒞.θ i ^ (j - 1 - k)) χ (S.inj.2 i) (S.exists_iterated_contraction.2 i)).1]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [specializedScale, eval₂_mul, eval₂_pow]
    ring
  · simp only [h, ↓reduceIte, map_zero]

theorem map_localized_W_eq_prod {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)] (S : 𝒞.SplittingData χ A E) :
    (𝒞.W.map (algebraMap B (FormLocalization 𝒞 k₂))).map φ = ∏ a, (X - C (S.Θ a)) := by
  rw [map_map, hφ, S.exists_iterated_contraction.1]

theorem map_coordinate_charpoly_coeff (hW : 𝒞.W.Monic) {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)]
    (S : 𝒞.SplittingData χ A E) (j : Fin 3 ⊕ η ⊕ Fin 3 × ζ) (k : ℕ) :
    φ ((rootValueCharpoly (𝒞.W.map (algebraMap B (FormLocalization 𝒞 k₂))) (coordinatePoly2 𝒞 k₂ k₁ j)).coeff k) =
      (∏ a, (X - C ((specializedScale 𝒞 k₂ k₁ φ S).auxCoord2 j a))).coeff k := by
  rw [← coeff_map, (map_trace_charpoly_of_split (hW.map _) (coordinatePoly2 𝒞 k₂ k₁ j) φ S.inj.1 (map_localized_W_eq_prod hφ S)).2]
  simp only [coord_function_eq_eval k₁ hφ S]

theorem map_coordinate_monomial_trace (hW : 𝒞.W.Monic) {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)]
    (S : 𝒞.SplittingData χ A E) (μ : Fin 3 ⊕ η ⊕ Fin 3 × ζ → ℕ) :
    φ (rootValueTrace (𝒞.W.map (algebraMap B (FormLocalization 𝒞 k₂))) (∏ j, coordinatePoly2 𝒞 k₂ k₁ j ^ μ j)) =
      ∑ a, ∏ j, (specializedScale 𝒞 k₂ k₁ φ S).auxCoord2 j a ^ μ j := by
  rw [(map_trace_charpoly_of_split (hW.map _) _ φ S.inj.1 (map_localized_W_eq_prod hφ S)).1]
  simp only [eval₂_finset_prod, eval₂_pow, coord_function_eq_eval k₁ hφ S]

theorem range_map_localized_form_eq_forms (hW : 𝒞.W.Monic) (hZBound : ∀ i, (𝒞.secondaryRate i).Monic) {A : Type} {E : ζ → Type} [Fintype A]
    [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (S : 𝒞.SplittingData χ A E) :
    Set.range (fun x => φ (localizedForm 𝒞 k₂ k₁ x)) = (specializedScale 𝒞 k₂ k₁ φ S).forms2 := by
  have combinedOffset : Fintype.card A = 𝒞.W.natDegree := by
    rw [← hW.natDegree_map χ, S.exists_iterated_contraction.1, nat_degree_prod_X_sub_C, Finset.card_univ]
  have hCompat7 : ∀ i, Fintype.card (E i) ≤ ∑ i, (𝒞.secondaryRate i).natDegree := fun i => by
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun i => (𝒞.secondaryRate i).natDegree) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i))
    rw [← (hZBound i).natDegree_map χ, S.exists_iterated_contraction.2 i, nat_degree_prod_X_sub_C, Finset.card_univ]
  have hDepL : ∀ i b, ((specializedScale 𝒞 k₂ k₁ φ S).interpolationNumerator i b).natDegree ≤ ∑ i, (𝒞.secondaryRate i).natDegree := fun i b =>
    natDegree_sum_le_of_forall_le _ _ fun σ _ => (natDegree_C_mul_le _ _).trans
      ((nat_degree_prod_X_sub_C _ _).trans_le ((Finset.card_le_univ _).trans (hCompat7 i)))
  have h0 : φ (algebraMap B (FormLocalization 𝒞 k₂) 𝒞.vp * localizedInverse 𝒞 k₂ (rootValueTrace 𝒞.W (𝒞.e ^ k₂))) =
      (specializedScale 𝒞 k₂ k₁ φ S).binaryEncode := by
    rw [map_mul, map_localized_base hφ]
    rfl
  have h1 := map_theta_charpoly_coeff k₁ hφ hZBound S
  have h2 := fun i => map_lagrange_trace_coeff k₁ hφ hZBound S i 1 (𝒞.e' i) ((specializedScale 𝒞 k₂ k₁ φ S).ep' i) fun σ => by
    rw [map_one, one_mul]
    rfl
  have h3 := fun i => map_lagrange_trace_coeff k₁ hφ hZBound S i (localizedInverse 𝒞 k₂ 𝒞.D) (𝒞.e' i * 𝒞.extraSets i)
    ((specializedScale 𝒞 k₂ k₁ φ S).ep' i * (specializedScale 𝒞 k₂ k₁ φ S).z i) fun σ => by
      rw [eval₂_mul, mul_left_comm]
      rfl
  have h4 := map_coordinate_charpoly_coeff k₁ hφ hW S
  have h5 := map_coordinate_monomial_trace k₁ hφ hW S
  have lt : ∀ k d : ℕ, min k (d + 1) < d + 2 := fun k d => by omega
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨_ | ⟨i, k⟩ | ⟨i, k⟩ | ⟨i, k⟩ | ⟨j, k⟩ | μ, rfl⟩
    · exact .inl h0
    · exact .inr (.inl ⟨i, k, .inl (h1 i k)⟩)
    · exact .inr (.inl ⟨i, k, .inr (.inl (h2 i k))⟩)
    · exact .inr (.inl ⟨i, k, .inr (.inr (h3 i k))⟩)
    · exact .inr (.inr (.inl ⟨j, k, h4 j k⟩))
    · exact .inr (.inr (.inr ⟨fun j => μ j, fun j => (μ j).2.trans_eq combinedOffset.symm, h5 _⟩))
  · rintro _ (rfl | ⟨i, k, rfl | rfl | rfl⟩ | ⟨j, k, rfl⟩ | ⟨μ, hμ, rfl⟩)
    · exact ⟨.inl (), h0⟩
    · exact ⟨.inr (.inl (i, ⟨_, lt k _⟩)),
        (h1 i _).trans (coeff_eq_coeff_min_succ ((nat_degree_prod_X_sub_C _ _).trans_le (hCompat7 i)) k).symm⟩
    · exact ⟨.inr (.inr (.inl (i, ⟨_, lt k _⟩))), (h2 i _).trans (coeff_eq_coeff_min_succ (hDepL i _) k).symm⟩
    · exact ⟨.inr (.inr (.inr (.inl (i, ⟨_, lt k _⟩)))), (h3 i _).trans (coeff_eq_coeff_min_succ (hDepL i _) k).symm⟩
    · exact ⟨.inr (.inr (.inr (.inr (.inl (j, ⟨_, lt k _⟩))))),
        (h4 j _).trans (coeff_eq_coeff_min_succ ((nat_degree_prod_X_sub_C _ _).trans_le combinedOffset.le) k).symm⟩
    · exact ⟨.inr (.inr (.inr (.inr (.inr fun j => ⟨μ j, (hμ j).trans_eq combinedOffset⟩)))), h5 μ⟩

end Point

def denominatorFactor : Fin 5 ⊕ Fin 3 × ζ → B :=
  Sum.elim ![𝒞.D, 𝒞.vp, 𝒞.β, (rootValueCharpoly 𝒞.W (derivative 𝒞.W)).coeff 0, rootValueTrace 𝒞.W (𝒞.e ^ k₂)] fun v =>
    (rootValueCharpoly (𝒞.secondaryRate v.2) (![derivative (𝒞.secondaryRate v.2), thetaDerivativeComp 𝒞 v.2, 𝒞.e' v.2] v.1)).coeff 0

omit [Fintype η] in
theorem denominator_eq_prod_factors : localizationDenominator 𝒞 k₂ = ∏ i, denominatorFactor 𝒞 k₂ i := by
  simp only [localizationDenominator, denominatorFactor, Fintype.prod_sum_type, Fintype.prod_prod_type, Fin.prod_univ_succ, Fin.prod_univ_zero,
    Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_succ]
  ring

end HasCertificate

open SizeFiltration

def invariantInputSize (G : ℕ) : ℕ :=
  powerMatrixInvariantBound G + 1 + (powerMatrixInvariantBound G + 1) * G + (powerMatrixInvariantBound G + 1) + (G + G + powerMatrixInvariantBound G * G) + G * G + G + 1
def denominatorFactorSize (G : ℕ) : ℕ := powerMatrixInvariantBound (invariantInputSize G) * powerMatrixInvariantBound (invariantInputSize G) + powerMatrixInvariantBound (invariantInputSize G) + G
def localizationDenominatorSize (G : ℕ) : ℕ := (5 + 3 * G) * denominatorFactorSize G
def inverseValuePolySize (G : ℕ) : ℕ := 1 + (powerMatrixInvariantBound (invariantInputSize G) + powerMatrixInvariantBound (invariantInputSize G) * invariantInputSize G + powerMatrixInvariantBound (invariantInputSize G))
def coordinatePolySize (G : ℕ) : ℕ := G + (2 * (inverseValuePolySize G + inverseValuePolySize G * G + inverseValuePolySize G) + G * G + 2 * G + 3)
def coordinateMonomialSize (G : ℕ) : ℕ := (3 + 4 * G) * (G * coordinatePolySize G) + coordinatePolySize G + G
def localizedFormSize (G : ℕ) : ℕ :=
  powerMatrixInvariantBound (coordinateMonomialSize G) * powerMatrixInvariantBound (coordinateMonomialSize G) + powerMatrixInvariantBound (coordinateMonomialSize G) + (denominatorFactorSize G + (1 + denominatorFactorSize G) + powerMatrixInvariantBound G) + G + 1
def certificateSizeBound2 (G : ℕ) : ℕ :=
  localizedFormSize G * (localizationDenominatorSize G + 1) + localizationDenominatorSize G + localizedFormSize G + 3 * (G * (G * G + 2)) + (3 + 4 * G) * (G + 2) + (G + 1) ^ (3 + 4 * G) + 1

theorem denominator_and_form_size_bounds {B η ζ : Type} [CommRing B] [Fintype η] [Fintype ζ] (Φ : SizeFiltration B) (𝒞 : LocalPolynomialData B η ζ) {k₁ k₂ G : ℕ}
    (hW : 𝒞.W.Monic) (hZBound : ∀ i, (𝒞.secondaryRate i).Monic) (hG : k₁ + k₂ + Fintype.card η + Fintype.card ζ ≤ G)
    (hDBound7 : Φ.F G 𝒞.D) (hVp : Φ.F G 𝒞.vp) (sβ : Φ.F G 𝒞.β) (sigma_mem : Φ.doubleCoverPoly.F G 𝒞.W) (hBe2 : Φ.doubleCoverPoly.F G 𝒞.be)
    (isFormula_set_eq : Φ.doubleCoverPoly.F G 𝒞.e) (hyPolar : ∀ j, Φ.doubleCoverPoly.F G (𝒞.y j)) (hExceptionRate2 : ∀ i, Φ.doubleCoverPoly.F G (𝒞.exceptionRateNNReal i)) (hVanishes : ∀ i, Φ.doubleCoverPoly.F G (𝒞.secondaryRate i))
    (hOrthogonalCenter : ∀ i, Φ.doubleCoverPoly.F G (𝒞.extraSets i)) (hEqOn2 : ∀ i, Φ.doubleCoverPoly.F G (𝒞.θ i)) (hePrime4 : ∀ i, Φ.doubleCoverPoly.F G (𝒞.e' i)) :
    ∃ hD : Φ.F (localizationDenominatorSize G) (localizationDenominator 𝒞 k₂), ∀ x, (Φ.localizationAway2 hD).F (localizedFormSize G) (localizedForm 𝒞 k₂ k₁ x) := by
  classical
  have up : ∀ {q a}, Φ.doubleCoverPoly.F a q → a ≤ invariantInputSize G → Φ.doubleCoverPoly.F (invariantInputSize G) q := Φ.doubleCoverPoly.mono
  have LinearGroup : G + 1 ≤ invariantInputSize G := by unfold invariantInputSize; omega
  have sym : ∀ {m a}, m.Monic → Φ.doubleCoverPoly.F G m → Φ.doubleCoverPoly.F (invariantInputSize G) a → Φ.F (denominatorFactorSize G) (rootValueTrace m a) ∧
      Φ.doubleCoverPoly.F (powerMatrixInvariantBound (invariantInputSize G)) (rootValueCharpoly m a) ∧ ∀ k, Φ.F (denominatorFactorSize G) ((rootValueCharpoly m a).coeff k) := fun hm h₁ h₂ =>
    have := trace_charpoly_size_bounds Φ hm (up h₁ (by omega)) h₂
    ⟨Φ.mono this.1 (by unfold denominatorFactorSize; omega), this.2, fun k => Φ.mono (this.2.2 k) (by unfold denominatorFactorSize; omega)⟩
  have cp : ∀ i, Φ.doubleCoverPoly.F (powerMatrixInvariantBound G) (thetaCharpoly 𝒞 i) := fun i => (trace_charpoly_size_bounds Φ (hZBound i) (hVanishes i) (hEqOn2 i)).2
  have hCoeffF : ∀ i k, Φ.F (denominatorFactorSize G) ((thetaCharpoly 𝒞 i).coeff k) := fun i =>
    (sym (hZBound i) (hVanishes i) (up (hEqOn2 i) (by omega))).2.2
  have total_degree_aeval_le_sq : ∀ i, Φ.doubleCoverPoly.F (invariantInputSize G) (thetaDerivativeComp 𝒞 i) := fun i =>
    up (Φ.poly_comp (Φ.poly_derivative (cp i)) (hEqOn2 i)) (by unfold invariantInputSize; omega)
  have PartialHomomorphisms : G ≤ denominatorFactorSize G := Nat.le_add_left _ _
  have fac : ∀ i, Φ.F (denominatorFactorSize G) (denominatorFactor 𝒞 k₂ i) := by
    rintro (i | ⟨j, i⟩)
    · fin_cases i
      exacts [Φ.mono hDBound7 PartialHomomorphisms, Φ.mono hVp PartialHomomorphisms, Φ.mono sβ PartialHomomorphisms, (sym hW sigma_mem (up (Φ.poly_derivative sigma_mem) LinearGroup)).2.2 0,
        (sym hW sigma_mem (up (Φ.doubleCoverPoly.pow isFormula_set_eq (by omega : k₂ ≤ G)) (by unfold invariantInputSize; omega))).1]
    · fin_cases j
      exacts [(sym (hZBound i) (hVanishes i) (up (Φ.poly_derivative (hVanishes i)) LinearGroup)).2.2 0, (sym (hZBound i) (hVanishes i) (total_degree_aeval_le_sq i)).2.2 0,
        (sym (hZBound i) (hVanishes i) (up (hePrime4 i) (by omega))).2.2 0]
  have card : Fintype.card (Fin 5 ⊕ Fin 3 × ζ) ≤ 5 + 3 * G := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega
  have hD : Φ.F (localizationDenominatorSize G) (localizationDenominator 𝒞 k₂) := denominator_eq_prod_factors 𝒞 k₂ ▸ Φ.abelianProd _ _ card fun i _ => fac i
  refine ⟨hD, ?_⟩
  have inv : ∀ i, (Φ.localizationAway2 hD).F 1 (localizedInverse 𝒞 k₂ (denominatorFactor 𝒞 k₂ i)) := fun i =>
    Φ.localization_inverse_of_factor hD ((denominator_eq_prod_factors 𝒞 k₂).trans (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm)
      (Φ.abelianProd _ _ ((Finset.card_le_univ _).trans card) fun j _ => fac j)
  have mp := fun {a q} => Φ.poly_map_localization (a := a) (q := q) hD
  have hMem8 := fun {a x} => Φ.localization_algebra_map (a := a) (x := x) hD
  generalize Φ.localizationAway2 hD = Ψ at inv mp hMem8 ⊢
  have relIndex_ne_zero3 : ∀ i {a}, Φ.doubleCoverPoly.F (invariantInputSize G) a → Ψ.F 1 (localizedInverse 𝒞 k₂ ((rootValueCharpoly (𝒞.secondaryRate i) a).coeff 0)) →
      Ψ.doubleCoverPoly.F (inverseValuePolySize G + inverseValuePolySize G * G + inverseValuePolySize G)
        ((inverseValuePoly 𝒞 k₂ (𝒞.secondaryRate i) a).comp ((𝒞.exceptionRateNNReal i).map (algebraMap B (FormLocalization 𝒞 k₂)))) := fun i _ ha hi =>
    Ψ.poly_comp (Ψ.doubleCoverPoly.mul (Ψ.poly_const (Ψ.neg hi))
      (Ψ.poly_comp (Ψ.poly_divX (mp (sym (hZBound i) (hVanishes i) ha).2.1)) (mp ha))) (mp (hExceptionRate2 i))
  have auxCoord2 : ∀ j, Ψ.doubleCoverPoly.F (coordinatePolySize G) (coordinatePoly2 𝒞 k₂ k₁ j) := fun j => by
    refine Ψ.doubleCoverPoly.mul (mp isFormula_set_eq) ?_
    rcases j with j | l | ⟨j, i⟩
    · fin_cases j
      · exact Ψ.doubleCoverPoly.one' _
      · exact Ψ.doubleCoverPoly.mono (Ψ.poly_const (hMem8 hVp)) (by omega)
      · exact Ψ.doubleCoverPoly.mono (Ψ.doubleCoverPoly.mul (Ψ.poly_const (Ψ.mul (Ψ.mul (inv (.inl 2)) (Ψ.pow (inv (.inl 1)) le_rfl)) (inv (.inl 0))))
          (mp hBe2)) (by omega)
    · exact Ψ.doubleCoverPoly.mono (Ψ.doubleCoverPoly.mul (Ψ.poly_const (inv (.inl 0))) (mp (hyPolar l))) (by omega)
    · fin_cases j
      · exact Ψ.doubleCoverPoly.mono (mp (Φ.poly_comp (hEqOn2 i) (hExceptionRate2 i))) (by omega)
      · exact Ψ.doubleCoverPoly.mono (Ψ.doubleCoverPoly.mul (Ψ.poly_const (hMem8 hVp)) (relIndex_ne_zero3 i (total_degree_aeval_le_sq i) (inv (.inr (1, i))))) (by omega)
      · exact Ψ.doubleCoverPoly.mono (Ψ.doubleCoverPoly.mul (Ψ.poly_const (hMem8 hVp)) (Ψ.doubleCoverPoly.mul (relIndex_ne_zero3 i (up (hePrime4 i) (by omega)) (inv (.inr (2, i))))
          (relIndex_ne_zero3 i (total_degree_aeval_le_sq i) (inv (.inr (1, i)))))) (by omega)
  have interpolationNumerator : ∀ i {u a} k, Ψ.F 1 u → Φ.doubleCoverPoly.F (G + G) a → Ψ.F (localizedFormSize G) (lagrangeTraceCoeff 𝒞 k₂ i u a k) := fun i u a k hu ha => by
    refine Ψ.mono (Ψ.val_sum_le_log_card (a := denominatorFactorSize G + (1 + denominatorFactorSize G)) (c := powerMatrixInvariantBound G) _ _
      ((Finset.card_range _).trans_le (Nat.succ_le_succ (cp i).1)) fun j hj => ?_) (by unfold localizedFormSize; omega)
    have hj' : j - 1 - k ≤ powerMatrixInvariantBound G := by
      have := (cp i).1
      have := Finset.mem_range.1 hj
      omega
    split_ifs
    · exact Ψ.mul (hMem8 (hCoeffF i j)) (Ψ.mul hu (hMem8 (sym (hZBound i) (hVanishes i)
        (up (Φ.doubleCoverPoly.mul ha (Φ.doubleCoverPoly.pow (hEqOn2 i) hj')) (by unfold invariantInputSize; omega))).1))
    · exact Ψ.topPath _
  have hWMeasurable : Ψ.doubleCoverPoly.F (coordinateMonomialSize G) (𝒞.W.map (algebraMap B (FormLocalization 𝒞 k₂))) := Ψ.doubleCoverPoly.mono (mp sigma_mem) (Nat.le_add_left _ _)
  rintro (_ | ⟨i, k⟩ | ⟨i, k⟩ | ⟨i, k⟩ | ⟨j, k⟩ | μ)
  · exact Ψ.mono (Ψ.mul (hMem8 hVp) (inv (.inl 4))) (by unfold localizedFormSize; omega)
  · exact Ψ.mono (hMem8 (hCoeffF i k)) (by unfold localizedFormSize; omega)
  · exact interpolationNumerator i k (Ψ.one' 1) (Φ.doubleCoverPoly.mono (hePrime4 i) (Nat.le_add_left _ _))
  · exact interpolationNumerator i k (inv (.inl 0)) (Φ.doubleCoverPoly.mul (hePrime4 i) (hOrthogonalCenter i))
  · exact Ψ.mono ((trace_charpoly_size_bounds Ψ (hW.map _) hWMeasurable (Ψ.doubleCoverPoly.mono (auxCoord2 j) (by unfold coordinateMonomialSize; omega))).2.2 k) (by unfold localizedFormSize; omega)
  · refine Ψ.mono (trace_charpoly_size_bounds Ψ (hW.map _) hWMeasurable (Ψ.doubleCoverPoly.mono (Ψ.doubleCoverPoly.abelianProd (c := 3 + 4 * G) _ _ ?_ fun j _ =>
      Ψ.doubleCoverPoly.pow (auxCoord2 j) ((μ j).2.le.trans sigma_mem.1)) (by unfold coordinateMonomialSize; omega))).1 (by unfold localizedFormSize; omega)
    simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega

theorem certificate_family_size_bound : CertificateFamily certificateSizeBound2 := by
  classical
  rintro ι η ζ _ _ 𝒞 k₁ k₂ G hW hZBound hG ⟨⟨s1, s2, hSumEstimate3⟩, ⟨hFrame6, hFrame7, hFrame8⟩, inv_seven_mem_valuation_subring, hYNonneg4⟩
  obtain ⟨hD, hb⟩ := denominator_and_form_size_bounds (intMvPolynomialFiltration ι) 𝒞 hW hZBound hG s1 s2 hSumEstimate3 (poly_bound_of_int_mv_poly_bound hFrame6) (poly_bound_of_int_mv_poly_bound hFrame7) (poly_bound_of_int_mv_poly_bound hFrame8)
    (fun j => poly_bound_of_int_mv_poly_bound (inv_seven_mem_valuation_subring j)) (fun i => poly_bound_of_int_mv_poly_bound (hYNonneg4 i).1) (fun i => poly_bound_of_int_mv_poly_bound (hYNonneg4 i).2.1)
    (fun i => poly_bound_of_int_mv_poly_bound (hYNonneg4 i).2.2.1) (fun i => poly_bound_of_int_mv_poly_bound (hYNonneg4 i).2.2.2.1) fun i => poly_bound_of_int_mv_poly_bound (hYNonneg4 i).2.2.2.2
  choose b hs hb using hb
  let ε := (Fintype.equivFin (FormIndex η ζ (∑ i, (𝒞.secondaryRate i).natDegree) 𝒞.W.natDegree)).symm
  refine ⟨localizationDenominator 𝒞 k₂, _, localizedFormSize G, b ∘ ε, fun R _ _ χ => ⟨units_separable_of_denominator_unit hW hZBound χ, fun A E _ _ _ S =>
    ⟨denominator_ne_zero_of_general_pos hW hZBound S, fun hu => ?_⟩⟩, ?_, by unfold certificateSizeBound2; omega,
    (intMvPolynomialFiltration ι).mono hD (by unfold certificateSizeBound2; omega), fun a => (intMvPolynomialFiltration ι).mono (hs _) (by unfold certificateSizeBound2; omega)⟩
  · have hφ := IsLocalization.Away.lift_comp (S := FormLocalization 𝒞 k₂) (localizationDenominator 𝒞 k₂) hu
    refine ⟨_, (fun x => IsLocalization.Away.lift (localizationDenominator 𝒞 k₂) hu (localizedForm 𝒞 k₂ k₁ x)) ∘ ε, specialized_scale_admissible k₁ hφ S,
      specialized_scale_within_bounds k₁ hφ hW hZBound S, fun a => ?_, (ε.surjective.range_comp _).trans (range_map_localized_form_eq_forms k₁ hφ hW hZBound S)⟩
    rw [Function.comp_apply, Function.comp_apply, ← map_localized_base hφ (b (ε a)), ← hb, map_mul,
      map_localized_base hφ, map_pow]
  · have d1 : ∑ i, (𝒞.secondaryRate i).natDegree ≤ G * G :=
      (Finset.sum_le_card_nsmul _ _ G fun i _ => (hYNonneg4 i).2.1.1).trans (Nat.mul_le_mul_right G (by rw [Finset.card_univ]; omega))
    have c1 : Fintype.card (Fin 3 ⊕ η ⊕ Fin 3 × ζ) ≤ 3 + 4 * G := by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      omega
    have h1 := Nat.mul_le_mul (by omega : Fintype.card ζ ≤ G) (Nat.add_le_add_right d1 2)
    have h2 := Nat.mul_le_mul c1 (Nat.add_le_add_right hFrame6.1 2)
    have h3 := (Nat.pow_le_pow_left (hFrame6.1.trans G.le_succ) _).trans (Nat.pow_le_pow_right G.succ_pos c1)
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_fun,
      Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, Fintype.card_unit, certificateSizeBound2]
    rw [Nat.succ_eq_add_one] at h3
    omega

end ArithmeticCore.UniformSelection.Loc.QuantitativeLocalizedForms
