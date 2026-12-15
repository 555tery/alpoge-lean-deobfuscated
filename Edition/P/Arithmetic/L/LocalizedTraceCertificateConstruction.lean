/- Reading edition
Constructs auxiliary forms over a localization using traces, characteristic polynomials
and interpolation, then identifies their specializations and clears common denominators.
-/

module
public import P.Arithmetic.L.LocalFrameReductionStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.Loc.LocalizedTraceForms
open Polynomial

section Lagrange
variable {R : Type*} [CommRing R]

def dividedDifference3 (n : ℕ) (G : R[X]) (c : R) : R[X] :=
  ∑ j ∈ Finset.range n, C (G.coeff j) * ∑ i ∈ Finset.range j, X ^ i * C c ^ (j - 1 - i)

theorem mul_divided_difference {n : ℕ} {G : R[X]} (hn : G.natDegree < n) (c : R) :
    (X - C c) * dividedDifference3 n G c = G - C (G.eval c) := by
  have h1 := G.as_sum_range' n hn
  have h2 := eval_eq_sum_range' hn c
  unfold dividedDifference3
  rw [Finset.mul_sum]
  calc ∑ j ∈ Finset.range n, (X - C c) * (C (G.coeff j) * ∑ i ∈ Finset.range j, X ^ i * C c ^ (j - 1 - i))
      = ∑ j ∈ Finset.range n, (monomial j (G.coeff j) - C (G.coeff j * c ^ j)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have := geom_sum₂_mul (X : R[X]) (C c) j
        rw [← C_mul_X_pow_eq_monomial, C_mul, C_pow]
        linear_combination C (G.coeff j) * this
    _ = G - C (G.eval c) := by
        rw [Finset.sum_sub_distrib, ← h1, h2, map_sum]

theorem coeff_divided_difference (n : ℕ) (G : R[X]) (c : R) (k : ℕ) :
    (dividedDifference3 n G c).coeff k = ∑ j ∈ Finset.range n, if k < j then G.coeff j * c ^ (j - 1 - k) else 0 := by
  unfold dividedDifference3
  rw [finset_sum_coeff]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : ∀ i, (X ^ i * C c ^ (j - 1 - i) : R[X]).coeff k = if k = i then c ^ (j - 1 - i) else 0 := by
    intro i
    rw [← C_pow, mul_comm, coeff_C_mul_X_pow]
  rw [coeff_C_mul, finset_sum_coeff]
  simp only [h, Finset.sum_ite_eq, Finset.mem_range, mul_ite, mul_zero]

theorem prod_erase_eq_divided_difference [IsDomain R] {E : Type*} [Fintype E] [DecidableEq E] (c : E → R)
    (σ : E) {n : ℕ} (hn : (∏ τ, (X - C (c τ))).natDegree < n) :
    ∏ τ ∈ Finset.univ.erase σ, (X - C (c τ)) = dividedDifference3 n (∏ τ, (X - C (c τ))) (c σ) := by
  apply mul_left_cancel₀ (X_sub_C_ne_zero (c σ))
  rw [Finset.mul_prod_erase _ (fun τ => X - C (c τ)) (Finset.mem_univ σ), mul_divided_difference hn, eval_prod,
    Finset.prod_eq_zero (f := fun τ => eval (c σ) (X - C (c τ))) (Finset.mem_univ σ) (by simp), C_0, sub_zero]

theorem coeff_weighted_prod_erase_sum [IsDomain R] {E : Type*} [Fintype E] [DecidableEq E] (c a : E → R) {n : ℕ}
    (hn : (∏ τ, (X - C (c τ))).natDegree < n) (k : ℕ) :
    (∑ σ, C (a σ) * ∏ τ ∈ Finset.univ.erase σ, (X - C (c τ))).coeff k =
      ∑ j ∈ Finset.range n,
        if k < j then (∏ τ, (X - C (c τ))).coeff j * ∑ σ, a σ * c σ ^ (j - 1 - k) else 0 := by
  have hq : ∀ σ, ∏ τ ∈ Finset.univ.erase σ, (X - C (c τ)) = dividedDifference3 n (∏ τ, (X - C (c τ))) (c σ) :=
    fun σ => prod_erase_eq_divided_difference c σ hn
  simp only [finset_sum_coeff, coeff_C_mul, hq, coeff_divided_difference, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : k < j
  · simp only [h, ↓reduceIte]
    exact Finset.sum_congr rfl fun σ _ => by ring
  · simp only [h, ↓reduceIte, mul_zero, Finset.sum_const_zero]

theorem eval_derivative_prod_X_sub_C2 {E : Type*} [Fintype E] [DecidableEq E] (c : E → R) (σ : E) :
    (derivative (∏ τ, (X - C (c τ)))).eval (c σ) = ∏ τ ∈ Finset.univ.erase σ, (c σ - c τ) := by
  rw [← Finset.mul_prod_erase _ (fun τ => X - C (c τ)) (Finset.mem_univ σ), derivative_mul]
  simp [eval_prod]

theorem eval_divX_inverse_mul {S : Type*} [CommRing S] (φ : R →+* S) (g a : R[X]) {u : R}
    (hu : u * g.coeff 0 = 1) {x : S} (hx : g.eval₂ φ (a.eval₂ φ x) = 0) :
    (C (-u) * (divX g).comp a).eval₂ φ x * a.eval₂ φ x = 1 := by
  have h := congrArg (eval₂ φ (a.eval₂ φ x)) (divX_mul_X_add g)
  rw [eval₂_add, eval₂_mul, eval₂_X, eval₂_C, hx] at h
  have hu' : φ u * φ (g.coeff 0) = 1 := by rw [← map_mul, hu, map_one]
  rw [eval₂_mul, eval₂_C, eval₂_comp, map_neg]
  linear_combination (-φ u) * h + hu'

theorem coeff_eq_coeff_min_succ {P : R[X]} {d : ℕ} (h : P.natDegree ≤ d) (k : ℕ) :
    P.coeff k = P.coeff (min k (d + 1)) := by
  rcases le_or_gt k (d + 1) with hk | hk
  · rw [min_eq_left hk]
  · rw [min_eq_right hk.le, coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]

end Lagrange

theorem eval_derivative_of_map_split {B S E : Type*} [CommRing B] [CommRing S] [Fintype E] [DecidableEq E]
    (χ : B →+* S) {G : B[X]} {c : E → S} (hG : G.map χ = ∏ τ, (X - C (c τ))) (σ : E) :
    (derivative G).eval₂ χ (c σ) = ∏ τ ∈ Finset.univ.erase σ, (c σ - c τ) := by
  rw [← eval_map, ← derivative_map, hG, eval_derivative_prod_X_sub_C2]

theorem prod_root_differences_ne_zero {S E : Type*} [CommRing S] [IsDomain S] [Fintype E] [DecidableEq E] {c : E → S}
    (hc : Function.Injective c) (σ : E) : ∏ τ ∈ Finset.univ.erase σ, (c σ - c τ) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ hτ => sub_ne_zero.2 (hc.ne (Finset.ne_of_mem_erase hτ).symm)

theorem map_coeff_zero_ne_zero_of_roots {B S ι : Type*} [CommRing B] [CommRing S] [IsDomain S] [Fintype ι] (χ : B →+* S)
    {g : B[X]} {r : ι → S} (hg : g.map χ = ∏ i, (X - C (r i))) (hr : ∀ i, r i ≠ 0) : χ (g.coeff 0) ≠ 0 := by
  rw [← coeff_map, hg, coeff_zero_eq_eval_zero, eval_prod]
  exact Finset.prod_ne_zero_iff.2 fun i _ => by simpa using hr i

section ProdBounds
variable (hS : traceAndNormPolynomial) {B : Type} [CommRing B]

open Classical in
def rootValueTrace (m a : B[X]) : B := if hm : m.Monic then (hS B m a hm).choose else 0

open Classical in
def rootValueCharpoly (m a : B[X]) : B[X] := if hm : m.Monic then (hS B m a hm).choose_spec.choose else 0

theorem map_trace_charpoly_of_split {m : B[X]} (hm : m.Monic) (a : B[X]) {R : Type} [CommRing R] [IsDomain R] (χ : B →+* R)
    {ι : Type} [Fintype ι] {ρ : ι → R} (hρ : Function.Injective ρ) (hm' : m.map χ = ∏ i, (X - C (ρ i))) :
    χ (rootValueTrace hS m a) = ∑ i, a.eval₂ χ (ρ i) ∧ (rootValueCharpoly hS m a).map χ = ∏ i, (X - C (a.eval₂ χ (ρ i))) := by
  unfold rootValueTrace rootValueCharpoly
  rw [dif_pos hm, dif_pos hm]
  exact (hS B m a hm).choose_spec.choose_spec.2.1 R χ ι ρ hρ hm'

theorem coprime_of_charpoly_constant_unit {m : B[X]} (hm : m.Monic) (a : B[X]) {R : Type} [CommRing R] (χ : B →+* R)
    (h : IsUnit (χ ((rootValueCharpoly hS m a).coeff 0))) : IsCoprime (m.map χ) (a.map χ) := by
  unfold rootValueCharpoly at h
  rw [dif_pos hm] at h
  exact (hS B m a hm).choose_spec.choose_spec.2.2 R χ h

end ProdBounds

section HasCertificate
variable (hS : traceAndNormPolynomial) {B η ζ : Type} [CommRing B] [Fintype η] [Fintype ζ] (𝒞 : LocalPolynomialData B η ζ)

def thetaCharpoly (i : ζ) : B[X] := rootValueCharpoly hS (𝒞.secondaryRate i) (𝒞.θ i)

def thetaDerivativeComp (i : ζ) : B[X] := (derivative (thetaCharpoly hS 𝒞 i)).comp (𝒞.θ i)

variable (k₂ : ℕ)

def localizationDenominator : B :=
  𝒞.D * 𝒞.vp * 𝒞.β * (rootValueCharpoly hS 𝒞.W (derivative 𝒞.W)).coeff 0 *
    (∏ i, (rootValueCharpoly hS (𝒞.secondaryRate i) (derivative (𝒞.secondaryRate i))).coeff 0) *
    (∏ i, (rootValueCharpoly hS (𝒞.secondaryRate i) (thetaDerivativeComp hS 𝒞 i)).coeff 0) *
    (∏ i, (rootValueCharpoly hS (𝒞.secondaryRate i) (𝒞.e' i)).coeff 0) * rootValueTrace hS 𝒞.W (𝒞.e ^ k₂)

theorem factors_dvd_localization_denominator :
    𝒞.D ∣ localizationDenominator hS 𝒞 k₂ ∧ 𝒞.vp ∣ localizationDenominator hS 𝒞 k₂ ∧ 𝒞.β ∣ localizationDenominator hS 𝒞 k₂ ∧
      (rootValueCharpoly hS 𝒞.W (derivative 𝒞.W)).coeff 0 ∣ localizationDenominator hS 𝒞 k₂ ∧
      (∀ i, (rootValueCharpoly hS (𝒞.secondaryRate i) (derivative (𝒞.secondaryRate i))).coeff 0 ∣ localizationDenominator hS 𝒞 k₂) ∧
      (∀ i, (rootValueCharpoly hS (𝒞.secondaryRate i) (thetaDerivativeComp hS 𝒞 i)).coeff 0 ∣ localizationDenominator hS 𝒞 k₂) ∧
      (∀ i, (rootValueCharpoly hS (𝒞.secondaryRate i) (𝒞.e' i)).coeff 0 ∣ localizationDenominator hS 𝒞 k₂) ∧
      rootValueTrace hS 𝒞.W (𝒞.e ^ k₂) ∣ localizationDenominator hS 𝒞 k₂ := by
  unfold localizationDenominator
  refine ⟨?_, ?_, ?_, ?_, fun i => ?_, fun i => ?_, fun i => ?_, dvd_mul_left _ _⟩
  · exact ((((((dvd_mul_right _ _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _
  · exact ((((((dvd_mul_left _ _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _
  · exact (((((dvd_mul_left _ _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _
  · exact ((((dvd_mul_left _ _).mul_right _).mul_right _).mul_right _).mul_right _
  · exact ((((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _).mul_right _).mul_right _).mul_right _
  · exact (((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _).mul_right _).mul_right _
  · exact ((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _).mul_right _

variable {hS 𝒞 k₂} in
theorem units_separable_of_denominator_unit (hW : 𝒞.W.Monic) (hZBound : ∀ i, (𝒞.secondaryRate i).Monic) {R : Type} [CommRing R] (χ : B →+* R)
    (hu : IsUnit (χ (localizationDenominator hS 𝒞 k₂))) :
    IsUnit (χ 𝒞.D) ∧ IsUnit (χ 𝒞.vp) ∧ (𝒞.W.map χ).Separable ∧ ∀ i, ((𝒞.secondaryRate i).map χ).Separable := by
  obtain ⟨h1, h2, -, h4, h5, -, -, -⟩ := factors_dvd_localization_denominator hS 𝒞 k₂
  have hd : ∀ x, x ∣ localizationDenominator hS 𝒞 k₂ → IsUnit (χ x) := fun x hx => isUnit_of_dvd_unit (map_dvd χ hx) hu
  refine ⟨hd _ h1, hd _ h2, ?_, fun i => ?_⟩
  · rw [separable_def, derivative_map]
    exact coprime_of_charpoly_constant_unit hS hW _ χ (hd _ h4)
  · rw [separable_def, derivative_map]
    exact coprime_of_charpoly_constant_unit hS (hZBound i) _ χ (hd _ (h5 i))

variable {hS 𝒞 k₂} in
theorem denominator_ne_zero_of_general_pos (hW : 𝒞.W.Monic) (hZBound : ∀ i, (𝒞.secondaryRate i).Monic) {R : Type} [CommRing R] [IsDomain R]
    {χ : B →+* R} {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)]
    (S : 𝒞.SplittingData χ A E) (hg : S.GeneralPosition2 k₂) : χ (localizationDenominator hS 𝒞 k₂) ≠ 0 := by
  classical
  obtain ⟨hRenameD, hRenameShifted, hInput3, smallWeight, ge, hRest9⟩ := hg
  have h4 : χ ((rootValueCharpoly hS 𝒞.W (derivative 𝒞.W)).coeff 0) ≠ 0 :=
    map_coeff_zero_ne_zero_of_roots χ (map_trace_charpoly_of_split hS hW _ χ S.inj.1 S.exists_iterated_contraction.1).2 fun a => by
      rw [eval_derivative_of_map_split χ S.exists_iterated_contraction.1 a]
      exact prod_root_differences_ne_zero S.inj.1 a
  have h5 : ∀ i, χ ((rootValueCharpoly hS (𝒞.secondaryRate i) (derivative (𝒞.secondaryRate i))).coeff 0) ≠ 0 := fun i =>
    map_coeff_zero_ne_zero_of_roots χ (map_trace_charpoly_of_split hS (hZBound i) _ χ (S.inj.2 i) (S.exists_iterated_contraction.2 i)).2 fun σ => by
      rw [eval_derivative_of_map_split χ (S.exists_iterated_contraction.2 i) σ]
      exact prod_root_differences_ne_zero (S.inj.2 i) σ
  have h6 : ∀ i, χ ((rootValueCharpoly hS (𝒞.secondaryRate i) (thetaDerivativeComp hS 𝒞 i)).coeff 0) ≠ 0 := fun i =>
    map_coeff_zero_ne_zero_of_roots χ (map_trace_charpoly_of_split hS (hZBound i) _ χ (S.inj.2 i) (S.exists_iterated_contraction.2 i)).2 fun σ => by
      have hd := eval_derivative_of_map_split χ (map_trace_charpoly_of_split hS (hZBound i) (𝒞.θ i) χ (S.inj.2 i) (S.exists_iterated_contraction.2 i)).2 σ
      rw [thetaDerivativeComp, eval₂_comp]
      exact hd ▸ prod_root_differences_ne_zero (smallWeight i) σ
  have h7 : ∀ i, χ ((rootValueCharpoly hS (𝒞.secondaryRate i) (𝒞.e' i)).coeff 0) ≠ 0 := fun i =>
    map_coeff_zero_ne_zero_of_roots χ (map_trace_charpoly_of_split hS (hZBound i) _ χ (S.inj.2 i) (S.exists_iterated_contraction.2 i)).2 (ge i)
  have hAuxBound : χ (rootValueTrace hS 𝒞.W (𝒞.e ^ k₂)) ≠ 0 := by
    rw [(map_trace_charpoly_of_split hS hW _ χ S.inj.1 S.exists_iterated_contraction.1).1]
    simpa only [eval₂_pow] using hRest9
  simp only [localizationDenominator, map_mul, map_prod]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hRenameD hRenameShifted) hInput3) h4)
    (Finset.prod_ne_zero_iff.2 fun i _ => h5 i)) (Finset.prod_ne_zero_iff.2 fun i _ => h6 i))
    (Finset.prod_ne_zero_iff.2 fun i _ => h7 i)) hAuxBound

abbrev FormLocalization : Type := Localization.Away (localizationDenominator hS 𝒞 k₂)

def localizedInverse (x : B) : FormLocalization hS 𝒞 k₂ := Ring.inverse (algebraMap B (FormLocalization hS 𝒞 k₂) x)

def inverseValuePoly (m a : B[X]) : (FormLocalization hS 𝒞 k₂)[X] :=
  C (-localizedInverse hS 𝒞 k₂ ((rootValueCharpoly hS m a).coeff 0)) *
    (divX ((rootValueCharpoly hS m a).map (algebraMap B (FormLocalization hS 𝒞 k₂)))).comp (a.map (algebraMap B (FormLocalization hS 𝒞 k₂)))

variable (k₁ : ℕ)

def coordinatePoly2 (j : Fin 3 ⊕ η ⊕ Fin 3 × ζ) : (FormLocalization hS 𝒞 k₂)[X] :=
  𝒞.e.map (algebraMap B (FormLocalization hS 𝒞 k₂)) *
    j.elim
      ![1, C (algebraMap B (FormLocalization hS 𝒞 k₂) 𝒞.vp),
        C (localizedInverse hS 𝒞 k₂ 𝒞.β * localizedInverse hS 𝒞 k₂ 𝒞.vp ^ (k₁ + 1) * localizedInverse hS 𝒞 k₂ 𝒞.D) *
          𝒞.be.map (algebraMap B (FormLocalization hS 𝒞 k₂))]
      (Sum.elim (fun l => C (localizedInverse hS 𝒞 k₂ 𝒞.D) * (𝒞.y l).map (algebraMap B (FormLocalization hS 𝒞 k₂))) fun v =>
        ![((𝒞.θ v.2).comp (𝒞.exceptionRateNNReal v.2)).map (algebraMap B (FormLocalization hS 𝒞 k₂)),
          C (algebraMap B (FormLocalization hS 𝒞 k₂) 𝒞.vp) *
            (inverseValuePoly hS 𝒞 k₂ (𝒞.secondaryRate v.2) (thetaDerivativeComp hS 𝒞 v.2)).comp
              ((𝒞.exceptionRateNNReal v.2).map (algebraMap B (FormLocalization hS 𝒞 k₂))),
          C (algebraMap B (FormLocalization hS 𝒞 k₂) 𝒞.vp) *
            ((inverseValuePoly hS 𝒞 k₂ (𝒞.secondaryRate v.2) (𝒞.e' v.2)).comp ((𝒞.exceptionRateNNReal v.2).map (algebraMap B (FormLocalization hS 𝒞 k₂))) *
              (inverseValuePoly hS 𝒞 k₂ (𝒞.secondaryRate v.2) (thetaDerivativeComp hS 𝒞 v.2)).comp
                ((𝒞.exceptionRateNNReal v.2).map (algebraMap B (FormLocalization hS 𝒞 k₂))))] v.1)

def specializedScale {R : Type} [CommRing R] {χ : B →+* R} (φ : FormLocalization hS 𝒞 k₂ →+* R) {A : Type} {E : ζ → Type}
    [Fintype A] [∀ i, Fintype (E i)] (S : 𝒞.SplittingData χ A E) : LocalFrame R η ζ A E where
  s := S.s
  exceptionRateNNReal i σ := (𝒞.θ i).eval₂ χ (S.ρ i σ)
  ep' i σ := (𝒞.e' i).eval₂ χ (S.ρ i σ)
  z i σ := φ (localizedInverse hS 𝒞 k₂ 𝒞.D) * (𝒞.extraSets i).eval₂ χ (S.ρ i σ)
  f670928 a := 𝒞.e.eval₂ χ (S.Θ a)
  be a := φ (localizedInverse hS 𝒞 k₂ 𝒞.D) * 𝒞.be.eval₂ χ (S.Θ a)
  coeff12 a := φ (localizedInverse hS 𝒞 k₂ 𝒞.β * localizedInverse hS 𝒞 k₂ 𝒞.vp ^ (k₁ + 1) * localizedInverse hS 𝒞 k₂ 𝒞.D) * 𝒞.be.eval₂ χ (S.Θ a)
  y j a := φ (localizedInverse hS 𝒞 k₂ 𝒞.D) * (𝒞.y j).eval₂ χ (S.Θ a)
  ia i a := χ 𝒞.vp * (inverseValuePoly hS 𝒞 k₂ (𝒞.secondaryRate i) (thetaDerivativeComp hS 𝒞 i)).eval₂ φ (S.ρ i (S.s i a))
  ib i a := χ 𝒞.vp * ((inverseValuePoly hS 𝒞 k₂ (𝒞.secondaryRate i) (𝒞.e' i)).eval₂ φ (S.ρ i (S.s i a)) *
    (inverseValuePoly hS 𝒞 k₂ (𝒞.secondaryRate i) (thetaDerivativeComp hS 𝒞 i)).eval₂ φ (S.ρ i (S.s i a)))
  vp := χ 𝒞.vp
  β := χ 𝒞.β
  binaryEncode := χ 𝒞.vp * φ (localizedInverse hS 𝒞 k₂ (rootValueTrace hS 𝒞.W (𝒞.e ^ k₂)))

abbrev FormIndex (η ζ : Type) (d e : ℕ) : Type :=
  Unit ⊕ (ζ × Fin (d + 2)) ⊕ (ζ × Fin (d + 2)) ⊕ (ζ × Fin (d + 2)) ⊕ ((Fin 3 ⊕ η ⊕ Fin 3 × ζ) × Fin (e + 2)) ⊕
    ((Fin 3 ⊕ η ⊕ Fin 3 × ζ) → Fin e)

def lagrangeTraceCoeff (i : ζ) (u : FormLocalization hS 𝒞 k₂) (a : B[X]) (k : ℕ) : FormLocalization hS 𝒞 k₂ :=
  ∑ j ∈ Finset.range ((thetaCharpoly hS 𝒞 i).natDegree + 1),
    if k < j then algebraMap B (FormLocalization hS 𝒞 k₂) ((thetaCharpoly hS 𝒞 i).coeff j) *
      (u * algebraMap B (FormLocalization hS 𝒞 k₂) (rootValueTrace hS (𝒞.secondaryRate i) (a * 𝒞.θ i ^ (j - 1 - k)))) else 0

def localizedForm : FormIndex η ζ (∑ i, (𝒞.secondaryRate i).natDegree) 𝒞.W.natDegree → FormLocalization hS 𝒞 k₂ :=
  Sum.elim (fun _ => algebraMap B (FormLocalization hS 𝒞 k₂) 𝒞.vp * localizedInverse hS 𝒞 k₂ (rootValueTrace hS 𝒞.W (𝒞.e ^ k₂))) <|
  Sum.elim (fun x => algebraMap B (FormLocalization hS 𝒞 k₂) ((thetaCharpoly hS 𝒞 x.1).coeff x.2)) <|
  Sum.elim (fun x => lagrangeTraceCoeff hS 𝒞 k₂ x.1 1 (𝒞.e' x.1) x.2) <|
  Sum.elim (fun x => lagrangeTraceCoeff hS 𝒞 k₂ x.1 (localizedInverse hS 𝒞 k₂ 𝒞.D) (𝒞.e' x.1 * 𝒞.extraSets x.1) x.2) <|
  Sum.elim (fun x => (rootValueCharpoly hS (𝒞.W.map (algebraMap B (FormLocalization hS 𝒞 k₂))) (coordinatePoly2 hS 𝒞 k₂ k₁ x.1)).coeff x.2)
    fun μ => rootValueTrace hS (𝒞.W.map (algebraMap B (FormLocalization hS 𝒞 k₂))) (∏ j, coordinatePoly2 hS 𝒞 k₂ k₁ j ^ (μ j : ℕ))

section Point
variable {hS 𝒞 k₂} {R : Type} [CommRing R] [IsDomain R] {χ : B →+* R} {φ : FormLocalization hS 𝒞 k₂ →+* R}
  (hφ : φ.comp (algebraMap B (FormLocalization hS 𝒞 k₂)) = χ)
include hφ

theorem map_localized_base (x : B) : φ (algebraMap B (FormLocalization hS 𝒞 k₂) x) = χ x := by
  rw [← hφ, RingHom.comp_apply]

theorem map_localized_inverse_mul {x : B} (hx : x ∣ localizationDenominator hS 𝒞 k₂) : φ (localizedInverse hS 𝒞 k₂ x) * χ x = 1 := by
  have hu : IsUnit (algebraMap B (FormLocalization hS 𝒞 k₂) x) :=
    isUnit_of_dvd_unit (map_dvd _ hx) (IsLocalization.Away.algebraMap_isUnit _)
  rw [← map_localized_base hφ, ← map_mul, localizedInverse, Ring.inverse_mul_cancel _ hu, map_one]

theorem eval_inverse_value_poly_mul {m : B[X]} (hm : m.Monic) (a : B[X]) (hd : (rootValueCharpoly hS m a).coeff 0 ∣ localizationDenominator hS 𝒞 k₂)
    {ι : Type} [Fintype ι] {ρ : ι → R} (hρ : Function.Injective ρ) (hm' : m.map χ = ∏ i, (X - C (ρ i))) (σ : ι) :
    (inverseValuePoly hS 𝒞 k₂ m a).eval₂ φ (ρ σ) * a.eval₂ χ (ρ σ) = 1 := by
  have hx : IsUnit (algebraMap B (FormLocalization hS 𝒞 k₂) ((rootValueCharpoly hS m a).coeff 0)) :=
    isUnit_of_dvd_unit (map_dvd _ hd) (IsLocalization.Away.algebraMap_isUnit _)
  have hz : eval₂ χ (a.eval₂ χ (ρ σ)) (rootValueCharpoly hS m a) = 0 := by
    rw [← eval_map, (map_trace_charpoly_of_split hS hm a χ hρ hm').2, eval_prod]
    exact Finset.prod_eq_zero (f := fun τ => eval (a.eval₂ χ (ρ σ)) (X - C (a.eval₂ χ (ρ τ))))
      (Finset.mem_univ σ) (by simp)
  have key := eval_divX_inverse_mul φ ((rootValueCharpoly hS m a).map (algebraMap B (FormLocalization hS 𝒞 k₂)))
    (a.map (algebraMap B (FormLocalization hS 𝒞 k₂))) (u := localizedInverse hS 𝒞 k₂ ((rootValueCharpoly hS m a).coeff 0))
    (by rw [coeff_map, localizedInverse, Ring.inverse_mul_cancel _ hx]) (x := ρ σ)
    (by rw [eval₂_map, eval₂_map, hφ, hz])
  rw [eval₂_map, hφ] at key
  exact key


theorem specialized_scale_admissible {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)] (S : 𝒞.SplittingData χ A E) :
    S.AdmissibleScale (specializedScale hS 𝒞 k₂ k₁ φ S) := by
  have hD := map_localized_inverse_mul hφ (factors_dvd_localization_denominator hS 𝒞 k₂).1
  refine ⟨rfl, rfl, rfl, fun i σ => ⟨rfl, rfl, ?_⟩, fun a => ⟨rfl, ?_, fun j => ?_⟩⟩ <;>
    simp only [specializedScale] <;> rw [← mul_assoc, mul_comm (χ 𝒞.D), hD, one_mul]

theorem scale_derivative_eq_eval (hZBound : ∀ i, (𝒞.secondaryRate i).Monic) {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)]
    [∀ i, DecidableEq (E i)] (S : 𝒞.SplittingData χ A E) (i : ζ) (σ : E i) :
    (specializedScale hS 𝒞 k₂ k₁ φ S).g' i σ = (thetaDerivativeComp hS 𝒞 i).eval₂ χ (S.ρ i σ) := by
  have hd := eval_derivative_of_map_split χ (map_trace_charpoly_of_split hS (hZBound i) (𝒞.θ i) χ (S.inj.2 i) (S.exists_iterated_contraction.2 i)).2 σ
  rw [thetaDerivativeComp, eval₂_comp]
  exact hd.symm

theorem specialized_scale_within_bounds (hW : 𝒞.W.Monic) (hZBound : ∀ i, (𝒞.secondaryRate i).Monic) {A : Type} {E : ζ → Type} [Fintype A]
    [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (S : 𝒞.SplittingData χ A E) : (specializedScale hS 𝒞 k₂ k₁ φ S).withinBounds k₁ k₂ := by
  obtain ⟨hD, hWitness, hβ, -, -, hθ, he, hStepError⟩ := factors_dvd_localization_denominator hS 𝒞 k₂
  have hD' := map_localized_inverse_mul hφ hD
  have hv' := map_localized_inverse_mul hφ hWitness
  have hβ' := map_localized_inverse_mul hφ hβ
  have hGeneric := map_localized_inverse_mul hφ hStepError
  have hRepr3 : (φ (localizedInverse hS 𝒞 k₂ 𝒞.vp) * χ 𝒞.vp) ^ (k₁ + 1) = 1 := by rw [hv', one_pow]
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
    linear_combination (φ (localizedInverse hS 𝒞 k₂ 𝒞.D) * 𝒞.be.eval₂ χ (S.Θ a) *
      (φ (localizedInverse hS 𝒞 k₂ 𝒞.vp) * χ 𝒞.vp) ^ (k₁ + 1)) * hβ' + (φ (localizedInverse hS 𝒞 k₂ 𝒞.D) * 𝒞.be.eval₂ χ (S.Θ a)) * hRepr3
  · have hs : ∑ a, (specializedScale hS 𝒞 k₂ k₁ φ S).f670928 a ^ k₂ = χ (rootValueTrace hS 𝒞.W (𝒞.e ^ k₂)) := by
      rw [(map_trace_charpoly_of_split hS hW _ χ S.inj.1 S.exists_iterated_contraction.1).1]
      simp only [specializedScale, eval₂_pow]
    rw [hs]
    exact k1_2 hGeneric

theorem coord_function_eq_eval {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)] (S : 𝒞.SplittingData χ A E)
    (j : Fin 3 ⊕ η ⊕ Fin 3 × ζ) (a : A) :
    (specializedScale hS 𝒞 k₂ k₁ φ S).auxCoord2 j a = (coordinatePoly2 hS 𝒞 k₂ k₁ j).eval₂ φ (S.Θ a) := by
  have h' := map_localized_base hφ
  rcases j with f | l | ⟨f, i⟩
  · fin_cases f <;>
      simp [LocalFrame.auxCoord2, coordinatePoly2, specializedScale, eval₂_map, eval₂_mul, eval₂_pow, eval₂_C, hφ, h', -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff] <;> ring
  · simp [LocalFrame.auxCoord2, coordinatePoly2, specializedScale, eval₂_map, hφ, h']
  · fin_cases f <;> simp [LocalFrame.auxCoord2, coordinatePoly2, specializedScale, eval₂_map, eval₂_comp, hφ, h', S.exceptionRateNNReal]

theorem map_theta_charpoly_coeff (hZBound : ∀ i, (𝒞.secondaryRate i).Monic) {A : Type} {E : ζ → Type} [Fintype A]
    [∀ i, Fintype (E i)] (S : 𝒞.SplittingData χ A E) (i : ζ) (k : ℕ) :
    φ (algebraMap B (FormLocalization hS 𝒞 k₂) ((thetaCharpoly hS 𝒞 i).coeff k)) =
      (∏ σ, (X - C ((specializedScale hS 𝒞 k₂ k₁ φ S).exceptionRateNNReal i σ))).coeff k := by
  rw [map_localized_base hφ, ← coeff_map]
  exact congrArg (coeff · k) (map_trace_charpoly_of_split hS (hZBound i) (𝒞.θ i) χ (S.inj.2 i) (S.exists_iterated_contraction.2 i)).2

theorem map_lagrange_trace_coeff (hZBound : ∀ i, (𝒞.secondaryRate i).Monic) {A : Type} {E : ζ → Type} [Fintype A]
    [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (S : 𝒞.SplittingData χ A E) (i : ζ) (u : FormLocalization hS 𝒞 k₂) (a : B[X])
    (b : E i → R) (hb : ∀ σ, b σ = φ u * a.eval₂ χ (S.ρ i σ)) (k : ℕ) :
    φ (lagrangeTraceCoeff hS 𝒞 k₂ i u a k) = ((specializedScale hS 𝒞 k₂ k₁ φ S).interpolationNumerator i b).coeff k := by
  have h' := map_localized_base hφ
  have hG : (thetaCharpoly hS 𝒞 i).map χ = ∏ τ, (X - C ((specializedScale hS 𝒞 k₂ k₁ φ S).exceptionRateNNReal i τ)) :=
    (map_trace_charpoly_of_split hS (hZBound i) (𝒞.θ i) χ (S.inj.2 i) (S.exists_iterated_contraction.2 i)).2
  have hn : (∏ τ, (X - C ((specializedScale hS 𝒞 k₂ k₁ φ S).exceptionRateNNReal i τ))).natDegree <
      (thetaCharpoly hS 𝒞 i).natDegree + 1 := by
    rw [← hG]
    exact Nat.lt_succ_of_le natDegree_map_le
  rw [LocalFrame.interpolationNumerator, coeff_weighted_prod_erase_sum _ _ hn, lagrangeTraceCoeff, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : k < j
  · simp only [h, ↓reduceIte, map_mul, h', ← hG, coeff_map, Finset.mul_sum, hb,
      (map_trace_charpoly_of_split hS (hZBound i) (a * 𝒞.θ i ^ (j - 1 - k)) χ (S.inj.2 i) (S.exists_iterated_contraction.2 i)).1]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [specializedScale, eval₂_mul, eval₂_pow]
    ring
  · simp only [h, ↓reduceIte, map_zero]

theorem map_localized_W_eq_prod {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)] (S : 𝒞.SplittingData χ A E) :
    (𝒞.W.map (algebraMap B (FormLocalization hS 𝒞 k₂))).map φ = ∏ a, (X - C (S.Θ a)) := by
  rw [map_map, hφ, S.exists_iterated_contraction.1]

theorem map_coordinate_charpoly_coeff (hW : 𝒞.W.Monic) {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)]
    (S : 𝒞.SplittingData χ A E) (j : Fin 3 ⊕ η ⊕ Fin 3 × ζ) (k : ℕ) :
    φ ((rootValueCharpoly hS (𝒞.W.map (algebraMap B (FormLocalization hS 𝒞 k₂))) (coordinatePoly2 hS 𝒞 k₂ k₁ j)).coeff k) =
      (∏ a, (X - C ((specializedScale hS 𝒞 k₂ k₁ φ S).auxCoord2 j a))).coeff k := by
  rw [← coeff_map, (map_trace_charpoly_of_split hS (hW.map _) (coordinatePoly2 hS 𝒞 k₂ k₁ j) φ S.inj.1 (map_localized_W_eq_prod hφ S)).2]
  simp only [coord_function_eq_eval k₁ hφ S]

theorem map_coordinate_monomial_trace (hW : 𝒞.W.Monic) {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)]
    (S : 𝒞.SplittingData χ A E) (μ : Fin 3 ⊕ η ⊕ Fin 3 × ζ → ℕ) :
    φ (rootValueTrace hS (𝒞.W.map (algebraMap B (FormLocalization hS 𝒞 k₂))) (∏ j, coordinatePoly2 hS 𝒞 k₂ k₁ j ^ μ j)) =
      ∑ a, ∏ j, (specializedScale hS 𝒞 k₂ k₁ φ S).auxCoord2 j a ^ μ j := by
  rw [(map_trace_charpoly_of_split hS (hW.map _) _ φ S.inj.1 (map_localized_W_eq_prod hφ S)).1]
  simp only [eval₂_finset_prod, eval₂_pow, coord_function_eq_eval k₁ hφ S]

omit hφ in
theorem nat_degree_prod_X_sub_C {ι : Type} (t : Finset ι) (c : ι → R) : (∏ i ∈ t, (X - C (c i))).natDegree = t.card := by
  rw [natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
  simp

theorem range_map_localized_form_eq_forms (hW : 𝒞.W.Monic) (hZBound : ∀ i, (𝒞.secondaryRate i).Monic) {A : Type} {E : ζ → Type} [Fintype A]
    [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (S : 𝒞.SplittingData χ A E) :
    Set.range (fun x => φ (localizedForm hS 𝒞 k₂ k₁ x)) = (specializedScale hS 𝒞 k₂ k₁ φ S).forms2 := by
  have combinedOffset : Fintype.card A = 𝒞.W.natDegree := by
    rw [← hW.natDegree_map χ, S.exists_iterated_contraction.1, nat_degree_prod_X_sub_C, Finset.card_univ]
  have hCompat7 : ∀ i, Fintype.card (E i) ≤ ∑ i, (𝒞.secondaryRate i).natDegree := fun i => by
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun i => (𝒞.secondaryRate i).natDegree) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i))
    rw [← (hZBound i).natDegree_map χ, S.exists_iterated_contraction.2 i, nat_degree_prod_X_sub_C, Finset.card_univ]
  have hDepL : ∀ i b, ((specializedScale hS 𝒞 k₂ k₁ φ S).interpolationNumerator i b).natDegree ≤ ∑ i, (𝒞.secondaryRate i).natDegree := fun i b =>
    natDegree_sum_le_of_forall_le _ _ fun σ _ => (natDegree_C_mul_le _ _).trans
      ((nat_degree_prod_X_sub_C _ _).trans_le ((Finset.card_le_univ _).trans (hCompat7 i)))
  have h0 : φ (algebraMap B (FormLocalization hS 𝒞 k₂) 𝒞.vp * localizedInverse hS 𝒞 k₂ (rootValueTrace hS 𝒞.W (𝒞.e ^ k₂))) =
      (specializedScale hS 𝒞 k₂ k₁ φ S).binaryEncode := by
    rw [map_mul, map_localized_base hφ]
    rfl
  have h1 := map_theta_charpoly_coeff k₁ hφ hZBound S
  have h2 := fun i => map_lagrange_trace_coeff k₁ hφ hZBound S i 1 (𝒞.e' i) ((specializedScale hS 𝒞 k₂ k₁ φ S).ep' i) fun σ => by
    rw [map_one, one_mul]
    rfl
  have h3 := fun i => map_lagrange_trace_coeff k₁ hφ hZBound S i (localizedInverse hS 𝒞 k₂ 𝒞.D) (𝒞.e' i * 𝒞.extraSets i)
    ((specializedScale hS 𝒞 k₂ k₁ φ S).ep' i * (specializedScale hS 𝒞 k₂ k₁ φ S).z i) fun σ => by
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
end HasCertificate
end ArithmeticCore.UniformSelection.Loc.LocalizedTraceForms

namespace ArithmeticCore.UniformSelection.Loc
open LocalizedTraceForms

theorem auxiliary_of_trace_charpoly_lift : LocalReductionOfTraceAndNorm := by
  classical
  intro hS B η ζ _ _ _ 𝒞 k₁ k₂ hW hZBound
  obtain ⟨⟨_, N, rfl⟩, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (Submonoid.powers (localizationDenominator hS 𝒞 k₂))
    (localizedForm hS 𝒞 k₂ k₁)
  choose b hb using hb
  let ε := (Fintype.equivFin (FormIndex η ζ (∑ i, (𝒞.secondaryRate i).natDegree) 𝒞.W.natDegree)).symm
  refine ⟨localizationDenominator hS 𝒞 k₂, _, N, b ∘ ε, fun R _ _ χ => ⟨units_separable_of_denominator_unit hW hZBound χ, fun A E _ _ _ S =>
    ⟨denominator_ne_zero_of_general_pos hW hZBound S, fun hu => ?_⟩⟩⟩
  have hφ := IsLocalization.Away.lift_comp (S := FormLocalization hS 𝒞 k₂) (localizationDenominator hS 𝒞 k₂) hu
  refine ⟨_, (fun x => IsLocalization.Away.lift (localizationDenominator hS 𝒞 k₂) hu (localizedForm hS 𝒞 k₂ k₁ x)) ∘ ε, specialized_scale_admissible k₁ hφ S,
    specialized_scale_within_bounds k₁ hφ hW hZBound S, fun a => ?_, (ε.surjective.range_comp _).trans (range_map_localized_form_eq_forms k₁ hφ hW hZBound S)⟩
  rw [Function.comp_apply, Function.comp_apply, ← map_localized_base hφ (b (ε a)), hb, Algebra.smul_def, map_mul,
    map_localized_base hφ, map_pow]

end ArithmeticCore.UniformSelection.Loc
