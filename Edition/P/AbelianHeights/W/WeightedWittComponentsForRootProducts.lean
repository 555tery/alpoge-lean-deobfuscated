/- Reading edition
Uses chart homogenization and Teichmüller scaling to isolate a weighted homogeneous
component representing a denominator-adjusted product over the roots of a split
polynomial.
-/

module
public import P.AbelianHeights.A.AtlasCoordinatesAndStageEquations

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials AtlasAssembly

variable {𝒞 : Cone} {d₀ d' : ℕ}

section ExplicitBounds2

variable {ι : Type} (T : ι → Prop) [DecidablePred T]

private theorem selected_degree_zero_of_disjoint (m : ι →₀ ℕ) (h : ∀ i ∈ m.support, ¬ T i) :
    markedDegree T m = 0 := by
  unfold markedDegree
  rw [Finsupp.sum]
  exact Finset.sum_eq_zero fun i hi => by simp [h i hi]

private theorem homogenize_eq_self_of_disjoint (n : ι) (E : MvPolynomial ι ℤ) (h : ∀ t ∈ E.vars, ¬ T t) :
    homogenize14 T n E = E := by
  have hz : ∀ m ∈ E.support, markedDegree T m = 0 := fun m hm =>
    selected_degree_zero_of_disjoint T m fun i hi => h i ((mem_vars_iff_mem_support i).2 ⟨m, hm, hi⟩)
  have hD : E.support.sup (markedDegree T) = 0 :=
    Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm => (hz m hm).le)
  unfold homogenize14
  conv_rhs => rw [E.as_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [hD, hz m hm]
  simp

private theorem vars_homogenize_subset_insert (n : ι) (E : MvPolynomial ι ℤ) :
    ∀ t ∈ (homogenize14 T n E).vars, t ∈ E.vars ∨ t = n := by
  classical
  intro t ht
  unfold homogenize14 at ht
  obtain ⟨m, hm, ht'⟩ := Finset.mem_biUnion.1 (vars_sum_subset _ _ ht)
  rw [vars_monomial (mem_support_iff.1 hm)] at ht'
  rcases Finset.mem_union.1 (Finsupp.support_add ht') with h1 | h1
  · exact Or.inl ((mem_vars_iff_mem_support t).2 ⟨m, hm, h1⟩)
  · exact Or.inr (Finset.mem_singleton.1 (Finsupp.support_single_subset h1))

private theorem aeval_homogenize_of_scaled_vars2 {R : Type} [CommRing R] (n : ι) (E : MvPolynomial ι ℤ) (x y : ι → R)
    (hT : ∀ t ∈ E.vars, T t) (hxy : ∀ t, T t → x t = y t * x n) :
    aeval x (homogenize14 T n E) =
      x n ^ (E.support.sup (markedDegree T)) * eval₂ (Int.castRingHom R) y E := by
  unfold homogenize14
  rw [map_sum, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hle : markedDegree T m ≤ E.support.sup (markedDegree T) := Finset.le_sup hm
  have hsupp : ∀ i ∈ m.support, T i := fun i hi => hT i ((mem_vars_iff_mem_support i).2 ⟨m, hm, hi⟩)
  have hProdBound : m.prod (fun i k => x i ^ k) =
      (∏ i ∈ m.support, y i ^ m i) * x n ^ markedDegree T m := by
    rw [Finsupp.prod, markedDegree, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi => ?_
    simp only [hsupp i hi, ite_true]
    rw [hxy i (hsupp i hi), mul_pow]
  rw [aeval_monomial, Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add]),
    Finsupp.prod_single_index (by simp), hProdBound]
  have hPowBound8 : x n ^ (E.support.sup (markedDegree T)) = x n ^ markedDegree T m *
      x n ^ (E.support.sup (markedDegree T) - markedDegree T m) := by
    rw [← pow_add, Nat.add_sub_cancel' hle]
  rw [hPowBound8]
  simp only [algebraMap_int_eq, eq_intCast]
  ring

end ExplicitBounds2

section CombinedProof

open Polynomial in
private def chartSupportedInclusion (c : Bool) :
    MvPolynomial.supported ℤ {t : AtlasAssembly 𝒞 d₀ d' | isCopyCoord c t} →+* CoordPoly 𝒞 d₀ d' :=
  (MvPolynomial.supported ℤ {t : AtlasAssembly 𝒞 d₀ d' | isCopyCoord c t}).val.toRingHom

private def chartPolynomialLifts (c : Bool) : Subring (Polynomial (CoordPoly 𝒞 d₀ d')) :=
  Polynomial.liftsRing (chartSupportedInclusion c)

private theorem C_X_mem_chart_lifts {c : Bool} {t : AtlasAssembly 𝒞 d₀ d'} (h : isCopyCoord c t) :
    Polynomial.C (X t) ∈ chartPolynomialLifts c := by
  rw [chartPolynomialLifts, ← Polynomial.lifts_iff_liftsRing]
  exact Polynomial.C_mem_lifts (chartSupportedInclusion c) ⟨X t, MvPolynomial.X_mem_supported.2 h⟩

private theorem X_mem_chart_lifts (c : Bool) :
    (Polynomial.X : Polynomial (CoordPoly 𝒞 d₀ d')) ∈ chartPolynomialLifts c := by
  rw [chartPolynomialLifts, ← Polynomial.lifts_iff_liftsRing]
  exact Polynomial.X_mem_lifts _

private theorem power_sum_mem_chart_lifts {c : Bool} {t : Fin d' → AtlasAssembly 𝒞 d₀ d'}
    (h : ∀ k, isCopyCoord c (t k)) : polyOfCoeffs12 (fun k => X (t k)) ∈ chartPolynomialLifts c :=
  Subring.sum_mem _ fun k _ =>
    Subring.mul_mem _ (C_X_mem_chart_lifts (h k)) (Subring.pow_mem _ (X_mem_chart_lifts c) _)

private theorem parameter_poly_mem_chart_lifts (c : Bool) :
    embeddingPoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c ∈ chartPolynomialLifts c :=
  power_sum_mem_chart_lifts fun _ => rfl

private theorem parameter_sum_mem_chart_lifts {c : Bool} {t : Fin d₀ → AtlasAssembly 𝒞 d₀ d'}
    (h : ∀ k, isCopyCoord c (t k)) : baseElementPoly c (fun k => X (t k)) ∈ chartPolynomialLifts c :=
  Subring.sum_mem _ fun k _ => Subring.mul_mem _ (C_X_mem_chart_lifts (h k))
    (Subring.pow_mem _ (parameter_poly_mem_chart_lifts c) _)

private theorem base_monic_poly_mem_chart_lifts (c : Bool) :
    baseMinpoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c ∈ chartPolynomialLifts c :=
  Subring.add_mem _ (Subring.pow_mem _ (X_mem_chart_lifts c) _) (Subring.sum_mem _ fun _ _ =>
    Subring.mul_mem _ (C_X_mem_chart_lifts rfl) (Subring.pow_mem _ (X_mem_chart_lifts c) _))

private theorem root_poly_mem_chart_lifts (c : Bool) :
    extMinpoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c ∈ chartPolynomialLifts c :=
  Subring.add_mem _ (Subring.pow_mem _ (X_mem_chart_lifts c) _) (Subring.sum_mem _ fun _ _ =>
    Subring.mul_mem _ (C_X_mem_chart_lifts rfl) (Subring.pow_mem _ (X_mem_chart_lifts c) _))

private theorem extMinpoly_monic (c : Bool) : (extMinpoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).Monic :=
  Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)

private theorem coordinate_poly_mem_chart_lifts (c : Bool) (v : 𝒞.θ ⊕ 𝒞.η) :
    coordinatePolynomial2 (d₀ := d₀) (d' := d') c v ∈ chartPolynomialLifts c := by
  rcases v with a | j
  · exact parameter_sum_mem_chart_lifts fun _ => rfl
  · exact power_sum_mem_chart_lifts fun _ => rfl

private theorem aeval_coordinates_mem_chart_lifts (c : Bool) (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    aeval (coordinatePolynomial2 (d₀ := d₀) (d' := d') c) G ∈ chartPolynomialLifts c :=
  MvPolynomial.eval₂_mem (fun _ _ => by rw [eq_intCast]; exact intCast_mem _ _)
    (coordinate_poly_mem_chart_lifts c)

private theorem comp_mem_chart_lifts {c : Bool} {q r : Polynomial (CoordPoly 𝒞 d₀ d')}
    (hq : q ∈ chartPolynomialLifts c) (hr : r ∈ chartPolynomialLifts c) : q.comp r ∈ chartPolynomialLifts c := by
  rw [chartPolynomialLifts, ← Polynomial.lifts_iff_liftsRing, Polynomial.mem_lifts] at hq hr ⊢
  obtain ⟨q', rfl⟩ := hq
  obtain ⟨r', rfl⟩ := hr
  exact ⟨q'.comp r', Polynomial.map_comp _ _ _⟩

private theorem remainder_coeff_mem_chart_supported {c : Bool} {h : Polynomial (CoordPoly 𝒞 d₀ d')}
    (hh : h ∈ chartPolynomialLifts c) (k : Fin d') :
    reducedCoords2 c h k ∈ MvPolynomial.supported ℤ {t : AtlasAssembly 𝒞 d₀ d' | isCopyCoord c t} := by
  have hm := root_poly_mem_chart_lifts (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c
  rw [chartPolynomialLifts, ← Polynomial.lifts_iff_liftsRing] at hh hm
  obtain ⟨q', hq', -, hMon⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hm (extMinpoly_monic c)
  obtain ⟨h', rfl⟩ := (Polynomial.mem_lifts _).1 hh
  unfold reducedCoords2 remCoeffs
  rw [← hq', ← Polynomial.map_modByMonic _ hMon, Polynomial.coeff_map]
  exact ((h' %ₘ q').coeff k).2

private theorem equation_vars_in_chart (g : ℕ) (c : Bool) (i : CopyEquationIndex 𝒞 d') :
    ∀ t ∈ (copyEquation (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g c i).vars, isCopyCoord c t := by
  have key : copyEquation (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g c i ∈
      MvPolynomial.supported ℤ {t : AtlasAssembly 𝒞 d₀ d' | isCopyCoord c t} := by
    rcases i with k | ⟨G, k⟩ | k
    · exact remainder_coeff_mem_chart_supported (comp_mem_chart_lifts (base_monic_poly_mem_chart_lifts c)
        (parameter_poly_mem_chart_lifts c)) k
    · exact remainder_coeff_mem_chart_supported (aeval_coordinates_mem_chart_lifts c _) k
    · refine remainder_coeff_mem_chart_supported (Subring.sub_mem _ (Subring.sum_mem _ fun f _ =>
        Subring.mul_mem _
          (power_sum_mem_chart_lifts (t := fun k => formCoeffCoord c f k) fun _ => rfl)
          (Subring.pow_mem _ (aeval_coordinates_mem_chart_lifts c _) _))
        (Subring.pow_mem _
          (power_sum_mem_chart_lifts (t := fun k => auxiliaryIndex c k) fun _ => rfl) _)) k
  intro t ht
  exact (MvPolynomial.mem_supported.1 key) ht

private theorem chart_var_not_auxiliary {c : Bool} {t : AtlasAssembly 𝒞 d₀ d'}
    (h : isCopyCoord c t) : ¬ isTransitionCoord t := by
  rcases t with ⟨c', _ | _⟩ | _ <;> simp_all [isCopyCoord, isTransitionCoord]

private theorem chart_var_not_other_chart {c c' : Bool} {t : AtlasAssembly 𝒞 d₀ d'}
    (h : isCopyCoord c t) (hc : c' ≠ c) : ¬ isCopyCoord c' t := by
  rcases t with ⟨c'', _ | _⟩ | _ <;> (simp_all [isCopyCoord]; try exact fun h' => hc h'.symm)

private theorem den_not_chart_var (c c' : Bool) :
    ¬ isCopyCoord c' (den c : AtlasAssembly 𝒞 d₀ d') := by
  simp [isCopyCoord, den]

private theorem homogenize_eq_chart_homogenize {c : Bool} (E : CoordPoly 𝒞 d₀ d')
    (hE : ∀ t ∈ E.vars, isCopyCoord c t) :
    homogenizeAll E = homogenize14 (isCopyCoord c) (den c) E := by
  unfold homogenizeAll
  rw [homogenize_eq_self_of_disjoint _ _ E fun t ht => chart_var_not_auxiliary (hE t ht)]
  cases c
  · refine homogenize_eq_self_of_disjoint _ _ _ fun t ht => ?_
    rcases vars_homogenize_subset_insert _ _ E t ht with h | rfl
    · exact chart_var_not_other_chart (hE t h) (by decide)
    · exact den_not_chart_var _ _
  · rw [homogenize_eq_self_of_disjoint (isCopyCoord false) _ E fun t ht =>
      chart_var_not_other_chart (hE t ht) (by decide)]

end CombinedProof

def RepresentsChartRootProduct (p : ℕ) [Fact p.Prime] (g a b a' : ℕ) (a₀ : 𝒞.θ) (c : Bool)
    (P : 𝒞.Φ → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) 𝒞.depth) (R : CoordPolynomial
        (PrimeCoordinates.PrimeFieldClosure p) (constantDepthTwo 𝒞 d₀ d')) :
    Prop :=
  ∀ (S : Type) [Field S] [Algebra (PrimeCoordinates.PrimeFieldClosure p) S] (x : CoordinateFamily p (AtlasAssembly 𝒞 d₀ d') S)
    (ρ : Fin d' → WittVector p S),
    (∀ i, evalAtPoint3 x (copyEquation (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g c i) = 0) →
    IsUnit ((x (den c)).coeff 0) →
    (extMinpoly c).map (evalAtPoint3 x) = ∏ σ, (Polynomial.X - Polynomial.C (ρ σ)) →
    ev (PrimeCoordinates.PrimeFieldClosure p) _ x R =
      ((x (den c)).coeff 0) ^ (p * a') * ∏ σ, rootContribution g a b a₀ c P x (ρ σ)

section Shape

variable {p : ℕ} [hp : Fact p.Prime]

private theorem prime_cast_mv_polynomial_ne_zero2 (σ : Type) : (p : MvPolynomial σ ℤ) ≠ 0 := by
  rw [← map_natCast (C : ℤ →+* MvPolynomial σ ℤ) p]
  exact (map_ne_zero_iff _ (C_injective σ ℤ)).mpr (by exact_mod_cast hp.out.ne_zero)

private theorem prime_mul_witt_mul_one :
    (p : MvPolynomial (Fin 2 × ℕ) ℤ) * WittVector.wittMul p 1 =
      (p : MvPolynomial (Fin 2 × ℕ) ℤ) * ((X (0, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (1, 1) +
        (X (1, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (0, 1) +
        (p : MvPolynomial (Fin 2 × ℕ) ℤ) * X (0, 1) * X (1, 1)) := by
  have h := wittStructureInt_prop p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) 1
  simp only [wittPolynomial_one, map_add, map_mul, map_pow, bind₁_X_right, rename_X,
    map_natCast] at h
  have h0 : wittStructureInt p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) 0 = X (0, 0) * X (1, 0) :=
    WittVector.wittMul_zero (p := p)
  change (p : MvPolynomial (Fin 2 × ℕ) ℤ) * wittStructureInt p (X 0 * X 1) 1 = _
  rw [h0] at h
  linear_combination h

private theorem witt_mul_coeff_one_of_char_p3 {R : Type} [CommRing R] [CharP R p] (x y : WittVector p R) :
    (x * y).coeff 1 = x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 := by
  have hm : WittVector.wittMul p 1 = (X (0, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (1, 1) +
      (X (1, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (0, 1) +
      (p : MvPolynomial (Fin 2 × ℕ) ℤ) * X (0, 1) * X (1, 1) :=
    mul_left_cancel₀ (prime_cast_mv_polynomial_ne_zero2 _) prime_mul_witt_mul_one
  rw [WittVector.mul_coeff, hm]
  simp [WittVector.peval, Function.uncurry]

private def scaleChartWittFamily {S : Type} [CommRing S] (c : Bool) (l : S)
    (x : CoordinateFamily p (AtlasAssembly 𝒞 d₀ d') S) :
    CoordinateFamily p (AtlasAssembly 𝒞 d₀ d') S :=
  fun t => if InComponent c t then WittVector.teichmuller p l * x t else x t

private theorem cancel_unit_mul_inverse {W : Type} [CommRing W] {u : W} (hu : IsUnit u) (a n : W) :
    u * a * Ring.inverse (u * n) = a * Ring.inverse n := by
  rw [Ring.mul_inverse_rev]
  have h := Ring.mul_inverse_cancel u hu
  linear_combination (a * Ring.inverse n) * h

private theorem normalized_var_scale_chart {S : Type} [CommRing S] (c : Bool) {l : S} (hl : IsUnit l)
    (x : CoordinateFamily p (AtlasAssembly 𝒞 d₀ d') S) (t : AtlasAssembly 𝒞 d₀ d') (ht : t ≠ den c) :
    dehomogenizedPoint (scaleChartWittFamily c l x) t = dehomogenizedPoint x t := by
  have hT : IsUnit (WittVector.teichmuller p l) := hl.map _
  rcases t with ⟨c', _ | u⟩ | u
  · have hc : c' ≠ c := fun h => ht (by subst h; rfl)
    cases c <;> cases c' <;> simp_all [dehomogenizedPoint, scaleChartWittFamily, isCopyCoord, InComponent, isTransitionCoord]
  · by_cases hc : c' = c
    · subst hc
      cases c' <;> simp [dehomogenizedPoint, scaleChartWittFamily, isCopyCoord, InComponent, den,
        cancel_unit_mul_inverse hT]
    · cases c <;> cases c' <;> simp_all [dehomogenizedPoint, scaleChartWittFamily, isCopyCoord, InComponent, den]
  · cases c <;> simp [dehomogenizedPoint, scaleChartWittFamily, isCopyCoord, InComponent, isTransitionCoord, sharedDen]

end Shape

section Blocks

variable {W : Type} [CommRing W] (f₁ f₂ : CoordPoly 𝒞 d₀ d' →+* W) (c : Bool)
  (hX : ∀ t, t ≠ den c → f₁ (X t) = f₂ (X t))
include hX

private theorem map_power_sum_congr {v : Fin d' → AtlasAssembly 𝒞 d₀ d'} (hWitness : ∀ k, v k ≠ den c) :
    (polyOfCoeffs12 fun k => X (v k)).map f₁ = (polyOfCoeffs12 fun k => X (v k)).map f₂ := by
  simp only [polyOfCoeffs12, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_pow, Polynomial.map_X, hX _ (hWitness _)]

private theorem map_parameter_poly_congr : (embeddingPoly c).map f₁ = (embeddingPoly c).map f₂ :=
  map_power_sum_congr f₁ f₂ c hX fun k => by simp [embeddingCoord, den]

private theorem map_parameter_sum_congr {v : Fin d₀ → AtlasAssembly 𝒞 d₀ d'} (hWitness : ∀ k, v k ≠ den c) :
    (baseElementPoly c fun k => X (v k)).map f₁ = (baseElementPoly c fun k => X (v k)).map f₂ := by
  simp only [baseElementPoly, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_pow, map_parameter_poly_congr f₁ f₂ c hX, hX _ (hWitness _)]

private theorem map_base_monic_poly_congr : (baseMinpoly c).map f₁ = (baseMinpoly c).map f₂ := by
  simp only [baseMinpoly, Polynomial.map_add, Polynomial.map_sum, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    fun k => hX (baseIndex6 c k) (by simp [baseIndex6, den])]

private theorem map_root_poly_congr : (extMinpoly c).map f₁ = (extMinpoly c).map f₂ := by
  simp only [extMinpoly, Polynomial.map_add, Polynomial.map_sum, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    fun k => hX (extMinpolyCoeffCoord c k) (by simp [extMinpolyCoeffCoord, den])]

private theorem map_base_derivative_congr :
    (Polynomial.derivative (baseMinpoly c)).map f₁ = (Polynomial.derivative (baseMinpoly c)).map f₂ := by
  rw [← Polynomial.derivative_map, ← Polynomial.derivative_map, map_base_monic_poly_congr f₁ f₂ c hX]

private theorem map_frame_poly_congr (f : 𝒞.Φ) :
    (formCoeffPoly c f).map f₁ = (formCoeffPoly c f).map f₂ :=
  map_power_sum_congr f₁ f₂ c hX fun k => by simp [formCoeffCoord, den]

private theorem map_coordinate_poly_congr (v : 𝒞.θ ⊕ 𝒞.η) :
    (coordinatePolynomial2 c v).map f₁ = (coordinatePolynomial2 c v).map f₂ := by
  rcases v with a | j
  · exact map_parameter_sum_congr f₁ f₂ c hX fun k => by simp [baseVarCoord, den]
  · exact map_power_sum_congr f₁ f₂ c hX fun k => by simp [extVarCoord, den]

end Blocks

section RescaledSpace

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

private theorem eval_X_scale_chart (c : Bool) {l : S} (hl : IsUnit l)
    (x : CoordinateFamily p (AtlasAssembly 𝒞 d₀ d') S)
    (t : AtlasAssembly 𝒞 d₀ d') (ht : t ≠ den c) :
    evalAtPoint3 (scaleChartWittFamily c l x) (X t) = evalAtPoint3 x (X t) := by
  simp only [evalAtPoint3, eval₂Hom_X']
  exact normalized_var_scale_chart c hl x t ht

private theorem root_coordinates_scale_chart (c : Bool) {l : S} (hl : IsUnit l)
    (x : CoordinateFamily p (AtlasAssembly 𝒞 d₀ d') S) (ρ : WittVector p S) :
    copyPointAt c (scaleChartWittFamily c l x) ρ = copyPointAt c x ρ := by
  funext v
  simp only [copyPointAt]
  rw [map_coordinate_poly_congr _ _ c (eval_X_scale_chart c hl x)]

private theorem root_factor_scale_chart [Algebra (PrimeCoordinates.PrimeFieldClosure p) S] (g a b : ℕ) (a₀ : 𝒞.θ) (c : Bool)
    (P : 𝒞.Φ → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) 𝒞.depth) {l : S} (hl : IsUnit l)
    (x : CoordinateFamily p (AtlasAssembly 𝒞 d₀ d') S) (ρ : WittVector p S) :
    rootContribution g a b a₀ c P (scaleChartWittFamily c l x) ρ = rootContribution g a b a₀ c P x ρ := by
  have hX := eval_X_scale_chart c hl x
  simp only [rootContribution, root_coordinates_scale_chart c hl x ρ, map_base_derivative_congr _ _ c hX,
    map_parameter_poly_congr _ _ c hX, map_frame_poly_congr _ _ c hX]

end RescaledSpace

section Homogeneous

variable {p : ℕ} [hp : Fact p.Prime]

private def wittCoordinateWeight2 (𝒞 : Cone) (d₀ d' p : ℕ) : CoordIndex (constantDepthTwo 𝒞 d₀ d') → ℕ := fun v => p ^ v.1.2

private theorem chart_var_ne_den {c : Bool} {t : AtlasAssembly 𝒞 d₀ d'} (ht : isCopyCoord c t) :
    t ≠ den c := by
  rintro rfl
  cases c <;> simp [isCopyCoord, den] at ht

private theorem coeff_scale_chart_witt_family {S : Type} [CommRing S] [CharP S p] (c : Bool) (l : S)
    (x : CoordinateFamily p (AtlasAssembly 𝒞 d₀ d') S) (v : CoordIndex (constantDepthTwo 𝒞 d₀ d')) (hWitness : InComponent c v.1.1) :
    (scaleChartWittFamily c l x v.1.1).coeff v.1.2 = l ^ wittCoordinateWeight2 𝒞 d₀ d' p v * (x v.1.1).coeff v.1.2 := by
  obtain ⟨⟨t, j⟩, hj⟩ := v
  have hj' : j = 0 ∨ j = 1 := by simp [constantDepthTwo] at hj; omega
  simp only [scaleChartWittFamily, hWitness, ↓reduceIte, wittCoordinateWeight2]
  rcases hj' with rfl | rfl
  · simp [WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero]
  · rw [witt_mul_coeff_one_of_char_p3, WittVector.teichmuller_coeff_zero,
      WittVector.teichmuller_coeff_pos p l 1 one_pos]
    simp

private def wittScalingPolynomial {S : Type} [CommRing S] [Algebra (PrimeCoordinates.PrimeFieldClosure p) S]
    (x : CoordinateFamily p (AtlasAssembly 𝒞 d₀ d') S)
    (R : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (constantDepthTwo 𝒞 d₀ d')) : Polynomial S :=
  ∑ m ∈ R.support, Polynomial.C (ev (PrimeCoordinates.PrimeFieldClosure p) _ x (monomial m (R.coeff m))) *
    Polynomial.X ^ Finsupp.weight (wittCoordinateWeight2 𝒞 d₀ d' p) m

private theorem ev_scale_eq_scaling_poly_eval {S : Type} [CommRing S] [CharP S p]
    [Algebra (PrimeCoordinates.PrimeFieldClosure p) S]
    (c : Bool) (x : CoordinateFamily p (AtlasAssembly 𝒞 d₀ d') S) (R : CoordPolynomial
        (PrimeCoordinates.PrimeFieldClosure p) (constantDepthTwo 𝒞 d₀ d'))
    (hWitness : ∀ v ∈ R.vars, InComponent c v.1.1) (l : S) :
    ev (PrimeCoordinates.PrimeFieldClosure p) _ (scaleChartWittFamily c l x) R = (wittScalingPolynomial x R).eval l := by
  conv_lhs => rw [R.as_sum]
  simp only [wittScalingPolynomial, map_sum, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [ev, aeval_monomial]
  have hm' : ∀ v ∈ m.support, InComponent c v.1.1 := fun v hvm =>
    hWitness v ((mem_vars_iff_mem_support v).2 ⟨m, hm, hvm⟩)
  rw [Finsupp.prod_congr (g2 := fun v e => (l ^ wittCoordinateWeight2 𝒞 d₀ d' p v * (x v.1.1).coeff v.1.2) ^ e)
    (fun v hvm => by rw [coeff_scale_chart_witt_family c l x v (hm' v hvm)])]
  simp only [mul_pow, Finsupp.prod_mul]
  have hl : (m.prod fun v e => (l ^ wittCoordinateWeight2 𝒞 d₀ d' p v) ^ e) =
      l ^ Finsupp.weight (wittCoordinateWeight2 𝒞 d₀ d' p) m := by
    rw [Finsupp.weight_apply, Finsupp.prod, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [← pow_mul, smul_eq_mul, mul_comm]
  rw [hl]
  ring

private theorem scaling_poly_coeff_eq_ev_component {S : Type} [CommRing S] [Algebra (PrimeCoordinates.PrimeFieldClosure p) S]
    (x : CoordinateFamily p (AtlasAssembly 𝒞 d₀ d') S) (R : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p)
        (constantDepthTwo 𝒞 d₀ d')) (n : ℕ) :
    (wittScalingPolynomial x R).coeff n =
      ev (PrimeCoordinates.PrimeFieldClosure p) _ x (weightedHomogeneousComponent (wittCoordinateWeight2 𝒞 d₀ d' p) n R) := by
  classical
  rw [weightedHomogeneousComponent_apply, map_sum, wittScalingPolynomial, Polynomial.finsetSum_coeff,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Polynomial.coeff_C_mul_X_pow]
  by_cases h : Finsupp.weight (wittCoordinateWeight2 𝒞 d₀ d' p) m = n
  · simp [h]
  · simp [h, Ne.symm h]

private theorem index_weight_eq_chart_weight_div_p (m : WittMultiIndex (constantDepthTwo 𝒞 d₀ d')) :
    indexWeight p (1 : AtlasAssembly 𝒞 d₀ d' → ℝ) m = (Finsupp.weight (wittCoordinateWeight2 𝒞 d₀ d' p) m : ℝ) / p := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  simp only [indexWeight, Finsupp.weight_apply, Finsupp.sum, coordWeight, wittCoordinateWeight2, constantDepthTwo, Pi.one_apply,
    one_mul, nsmul_eq_mul, smul_eq_mul, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  field_simp
  ring

end Homogeneous

private theorem chart_equations_of_homogenized {p : ℕ} [Fact p.Prime] {S : Type} [Field S]
    [Algebra (PrimeCoordinates.PrimeFieldClosure p) S] (g : ℕ) (c : Bool) (x : CoordinateFamily p (AtlasAssembly 𝒞 d₀ d') S)
    (h : ∀ i, aeval x (homogenizeAll (copyEquation (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g c i)) = 0)
    (hu : IsUnit ((x (den c)).coeff 0)) :
    ∀ i, evalAtPoint3 x (copyEquation (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g c i) = 0 := by
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (PrimeCoordinates.PrimeFieldClosure p) S).injective p
  have hunit : IsUnit (x (den c)) := WittVector.isUnit_of_coeff_zero_ne_zero _ hu.ne_zero
  intro i
  have hWitness := equation_vars_in_chart (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g c i
  have hxy : ∀ t, isCopyCoord c t → x t = dehomogenizedPoint x t * x (den c) := by
    intro t ht
    have hValEq14 : dehomogenizedPoint x t = x t * Ring.inverse (x (den c)) := by
      cases c
      · have h1 : ¬ isCopyCoord true t := chart_var_not_other_chart ht (by decide)
        simp [dehomogenizedPoint, h1, ht]
      · simp [dehomogenizedPoint, ht]
    rw [hValEq14, mul_assoc, Ring.inverse_mul_cancel _ hunit, mul_one]
  have h1 := h i
  rw [homogenize_eq_chart_homogenize _ hWitness, aeval_homogenize_of_scaled_vars2 _ _ _ x (dehomogenizedPoint x) hWitness hxy] at h1
  exact (hunit.pow _).mul_right_eq_zero.1 h1

theorem exists_weighted_root_product_component {p : ℕ} [Fact p.Prime] {g a b a' : ℕ} {a₀ : 𝒞.θ} {c : Bool}
    {P : 𝒞.Φ → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) 𝒞.depth} {R : CoordPolynomial
        (PrimeCoordinates.PrimeFieldClosure p) (constantDepthTwo 𝒞 d₀ d')}
    (hR : RepresentsChartRootProduct p g a b a' a₀ c P R) (hWitness : ∀ v ∈ R.vars, InComponent c v.1.1) :
    ∃ R', IsNormLiftPoly (d₀ := d₀) (d' := d') p g a b a' a₀ c P R' := by
  classical
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  refine ⟨weightedHomogeneousComponent (wittCoordinateWeight2 𝒞 d₀ d' p) (p * a') R, ?_, ?_, ?_⟩
  · rw [weightAtMost, mem_restrictSupport_iff]
    intro m hm
    have hw : Finsupp.weight (wittCoordinateWeight2 𝒞 d₀ d' p) m = p * a' := by
      by_contra h
      exact (mem_support_iff.1 hm) (by simp [coeff_weightedHomogeneousComponent, h])
    simp only [Set.mem_ofPred_eq, index_weight_eq_chart_weight_div_p, hw]
    push_cast
    rw [mul_div_cancel_left₀ _ hp0]
  · intro v hv'
    apply hWitness
    obtain ⟨m, hm, hvm⟩ := (mem_vars_iff_mem_support v).1 hv'
    refine (mem_vars_iff_mem_support v).2 ⟨m, ?_, hvm⟩
    rw [mem_support_iff, coeff_weightedHomogeneousComponent] at hm
    rw [mem_support_iff]
    split_ifs at hm
    · exact hm
    · exact absurd rfl hm
  · intro S _ _ x ρ hClosed4 hu hsplit
    have : CharP S p :=
      charP_of_injective_algebraMap (algebraMap (PrimeCoordinates.PrimeFieldClosure p) S).injective p
    have : Infinite S := Infinite.of_injective _ (algebraMap (PrimeCoordinates.PrimeFieldClosure p) S).injective
    have hwAux7 := chart_equations_of_homogenized g c x hClosed4 hu
    set T := ((x (den c)).coeff 0) ^ (p * a') * ∏ σ, rootContribution g a b a₀ c P x (ρ σ) with hT
    have hValEq14 : ∀ l : S, l ≠ 0 → (wittScalingPolynomial x R).eval l = l ^ (p * a') * T := by
      intro l hl
      have hlu : IsUnit l := hl.isUnit
      have hX := eval_X_scale_chart c hlu x
      have hden : (scaleChartWittFamily c l x (den c)).coeff 0 = l * (x (den c)).coeff 0 := by
        have : InComponent c (den c : AtlasAssembly 𝒞 d₀ d') := by cases c <;> simp [InComponent, den]
        simp [scaleChartWittFamily, this, WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero]
      rw [← ev_scale_eq_scaling_poly_eval c x R hWitness l, hR S (scaleChartWittFamily c l x) ρ ?_ ?_ ?_]
      · simp only [root_factor_scale_chart g a b a₀ c P hlu x, hT, hden]
        ring
      · intro i
        rw [← hwAux7 i]
        simp only [evalAtPoint3]
        exact eval₂Hom_congr' rfl (fun t ht _ => normalized_var_scale_chart c hlu x t
          (chart_var_ne_den (equation_vars_in_chart g c i t ht))) rfl
      · rw [hden]
        exact hlu.mul hu
      · rw [map_root_poly_congr _ _ c hX, hsplit]
    have hQ : wittScalingPolynomial x R - Polynomial.C T * Polynomial.X ^ (p * a') = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      refine Set.Infinite.mono ?_ (Set.finite_singleton (0 : S)).infinite_compl
      intro l hl
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hl
      change Polynomial.IsRoot _ l
      rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, hValEq14 l hl, mul_comm, sub_self]
    have hc := congrArg (fun q => Polynomial.coeff q (p * a')) hQ
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero,
      sub_eq_zero] at hc
    rw [← scaling_poly_coeff_eq_ev_component, hc]
    simp

end ArithmeticCore.AbelianHeights2
