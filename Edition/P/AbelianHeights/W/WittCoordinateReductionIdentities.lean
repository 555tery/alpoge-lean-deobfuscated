/- Reading edition
Computes the first two Witt coordinates of products, inverses and normalized coordinates,
then shows auxiliary polynomial evaluation matches constant coefficients of Witt
evaluation, yielding a weighted homogeneity identity after reduction.
-/

module
public import P.AbelianHeights.C.ChartWittPolynomialClearing
public import P.AbelianHeights.S.SecondWittCoordinateOfPolynomialEvaluation

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials AtlasAssembly

variable {𝒞 : Cone} {d₀ d' : ℕ}

section Product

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

private theorem witt_mul_coeff_one_of_char_p2 {R : Type} [CommRing R] [CharP R p] (x y : WittVector p R) :
    (x * y).coeff 1 = x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 := by
  have hm : WittVector.wittMul p 1 = (X (0, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (1, 1) +
      (X (1, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (0, 1) +
      (p : MvPolynomial (Fin 2 × ℕ) ℤ) * X (0, 1) * X (1, 1) :=
    mul_left_cancel₀ (prime_cast_mv_polynomial_ne_zero2 _) prime_mul_witt_mul_one
  rw [WittVector.mul_coeff, hm]
  simp [WittVector.peval, Function.uncurry]

private theorem inverse_coeff_zero_one {S : Type} [Field S] [CharP S p] (n : WittVector p S)
    (hu : IsUnit (n.coeff 0)) :
    (Ring.inverse n).coeff 0 = (n.coeff 0)⁻¹ ∧
      (Ring.inverse n).coeff 1 = -(n.coeff 1 * ((n.coeff 0)⁻¹) ^ (2 * p)) := by
  have hn : IsUnit n := WittVector.isUnit_of_coeff_zero_ne_zero n hu.ne_zero
  have h := Ring.mul_inverse_cancel n hn
  have h0 : n.coeff 0 * (Ring.inverse n).coeff 0 = 1 := by
    rw [← WittVector.mul_coeff_zero, h, WittVector.one_coeff_zero]
  have h1 : n.coeff 0 ^ p * (Ring.inverse n).coeff 1 + (Ring.inverse n).coeff 0 ^ p * n.coeff 1 =
      0 := by
    rw [← witt_mul_coeff_one_of_char_p2, h, WittVector.one_coeff_eq_of_pos _ _ _ one_pos]
  have hNonzero : n.coeff 0 ≠ 0 := hu.ne_zero
  have hNz2 : (Ring.inverse n).coeff 0 = (n.coeff 0)⁻¹ := eq_inv_of_mul_eq_one_right h0
  refine ⟨hNz2, ?_⟩
  rw [hNz2] at h1
  have e : (Ring.inverse n).coeff 1 =
      (n.coeff 0)⁻¹ ^ p * (n.coeff 0 ^ p * (Ring.inverse n).coeff 1) := by
    rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hNonzero, one_pow, one_mul]
  rw [e, show n.coeff 0 ^ p * (Ring.inverse n).coeff 1 = -((n.coeff 0)⁻¹ ^ p * n.coeff 1) by
    linear_combination h1]
  ring

end Product

section Helpers10

variable {p : ℕ} [Fact p.Prime]

private theorem normalize_eq_mul_inverse {S : Type} [CommRing S] (x : CoordinateFamily p (AtlasAssembly 𝒞 d₀ d') S)
    {c : Bool} {t : AtlasAssembly 𝒞 d₀ d'} (h : isCopyCoord c t) :
    dehomogenizedPoint x t = x t * Ring.inverse (x (den c)) := by
  rcases t with ⟨c', _ | u⟩ | u
  · simp [isCopyCoord] at h
  · simp only [isCopyCoord] at h
    subst h
    cases c' <;> simp [dehomogenizedPoint, isCopyCoord, den]
  · simp [isCopyCoord] at h

private theorem normalize_coeff_zero_one {S : Type} [Field S] [CharP S p] (x : CoordinateFamily p (AtlasAssembly 𝒞 d₀ d') S)
    {c : Bool} {t : AtlasAssembly 𝒞 d₀ d'} (h : isCopyCoord c t)
    (hu : IsUnit ((x (den c)).coeff 0)) :
    (dehomogenizedPoint x t).coeff 0 = (x t).coeff 0 * ((x (den c)).coeff 0)⁻¹ ∧
      (dehomogenizedPoint x t).coeff 1 = (x t).coeff 1 * ((x (den c)).coeff 0)⁻¹ ^ p -
        (x t).coeff 0 ^ p * (x (den c)).coeff 1 * ((x (den c)).coeff 0)⁻¹ ^ (2 * p) := by
  obtain ⟨h0, h1⟩ := inverse_coeff_zero_one (x (den c)) hu
  rw [normalize_eq_mul_inverse x h]
  refine ⟨by rw [WittVector.mul_coeff_zero, h0], ?_⟩
  rw [witt_mul_coeff_one_of_char_p2, h0, h1]
  ring

end Helpers10

section Auxiliary47

variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]

private theorem coeff_zero_eval_eq_eval_map (h : Polynomial (WittVector p R)) (w : WittVector p R) :
    (h.eval w).coeff 0 =
      (h.map (WittVector.constantCoeff (p := p) (R := R))).eval (w.coeff 0) := by
  show WittVector.constantCoeff (h.eval w) =
    (h.map WittVector.constantCoeff).eval (WittVector.constantCoeff w)
  rw [Polynomial.eval_map, Polynomial.eval₂_hom]

end Auxiliary47

section Preliminaries13

variable {p : ℕ} [Fact p.Prime]

private theorem coeff_sum_fin_c_mul_x_pow {R : Type*} [CommRing R] (d : ℕ) (f : Fin d → R) (i : ℕ) :
    (∑ k : Fin d, Polynomial.C (f k) * Polynomial.X ^ (k : ℕ)).coeff i =
      if h : i < d then f ⟨i, h⟩ else 0 := by
  classical
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases h : i < d
  · rw [dite_eq_left h, Finset.sum_eq_single ⟨i, h⟩]
    · simp
    · intro k _ hk
      rw [ite_eq_right]
      intro hik
      exact hk (Fin.ext hik.symm)
    · simp
  · rw [dite_eq_right h, Finset.sum_eq_zero]
    intro k _
    rw [ite_eq_right]
    intro hk
    exact h (hk ▸ k.2)

private theorem coeff_x_pow_add_sum_c_mul_x_pow {R : Type*} [CommRing R] (d : ℕ) (f : Fin d → R)
    (i : ℕ) :
    (Polynomial.X ^ d + ∑ k : Fin d, Polynomial.C (f k) * Polynomial.X ^ (k : ℕ)).coeff i =
      if h : i < d then f ⟨i, h⟩ else if i = d then 1 else 0 := by
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, coeff_sum_fin_c_mul_x_pow]
  split_ifs <;> first | omega | simp

private theorem extMinpoly_monic (c : Bool) :
    (extMinpoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).Monic :=
  Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)

private theorem map_eq_of_lifts_eqLocus {R T : Type*} [CommRing R] [CommRing T]
    {f₁ f₂ : R →+* T} {h : Polynomial R}
    (hh : h ∈ Polynomial.lifts (RingHom.eqLocus f₁ f₂).subtype) : h.map f₁ = h.map f₂ := by
  obtain ⟨q, rfl⟩ := (Polynomial.mem_lifts _).1 hh
  rw [Polynomial.map_map, Polynomial.map_map]
  congr 1
  ext a
  exact a.2

private theorem derivative_mem_lifts {R T : Type*} [CommRing R] [CommRing T]
    (f : R →+* T) {h : Polynomial T} (hh : h ∈ Polynomial.lifts f) :
    Polynomial.derivative h ∈ Polynomial.lifts f := by
  obtain ⟨q, rfl⟩ := (Polynomial.mem_lifts _).1 hh
  exact (Polynomial.mem_lifts _).2 ⟨Polynomial.derivative q, (Polynomial.derivative_map q f).symm⟩

private theorem sum_monomials_mem_lifts {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T)
    {n : ℕ} (v : Fin n → T) (hWitness : ∀ k, v k ∈ Set.range f) :
    ∑ k : Fin n, Polynomial.C (v k) * Polynomial.X ^ (k : ℕ) ∈ Polynomial.lifts f := by
  refine Subsemiring.sum_mem _ fun k _ => Subsemiring.mul_mem _ ?_ (Polynomial.X_pow_mem_lifts f _)
  obtain ⟨a, ha⟩ := hWitness k
  exact ha ▸ Polynomial.C_mem_lifts f a

variable {S : Type} [Field S] [CharP S p] [Algebra (PrimeCoordinates.PrimeFieldClosure p) S]

private def agreementSubring (c : Bool) (x : CoordinateFamily p (AtlasAssembly 𝒞 d₀ d') S) (r : S) :
    Subring (CoordPoly 𝒞 d₀ d') :=
  RingHom.eqLocus ((evalAuxWittPoly (PrimeCoordinates.PrimeFieldClosure p) c x r).toRingHom.comp
    (chartCoeffZeroMap (PrimeCoordinates.PrimeFieldClosure p) c))
    ((WittVector.constantCoeff (p := p) (R := S)).comp (evalAtPoint3 x))

private theorem X_mem_agreementSubring {c : Bool} {x : CoordinateFamily p (AtlasAssembly 𝒞 d₀ d') S} (r : S)
    (hu : IsUnit ((x (den c)).coeff 0)) {t : AtlasAssembly 𝒞 d₀ d'} (ht : isCopyCoord c t) :
    X t ∈ agreementSubring c x r := by
  change (evalAuxWittPoly (PrimeCoordinates.PrimeFieldClosure p) c x r) (chartCoeffZeroMap (PrimeCoordinates.PrimeFieldClosure p) c (X t)) =
    WittVector.constantCoeff (evalAtPoint3 x (X t))
  rw [chartCoeffZeroMap, eval₂Hom_X', ite_eq_left ht, coordZeroRatio, wittVar, trueVariable, map_mul, evalAuxWittPoly,
    aeval_X, aeval_X, evalAtPoint3, eval₂Hom_X', WittVector.constantCoeff_apply,
    (normalize_coeff_zero_one x ht hu).1]
  rfl

end Preliminaries13

section HeightEstimates9

variable {p : ℕ} [Fact p.Prime] {S : Type} [Field S] [CharP S p] [Algebra (PrimeCoordinates.PrimeFieldClosure p) S]

omit [CharP S p] in
private theorem auxEval_polynomial_eval {c : Bool} {x : CoordinateFamily p (AtlasAssembly 𝒞 d₀ d') S} {r : S}
    {h : Polynomial (CoordPoly 𝒞 d₀ d')}
    (hh : h ∈ Polynomial.lifts (agreementSubring c x r).subtype)
    (w : AuxWittPoly 𝒞 d₀ d' (PrimeCoordinates.PrimeFieldClosure p))
    (s : S) (hw : evalAuxWittPoly (PrimeCoordinates.PrimeFieldClosure p) c x r w = s) :
    evalAuxWittPoly (PrimeCoordinates.PrimeFieldClosure p) c x r ((h.map (chartCoeffZeroMap (PrimeCoordinates.PrimeFieldClosure p) c)).eval w) =
      ((h.map (evalAtPoint3 x)).map (WittVector.constantCoeff (p := p) (R := S))).eval s := by
  have e := map_eq_of_lifts_eqLocus hh
  have h1 : evalAuxWittPoly (PrimeCoordinates.PrimeFieldClosure p) c x r ((h.map (chartCoeffZeroMap (PrimeCoordinates.PrimeFieldClosure p) c)).eval w) =
      ((h.map (chartCoeffZeroMap (PrimeCoordinates.PrimeFieldClosure p) c)).map
        (evalAuxWittPoly (PrimeCoordinates.PrimeFieldClosure p) c x r).toRingHom).eval s := by
    have e2 := Polynomial.eval₂_hom (p := h.map (chartCoeffZeroMap (PrimeCoordinates.PrimeFieldClosure p) c))
      (evalAuxWittPoly (PrimeCoordinates.PrimeFieldClosure p) c x r).toRingHom w
    rw [← Polynomial.eval_map] at e2
    rw [← hw]
    exact e2.symm
  rw [h1, Polynomial.map_map, e, ← Polynomial.map_map]

private theorem sum_mem_lifts_agreement {c : Bool} {x : CoordinateFamily p (AtlasAssembly 𝒞 d₀ d') S} {r : S}
    (hu : IsUnit ((x (den c)).coeff 0)) {n : ℕ} (t : Fin n → AtlasAssembly 𝒞 d₀ d')
    (ht : ∀ k, isCopyCoord c (t k)) :
    ∑ k : Fin n, Polynomial.C (X (t k) : CoordPoly 𝒞 d₀ d') * Polynomial.X ^ (k : ℕ) ∈
      Polynomial.lifts (agreementSubring c x r).subtype :=
  sum_monomials_mem_lifts _ _ fun k => ⟨⟨X (t k), X_mem_agreementSubring r hu (ht k)⟩, rfl⟩

end HeightEstimates9

section AnalyticEstimates

variable {p : ℕ} [Fact p.Prime]

private theorem map_eval_int_poly {A B σ : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (g : σ → A) (F : MvPolynomial σ ℤ) :
    φ (eval₂Hom (Int.castRingHom A) g F) = MvPolynomial.aeval (fun i => φ (g i)) F := by
  induction F using MvPolynomial.induction_on with
  | C n => simp
  | add f₁ f₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | mul_X f i hf => simp only [map_mul, hf, eval₂Hom_X', aeval_X]

private theorem natDegree_monic_sum {R : Type*} [CommRing R] [Nontrivial R] (d : ℕ)
    (f : Fin d → R) :
    (Polynomial.X ^ d + ∑ k : Fin d, Polynomial.C (f k) * Polynomial.X ^ (k : ℕ)).natDegree =
      d := by
  rw [Polynomial.natDegree_add_eq_left_of_degree_lt (by
    rw [Polynomial.degree_X_pow]; exact Polynomial.degree_sum_fin_lt _), Polynomial.natDegree_X_pow]

private theorem natDegree_sum_le2 {R : Type*} [CommRing R] (d : ℕ) (f : Fin d → R) :
    (∑ k : Fin d, Polynomial.C (f k) * Polynomial.X ^ (k : ℕ)).natDegree ≤ d :=
  Polynomial.natDegree_le_of_degree_le (le_of_lt (Polynomial.degree_sum_fin_lt _))

variable {S : Type} [Field S] [CharP S p] [Algebra (PrimeCoordinates.PrimeFieldClosure p) S]

private theorem auxEval_coordZeroRatio {c : Bool} (x : CoordinateFamily p (AtlasAssembly 𝒞 d₀ d') S) (r : S)
    (hu : IsUnit ((x (den c)).coeff 0)) {t : AtlasAssembly 𝒞 d₀ d'} (ht : isCopyCoord c t) :
    evalAuxWittPoly (PrimeCoordinates.PrimeFieldClosure p) c x r (coordZeroRatio (PrimeCoordinates.PrimeFieldClosure p) t) = (dehomogenizedPoint x t).coeff 0 := by
  rw [(normalize_coeff_zero_one x ht hu).1, coordZeroRatio, wittVar, trueVariable, map_mul, evalAuxWittPoly, aeval_X, aeval_X]
  rfl

private theorem auxEval_coordOneRatio {c : Bool} (x : CoordinateFamily p (AtlasAssembly 𝒞 d₀ d') S) (r : S)
    (hu : IsUnit ((x (den c)).coeff 0)) {t : AtlasAssembly 𝒞 d₀ d'} (ht : isCopyCoord c t) :
    evalAuxWittPoly (PrimeCoordinates.PrimeFieldClosure p) c x r (coordOneRatio (PrimeCoordinates.PrimeFieldClosure p) p c t) = (dehomogenizedPoint x t).coeff 1 := by
  rw [(normalize_coeff_zero_one x ht hu).2, coordOneRatio, wittVar, wittVar, wittVar, trueVariable]
  simp only [map_sub, map_mul, map_pow, evalAuxWittPoly, aeval_X]
  rfl

private theorem auxEval_minpolyCoeffZero {c : Bool} (x : CoordinateFamily p (AtlasAssembly 𝒞 d₀ d') S) (r : S)
    (hu : IsUnit ((x (den c)).coeff 0)) (k : Fin (d₀ + 1)) :
    evalAuxWittPoly (PrimeCoordinates.PrimeFieldClosure p) c x r (minpolyCoeffZero (𝒞 := 𝒞) (d' := d') (PrimeCoordinates.PrimeFieldClosure p) c k) =
      (((baseMinpoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (evalAtPoint3 x)).coeff k).coeff 0 ∧
    evalAuxWittPoly (PrimeCoordinates.PrimeFieldClosure p) c x r (minpolyCoeffOne (𝒞 := 𝒞) (d' := d') (PrimeCoordinates.PrimeFieldClosure p) p c k) =
      (((baseMinpoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (evalAtPoint3 x)).coeff k).coeff 1 := by
  rw [Polynomial.coeff_map, baseMinpoly, coeff_x_pow_add_sum_c_mul_x_pow, minpolyCoeffZero, minpolyCoeffOne]
  by_cases h : (k : ℕ) < d₀
  · simp only [dite_eq_left h]
    rw [evalAtPoint3, eval₂Hom_X']
    exact ⟨auxEval_coordZeroRatio x r hu rfl, auxEval_coordOneRatio x r hu rfl⟩
  · have hk : (k : ℕ) = d₀ := by omega
    simp [dite_eq_right h, ite_eq_left hk, WittVector.one_coeff_eq_of_pos]

private theorem auxEval_thetaRepCoeffZero {c : Bool} (x : CoordinateFamily p (AtlasAssembly 𝒞 d₀ d') S) (r : S)
    (hu : IsUnit ((x (den c)).coeff 0)) (a : 𝒞.θ) (k : Fin (d₀ + 1)) :
    evalAuxWittPoly (PrimeCoordinates.PrimeFieldClosure p) c x r (thetaRepCoeffZero (d' := d') (PrimeCoordinates.PrimeFieldClosure p) c a k) =
      (((thetaRepPoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c a).map (evalAtPoint3 x)).coeff k).coeff 0 ∧
    evalAuxWittPoly (PrimeCoordinates.PrimeFieldClosure p) c x r (thetaRepCoeffOne (d' := d') (PrimeCoordinates.PrimeFieldClosure p) p c a k) =
      (((thetaRepPoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c a).map (evalAtPoint3 x)).coeff k).coeff 1 := by
  rw [Polynomial.coeff_map, thetaRepPoly, coeff_sum_fin_c_mul_x_pow, thetaRepCoeffZero, thetaRepCoeffOne]
  by_cases h : (k : ℕ) < d₀
  · simp only [dite_eq_left h]
    rw [evalAtPoint3, eval₂Hom_X']
    exact ⟨auxEval_coordZeroRatio x r hu rfl, auxEval_coordOneRatio x r hu rfl⟩
  · simp [dite_eq_right h]

end AnalyticEstimates

section Homogenize

private theorem aeval_homogenize5 {K S ι : Type} [CommRing K] [CommRing S]
    [Algebra K S] {dep : ι → ℕ} (g : ℕ) (P : CoordPolynomial K dep)
    (hP : ∀ m ∈ P.support, wittCoordWeight6 m ≤ g) (B : S) (z : CoordIndex dep → S) :
    aeval (Sum.elim (fun v => B ^ v.1.2 * z v) fun _ => B) (homogenizeWittWeight K g P) =
      B ^ g * aeval z P := by
  classical
  conv_rhs => rw [P.as_sum]
  rw [homogenizeWittWeight, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [aeval_monomial, aeval_monomial, Finsupp.prod_add_index' (fun _ => pow_zero _)
    (fun _ _ _ => pow_add _ _ _), Finsupp.prod_mapDomain_index_inj Sum.inl_injective]
  simp only [Finsupp.prod_single_index, pow_zero]
  have key : (m.prod fun v k => (Sum.elim (fun v => B ^ v.1.2 * z v) (fun _ => B)
      (Sum.inl v : CoordIndex dep ⊕ Unit)) ^ k) = B ^ wittCoordWeight6 m * m.prod fun v k => z v ^ k := by
    simp only [Sum.elim_inl, mul_pow, ← pow_mul]
    rw [Finsupp.prod_mul]
    congr 1
    rw [Finsupp.prod, wittCoordWeight6, Finsupp.sum, Finset.prod_pow_eq_pow_sum]
  rw [key]
  simp only [Sum.elim_inr]
  have hB : B ^ g = B ^ wittCoordWeight6 m * B ^ (g - wittCoordWeight6 m) := by
    rw [← pow_add, Nat.add_sub_cancel' (hP m hm)]
  rw [hB]
  ring

end Homogenize

theorem reduction_weighted_identity {p : ℕ} [Fact p.Prime] {g e a b : ℕ} {a₀ : 𝒞.θ} {c : Bool}
    {P : 𝒞.Φ → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) 𝒞.depth} (hP : 𝒞.IsAdmissibleForms p g e b P)
    {S : Type} [Field S] [Algebra (PrimeCoordinates.PrimeFieldClosure p) S] (x : CoordinateFamily p (AtlasAssembly 𝒞 d₀ d') S)
    (ρ : WittVector p S)
    (hVanish47 : ∀ i, evalAtPoint3 x (copyEquation (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g c i) = 0)
    (hu : IsUnit ((x (den c)).coeff 0))
    (hρ : ((extMinpoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (evalAtPoint3 x)).eval ρ = 0) :
    evalAuxWittPoly (PrimeCoordinates.PrimeFieldClosure p) c x (ρ.coeff 0) (wittWeightedPower (PrimeCoordinates.PrimeFieldClosure p) p g a b a₀ c P) =
      rootContribution g a b a₀ c P x ρ := by
  have : CharP S p :=
    charP_of_injective_algebraMap (algebraMap (PrimeCoordinates.PrimeFieldClosure p) S).injective p
  set φ := evalAuxWittPoly (PrimeCoordinates.PrimeFieldClosure p) c x (ρ.coeff 0) with hφ
  have hRoot5 : φ (falseVariable (PrimeCoordinates.PrimeFieldClosure p)) = ρ.coeff 0 := by
    rw [hφ, evalAuxWittPoly, falseVariable, aeval_X]
    rfl
  set exceptionRateNNReal := ((embeddingPoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (evalAtPoint3 x)).eval ρ with hEvalEq24
  have hprim : embeddingPoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c ∈
      Polynomial.lifts (agreementSubring c x (ρ.coeff 0)).subtype :=
    sum_mem_lifts_agreement hu _ fun _ => rfl
  have hCoeffAux : φ (specializedRootExpr (PrimeCoordinates.PrimeFieldClosure p) c) = exceptionRateNNReal.coeff 0 := by
    rw [specializedRootExpr, auxEval_polynomial_eval hprim _ _ hRoot5, coeff_zero_eval_eq_eval_map]
  have hPolyMem : baseMinpoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c ∈
      Polynomial.lifts (agreementSubring c x (ρ.coeff 0)).subtype :=
    Subsemiring.add_mem _ (Polynomial.X_pow_mem_lifts _ _) (sum_mem_lifts_agreement hu _ fun _ => rfl)
  have hA : φ (minpolyDerivAtRoot (PrimeCoordinates.PrimeFieldClosure p) c) =
      ((Polynomial.derivative ((baseMinpoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (evalAtPoint3 x))).eval
        exceptionRateNNReal).coeff 0 := by
    rw [minpolyDerivAtRoot, auxEval_polynomial_eval (derivative_mem_lifts _ hPolyMem) _ _ hCoeffAux,
      coeff_zero_eval_eq_eval_map (Polynomial.derivative ((baseMinpoly c).map (evalAtPoint3 x))) exceptionRateNNReal,
      Polynomial.derivative_map]
  have hZeroSet2 : ((baseMinpoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (evalAtPoint3 x)).eval exceptionRateNNReal = 0 := by
    set M := (extMinpoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (evalAtPoint3 x) with hM
    set Q := ((baseMinpoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).comp (embeddingPoly c)).map (evalAtPoint3 x)
      with hQ
    have hMLe3 : M.Monic := (extMinpoly_monic c).map _
    have hMAux4 : M.natDegree = d' := by
      rw [hM, (extMinpoly_monic c).natDegree_map, extMinpoly, natDegree_monic_sum]
    have hR : Q %ₘ M = 0 := by
      refine Polynomial.ext fun k => ?_
      rw [Polynomial.coeff_zero]
      by_cases hk : k < d'
      · have := hVanish47 (Sum.inl ⟨k, hk⟩)
        rw [copyEquation, reducedCoords2, remCoeffs, ← Polynomial.coeff_map,
          Polynomial.map_modByMonic _ (extMinpoly_monic c)] at this
        simpa using this
      · apply Polynomial.coeff_eq_zero_of_degree_lt
        refine lt_of_lt_of_le (Polynomial.degree_modByMonic_lt _ hMLe3) ?_
        rw [Polynomial.degree_eq_natDegree hMLe3.ne_zero, hMAux4]
        exact_mod_cast not_lt.1 hk
    have hsplit := Polynomial.modByMonic_add_div Q M
    rw [hR, zero_add] at hsplit
    have hQEvalZero2 : Q.eval ρ = 0 := by
      rw [← hsplit, Polynomial.eval_mul, hρ, zero_mul]
    rwa [hQ, Polynomial.map_comp, Polynomial.eval_comp] at hQEvalZero2
  have hy : ∀ a, copyPointAt c x ρ (Sum.inl a) =
      ((thetaRepPoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c a).map (evalAtPoint3 x)).eval exceptionRateNNReal := by
    intro a
    simp only [copyPointAt, coordinatePolynomial2, Sum.elim_inl, baseElementPoly, thetaRepPoly, Polynomial.map_sum,
      Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X, hEvalEq24]
  have hCoeffAux8 : ∀ a, thetaRepPoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c a ∈
      Polynomial.lifts (agreementSubring c x (ρ.coeff 0)).subtype :=
    fun a => sum_mem_lifts_agreement hu _ fun _ => rfl
  have hConstantTerm : ∀ a, φ (thetaExprCoeffZero (PrimeCoordinates.PrimeFieldClosure p) c a) = (copyPointAt c x ρ (Sum.inl a)).coeff 0 := by
    intro a
    rw [thetaExprCoeffZero, auxEval_polynomial_eval (hCoeffAux8 a) _ _ hCoeffAux, hy,
      coeff_zero_eval_eq_eval_map ((thetaRepPoly c a).map (evalAtPoint3 x)) exceptionRateNNReal]
  have hPowerEstimate3 : ∀ a, φ (thetaExprCoeffOneNum (PrimeCoordinates.PrimeFieldClosure p) p c a) =
      φ (minpolyDerivAtRoot (PrimeCoordinates.PrimeFieldClosure p) c) ^ p * (copyPointAt c x ρ (Sum.inl a)).coeff 1 := by
    intro a
    obtain ⟨-, -, hVal2⟩ := Classical.choose_spec (exists_witt_eval_coeff_one_polynomial d₀ p)
    set hEq7 := (baseMinpoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (evalAtPoint3 x)
    set hW := (thetaRepPoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c a).map (evalAtPoint3 x) with hHeightEq6
    have hcd : hEq7.natDegree ≤ d₀ :=
      Polynomial.natDegree_map_le.trans (by rw [baseMinpoly, natDegree_monic_sum])
    have hHAux6 : hW.natDegree ≤ d₀ := Polynomial.natDegree_map_le.trans (natDegree_sum_le2 _ _)
    have hCoeffEq7 := hVal2 S hEq7 exceptionRateNNReal hcd
    have hEq8 := hVal2 S hW exceptionRateNNReal hHAux6
    rw [hZeroSet2, WittVector.zero_coeff] at hCoeffEq7
    have hD : φ (((Polynomial.derivative (thetaRepPoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c a)).map
        (chartCoeffZeroMap (PrimeCoordinates.PrimeFieldClosure p) c)).eval (specializedRootExpr (PrimeCoordinates.PrimeFieldClosure p) c)) =
        ((Polynomial.derivative hW).eval exceptionRateNNReal).coeff 0 := by
      rw [auxEval_polynomial_eval (derivative_mem_lifts _ (hCoeffAux8 a)) _ _ hCoeffAux,
        coeff_zero_eval_eq_eval_map (Polynomial.derivative hW) exceptionRateNNReal, hHeightEq6, Polynomial.derivative_map]
    have hWitness2 : φ (minpolyEvalCoeffOne (𝒞 := 𝒞) (d₀ := d₀) (d' := d') (PrimeCoordinates.PrimeFieldClosure p) p c) =
        MvPolynomial.aeval (Sum.elim (Sum.elim (fun k : Fin (d₀ + 1) => (hEq7.coeff k).coeff 0)
          (fun k : Fin (d₀ + 1) => (hEq7.coeff k).coeff 1)) fun _ => exceptionRateNNReal.coeff 0)
          (Classical.choose (exists_witt_eval_coeff_one_polynomial d₀ p)) := by
      rw [minpolyEvalCoeffOne, wittEvalCoeffOnePoly]
      refine (map_eval_int_poly (φ : AuxWittPoly 𝒞 d₀ d' (PrimeCoordinates.PrimeFieldClosure p) →+* S) _ _).trans
        (congrArg (fun f => MvPolynomial.aeval f (Classical.choose (exists_witt_eval_coeff_one_polynomial d₀ p)))
          (funext fun w => ?_))
      rcases w with (k | k) | u
      · simp only [Sum.elim_inl, RingHom.coe_coe]
        exact (auxEval_minpolyCoeffZero x (ρ.coeff 0) hu k).1
      · simp only [Sum.elim_inl, Sum.elim_inr, RingHom.coe_coe]
        exact (auxEval_minpolyCoeffZero x (ρ.coeff 0) hu k).2
      · simpa using hCoeffAux
    have hTLeH3 : φ (thetaRepEvalCoeffOne (𝒞 := 𝒞) (d₀ := d₀) (d' := d') (PrimeCoordinates.PrimeFieldClosure p) p c a) =
        MvPolynomial.aeval (Sum.elim (Sum.elim (fun k : Fin (d₀ + 1) => (hW.coeff k).coeff 0)
          (fun k : Fin (d₀ + 1) => (hW.coeff k).coeff 1)) fun _ => exceptionRateNNReal.coeff 0)
          (Classical.choose (exists_witt_eval_coeff_one_polynomial d₀ p)) := by
      rw [thetaRepEvalCoeffOne, wittEvalCoeffOnePoly]
      refine (map_eval_int_poly (φ : AuxWittPoly 𝒞 d₀ d' (PrimeCoordinates.PrimeFieldClosure p) →+* S) _ _).trans
        (congrArg (fun f => MvPolynomial.aeval f (Classical.choose (exists_witt_eval_coeff_one_polynomial d₀ p)))
          (funext fun w => ?_))
      rcases w with (k | k) | u
      · simp only [Sum.elim_inl, RingHom.coe_coe]
        exact (auxEval_thetaRepCoeffZero x (ρ.coeff 0) hu a k).1
      · simp only [Sum.elim_inl, Sum.elim_inr, RingHom.coe_coe]
        exact (auxEval_thetaRepCoeffZero x (ρ.coeff 0) hu a k).2
      · simpa using hCoeffAux
    rw [thetaExprCoeffOneNum, map_add, map_mul, map_mul, map_pow, map_pow, map_neg, hD, hWitness2, hTLeH3, hA, hy a]
    linear_combination (-(((Polynomial.derivative hEq7).eval exceptionRateNNReal).coeff 0 ^ p)) * hEq8 +
      (((Polynomial.derivative hW).eval exceptionRateNNReal).coeff 0 ^ p) * hCoeffEq7
  have hHigh : ∀ j,
      φ (etaExpr (PrimeCoordinates.PrimeFieldClosure p) c j) = (copyPointAt c x ρ (Sum.inr j)).coeff 0 := by
    intro j
    rw [etaExpr, auxEval_polynomial_eval
      (h := polyOfCoeffs12 fun k => X (extVarCoord c j k))
      (sum_mem_lifts_agreement hu (fun k => extVarCoord c j k) fun _ => rfl) _ _ hRoot5,
      ← coeff_zero_eval_eq_eval_map]
    rfl
  have hBezout : ∀ f, φ (phiExpr (PrimeCoordinates.PrimeFieldClosure p) c f) =
      (((formCoeffPoly c f).map (evalAtPoint3 x)).eval ρ).coeff 0 := by
    intro f
    rw [phiExpr, auxEval_polynomial_eval
      (h := formCoeffPoly c f)
      (sum_mem_lifts_agreement hu (fun k => formCoeffCoord c f k) fun _ => rfl) _ _ hRoot5,
      coeff_zero_eval_eq_eval_map]
  have hhom : ∀ f,
      φ (aeval (wittChartSubst (PrimeCoordinates.PrimeFieldClosure p) p c) (homogenizeWittWeight (PrimeCoordinates.PrimeFieldClosure p) g (P f))) =
        φ (minpolyDerivAtRoot (PrimeCoordinates.PrimeFieldClosure p) c) ^ (p * g) *
          ev (PrimeCoordinates.PrimeFieldClosure p) 𝒞.depth (copyPointAt c x ρ) (P f) := by
    intro f
    have hdeg : ∀ m ∈ (P f).support, wittCoordWeight6 m ≤ g := by
      intro m hm
      have h1 := le_weightedTotalDegree (fun v : CoordIndex 𝒞.depth => v.1.2) hm
      have h2 := (hP.1 f).2.2
      have h3 : wittCoordWeight6 m = Finsupp.weight (fun v : CoordIndex 𝒞.depth => v.1.2) m := by
        rw [wittCoordWeight6, Finsupp.weight_apply]
        exact Finsupp.sum_congr fun v _ => by simp [mul_comm]
      omega
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    have hsub : (fun i => φ (wittChartSubst (d₀ := d₀) (d' := d') (PrimeCoordinates.PrimeFieldClosure p) p c i)) =
        Sum.elim (fun v => (φ (minpolyDerivAtRoot (PrimeCoordinates.PrimeFieldClosure p) c) ^ p) ^ v.1.2 *
          (copyPointAt c x ρ v.1.1).coeff v.1.2) fun _ => φ (minpolyDerivAtRoot (PrimeCoordinates.PrimeFieldClosure p) c) ^ p := by
      funext w
      rcases w with ⟨⟨a | j, l⟩, hl⟩ | u
      · rcases l with _ | _ | l
        · show φ (if (0 : ℕ) = 0 then thetaExprCoeffZero (PrimeCoordinates.PrimeFieldClosure p) c a
              else thetaExprCoeffOneNum (PrimeCoordinates.PrimeFieldClosure p) p c a) =
            (φ (minpolyDerivAtRoot (PrimeCoordinates.PrimeFieldClosure p) c) ^ p) ^ 0 * (copyPointAt c x ρ (Sum.inl a)).coeff 0
          rw [ite_eq_left rfl, hConstantTerm, pow_zero, one_mul]
        · show φ (if (1 : ℕ) = 0 then thetaExprCoeffZero (PrimeCoordinates.PrimeFieldClosure p) c a
              else thetaExprCoeffOneNum (PrimeCoordinates.PrimeFieldClosure p) p c a) =
            (φ (minpolyDerivAtRoot (PrimeCoordinates.PrimeFieldClosure p) c) ^ p) ^ 1 * (copyPointAt c x ρ (Sum.inl a)).coeff 1
          rw [ite_eq_right one_ne_zero, hPowerEstimate3, pow_one]
        · exact absurd (show l + 2 < 2 from hl) (by omega)
      · rcases l with _ | l
        · show φ (etaExpr (PrimeCoordinates.PrimeFieldClosure p) c j) =
            (φ (minpolyDerivAtRoot (PrimeCoordinates.PrimeFieldClosure p) c) ^ p) ^ 0 * (copyPointAt c x ρ (Sum.inr j)).coeff 0
          rw [hHigh, pow_zero, one_mul]
        · exact absurd (show l + 1 < 1 from hl) (by omega)
      · show φ (minpolyDerivAtRoot (PrimeCoordinates.PrimeFieldClosure p) c ^ p) = φ (minpolyDerivAtRoot (PrimeCoordinates.PrimeFieldClosure p) c) ^ p
        rw [map_pow]
    rw [hsub, aeval_homogenize5 g (P f) hdeg, ← pow_mul]
    rfl
  have hA' : φ (minpolyDerivAtRoot (PrimeCoordinates.PrimeFieldClosure p) c) =
      (((Polynomial.derivative (baseMinpoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c)).map (evalAtPoint3 x)).eval
        exceptionRateNNReal).coeff 0 := by
    rw [hA, Polynomial.derivative_map]
  rw [wittWeightedPower, map_mul, map_pow, map_pow, map_sum, hConstantTerm, rootContribution, ← hA']
  simp only [map_mul, map_pow, hBezout, hhom,
    mul_left_comm _ (φ (minpolyDerivAtRoot (PrimeCoordinates.PrimeFieldClosure p) c) ^ (p * g)), ← Finset.mul_sum, mul_pow,
    ← pow_mul]

end ArithmeticCore.AbelianHeights2
