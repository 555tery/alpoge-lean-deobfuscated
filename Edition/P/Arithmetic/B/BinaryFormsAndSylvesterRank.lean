/- Reading edition
Relates divisibility of binary forms to dehomogenization and bounds the rank of a
Sylvester matrix using common divisors and the polynomial gcd.
-/

import P.Arithmetic.H.HeightBoundReductionFramework

noncomputable section
namespace ArithmeticCore.D
open NumberField Polynomial AuxiliaryTheory
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

section FieldEstimates
variable {R : Type} [CommRing R]

def dehomogenize : MvPolynomial (Fin 2) R →+* R[X] := MvPolynomial.eval₂Hom Polynomial.C ![1, Polynomial.X]

private theorem weight_one_fin_two5 (m : Fin 2 →₀ ℕ) : Finsupp.weight 1 m = m 0 + m 1 := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [Fin.sum_univ_two]

theorem support_exponent_sum_eq_of_homogeneous {P : MvPolynomial (Fin 2) R} {n : ℕ} (hP : P.IsHomogeneous n)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ P.support) : m 0 + m 1 = n := by
  rw [← weight_one_fin_two5]
  exact hP (MvPolynomial.mem_support_iff.1 hm)

theorem coeff_dehomogenize3 (P : MvPolynomial (Fin 2) R) (k : ℕ) :
    (dehomogenize P).coeff k = ∑ m ∈ P.support, if k = m 1 then P.coeff m else 0 := by
  rw [dehomogenize, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq', Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul]
  rw [Polynomial.coeff_C_mul_X_pow]

theorem coeff_homogeneous_dehomogenize {P : MvPolynomial (Fin 2) R} {n : ℕ} (hP : P.IsHomogeneous n)
    (m : Fin 2 →₀ ℕ) (hm : m 0 + m 1 = n) : (dehomogenize P).coeff (m 1) = P.coeff m := by
  rw [coeff_dehomogenize3]
  have key : ∀ b ∈ P.support, m 1 = b 1 → b = m := by
    intro b hb hSizeEq2
    have := support_exponent_sum_eq_of_homogeneous hP hb
    ext i
    fin_cases i <;> simp <;> omega
  by_cases hmem : m ∈ P.support
  · rw [Finset.sum_eq_single m (fun b hb hSizeEq2 => if_neg fun h => hSizeEq2 (key b hb h))
      (fun h => absurd hmem h), if_pos rfl]
  · have h0 : P.coeff m = 0 := by
      by_contra h
      exact hmem (MvPolynomial.mem_support_iff.2 h)
    rw [h0]
    refine Finset.sum_eq_zero fun b hb => ?_
    split_ifs with h
    · rw [key b hb h] at hb
      exact absurd hb hmem
    · rfl

theorem exists_coeff_dehomogenize {P : MvPolynomial (Fin 2) R} {n : ℕ} (hP : P.IsHomogeneous n) (k : ℕ) :
    ∃ m, (dehomogenize P).coeff k = P.coeff m := by
  refine ⟨Finsupp.single 0 (n - k) + Finsupp.single 1 k, ?_⟩
  by_cases hk : k ≤ n
  · have := coeff_homogeneous_dehomogenize hP (Finsupp.single 0 (n - k) + Finsupp.single 1 k)
      (by simp; omega)
    simpa using this
  · rw [coeff_dehomogenize3]
    have h1 : P.coeff (Finsupp.single 0 (n - k) + Finsupp.single 1 k) = 0 := by
      by_contra h
      have := support_exponent_sum_eq_of_homogeneous hP (MvPolynomial.mem_support_iff.2 h)
      simp at this
      omega
    rw [h1]
    refine Finset.sum_eq_zero fun b hb => if_neg fun h => ?_
    have := support_exponent_sum_eq_of_homogeneous hP hb
    omega

theorem dehomogenize_injective_of_hom {P Q : MvPolynomial (Fin 2) R} {n : ℕ} (hP : P.IsHomogeneous n)
    (hQ : Q.IsHomogeneous n) (h : dehomogenize P = dehomogenize Q) : P = Q := by
  ext m
  by_cases hm : m 0 + m 1 = n
  · rw [← coeff_homogeneous_dehomogenize hP m hm, ← coeff_homogeneous_dehomogenize hQ m hm, h]
  · have h1 : P.coeff m = 0 := by
      by_contra h'
      exact hm (support_exponent_sum_eq_of_homogeneous hP (MvPolynomial.mem_support_iff.2 h'))
    have h2 : Q.coeff m = 0 := by
      by_contra h'
      exact hm (support_exponent_sum_eq_of_homogeneous hQ (MvPolynomial.mem_support_iff.2 h'))
    rw [h1, h2]

theorem eval_zero_one_eq_dehom_coeff {P : MvPolynomial (Fin 2) R} {n : ℕ} (hP : P.IsHomogeneous n) :
    MvPolynomial.eval ![0, 1] P = (dehomogenize P).coeff n := by
  rw [MvPolynomial.eval_eq', coeff_dehomogenize3]
  refine Finset.sum_congr rfl fun m hm => ?_
  have := support_exponent_sum_eq_of_homogeneous hP hm
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one]
  by_cases h0 : m 0 = 0
  · rw [h0, pow_zero, mul_one, if_pos (by omega)]
  · rw [zero_pow h0, mul_zero, if_neg (by omega)]

theorem natDegree_dehomogenize_le (P : MvPolynomial (Fin 2) R) :
    (dehomogenize P).natDegree ≤ P.totalDegree := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [coeff_dehomogenize3]
  refine Finset.sum_eq_zero fun m hm => if_neg fun h => ?_
  have h1 := MvPolynomial.le_totalDegree hm
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at h1
  omega

theorem map_dehomogenize {S : Type} [CommRing S] (f : R →+* S) (P : MvPolynomial (Fin 2) R) :
    (dehomogenize P).map f = dehomogenize (MvPolynomial.map f P) := by
  have h : (Polynomial.mapRingHom f).comp dehomogenize = dehomogenize.comp (MvPolynomial.map f) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [dehomogenize]
    · intro i
      fin_cases i <;> simp [dehomogenize]
  exact RingHom.congr_fun h P

end FieldEstimates

section Homogenize
variable {K : Type} [Field K]

theorem dehomogenize_degree_of_dvd {Δ h : BinaryPolynomial K} {n : ℕ} (hΔ : Δ.IsHomogeneous n)
    (hPairZeroOne : MvPolynomial.eval ![0, 1] Δ ≠ 0) (hh : h ∣ Δ) : h.totalDegree ≤ (dehomogenize h).natDegree := by
  obtain ⟨q, rfl⟩ := hh
  have hNonzero : h * q ≠ 0 := fun h0 => hPairZeroOne (by rw [h0, map_zero])
  have hhNe : h ≠ 0 := left_ne_zero_of_mul hNonzero
  have hQNeZero : q ≠ 0 := right_ne_zero_of_mul hNonzero
  have hc : (dehomogenize (h * q)).coeff n ≠ 0 := by rwa [← eval_zero_one_eq_dehom_coeff hΔ]
  have hIndexWeightEq : (dehomogenize (h * q)).natDegree = n :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ((natDegree_dehomogenize_le _).trans hΔ.totalDegree_le) hc
  have hTotalDeg : (h * q).totalDegree = n := hΔ.totalDegree hNonzero
  rw [MvPolynomial.totalDegree_mul_of_isDomain hhNe hQNeZero] at hTotalDeg
  have hne' : dehomogenize (h * q) ≠ 0 := fun h0 => hc (by rw [h0, Polynomial.coeff_zero])
  rw [map_mul] at hIndexWeightEq hne'
  rw [Polynomial.natDegree_mul (left_ne_zero_of_mul hne') (right_ne_zero_of_mul hne')] at hIndexWeightEq
  have := natDegree_dehomogenize_le h
  have := natDegree_dehomogenize_le q
  omega

def homogenizeToDegree7 (k : ℕ) (g : K[X]) : BinaryPolynomial K :=
  ∑ i ∈ Finset.range (k + 1), MvPolynomial.C (g.coeff i) * MvPolynomial.X 0 ^ (k - i) * MvPolynomial.X 1 ^ i

theorem homogenize_to_degree_is_homogeneous (k : ℕ) (g : K[X]) : (homogenizeToDegree7 k g).IsHomogeneous k := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i hi => ?_
  have hi' : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have := ((MvPolynomial.isHomogeneous_C (Fin 2) (g.coeff i)).mul
    (MvPolynomial.isHomogeneous_X_pow (0 : Fin 2) (k - i))).mul (MvPolynomial.isHomogeneous_X_pow (1 : Fin 2) i)
  convert this using 1
  omega

theorem dehomogenize_homogenize_of_nat_degree_le {k : ℕ} {g : K[X]} (hg : g.natDegree ≤ k) :
    dehomogenize (homogenizeToDegree7 k g) = g := by
  rw [homogenizeToDegree7, map_sum]
  conv_rhs => rw [g.as_sum_range' (k + 1) (Nat.lt_succ_of_le hg)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [dehomogenize, Polynomial.C_mul_X_pow_eq_monomial]

theorem homogenize_dvd_of_dvd {P : BinaryPolynomial K} {n : ℕ} (hP : P.IsHomogeneous n) {g : K[X]} (hg : g ∣ dehomogenize P) :
    homogenizeToDegree7 g.natDegree g ∣ P := by
  obtain ⟨r, hr⟩ := hg
  by_cases h0 : dehomogenize P = 0
  · have : P = 0 := dehomogenize_injective_of_hom hP (MvPolynomial.isHomogeneous_zero _ _ n) (by rw [h0, map_zero])
    rw [this]
    exact dvd_zero _
  have hg0 : g ≠ 0 := fun h => h0 (by rw [hr, h, zero_mul])
  have hr0 : r ≠ 0 := fun h => h0 (by rw [hr, h, mul_zero])
  have hIndexWeightEq : g.natDegree + r.natDegree ≤ n := by
    rw [← Polynomial.natDegree_mul hg0 hr0, ← hr]
    exact (natDegree_dehomogenize_le P).trans hP.totalDegree_le
  refine ⟨MvPolynomial.X 0 ^ (n - g.natDegree - r.natDegree) * homogenizeToDegree7 r.natDegree r, ?_⟩
  refine dehomogenize_injective_of_hom hP ?_ ?_
  · have := (homogenize_to_degree_is_homogeneous g.natDegree g).mul
      ((MvPolynomial.isHomogeneous_X_pow (0 : Fin 2) (n - g.natDegree - r.natDegree)).mul
        (homogenize_to_degree_is_homogeneous r.natDegree r))
    convert this using 1
    omega
  · rw [map_mul, map_mul, map_pow, dehomogenize_homogenize_of_nat_degree_le le_rfl, dehomogenize_homogenize_of_nat_degree_le le_rfl, hr]
    simp [dehomogenize]

theorem homogeneous_rank_bound [DecidableEq K] {Δ Φ : BinaryPolynomial K} {D e c μ : ℕ} (hΔ : Δ.IsHomogeneous D) (hΦ : Φ.IsHomogeneous e)
    (hR : ∀ h : BinaryPolynomial K, h ∣ Δ → h ∣ Φ → h.totalDegree + c < μ) (hNonzero : dehomogenize Δ ≠ 0) :
    (gcd (dehomogenize Φ) (dehomogenize Δ)).natDegree + c < μ := by
  set g := gcd (dehomogenize Φ) (dehomogenize Δ) with hgDef
  have hg0 : g ≠ 0 := fun h => hNonzero (by rw [hgDef, gcd_eq_zero_iff] at h; exact h.2)
  have hne' : homogenizeToDegree7 g.natDegree g ≠ 0 := by
    intro h
    apply hg0
    rw [← dehomogenize_homogenize_of_nat_degree_le (le_refl g.natDegree), h, map_zero]
  have := hR _ (homogenize_dvd_of_dvd hΔ (gcd_dvd_right _ _)) (homogenize_dvd_of_dvd hΦ (gcd_dvd_left _ _))
  rwa [(homogenize_to_degree_is_homogeneous g.natDegree g).totalDegree hne'] at this

end Homogenize

section GradedRankFunction
variable {R : Type} [CommRing R]

def polynomialOfVector {n : ℕ} (v : Fin n → R) : R[X] := ∑ j : Fin n, Polynomial.monomial (j : ℕ) (v j)

theorem coeff_polynomial_of_vector {n : ℕ} (v : Fin n → R) (i : ℕ) :
    (polynomialOfVector v).coeff i = if h : i < n then v ⟨i, h⟩ else 0 := by
  rw [polynomialOfVector, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i, h⟩ (fun b _ hb => if_neg fun e => hb (Fin.ext e)) (by simp), if_pos rfl]
  · exact Finset.sum_eq_zero fun b _ => if_neg fun (e : (b : ℕ) = i) => h (e ▸ b.2)

theorem polynomial_of_coeff_vector {n : ℕ} {p : R[X]} (hp : ∀ i, n ≤ i → p.coeff i = 0) :
    polynomialOfVector (fun j : Fin n => p.coeff j) = p := by
  ext i
  rw [coeff_polynomial_of_vector]
  split_ifs with h
  · rfl
  · exact (hp i (not_lt.1 h)).symm

theorem coeff_mul_eq_zero_of_degree_bound {p q : R[X]} {a b : ℕ} (hp : ∀ i, a ≤ i → p.coeff i = 0) (hq : q.natDegree ≤ b)
    (i : ℕ) (hi : a + b ≤ i) : (p * q).coeff i = 0 := by
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hx' := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  by_cases h : a ≤ x.1
  · rw [hp _ h, zero_mul]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := q) (n := x.2) (by omega), mul_zero]

def sylvesterColumn (e D : ℕ) (δ φ : R[X]) : Fin (e + D) → R[X] :=
  Fin.addCases (fun j : Fin e => X ^ (j : ℕ) * δ) (fun j : Fin D => X ^ (j : ℕ) * φ)

def sylvesterMatrix (e D : ℕ) (δ φ : R[X]) : Matrix (Fin (e + D)) (Fin (e + D)) R :=
  Matrix.of fun i j => (sylvesterColumn e D δ φ j).coeff i

theorem map_sylvester_matrix {S : Type} [CommRing S] (f : R →+* S) (e D : ℕ) (δ φ : R[X]) :
    (sylvesterMatrix e D δ φ).map f = sylvesterMatrix e D (δ.map f) (φ.map f) := by
  ext i j
  induction j using Fin.addCases with
  | left j =>
    simp only [Matrix.map_apply, sylvesterMatrix, Matrix.of_apply, sylvesterColumn, Fin.addCases_left]
    rw [← Polynomial.coeff_map, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
  | right j =>
    simp only [Matrix.map_apply, sylvesterMatrix, Matrix.of_apply, sylvesterColumn, Fin.addCases_right]
    rw [← Polynomial.coeff_map, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]

theorem sum_smul_sylvester_columns (e D : ℕ) (δ φ : R[X]) (c : Fin (e + D) → R) :
    ∑ j, c j • sylvesterColumn e D δ φ j = polynomialOfVector (fun j : Fin e => c (Fin.castAdd D j)) * δ +
      polynomialOfVector (fun j : Fin D => c (Fin.natAdd e j)) * φ := by
  rw [Fin.sum_univ_add]
  simp only [sylvesterColumn, Fin.addCases_left, Fin.addCases_right, polynomialOfVector, Finset.sum_mul]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ => ?_ <;>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.smul_eq_C_mul] <;> ring

theorem sylvester_mulVec_apply (e D : ℕ) (δ φ : R[X]) (c : Fin (e + D) → R) (i : Fin (e + D)) :
    (sylvesterMatrix e D δ φ).mulVec c i = (∑ j, c j • sylvesterColumn e D δ φ j).coeff i := by
  simp [Matrix.mulVec, dotProduct, sylvesterMatrix, Polynomial.finsetSum_coeff, mul_comm]

theorem coeff_mul_eq_zero {e D : ℕ} {δ φ : R[X]} (hδ : δ.natDegree ≤ D) (hφ : φ.natDegree ≤ e)
    (j : Fin (e + D)) {i : ℕ} (hi : e + D ≤ i) : (sylvesterColumn e D δ φ j).coeff i = 0 := by
  induction j using Fin.addCases with
  | left j =>
    have := j.2
    rw [sylvesterColumn, Fin.addCases_left, Polynomial.coeff_X_pow_mul']
    split_ifs
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    · rfl
  | right j =>
    have := j.2
    rw [sylvesterColumn, Fin.addCases_right, Polynomial.coeff_X_pow_mul']
    split_ifs
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    · rfl

end GradedRankFunction

section KernelBounds
variable {K : Type} [Field K]

theorem resultant_degree_bound {e D : ℕ} {δ φ h : K[X]} (hδ : δ.natDegree ≤ D) (hDeltaNe10 : δ ≠ 0)
    (hφ : φ.natDegree ≤ e) (h1 : h ∣ δ) (h2 : h ∣ φ) :
    h.natDegree + (sylvesterMatrix e D δ φ).rank ≤ e + D := by
  obtain ⟨δ', rfl⟩ := h1
  obtain ⟨φ', rfl⟩ := h2
  have hhNe : h ≠ 0 := left_ne_zero_of_mul hDeltaNe10
  have hDeltaNeZero : δ' ≠ 0 := right_ne_zero_of_mul hDeltaNe10
  set k := h.natDegree with hk
  have hDegSum : k + δ'.natDegree ≤ D := by rw [← Polynomial.natDegree_mul hhNe hDeltaNeZero]; exact hδ
  have hw : ∀ w : degreeLT K k, ∀ i, k ≤ i → (w : K[X]).coeff i = 0 := fun w i hi =>
    Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le (Polynomial.mem_degreeLT.1 w.2) (by exact_mod_cast hi))
  have hu : ∀ w : degreeLT K k, ∀ i, e ≤ i → ((w : K[X]) * φ').coeff i = 0 := by
    intro w i hi
    by_cases h0 : φ' = 0
    · rw [h0, mul_zero, Polynomial.coeff_zero]
    · have : k + φ'.natDegree ≤ e := by rw [← Polynomial.natDegree_mul hhNe h0]; exact hφ
      exact coeff_mul_eq_zero_of_degree_bound (hw w)               le_rfl i (by omega)
  have hCoeffZero : ∀ w : degreeLT K k, ∀ i, D ≤ i → ((w : K[X]) * -δ').coeff i = 0 := by
    intro w i hi
    rw [mul_neg, Polynomial.coeff_neg, coeff_mul_eq_zero_of_degree_bound (hw w) le_rfl i (by omega), neg_zero]
  let Ψ : degreeLT K k →ₗ[K] (Fin (e + D) → K) :=
    { toFun := fun w => Fin.addCases (fun j : Fin e => ((w : K[X]) * φ').coeff j)
        (fun j : Fin D => ((w : K[X]) * -δ').coeff j)
      map_add' := by
        intro w w'
        funext j
        induction j using Fin.addCases <;> simp only [Submodule.coe_add, add_mul, Polynomial.coeff_add,
          Fin.addCases_left, Fin.addCases_right, Pi.add_apply]
      map_smul' := by
        intro a w
        funext j
        induction j using Fin.addCases <;> simp only [Submodule.coe_smul, smul_mul_assoc, Polynomial.coeff_smul,
          Fin.addCases_left, Fin.addCases_right, Pi.smul_apply, RingHom.id_apply] }
  have hPsiKer : ∀ w, Ψ w ∈ LinearMap.ker (sylvesterMatrix e D (h * δ') (h * φ')).mulVecLin := by
    intro w
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    funext i
    rw [sylvester_mulVec_apply, sum_smul_sylvester_columns]
    simp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk, Fin.addCases_left, Fin.addCases_right]
    rw [polynomial_of_coeff_vector (hu w), polynomial_of_coeff_vector (hCoeffZero w)]
    have : (w : K[X]) * φ' * (h * δ') + (w : K[X]) * -δ' * (h * φ') = 0 := by ring
    rw [this, Polynomial.coeff_zero, Pi.zero_apply]
  have hPsiInj : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw0
    have hz : (w : K[X]) * -δ' = 0 := by
      ext i
      rw [Polynomial.coeff_zero]
      by_cases hi : i < D
      · have := congrFun hw0 (Fin.natAdd e ⟨i, hi⟩)
        simp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk, Fin.addCases_right, Pi.zero_apply] at this
        exact this
      · exact hCoeffZero w i (not_lt.1 hi)
    have : (w : K[X]) = 0 := by
      rcases mul_eq_zero.1 hz with h' | h'
      · exact h'
      · exact absurd (neg_eq_zero.1 h') hDeltaNeZero
    exact Subtype.ext this
  have hle : Module.finrank K (degreeLT K k) ≤
      Module.finrank K (LinearMap.ker (sylvesterMatrix e D (h * δ') (h * φ')).mulVecLin) :=
    LinearMap.finrank_le_finrank_of_injective (f := Ψ.codRestrict _ hPsiKer)
      (fun a b hab => hPsiInj (congrArg Subtype.val hab))
  rw [(Polynomial.degreeLTEquiv K k).finrank_eq, Module.finrank_fin_fun] at hle
  have hrn := LinearMap.finrank_range_add_finrank_ker (sylvesterMatrix e D (h * δ') (h * φ')).mulVecLin
  rw [Module.finrank_fin_fun] at hrn
  unfold Matrix.rank
  omega

theorem natDegree_resultant_le [DecidableEq K] {e D : ℕ} {δ φ : K[X]} (hδ : δ.natDegree = D) (hDeltaNe10 : δ ≠ 0)
    (hφ : φ.natDegree ≤ e) : e + D ≤ (gcd φ δ).natDegree + (sylvesterMatrix e D δ φ).rank := by
  set g := gcd φ δ with hg
  have hg0 : g ≠ 0 := fun h => hDeltaNe10 (((gcd_eq_zero_iff _ _).1 h).2)
  have hcop : IsCoprime (φ / g) (δ / g) := isCoprime_div_gcd_div_gcd hDeltaNe10
  have hGMulDivDelta : g * (δ / g) = δ := EuclideanDomain.mul_div_cancel' hg0 (gcd_dvd_right φ δ)
  have hφg : g * (φ / g) = φ := EuclideanDomain.mul_div_cancel' hg0 (gcd_dvd_left φ δ)
  have hDeltaDivNe : δ / g ≠ 0 := fun h => hDeltaNe10 (by rw [← hGMulDivDelta, h, mul_zero])
  have hIndexWeightEq : g.natDegree + (δ / g).natDegree = D := by rw [← Polynomial.natDegree_mul hg0 hDeltaDivNe, hGMulDivDelta, hδ]
  set s := (δ / g).natDegree with hs
  have hKerSpec : ∀ c ∈ LinearMap.ker (sylvesterMatrix e D δ φ).mulVecLin,
      polynomialOfVector (fun j : Fin e => c (Fin.castAdd D j)) * δ + polynomialOfVector (fun j : Fin D => c (Fin.natAdd e j)) * φ
        = 0 := by
    intro c hc
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hc
    rw [← sum_smul_sylvester_columns]
    ext i
    rw [Polynomial.coeff_zero]
    by_cases hi : i < e + D
    · have := congrFun hc ⟨i, hi⟩
      rwa [sylvester_mulVec_apply] at this
    · rw [Polynomial.finsetSum_coeff]
      exact Finset.sum_eq_zero fun j _ => by
        rw [Polynomial.coeff_smul, coeff_mul_eq_zero hδ.le hφ j (not_lt.1 hi), smul_zero]
  let Θ : LinearMap.ker (sylvesterMatrix e D δ φ).mulVecLin × degreeLT K s →ₗ[K] (Fin D → K) :=
    { toFun := fun x j => (x.1 : Fin (e + D) → K) (Fin.natAdd e j) + (x.2 : K[X]).coeff j
      map_add' := by
        intro x y
        funext j
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, Pi.add_apply, Polynomial.coeff_add]
        ring
      map_smul' := by
        intro a x
        funext j
        simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, Pi.smul_apply, Polynomial.coeff_smul,
          smul_eq_mul, RingHom.id_apply]
        ring }
  have hΘ : Function.Injective Θ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨⟨c, hc⟩, ⟨r, hr⟩⟩ hx
    have hr' : ∀ i, s ≤ i → r.coeff i = 0 := fun i hi =>
      Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le (Polynomial.mem_degreeLT.1 hr) (by exact_mod_cast hi))
    have hV : polynomialOfVector (fun j : Fin D => c (Fin.natAdd e j)) = -r := by
      have hTailEq : (fun j : Fin D => c (Fin.natAdd e j)) = fun j : Fin D => (-r).coeff j := by
        funext j
        have := congrFun hx j
        simp only [Θ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at this
        rw [Polynomial.coeff_neg]
        exact eq_neg_of_add_eq_zero_left this
      rw [hTailEq, polynomial_of_coeff_vector (fun i hi => by rw [Polynomial.coeff_neg, hr' i (by omega), neg_zero])]
    have hU := hKerSpec c hc
    rw [hV] at hU
    have h1 : δ / g ∣ r * (φ / g) := by
      refine ⟨polynomialOfVector (fun j : Fin e => c (Fin.castAdd D j)), ?_⟩
      apply mul_left_cancel₀ hg0
      calc g * (r * (φ / g)) = r * (g * (φ / g)) := by ring
        _ = r * φ := by rw [hφg]
        _ = polynomialOfVector (fun j : Fin e => c (Fin.castAdd D  j)) * δ := by linear_combination (-1 : K[X]) * hU
        _ = g * (δ / g * polynomialOfVector (fun j : Fin e => c (Fin.castAdd D j))) := by nth_rw 1 [← hGMulDivDelta]; ring
    have h2 : δ / g ∣ r := hcop.symm.dvd_of_dvd_mul_right h1
    have hr0 : r = 0 := by
      by_contra hNonzero
      have h3 := Polynomial.natDegree_le_of_dvd h2 hNonzero
      have h4 : r.natDegree < s := by
        rw [Polynomial.natDegree_lt_iff_degree_lt hNonzero]
        exact Polynomial.mem_degreeLT.1 hr
      omega
    rw [hr0, neg_zero] at hV
    rw [hr0, neg_zero, zero_mul, add_zero] at hU
    have hHeadZero : polynomialOfVector (fun j : Fin e => c (Fin.castAdd D j)) = 0 := by
      rcases mul_eq_zero.1 hU with h' | h'
      · exact h'
      · exact absurd h' hDeltaNe10
    have hc0 : c = 0 := by
      funext j
      induction j using Fin.addCases with
      | left j =>
        have := congrArg (fun p => p.coeff j) hHeadZero
        simpa [coeff_polynomial_of_vector] using this
      | right j =>
        have := congrArg (fun p => p.coeff j) hV
        simpa [coeff_polynomial_of_vector] using this
    subst hc0 hr0
    rfl
  have hle := LinearMap.finrank_le_finrank_of_injective hΘ
  rw [Module.finrank_prod, Module.finrank_fin_fun, (Polynomial.degreeLTEquiv K s).finrank_eq,
    Module.finrank_fin_fun] at hle
  have hrn := LinearMap.finrank_range_add_finrank_ker (sylvesterMatrix e D δ φ).mulVecLin
  rw [Module.finrank_fin_fun] at hrn
  unfold Matrix.rank
  omega

end KernelBounds

end ArithmeticCore.D
