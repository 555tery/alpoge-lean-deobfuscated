/- Reading edition
Constructs a monic nested polynomial by shearing and rescaling a bivariate polynomial,
proves degree bounds, and relates evaluations before and after the coordinate change.
-/

import P.Arithmetic.P.PlaneCurveModelsAndGenusZeroReductions

noncomputable section
namespace ArithmeticCore.EffectiveDiophantineBounds.boundedShearedPlaneModel
open Polynomial

variable {R : Type} [CommRing R]

def topDegreeSpecialization (G : MvPolynomial (Fin 2) R) (N : ℕ) : R[X] :=
  ∑ d ∈ G.support, if d 0 + d 1 = N then monomial (d 0) (G.coeff d) else 0

def ratio_scalar_descends (a c : R) : R[X][X] := C (C a * X) + C (C c) * X

def aggregate (a c : R) (p : ℕ) : R[X][X] :=
  ∑ i ∈ Finset.range p, ratio_scalar_descends a c ^ i * (C (C c) * X) ^ (p - 1 - i)

def term (G : MvPolynomial (Fin 2) R) (N : ℕ) (a c : R) (d : Fin 2 →₀ ℕ) : R[X][X] :=
  if d 0 + d 1 < N then C (C (G.coeff d * a ^ (N - 1 - (d 0 + d 1)))) * ratio_scalar_descends a c ^ d 0 * X ^ d 1
  else C (C (G.coeff d) * X) * aggregate a c (d 0) * X ^ d 1

def shearMatrix (G : MvPolynomial (Fin 2) R) (N : ℕ) (a c : R) : R[X][X] :=
  X ^ N + ∑ d ∈ G.support, term G N a c d

theorem shear_geom_sum_mul_add (a c : R) (p : ℕ) : aggregate a c p * C (C a * X) + (C (C c) * X) ^ p = ratio_scalar_descends a c ^ p :=
  geom_sum₂_mul_add _ _ p

theorem sum_exponents_le_of_total_degree_le2 {G : MvPolynomial (Fin 2) R} {N : ℕ} (hG : G.totalDegree ≤ N) {d : Fin 2 →₀ ℕ}
    (hd : d ∈ G.support) : d 0 + d 1 ≤ N := by
  have h := (MvPolynomial.le_totalDegree hd).trans hG
  rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at h

def NestedTotalDegreeLE (A : R[X][X]) (e : ℕ) : Prop := ∀ j, (A.coeff j).natDegree ≤ e - j ∧ (e < j → A.coeff j = 0)

theorem NestedTotalDegreeLE.UpperStack {A : R[X][X]} {e : ℕ} (h : NestedTotalDegreeLE A e) : DegreeBound3 A e := fun j hj ↦ by
  have h1 := (h j).1
  have h2 : j ≤ e := by
    by_contra h'
    exact hj ((h j).2 (by omega))
  omega

theorem NestedTotalDegreeLE.mono {A : R[X][X]} {e f : ℕ} (h : NestedTotalDegreeLE A e) (he : e ≤ f) : NestedTotalDegreeLE A f := fun j ↦
  ⟨(h j).1.trans (by omega), fun hj ↦ (h j).2 (by omega)⟩

theorem nestedTotalDegreeLE_zero (e : ℕ) : NestedTotalDegreeLE (0 : R[X][X]) e := fun j ↦ by simp

theorem NestedTotalDegreeLE.add {A B : R[X][X]} {e : ℕ} (ha : NestedTotalDegreeLE A e) (hb : NestedTotalDegreeLE B e) :
    NestedTotalDegreeLE (A + B) e := fun j ↦ by
  rw [coeff_add]
  exact ⟨(natDegree_add_le _ _).trans (max_le (ha j).1 (hb j).1),
    fun hj ↦ by rw [(ha j).2 hj, (hb j).2 hj, add_zero]⟩

theorem NestedTotalDegreeLE.mul {A B : R[X][X]} {e f : ℕ} (ha : NestedTotalDegreeLE A e) (hb : NestedTotalDegreeLE B f) :
    NestedTotalDegreeLE (A * B) (e + f) := fun j ↦ by
  rw [coeff_mul]
  constructor
  · refine natDegree_sum_le_of_forall_le _ _ (fun x hx ↦ ?_)
    replace hx : x.1 + x.2 = j := by simpa using hx
    by_cases h1 : x.1 ≤ e
    · by_cases h2 : x.2 ≤ f
      · have h3 := (ha x.1).1
        have h4 := (hb x.2).1
        exact natDegree_mul_le.trans (by omega)
      · rw [(hb x.2).2 (by omega), mul_zero, natDegree_zero]
        exact Nat.zero_le _
    · rw [(ha x.1).2 (by omega), zero_mul, natDegree_zero]
      exact Nat.zero_le _
  · intro hj
    refine Finset.sum_eq_zero (fun x hx ↦ ?_)
    replace hx : x.1 + x.2 = j := by simpa using hx
    by_cases h1 : x.1 ≤ e
    · rw [(hb x.2).2 (by omega), mul_zero]
    · rw [(ha x.1).2 (by omega), zero_mul]

theorem nestedTotalDegreeLE_C (p : R[X]) {e : ℕ} (hp : p.natDegree ≤ e) : NestedTotalDegreeLE (C p) e := fun j ↦ by
  rw [coeff_C]
  split_ifs with h
  · subst h
    exact ⟨by simpa using hp, fun h ↦ absurd h (Nat.not_lt_zero _)⟩
  · exact ⟨by simp, fun _ ↦ rfl⟩

theorem nestedTotalDegreeLE_X : NestedTotalDegreeLE (X : R[X][X]) 1 := fun j ↦ by
  rw [coeff_X]
  split_ifs with h
  · subst h
    simp
  · exact ⟨by simp, fun _ ↦ rfl⟩

theorem NestedTotalDegreeLE.pow {A : R[X][X]} {e : ℕ} (ha : NestedTotalDegreeLE A e) (n : ℕ) : NestedTotalDegreeLE (A ^ n) (n * e) := by
  induction n with
  | zero =>
    rw [pow_zero, zero_mul, ← C_1]
    exact nestedTotalDegreeLE_C _ (by simp)
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul ha

theorem NestedTotalDegreeLE.sum2 {ι : Type*} {e : ℕ} (s : Finset ι) (F : ι → R[X][X]) (h : ∀ i ∈ s, NestedTotalDegreeLE (F i) e) :
    NestedTotalDegreeLE (∑ i ∈ s, F i) e :=
  Finset.sum_induction F (fun A ↦ NestedTotalDegreeLE A e) (fun _ _ ha hb ↦ ha.add hb) (nestedTotalDegreeLE_zero e) h

theorem natDegree_C_mul_X_le_one (a : R[X]) : (C a * X : R[X][X]).natDegree ≤ 1 :=
  (natDegree_C_mul_le _ _).trans natDegree_X_le

theorem nestedTotalDegreeLE_scalar_mul_X (c : R) : NestedTotalDegreeLE (C (C c) * X : R[X][X]) 1 := by
  have h := (nestedTotalDegreeLE_C (C c) (e := 0) (natDegree_C c).le).mul nestedTotalDegreeLE_X
  rwa [zero_add] at h

theorem nestedTotalDegreeLE_shearLinear (a c : R) : NestedTotalDegreeLE (ratio_scalar_descends a c) 1 :=
  (nestedTotalDegreeLE_C _ ((natDegree_C_mul_le a X).trans natDegree_X_le)).add (nestedTotalDegreeLE_scalar_mul_X c)

theorem nestedTotalDegreeLE_shearGeomSum (a c : R) (p : ℕ) : NestedTotalDegreeLE (aggregate a c p) (p - 1) :=
  NestedTotalDegreeLE.sum2 _ _ fun i hi ↦ by
    rw [Finset.mem_range] at hi
    exact (((nestedTotalDegreeLE_shearLinear a c).pow i).mul ((nestedTotalDegreeLE_scalar_mul_X c).pow (p - 1 - i))).mono (by omega)

theorem sheared_coeff_degree_bound (G : MvPolynomial (Fin 2) R) (N : ℕ) (a c : R) (hG : G.totalDegree ≤ N) :
    DegreeBound3 (shearMatrix G N a c) N := by
  refine NestedTotalDegreeLE.UpperStack (NestedTotalDegreeLE.add ?_ (NestedTotalDegreeLE.sum2 _ _ fun d hd ↦ ?_))
  · have h := (nestedTotalDegreeLE_X (R := R)).pow N
    rwa [mul_one] at h
  · have hs := sum_exponents_le_of_total_degree_le2 hG hd
    unfold term
    split_ifs with h
    · exact (((nestedTotalDegreeLE_C _ (natDegree_C _).le).mul ((nestedTotalDegreeLE_shearLinear a c).pow _)).mul
        (nestedTotalDegreeLE_X.pow _)).mono (by omega)
    · rcases Nat.eq_zero_or_pos (d 0) with h0 | h0
      · rw [h0, show aggregate a c 0 = 0 by simp [aggregate], mul_zero, zero_mul]
        exact nestedTotalDegreeLE_zero N
      · exact (((nestedTotalDegreeLE_C _ ((natDegree_C_mul_le _ _).trans natDegree_X_le)).mul
          (nestedTotalDegreeLE_shearGeomSum a c _)).mul
          (nestedTotalDegreeLE_X.pow _)).mono (by omega)

theorem natDegree_linear_le_one (a c : R) : (ratio_scalar_descends a c).natDegree ≤ 1 :=
  (natDegree_add_le _ _).trans (max_le ((natDegree_C _).le.trans (Nat.zero_le _)) (natDegree_C_mul_X_le_one _))

theorem natDegree_shearGeomSum_le (a c : R) (p : ℕ) : (aggregate a c p).natDegree ≤ p - 1 :=
  natDegree_sum_le_of_forall_le _ _ fun i hi ↦ by
    rw [Finset.mem_range] at hi
    have h1 := natDegree_pow_le_of_le i (natDegree_linear_le_one a c)
    have h2 := natDegree_pow_le_of_le (p - 1 - i) (natDegree_C_mul_X_le_one (C c))
    exact natDegree_mul_le.trans (by omega)

theorem sheared_monic_and_natDegree [Nontrivial R] (G : MvPolynomial (Fin 2) R) (N : ℕ) (a c : R) (hN : 1 ≤ N) (hG : G.totalDegree ≤ N) :
    (shearMatrix G N a c).Monic ∧ (shearMatrix G N a c).natDegree = N := by
  have htail : (∑ d ∈ G.support, term G N a c d).natDegree ≤ N - 1 :=
    natDegree_sum_le_of_forall_le _ _ fun d hd ↦ by
      have hs := sum_exponents_le_of_total_degree_le2 hG hd
      unfold term
      split_ifs with h
      · have h1 := natDegree_pow_le_of_le (d 0) (natDegree_linear_le_one a c)
        have h2 := natDegree_X_pow_le (R := R[X]) (d 1)
        have h3 := natDegree_C (R := R[X]) (C (G.coeff d * a ^ (N - 1 - (d 0 + d 1))))
        refine natDegree_mul_le.trans ?_
        have h4 := (natDegree_mul_le (p := C (C (G.coeff d * a ^ (N - 1 - (d 0 + d 1))))) (q := ratio_scalar_descends a c ^ d 0))
        omega
      · rcases Nat.eq_zero_or_pos (d 0) with h0 | h0
        · rw [h0, show aggregate a c 0 = 0 by simp [aggregate], mul_zero, zero_mul, natDegree_zero]
          exact Nat.zero_le _
        · have h1 := natDegree_shearGeomSum_le a c (d 0)
          have h2 := natDegree_X_pow_le (R := R[X]) (d 1)
          have h3 := natDegree_C (R := R[X]) (C (G.coeff d) * X)
          refine natDegree_mul_le.trans ?_
          have h4 := (natDegree_mul_le (p := C (C (G.coeff d) * X)) (q := aggregate a c (d 0)))
          omega
  have hdeg : (∑ d ∈ G.support, term G N a c d).degree < (N : WithBot ℕ) :=
    (degree_le_of_natDegree_le htail).trans_lt (by exact_mod_cast (by omega : N - 1 < N))
  refine ⟨monic_X_pow_add hdeg, ?_⟩
  rw [shearMatrix, natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]

theorem eval_sheared_polynomial {L : Type*} [CommRing L] (φ : R →+* L) (G : MvPolynomial (Fin 2) R) (N : ℕ) (c : R)
    (hN : 1 ≤ N) (hG : G.totalDegree ≤ N) (t y : L) :
    φ ((topDegreeSpecialization G N).eval c) * (shearMatrix G N ((topDegreeSpecialization G N).eval c) c).eval₂
        (eval₂RingHom φ t) (φ ((topDegreeSpecialization G N).eval c) * y)
      = φ ((topDegreeSpecialization G N).eval c) ^ N * MvPolynomial.eval₂ φ ![t + φ c * y, y] G := by
  set a := (topDegreeSpecialization G N).eval c with ha
  set A := φ a with hA
  set ev : R[X][X] →+* L := eval₂RingHom (eval₂RingHom φ t) (A * y) with homogeneousEvaluation
  change A * ev (shearMatrix G N a c) = _
  have hCReal : ∀ x, ev (C (C x)) = φ x := fun x ↦ by simp [ev]
  have hCX : ∀ x, ev (C (C x * X)) = φ x * t := fun x ↦ by simp [ev]
  have hX : ev X = A * y := by simp [ev]
  have hConstLe : ev (C (C c) * X) = φ c * (A * y) := by rw [map_mul, hCReal, hX]
  have hLin2 : ev (ratio_scalar_descends a c) = A * (t + φ c * y) := by
    rw [ratio_scalar_descends, map_add, hCX, hConstLe]
    ring
  have htail : ∀ p, ev (aggregate a c p) * (A * t) = (A * (t + φ c * y)) ^ p - (φ c * (A * y)) ^ p := fun p ↦ by
    have h := congrArg ev (shear_geom_sum_mul_add a c p)
    rw [map_add, map_mul, map_pow, map_pow, hCX, hConstLe, hLin2] at h
    linear_combination h
  have hPointwise : ∀ d ∈ G.support, A * ev (term G N a c d) = A ^ N * (φ (G.coeff d) * ((t + φ c * y) ^ d 0 * y ^ d 1))
      - A ^ N * y ^ N * (if d 0 + d 1 = N then φ (G.coeff d) * φ c ^ d 0 else 0) := by
    intro d hd
    have hs := sum_exponents_le_of_total_degree_le2 hG hd
    unfold term
    split_ifs with h1 h2 h2
    · omega
    · rw [map_mul, map_mul, map_pow, map_pow, hLin2, hCReal, hX, map_mul, map_pow]
      have hN' : N = (N - 1 - (d 0 + d 1)) + d 0 + d 1 + 1 := by omega
      generalize N - 1 - (d 0 + d 1) = k at hN' ⊢
      rw [← hA, hN']
      simp only [mul_pow]
      ring
    · rw [map_mul, map_mul, map_pow, hX, hCX]
      have h := htail (d 0)
      rw [← h2]
      simp only [mul_pow] at h ⊢
      linear_combination (φ (G.coeff d) * (A * y) ^ d 1) * h
    · omega
  have htop : A = ∑ d ∈ G.support, if d 0 + d 1 = N then φ (G.coeff d) * φ c ^ d 0 else 0 := by
    rw [hA, ha, topDegreeSpecialization, eval_finset_sum, map_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    split_ifs <;> simp [eval_monomial]
  have hGAux5 : MvPolynomial.eval₂ φ ![t + φ c * y, y] G =
      ∑ d ∈ G.support, φ (G.coeff d) * ((t + φ c * y) ^ d 0 * y ^ d 1) := by
    rw [MvPolynomial.eval₂_eq']
    simp [Fin.prod_univ_two]
  calc A * ev (shearMatrix G N a c) = A * (A * y) ^ N + ∑ d ∈ G.support, A * ev (term G N a c d) := by
        rw [shearMatrix, map_add, map_pow, hX, map_sum, mul_add, Finset.mul_sum]
    _ = A * (A * y) ^ N + ∑ d ∈ G.support, (A ^ N * (φ (G.coeff d) * ((t + φ c * y) ^ d 0 * y ^ d 1))
          - A ^ N * y ^ N * (if d 0 + d 1 = N then φ (G.coeff d) * φ c ^ d 0 else 0)) := by
        rw [Finset.sum_congr rfl hPointwise]
    _ = A * (A * y) ^ N + A ^ N * MvPolynomial.eval₂ φ ![t + φ c * y, y] G - A ^ N * y ^ N * A := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← htop, hGAux5]
        ring
    _ = A ^ N * MvPolynomial.eval₂ φ ![t + φ c * y, y] G := by ring

end ArithmeticCore.EffectiveDiophantineBounds.boundedShearedPlaneModel
