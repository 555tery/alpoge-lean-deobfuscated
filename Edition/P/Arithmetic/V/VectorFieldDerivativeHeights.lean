/- Reading edition
Defines coefficientwise partial derivatives and a vector-field derivative of curve
polynomials, proving homogeneity degrees, vanishing beyond degree, and logarithmic house
bounds for coefficients, then derives mod p divisor-degree nondegeneracy from auxiliary
hypotheses.
-/

import P.Arithmetic.B.BinaryFormsAndSylvesterRank
import P.Arithmetic.W.WeightedHomogeneityOfAdjoinRootNorm
import P.Arithmetic.R.RelationDegreeAndHouseBounds

noncomputable section
namespace ArithmeticCore.D
open NumberField Polynomial AuxiliaryTheory
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

section Derivative
variable {R : Type} [CommRing R]

def partialCoeffDeriv (i : Fin 2) (G : (MvPolynomial (Fin 2) R)[X]) : (MvPolynomial (Fin 2) R)[X] :=
  ∑ j ∈ G.support, monomial j (MvPolynomial.pderiv i (G.coeff j))

def vectorFieldDeriv (G : (MvPolynomial (Fin 2) R)[X]) (α β : R) (lam : MvPolynomial (Fin 2) R) :
    (MvPolynomial (Fin 2) R)[X] :=
  C (MvPolynomial.C α) * partialCoeffDeriv 0 G + C (MvPolynomial.C β) * partialCoeffDeriv 1 G + C lam * derivative G

theorem vector_field_deriv_eq {K : Type} [Field K] (G : (BinaryPolynomial K)[X]) (α β : K) (lam : BinaryPolynomial K) : vectorFieldDeriv G α β lam = weightedDirectionalDerivative G α β lam :=
  rfl

theorem coeff_partial_coeff_deriv (i : Fin 2) (G : (MvPolynomial (Fin 2) R)[X]) (j : ℕ) :
    (partialCoeffDeriv i G).coeff j = MvPolynomial.pderiv i (G.coeff j) := by
  rw [partialCoeffDeriv, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Polynomial.notMem_support_iff.1 h, map_zero]

theorem coeff_vector_field_deriv (G : (MvPolynomial (Fin 2) R)[X]) (α β : R) (lam : MvPolynomial (Fin 2) R) (j : ℕ) :
    (vectorFieldDeriv G α β lam).coeff j = MvPolynomial.C α * MvPolynomial.pderiv 0 (G.coeff j) +
      MvPolynomial.C β * MvPolynomial.pderiv 1 (G.coeff j) + lam * (G.coeff (j + 1) * ((j : MvPolynomial (Fin 2) R) + 1)) := by
  simp only [vectorFieldDeriv, Polynomial.coeff_add, Polynomial.coeff_C_mul, coeff_partial_coeff_deriv, Polynomial.coeff_derivative]

theorem map_vector_field_deriv {S : Type} [CommRing S] (f : R →+* S) (G : (MvPolynomial (Fin 2) R)[X]) (α β : R)
    (lam : MvPolynomial (Fin 2) R) :
    (vectorFieldDeriv G α β lam).map (MvPolynomial.map f) =
      vectorFieldDeriv (G.map (MvPolynomial.map f)) (f α) (f β) (MvPolynomial.map f lam) := by
  ext1 j
  simp only [Polynomial.coeff_map, coeff_vector_field_deriv, map_add, map_mul, MvPolynomial.map_C, MvPolynomial.pderiv_map,
    map_natCast, map_one]

private theorem coeff_is_homogeneous2 {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]} (hG : HomogeneousMonicForm a N G) (i : ℕ) :
    ((derivative G).coeff i).IsHomogeneous (a * (N - 1) - a * i) := by
  rw [Polynomial.coeff_derivative]
  by_cases hi : i + 1 ≤ N
  · have hc : ((i : MvPolynomial (Fin 2) R) + 1) = MvPolynomial.C ((i : R) + 1) := by simp
    rw [hc]
    have := (hG.hom (i + 1) hi).mul (MvPolynomial.isHomogeneous_C (Fin 2) ((i : R) + 1))
    rw [add_zero, show N - (i + 1) = N - 1 - i by omega, Nat.mul_sub] at this
    exact this
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega), zero_mul]
    exact MvPolynomial.isHomogeneous_zero _ _ _

private theorem coeff_eq_zero_of_coordDual {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]} (hG : HomogeneousMonicForm a N G) {i : ℕ}
    (hi : N ≤ i) : (derivative G).coeff i = 0 := by
  rw [Polynomial.coeff_derivative, Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega), zero_mul]

theorem vector_field_deriv_coeff_eq_zero_of_ge {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]} (hG : HomogeneousMonicForm a N G) {α β : R}
    {lam : MvPolynomial (Fin 2) R} {i : ℕ} (hi : N ≤ i) : (vectorFieldDeriv G α β lam).coeff i = 0 := by
  have hc0 : G.coeff (i + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)
  have hp : ∀ k : Fin 2, MvPolynomial.pderiv k (G.coeff i) = 0 := by
    intro k
    rcases eq_or_lt_of_le hi with h | h
    · rw [← h, ← hG.deg, hG.monic.coeff_natDegree]
      exact Derivation.map_one_eq_zero _
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; exact h), map_zero]
  rw [coeff_vector_field_deriv, hp 0, hp 1, hc0]
  simp

private theorem is_homogeneous_of_degree_eq {φ : MvPolynomial (Fin 2) R} {m n : ℕ} (h : φ.IsHomogeneous m) (e : m = n) :
    φ.IsHomogeneous n :=
  e ▸ h

theorem vector_field_deriv_coeff_homogeneous {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]} (hG : HomogeneousMonicForm a N G) (ha : 1 ≤ a)
    {lam : MvPolynomial (Fin 2) R} (lambdaHomogeneous : lam.IsHomogeneous (a - 1)) (α β : R) (i : ℕ) :
    ((vectorFieldDeriv G α β lam).coeff i).IsHomogeneous (a * N - 1 - a * i) := by
  rw [coeff_vector_field_deriv]
  by_cases hi : i < N
  · obtain ⟨q, rfl⟩ : ∃ q, N = i + 1 + q := ⟨N - i - 1, by omega⟩
    have e1 : a * (i + 1 + q - i) = a * i + a + a * q - a * i := by
      rw [show i + 1 + q - i = q + 1 by omega]
      ring_nf
      omega
    have e2 : a * (i + 1 + q) = a * i + a + a * q := by ring
    have hMulSubEq : a * (i + 1 + q - (i + 1)) = a * q := by rw [show i + 1 + q - (i + 1) = q by omega]
    have hHomAtIndex := hG.hom i (by omega)
    have hHomAtSucc := hG.hom (i + 1) (by omega)
    rw [hMulSubEq] at hHomAtSucc
    rw [e1] at hHomAtIndex
    have hc : ((i : MvPolynomial (Fin 2) R) + 1) = MvPolynomial.C ((i : R) + 1) := by simp
    rw [hc, e2]
    generalize a * i = x at *
    generalize a * q = y at *
    have t1 := is_homogeneous_of_degree_eq ((MvPolynomial.isHomogeneous_C _ α).mul (hHomAtIndex.pderiv (i := 0)))
      (show 0 + (x + a + y - x - 1) = x + a + y - 1 - x by omega)
    have t2 := is_homogeneous_of_degree_eq ((MvPolynomial.isHomogeneous_C _ β).mul (hHomAtIndex.pderiv (i := 1)))
      (show 0 + (x + a + y - x - 1) = x + a + y - 1 - x by omega)
    have hProductHom := is_homogeneous_of_degree_eq (lambdaHomogeneous.mul (hHomAtSucc.mul (MvPolynomial.isHomogeneous_C _ ((i : R) + 1))))
      (show a - 1 + (y + 0) = x + a + y - 1 - x by omega)
    exact (t1.add t2).add hProductHom
  · rw [← coeff_vector_field_deriv, vector_field_deriv_coeff_eq_zero_of_ge hG (not_lt.1 hi)]
    exact MvPolynomial.isHomogeneous_zero _ _ _

theorem degreeBound_of_form {K : Type} [Field K] {a N : ℕ} {G : (BinaryPolynomial K)[X]} (hG : WeightedMonicForm a N G) : HomogeneousMonicForm a N G :=
  ⟨hG.monic, hG.deg, hG.hom⟩

theorem resultant_isHomogeneous {K : Type} [Field K] {a N : ℕ} {G : (BinaryPolynomial K)[X]} (hG : WeightedMonicForm a N G) :
    (normInAdjoinRoot G (derivative G)).IsHomogeneous (N * (a * (N - 1))) :=
  adjoin_root_norm_is_homogeneous hG (coeff_is_homogeneous2 (degreeBound_of_form hG))
    (fun i hi => coeff_eq_zero_of_coordDual (degreeBound_of_form hG) (by have := Nat.lt_of_mul_lt_mul_left hi; omega))

theorem dehomogenize_form {K : Type} [Field K] {a N : ℕ} {G : (BinaryPolynomial K)[X]} (hG : WeightedMonicForm a N G) (ha : 1 ≤ a)
    {lam : BinaryPolynomial K} (lambdaHomogeneous : lam.IsHomogeneous (a - 1)) (α β : K) :
    (normInAdjoinRoot G (weightedDirectionalDerivative G α β lam)).IsHomogeneous (N * (a * N - 1)) := by
  rw [← vector_field_deriv_eq]
  refine adjoin_root_norm_is_homogeneous hG (vector_field_deriv_coeff_homogeneous (degreeBound_of_form hG) ha lambdaHomogeneous α β) (fun i hi => ?_)
  refine vector_field_deriv_coeff_eq_zero_of_ge (degreeBound_of_form hG) ?_
  by_contra h
  have h1 := Nat.mul_le_mul_left a (show i + 1 ≤ N by omega)
  rw [Nat.mul_add, mul_one] at h1
  generalize a * i = x at *
  generalize a * N = y at *
  omega

end Derivative

section TranscendenceBasisAlgSize
variable {F : Type} [Field F] [NumberField F]

private theorem house_zero : house (0 : F) = 0 := by simp [house]

private theorem house_sum_le {ι : Type} (s : Finset ι) (f : ι → F) : house (∑ i ∈ s, f i) ≤ ∑ i ∈ s, house (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [house_zero]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (house_add_le _ _).trans (add_le_add_right ih _)

private theorem house_nat_cast_le (n : ℕ) : house (n : F) ≤ n := by
  refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg n)).2 fun φ => ?_
  have : (canonicalEmbedding F (n : F)) φ = (n : ℂ) := by simp
  rw [this, Complex.norm_natCast]

private theorem house_le_exp_of_log_le {x : F} {b : ℝ} (h : Real.log (max 1 (house x)) ≤ b) : house x ≤ Real.exp b := by
  calc house x ≤ max 1 (house x) := le_max_right _ _
    _ = Real.exp (Real.log (max 1 (house x))) := (Real.exp_log (by positivity)).symm
    _ ≤ Real.exp b := Real.exp_le_exp.2 h

theorem log_house_mul_le2 (x y : F) :
    Real.log (max 1 (house (x * y))) ≤ Real.log (max 1 (house x)) + Real.log (max 1 (house y)) := by
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · exact (house_mul_le x y).trans (mul_le_mul (le_max_right _ _) (le_max_right _ _) (house_nonneg _) (by positivity))

theorem log_house_sum_le {ι : Type} (s : Finset ι) (f : ι → F) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i ∈ s, Real.log (max 1 (house (f i))) ≤ b) :
    Real.log (max 1 (house (∑ i ∈ s, f i))) ≤ b + s.card := by
  have h1 : house (∑ i ∈ s, f i) ≤ s.card * Real.exp b := by
    refine (house_sum_le s f).trans ?_
    calc ∑ i ∈ s, house (f i) ≤ ∑ _i ∈ s, Real.exp b := Finset.sum_le_sum fun i hi => house_le_exp_of_log_le (h i hi)
      _ = s.card * Real.exp b := by rw [Finset.sum_const, nsmul_eq_mul]
  have h2 : max 1 (house (∑ i ∈ s, f i)) ≤ (s.card + 1) * Real.exp b := by
    have := Real.one_le_exp hb
    refine max_le ?_ ?_ <;> nlinarith [Real.exp_pos b]
  calc Real.log (max 1 (house (∑ i ∈ s, f i))) ≤ Real.log ((s.card + 1) * Real.exp b) :=
        Real.log_le_log (by positivity) h2
    _ = Real.log (s.card + 1) + b := by rw [Real.log_mul (by positivity) (Real.exp_pos b).ne', Real.log_exp]
    _ ≤ b + s.card := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < s.card + 1 by positivity)
        linarith

theorem logHouse_bound_trans {x y : F} {b : ℝ} (hb : 0 ≤ b) (hx : Real.log (max 1 (house x)) ≤ b)
    (hy : Real.log (max 1 (house y)) ≤ b) : Real.log (max 1 (house (x + y))) ≤ b + 2 := by
  have := log_house_sum_le (Finset.univ : Finset (Fin 2)) ![x, y] hb (fun i _ => by fin_cases i <;> simpa)
  simpa [Fin.sum_univ_two] using this

theorem log_house_nat_cast_le (n : ℕ) : Real.log (max 1 (house (n : F))) ≤ n := by
  have h := house_nat_cast_le (F := F) n
  calc Real.log (max 1 (house (n : F))) ≤ Real.log (max 1 (n : ℝ)) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le_max le_rfl h)
    _ ≤ max 1 (n : ℝ) - 1 := Real.log_le_sub_one_of_pos (lt_of_lt_of_le one_pos (le_max_left _ _))
    _ ≤ n := by rcases le_total (1 : ℝ) n with h' | h' <;> simp [h']

private theorem homogeneous_bivariate_support_card_le {R : Type} [CommRing R] {P : MvPolynomial (Fin 2) R} {n : ℕ} (hP : P.IsHomogeneous n) :
    P.support.card ≤ n + 1 := by
  have hsub : P.support ⊆ (Finset.range (n + 1)).image (fun j => Finsupp.single 0 (n - j) + Finsupp.single 1 j) := by
    intro m hm
    have h := support_exponent_sum_eq_of_homogeneous hP hm
    rw [Finset.mem_image]
    refine ⟨m 1, Finset.mem_range.2 (by omega), ?_⟩
    ext i
    fin_cases i <;> simp <;> omega
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

theorem coeff_support_exponent_sum_le {R : Type} [CommRing R] {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : HomogeneousMonicForm a N G) (i : ℕ) {m : Fin 2 →₀ ℕ} (hm : m ∈ (G.coeff i).support) : m 0 + m 1 ≤ a * N := by
  by_cases hi : i ≤ N
  · rw [support_exponent_sum_eq_of_homogeneous (hG.hom i hi) hm]
    exact Nat.mul_le_mul_left a (Nat.sub_le N i)
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)] at hm
    simp at hm

theorem derivative_coeff_log_house_le {a N : ℕ} {ParameterInputIndex : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : HomogeneousMonicForm a N ParameterInputIndex) {Λ : ℝ}
    (hΛ : 0 ≤ Λ) (hCoeffLogHouse : ∀ i m, Real.log (max 1 (house (((ParameterInputIndex.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) (i : ℕ)
    (m : Fin 2 →₀ ℕ) :
    Real.log (max 1 (house ((((derivative ParameterInputIndex).coeff i).coeff m : 𝓞 F) : F))) ≤ Λ + N := by
  have hc : ((i : MvPolynomial (Fin 2) (𝓞 F)) + 1) = MvPolynomial.C ((i : 𝓞 F) + 1) := by simp
  rw [Polynomial.coeff_derivative, hc, mul_comm, MvPolynomial.coeff_C_mul]
  by_cases hi : i + 1 ≤ N
  · have h1 := log_house_mul_le2 ((i : F) + 1) (((ParameterInputIndex.coeff (i + 1)).coeff m : 𝓞 F) : F)
    have h3 : Real.log (max 1 (house ((i : F) + 1))) ≤ N := by
      have := log_house_nat_cast_le (F := F) (i + 1)
      push_cast at this
      exact this.trans (by exact_mod_cast hi)
    push_cast
    linarith [hCoeffLogHouse (i + 1) m]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)]
    have h0 : Real.log (max 1 (house ((0 : 𝓞 F) : F))) = 0 := by simp [house_zero]
    simp only [MvPolynomial.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, mul_zero]
    rw [h0]
    positivity

theorem logHouse_zero2 : Real.log (max 1 (house ((0 : 𝓞 F) : F))) = 0 := by simp [house_zero]

theorem log_house_integral_mul_le (x y : 𝓞 F) : Real.log (max 1 (house ((x * y : 𝓞 F) : F))) ≤
    Real.log (max 1 (house ((x : 𝓞 F) : F))) + Real.log (max 1 (house ((y : 𝓞 F) : F))) := by
  have h : ((x * y : 𝓞 F) : F) = (x : F) * (y : F) := map_mul (algebraMap (𝓞 F) F) x y
  rw [h]
  exact log_house_mul_le2 _ _

theorem log_house_integral_add_le {x y : 𝓞 F} {b : ℝ} (hb : 0 ≤ b) (hx : Real.log (max 1 (house ((x : 𝓞 F) : F))) ≤ b)
    (hy : Real.log (max 1 (house ((y : 𝓞 F) : F))) ≤ b) : Real.log (max 1 (house ((x + y : 𝓞 F) : F))) ≤ b + 2 := by
  have h : ((x + y : 𝓞 F) : F) = (x : F) + (y : F) := map_add (algebraMap (𝓞 F) F) x y
  rw [h]
  exact logHouse_bound_trans hb hx hy

theorem log_house_integral_sum_le {ι : Type} (s : Finset ι) (f : ι → 𝓞 F) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i ∈ s, Real.log (max 1 (house ((f i : 𝓞 F) : F))) ≤ b) :
    Real.log (max 1 (house ((∑ i ∈ s, f i : 𝓞 F) : F))) ≤ b + s.card := by
  have h' : ((∑ i ∈ s, f i : 𝓞 F) : F) = ∑ i ∈ s, ((f i : 𝓞 F) : F) := map_sum (algebraMap (𝓞 F) F) f s
  rw [h']
  exact log_house_sum_le s _ hb h

theorem log_house_nat_cast_add_one_le (n : ℕ) : Real.log (max 1 (house (((n : 𝓞 F) + 1 : 𝓞 F) : F))) ≤ n + 1 := by
  have h : (((n : 𝓞 F) + 1 : 𝓞 F) : F) = ((n + 1 : ℕ) : F) := by
    rw [← Nat.cast_succ]
    exact map_natCast (algebraMap (𝓞 F) F) (n + 1)
  rw [h]
  exact_mod_cast log_house_nat_cast_le (F := F) (n + 1)

theorem log_house_vector_field_coeff_le {a N : ℕ} {ParameterInputIndex : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : HomogeneousMonicForm a N ParameterInputIndex) (ha : 1 ≤ a)
    {α β : 𝓞 F} {lam : MvPolynomial (Fin 2) (𝓞 F)} (lambdaHomogeneous : lam.IsHomogeneous (a - 1)) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hCoeffLogHouse : ∀ i m, Real.log (max 1 (house (((ParameterInputIndex.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ)
    (hα : Real.log (max 1 (house ((α : 𝓞 F) : F))) ≤ Λ) (hβ : Real.log (max 1 (house ((β : 𝓞 F) : F))) ≤ Λ)
    (hl : ∀ m, Real.log (max 1 (house ((lam.coeff m : 𝓞 F) : F))) ≤ Λ) (i : ℕ) (m : Fin 2 →₀ ℕ) :
    Real.log (max 1 (house ((((vectorFieldDeriv ParameterInputIndex α β lam).coeff i).coeff m : 𝓞 F) : F))) ≤
      2 * Λ + (a * N + N + a + 4 : ℕ) := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have ha' : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  set b : ℝ := 2 * Λ + ((a : ℝ) * N + N + a) with hb
  have hbNonneg : 0 ≤ b := by positivity
  have haN : 0 ≤ (a : ℝ) * N := by positivity
  have hT : ∀ (k : Fin 2) (γ : 𝓞 F), Real.log (max 1 (house ((γ : 𝓞 F) : F))) ≤ Λ →
      Real.log (max 1 (house (((MvPolynomial.C γ * MvPolynomial.pderiv k (ParameterInputIndex.coeff i)).coeff m : 𝓞 F) : F))) ≤ b := by
    intro k γ hγ
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_pderiv]
    by_cases hc : (ParameterInputIndex.coeff i).coeff (m + Finsupp.single k 1) = 0
    · rw [hc, zero_mul, mul_zero, logHouse_zero2]
      exact hbNonneg
    · have hmem : m + Finsupp.single k 1 ∈ (ParameterInputIndex.coeff i).support := MvPolynomial.mem_support_iff.2 hc
      have hExponentBound := coeff_support_exponent_sum_le hG i hmem
      have hSuccExponentLe : m k + 1 ≤ a * N := by
        fin_cases k <;> simp at hExponentBound ⊢ <;> omega
      have h1 := log_house_integral_mul_le γ ((ParameterInputIndex.coeff i).coeff (m + Finsupp.single k 1) * ((m k : 𝓞 F) + 1))
      have h2 := log_house_integral_mul_le ((ParameterInputIndex.coeff i).coeff (m + Finsupp.single k 1)) ((m k : 𝓞 F) + 1)
      have h3 := log_house_nat_cast_add_one_le (F := F) (m k)
      have h4 : ((m k : ℕ) : ℝ) + 1 ≤ (a : ℝ) * N := by exact_mod_cast hSuccExponentLe
      linarith [hCoeffLogHouse i (m + Finsupp.single k 1)]
  have hL : Real.log (max 1 (house (((lam * (ParameterInputIndex.coeff (i + 1) * ((i : MvPolynomial (Fin 2) (𝓞 F)) + 1))).coeff m :
      𝓞 F) : F))) ≤ b + 2 := by
    have hc : ((i : MvPolynomial (Fin 2) (𝓞 F)) + 1) = MvPolynomial.C ((i : 𝓞 F) + 1) := by simp
    rw [hc]
    conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff lam, Finset.sum_mul, MvPolynomial.coeff_sum]
    have hcard : (lam.support.card : ℝ) ≤ a := by
      have := homogeneous_bivariate_support_card_le lambdaHomogeneous
      exact_mod_cast (show lam.support.card ≤ a by omega)
    have hs := log_house_integral_sum_le lam.support
      (fun v => (MvPolynomial.monomial v (lam.coeff v) * (ParameterInputIndex.coeff (i + 1) * MvPolynomial.C ((i : 𝓞 F) + 1))).coeff m)
      (b := 2 * Λ + N) (by positivity) (fun v _ => ?_)
    · linarith
    rw [MvPolynomial.coeff_monomial_mul']
    split_ifs with hWitness
    · rw [mul_comm (ParameterInputIndex.coeff (i + 1)), MvPolynomial.coeff_C_mul]
      by_cases hi : i + 1 ≤ N
      · have h1 := log_house_integral_mul_le (lam.coeff v) (((i : 𝓞 F) + 1) * (ParameterInputIndex.coeff (i + 1)).coeff (m - v))
        have h2 := log_house_integral_mul_le ((i : 𝓞 F) + 1) ((ParameterInputIndex.coeff (i + 1)).coeff (m - v))
        have h3 := log_house_nat_cast_add_one_le (F := F) i
        have h4 : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
        linarith [hl v, hCoeffLogHouse (i + 1) (m - v)]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)]
        simp only [MvPolynomial.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, mul_zero]
        rw [logHouse_zero2]
        positivity
    · rw [logHouse_zero2]
      positivity
  rw [coeff_vector_field_deriv, MvPolynomial.coeff_add, MvPolynomial.coeff_add]
  have h12 := log_house_integral_add_le hbNonneg (hT 0 α hα) (hT 1 β hβ)
  have hSizeEstimate := log_house_integral_add_le (by positivity) h12 hL
  have hcast : ((a * N + N + a + 4 : ℕ) : ℝ) = (a : ℝ) * N + N + a + 4 := by push_cast; ring
  rw [hcast]
  linarith

end TranscendenceBasisAlgSize

section Main

private theorem isHomogeneous_of_map {R S : Type} [CommRing R] [CommRing S] {f : R →+* S}
    (hf : Function.Injective f) {φ : MvPolynomial (Fin 2) R} {n : ℕ} (h : (MvPolynomial.map f φ).IsHomogeneous n) :
    φ.IsHomogeneous n := fun d hd => h (by rwa [MvPolynomial.coeff_map, ne_eq, map_eq_zero_iff f hf])

private theorem witt_specialization_eq_map {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    (σ : 𝓞 F →+* WittVector p (PrimeFieldClosure p)) (G : (MvPolynomial (Fin 2) (𝓞 F))[X]) :
    reduceForm σ G = G.map (MvPolynomial.map (wittConstCoeff.comp σ)) := by
  rw [reduceForm, Polynomial.map_map]
  congr 1
  ext <;> simp

def resultantDegreeSum (a N : ℕ) : ℕ := N * (a * N - 1) + N * (a * (N - 1))

def resultantHeightConstant (cr : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  d * (2 * resultantDegreeSum a N + 2) * (cr a N d * (a * N + N + a + 6) + 2 * resultantDegreeSum a N + 3)

theorem divisor_degree_mod_p_of_auxiliary {cr : ℕ → ℕ → ℕ → ℕ} (hrk : RankPreservingDenominatorStatement) (hMapEq12 : NormMapCommutesStatement) (hAtomCount2 : NormCoeffBoundStatement cr) :
    DivisorDegreeModPStatement (resultantHeightConstant cr) := by
  intro a N d F _ _ hd ParameterInputIndex α₁ β₁ lamInt Λ hΛ hFBound hData hDataAux hCoeffLogHouse hAlphaAux hBetaStep hLamStep
  classical
  have hIntAlgMapInj : Function.Injective (algebraMap (𝓞 F) F) := IsFractionRing.injective (𝓞 F) F
  obtain ⟨e, he⟩ : ∃ e, N * (a * N - 1) = e := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, N * (a * (N - 1)) = D := ⟨_, rfl⟩
  have hS : resultantDegreeSum a N = e + D := by rw [resultantDegreeSum, he, hD]
  have hMapDerivResultant : ∀ (K : Type) [Field K] (f : 𝓞 F →+* K), MvPolynomial.map f (resultantNorm ParameterInputIndex (derivative ParameterInputIndex)) =
      normInAdjoinRoot (ParameterInputIndex.map (MvPolynomial.map f)) (derivative (ParameterInputIndex.map (MvPolynomial.map f))) := by
    intro K _ f
    rw [hMapEq12 (𝓞 F) K f ParameterInputIndex (derivative ParameterInputIndex) hFBound.monic, Polynomial.derivative_map]
    rfl
  have hMapVectorResultant : ∀ (K : Type) [Field K] (f : 𝓞 F →+* K), MvPolynomial.map f (resultantNorm ParameterInputIndex (vectorFieldDeriv ParameterInputIndex α₁ β₁ lamInt)) =
      normInAdjoinRoot (ParameterInputIndex.map (MvPolynomial.map f)) (weightedDirectionalDerivative (ParameterInputIndex.map (MvPolynomial.map f)) (f α₁) (f β₁) (MvPolynomial.map f lamInt)) := by
    intro K _ f
    rw [hMapEq12 (𝓞 F) K f ParameterInputIndex _ hFBound.monic, map_vector_field_deriv]
    rfl
  have hMapDeltaF := hMapDerivResultant F (algebraMap (𝓞 F) F)
  have hDerivResultantMap := hMapVectorResultant F (algebraMap (𝓞 F) F)
  have hDerivResultantHom2 := resultant_isHomogeneous hData.form
  have hVectorResultantHom := dehomogenize_form hData.form hData.a1 hData.lambdaHomogeneous (α₁ : F) (β₁ : F)
  rw [hD] at hDerivResultantHom2
  rw [he] at hVectorResultantHom
  have hDerivResultantHom : (resultantNorm ParameterInputIndex (derivative ParameterInputIndex)).IsHomogeneous D := isHomogeneous_of_map hIntAlgMapInj (by rw [hMapDeltaF]; exact hDerivResultantHom2)
  have hVectorResultantHom2 : (resultantNorm ParameterInputIndex (vectorFieldDeriv ParameterInputIndex α₁ β₁ lamInt)).IsHomogeneous e :=
    isHomogeneous_of_map hIntAlgMapInj (by rw [hDerivResultantMap]; exact hVectorResultantHom)
  have hLambdaHom : lamInt.IsHomogeneous (a - 1) := isHomogeneous_of_map hIntAlgMapInj hData.lambdaHomogeneous
  have hNRealNonneg : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hB0 : (0 : ℝ) ≤ ((a * N + N + a + 4 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hBN : (N : ℝ) ≤ ((a * N + N + a + 4 : ℕ) : ℝ) := by exact_mod_cast (show N ≤ a * N + N + a + 4 by omega)
  set L : ℝ := 2 * Λ + ((a * N + N + a + 4 : ℕ) : ℝ) with hL
  have hLNonneg : 0 ≤ L := by positivity
  have hCoeffLogHouseLe : ∀ i m, Real.log (max 1 (house (((ParameterInputIndex.coeff i).coeff m : 𝓞 F) : F))) ≤ L := fun i m => by
    have := hCoeffLogHouse i m
    linarith
  have hDerivResultantBound := hAtomCount2 a N d F hd ParameterInputIndex (derivative ParameterInputIndex) L hLNonneg hFBound
    ((Polynomial.natDegree_derivative_le ParameterInputIndex).trans (by rw [hFBound.deg]; omega))
    (fun i => (coeff_is_homogeneous2 hFBound i).totalDegree_le.trans
      ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left a (Nat.sub_le N 1))))
    hCoeffLogHouseLe (fun i m => by have := derivative_coeff_log_house_le hFBound hΛ hCoeffLogHouse i m; linarith)
  have hVectorResultantBound := hAtomCount2 a N d F hd ParameterInputIndex (vectorFieldDeriv ParameterInputIndex α₁ β₁ lamInt) L hLNonneg hFBound
    (Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i hi => vector_field_deriv_coeff_eq_zero_of_ge hFBound hi.le)
    (fun i => (vector_field_deriv_coeff_homogeneous hFBound hData.a1 hLambdaHom α₁ β₁ i).totalDegree_le.trans
      ((Nat.sub_le _ _).trans (Nat.sub_le _ _)))
    hCoeffLogHouseLe (fun i m => by have := log_house_vector_field_coeff_le hFBound hData.a1 hLambdaHom hΛ hCoeffLogHouse hAlphaAux hBetaStep hLamStep i m; linarith)
  set l : ℝ := (cr a N d : ℝ) * (1 + L) with hl
  have hEllNonneg : 0 ≤ l := by positivity
  have hentry : ∀ P : MvPolynomial (Fin 2) (𝓞 F), ∀ n, P.IsHomogeneous n →
      (∀ m, Real.log (max 1 (house ((P.coeff m : 𝓞 F) : F))) ≤ l) →
      ∀ k, Real.log (max 1 (house (((dehomogenize P).coeff k : 𝓞 F) : F))) ≤ l := by
    intro P n hP hb k
    obtain ⟨m, hm⟩ := exists_coeff_dehomogenize hP k
    rw [hm]
    exact hb m
  set A := sylvesterMatrix e D (dehomogenize (resultantNorm ParameterInputIndex (derivative ParameterInputIndex))) (dehomogenize (resultantNorm ParameterInputIndex (vectorFieldDeriv ParameterInputIndex α₁ β₁ lamInt)))
    with hA
  have hEntryLogLe : ∀ i j, Real.log (max 1 (house ((A i j : 𝓞 F) : F))) ≤ l := by
    intro i j
    induction j using Fin.addCases with
    | left j =>
      simp only [hA, sylvesterMatrix, Matrix.of_apply, sylvesterColumn, Fin.addCases_left]
      rw [Polynomial.coeff_X_pow_mul']
      split_ifs
      · exact hentry _ _ hDerivResultantHom hDerivResultantBound _
      · rw [logHouse_zero2]
        exact hEllNonneg
    | right j =>
      simp only [hA, sylvesterMatrix, Matrix.of_apply, sylvesterColumn, Fin.addCases_right]
      rw [Polynomial.coeff_X_pow_mul']
      split_ifs
      · exact hentry _ _ hVectorResultantHom2 hVectorResultantBound _
      · rw [logHouse_zero2]
        exact hEllNonneg
  obtain ⟨E₁, hMatrixExceptional, hMatrixCardBound, hMatrixRank⟩ := hrk d F hd (e + D) (e + D) A l hEllNonneg hEntryLogLe
  set A₀ : Matrix (Fin 1) (Fin 1) (𝓞 F) := Matrix.of fun _ _ => (dehomogenize (resultantNorm ParameterInputIndex (derivative ParameterInputIndex))).coeff D
    with hA₀
  obtain ⟨E₂, hScalarExceptional, hScalarCardBound, hScalarRank⟩ := hrk d F hd 1 1 A₀ l hEllNonneg (fun _ _ => hentry _ _ hDerivResultantHom hDerivResultantBound D)
  refine ⟨E₁ * E₂, mul_ne_zero hMatrixExceptional hScalarExceptional, ?_, ?_⟩
  ·
    have hw : (1 : ℝ) ≤ 1 + Λ := by linarith
    have hdRealNonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have hEDSumNonneg : (0 : ℝ) ≤ ((e + D : ℕ) : ℝ) := Nat.cast_nonneg _
    have hCrNonneg : (0 : ℝ) ≤ (cr a N d : ℝ) := Nat.cast_nonneg _
    set C : ℝ := (cr a N d : ℝ) * (((a * N + N + a + 4 : ℕ) : ℝ) + 2) with hC
    have hCNonneg : 0 ≤ C := by positivity
    have hLLeC : l ≤ C * (1 + Λ) := by
      have h1 : (1 : ℝ) + L ≤ (((a * N + N + a + 4 : ℕ) : ℝ) + 2) * (1 + Λ) := by
        rw [hL]
        nlinarith
      calc l = (cr a N d : ℝ) * (1 + L) := rfl
        _ ≤ (cr a N d : ℝ) * ((((a * N + N + a + 4 : ℕ) : ℝ) + 2) * (1 + Λ)) :=
          mul_le_mul_of_nonneg_left h1 hCrNonneg
        _ = C * (1 + Λ) := by rw [hC]; ring
    have hLogLe : Real.log (((e + D : ℕ) : ℝ) + ((e + D : ℕ) : ℝ) + 1) ≤ (2 * ((e + D : ℕ) : ℝ) + 3) * (1 + Λ) := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((e + D : ℕ) : ℝ) + ((e + D : ℕ) : ℝ) + 1 by positivity)
      nlinarith
    have hLogOneLe : Real.log (((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) + 1) ≤ (2 * ((e + D : ℕ) : ℝ) + 3) * (1 + Λ) := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) + 1 by positivity)
      push_cast at this ⊢
      nlinarith
    have h1 : integerLogHeight E₁ ≤ (d : ℝ) * (((e + D : ℕ) : ℝ) + ((e + D : ℕ) : ℝ)) *
        ((C + (2 * ((e + D : ℕ) : ℝ) + 3)) * (1 + Λ)) :=
      hMatrixCardBound.trans (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
    have h2 : integerLogHeight E₂ ≤ (d : ℝ) * (((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ)) * ((C + (2 * ((e + D : ℕ) : ℝ) + 3)) * (1 + Λ)) :=
      hScalarCardBound.trans (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
    have hG : ((resultantHeightConstant cr a N d : ℕ) : ℝ) = (d : ℝ) * (2 * ((e + D : ℕ) : ℝ) + 2) *
        ((cr a N d : ℝ) * (((a * N + N + a + 4 : ℕ) : ℝ) + 2) + 2 * ((e + D : ℕ) : ℝ) + 3) := by
      simp only [resultantHeightConstant, hS]
      push_cast
      ring
    calc integerLogHeight (E₁ * E₂) ≤ integerLogHeight E₁ + integerLogHeight E₂ := HeightElimination.logHeight_mul_le2 _ _
      _ ≤ _ := add_le_add h1 h2
      _ = ((resultantHeightConstant cr a N d : ℕ) : ℝ) * (1 + Λ) := by
        rw [hG, hC]
        push_cast
        ring
  ·
    intro p _ σ hEAuxBound _ h hLower hHAux
    set φp : 𝓞 F →+* PrimeFieldClosure p := wittConstCoeff.comp σ with hEvalMap6
    have hE1Ne : ((E₁ : ℤ) : PrimeFieldClosure p) ≠ 0 := by
      intro h0
      rw [CharP.intCast_eq_zero_iff (PrimeFieldClosure p) p] at h0
      exact hEAuxBound (dvd_mul_of_dvd_left h0 _)
    have hE2Ne : ((E₂ : ℤ) : PrimeFieldClosure p) ≠ 0 := by
      intro h0
      rw [CharP.intCast_eq_zero_iff (PrimeFieldClosure p) p] at h0
      exact hEAuxBound (dvd_mul_of_dvd_right h0 _)
    have hMapSpec := witt_specialization_eq_map σ ParameterInputIndex
    have hMapResultant : MvPolynomial.map φp (resultantNorm ParameterInputIndex (derivative ParameterInputIndex)) =
        normInAdjoinRoot (reduceForm σ ParameterInputIndex) (derivative (reduceForm σ ParameterInputIndex)) := by
      rw [hMapSpec]
      exact hMapDerivResultant (PrimeFieldClosure p) φp
    have hMapCompanion : MvPolynomial.map φp (resultantNorm ParameterInputIndex (vectorFieldDeriv ParameterInputIndex α₁ β₁ lamInt)) = normInAdjoinRoot (reduceForm σ ParameterInputIndex)
        (weightedDirectionalDerivative (reduceForm σ ParameterInputIndex) (wittConstCoeff (σ α₁)) (wittConstCoeff (σ β₁)) (lamInt.map (wittConstCoeff.comp σ))) := by
      rw [hMapSpec]
      exact hMapVectorResultant (PrimeFieldClosure p) φp
    rw [← hMapResultant] at hLower
    rw [← hMapCompanion] at hHAux
    have hMapped := hDerivResultantHom.map φp
    have hHomogeneousMap := hVectorResultantHom2.map φp
    have hLeadCoeffNe : algebraMap (𝓞 F) F ((dehomogenize (resultantNorm ParameterInputIndex (derivative ParameterInputIndex))).coeff D) ≠ 0 := by
      rw [← Polynomial.coeff_map, map_dehomogenize, hMapDeltaF, ← eval_zero_one_eq_dehom_coeff hDerivResultantHom2]
      exact hDataAux
    have hEvalNe : MvPolynomial.eval ![0, 1] (MvPolynomial.map φp (resultantNorm ParameterInputIndex (derivative ParameterInputIndex))) ≠ 0 := by
      rw [eval_zero_one_eq_dehom_coeff hMapped, ← map_dehomogenize, Polynomial.coeff_map]
      intro h0
      have hr := hScalarRank (PrimeFieldClosure p) φp hE2Ne
      have hz : A₀.map φp = 0 := by
        ext i j
        simp [hA₀, h0]
      rw [hz, Matrix.rank_zero] at hr
      have hunit : IsUnit (A₀.map (algebraMap (𝓞 F) F)) := by
        rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_unique]
        exact isUnit_iff_ne_zero.2 (by simpa [hA₀] using hLeadCoeffNe)
      rw [Matrix.rank_of_isUnit _ hunit] at hr
      simp at hr
    have hAux := dehomogenize_degree_of_dvd hMapped hEvalNe hLower
    have hDehomNe2 : dehomogenize (MvPolynomial.map φp (resultantNorm ParameterInputIndex (derivative ParameterInputIndex))) ≠ 0 := by
      intro h0
      apply hEvalNe
      rw [eval_zero_one_eq_dehom_coeff hMapped, h0, Polynomial.coeff_zero]
    have hD1 := resultant_degree_bound (e := e) ((natDegree_dehomogenize_le _).trans hMapped.totalDegree_le) hDehomNe2
      ((natDegree_dehomogenize_le _).trans hHomogeneousMap.totalDegree_le) (map_dvd dehomogenize hLower) (map_dvd dehomogenize hHAux)
    have hAMap : A.map φp = sylvesterMatrix e D (dehomogenize (MvPolynomial.map φp (resultantNorm ParameterInputIndex (derivative ParameterInputIndex))))
        (dehomogenize (MvPolynomial.map φp (resultantNorm ParameterInputIndex (vectorFieldDeriv ParameterInputIndex α₁ β₁ lamInt)))) := by
      rw [hA, map_sylvester_matrix, map_dehomogenize, map_dehomogenize]
    have hAF : A.map (algebraMap (𝓞 F) F) = sylvesterMatrix e D
        (dehomogenize (normInAdjoinRoot (chartTransform ParameterInputIndex) (derivative (chartTransform ParameterInputIndex))))
        (dehomogenize (normInAdjoinRoot (chartTransform ParameterInputIndex) (weightedDirectionalDerivative (chartTransform ParameterInputIndex) (α₁ : F) (β₁ : F) (lamInt.map (algebraMap (𝓞 F) F))))) := by
      rw [hA, map_sylvester_matrix, map_dehomogenize, map_dehomogenize, hMapDeltaF, hDerivResultantMap]
    have hcF : (dehomogenize (normInAdjoinRoot (chartTransform ParameterInputIndex) (derivative (chartTransform ParameterInputIndex)))).coeff D ≠ 0 := by
      rw [← eval_zero_one_eq_dehom_coeff hDerivResultantHom2]
      exact hDataAux
    have hNatDegreeEq : (dehomogenize (normInAdjoinRoot (chartTransform ParameterInputIndex) (derivative (chartTransform ParameterInputIndex)))).natDegree = D :=
      Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ((natDegree_dehomogenize_le _).trans hDerivResultantHom2.totalDegree_le) hcF
    have hDehomNe : dehomogenize (normInAdjoinRoot (chartTransform ParameterInputIndex) (derivative (chartTransform ParameterInputIndex))) ≠ 0 := by
      intro h0
      rw [h0, Polynomial.coeff_zero] at hcF
      exact hcF rfl
    have hDegBound := natDegree_resultant_le (e := e) hNatDegreeEq hDehomNe ((natDegree_dehomogenize_le _).trans hVectorResultantHom.totalDegree_le)
    have hC := homogeneous_rank_bound hDerivResultantHom2 hVectorResultantHom hData.R hDehomNe
    have hrank := hMatrixRank (PrimeFieldClosure p) φp hE1Ne
    rw [hAMap, hAF] at hrank
    omega

end Main

end ArithmeticCore.D
