/- Reading edition
Constructs a weighted companion matrix whose power has trace equal to weighted root power
sums, using Vandermonde eigenvectors, and bounds the degree and coefficient size of the
resulting polynomial.
-/

module
public import P.Vojta.T.TransferCertificateStepStatements
public import P.Vojta.G.GrowthIterationAndJumpClosure
public import P.Vojta.R.RootDerivativePowerSumPolynomials
public import P.Vojta.C.CompanionMatricesForRootArithmetic
public import P.Arithmetic.S.SmallPolynomialClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.TransferCertificate
open ArithmeticCore.V.PeriodRepresentation

namespace powerSumPolynomialStep
open scoped Matrix
open ArithmeticCore.V.Vojta.Size2.MonicRootAddMulBound (bounded_add2 bounded_mul26 bounded_mono92 bounded_zero bounded_one)

theorem bounded_sum12 {σ ι : Type} {g : ℕ} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) (hf : ∀ i ∈ s, Bounded2 g (f i)) :
    Bounded2 (g + s.card) (∑ i ∈ s, f i) := by
  refine ⟨(MvPolynomial.totalDegree_finsetSum s f).trans (Finset.sup_le fun i hi => (hf i hi).1.trans
    (Nat.le_add_right _ _)), ?_⟩
  have h := ArithmeticCore.UniformSelection.PolyNorms.coeff_l1_norm_sum_le s f
  have h' : ∑ i ∈ s, ArithmeticCore.UniformSelection.PolyNorms.coeffNatAbsSum5 (f i) ≤ s.card * 2 ^ g := by
    have h₂ := Finset.sum_le_card_nsmul s (fun i => ArithmeticCore.UniformSelection.PolyNorms.coeffNatAbsSum5 (f i)) (2 ^ g) fun i hi => (hf i hi).2
    rwa [smul_eq_mul] at h₂
  have hc : s.card ≤ 2 ^ s.card := (Nat.lt_two_pow_self).le
  calc _ ≤ s.card * 2 ^ g := h.trans h'
    _ ≤ 2 ^ s.card * 2 ^ g := Nat.mul_le_mul_right _ hc
    _ = 2 ^ (g + s.card) := by rw [pow_add, mul_comm]

theorem bounded_natCast {σ : Type} (n : ℕ) : Bounded2 n (n : MvPolynomial σ ℤ) := by
  have h : (n : MvPolynomial σ ℤ) = ∑ _i ∈ Finset.range n, 1 := by simp
  rw [h]
  simpa using bounded_sum12 (Finset.range n) (fun _ => (1 : MvPolynomial σ ℤ)) fun _ _ => bounded_one 0

theorem bounded_X {σ : Type} (i : σ) : Bounded2 1 (MvPolynomial.X i : MvPolynomial σ ℤ) := by
  refine ⟨by rw [MvPolynomial.totalDegree_X], ?_⟩
  simp [MvPolynomial.support_X]

theorem bounded_neg2 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) : Bounded2 g (-P) := by
  refine ⟨by rw [MvPolynomial.totalDegree_neg]; exact hP.1, ?_⟩
  have h := ArithmeticCore.UniformSelection.PolyNorms.coeff_l1_norm_neg P
  unfold ArithmeticCore.UniformSelection.PolyNorms.coeffNatAbsSum5 at h
  rw [h]
  exact hP.2

theorem bounded_matrix_mul_apply {σ : Type} {N a b : ℕ} {A B : Matrix (Fin N) (Fin N) (MvPolynomial σ ℤ)}
    (hA : ∀ i j, Bounded2 a (A i j)) (hB : ∀ i j, Bounded2 b (B i j)) (i k : Fin N) : Bounded2 (a + b + N) ((A * B) i k) := by
  rw [Matrix.mul_apply]
  simpa using bounded_sum12 Finset.univ (fun j => A i j * B j k) fun j _ => bounded_mul26 (hA i j) (hB j k)

def coeffVar (N k : ℕ) : MvPolynomial (Fin N) ℤ := if h : k < N then MvPolynomial.X ⟨k, h⟩ else 1

def companionMatrix2 (N : ℕ) : Matrix (Fin N) (Fin N) (MvPolynomial (Fin N) ℤ) :=
  fun i k => if (i : ℕ) + 1 = k then 1 else if (i : ℕ) + 1 = N then -MvPolynomial.X k else 0

def companionDerivativeMatrix (N : ℕ) : Matrix (Fin N) (Fin N) (MvPolynomial (Fin N) ℤ) :=
  fun i j => ∑ k ∈ Finset.range (N + 1), (k * coeffVar N k) * (companionMatrix2 N ^ k) i j

def powerSumPolynomial (N E : ℕ) : MvPolynomial (Fin N) ℤ := (companionDerivativeMatrix N ^ E).trace

theorem bounded_coeffVar (N k : ℕ) : Bounded2 1 (coeffVar N k) := by
  unfold coeffVar
  split_ifs
  · exact bounded_X _
  · exact bounded_one 1

theorem bounded_companion_entry2 (N : ℕ) (i k : Fin N) : Bounded2 1 (companionMatrix2 N i k) := by
  unfold companionMatrix2
  split_ifs
  · exact bounded_one 1
  · exact bounded_neg2 (bounded_X k)
  · exact bounded_zero 1

theorem bounded_companion_pow_entry (N k : ℕ) (i j : Fin N) :
    Bounded2 (k * (N + 1)) ((companionMatrix2 N ^ k) i j) := by
  induction k generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs
    · exact bounded_one _
    · exact bounded_zero _
  | succ k ih =>
    rw [pow_succ]
    have h := bounded_matrix_mul_apply (fun i j => ih i j) (bounded_companion_entry2 N) i j
    exact bounded_mono92 (by ring_nf; omega) h

theorem bounded_weighted_matrix_entry (N : ℕ) (i j : Fin N) :
    Bounded2 ((N + 1) * (N + 1) + (N + 1)) (companionDerivativeMatrix N i j) := by
  unfold companionDerivativeMatrix
  have h := bounded_sum12 (g := (N + 1) * (N + 1)) (Finset.range (N + 1))
    (fun k => ((k : MvPolynomial (Fin N) ℤ) * coeffVar N k) * (companionMatrix2 N ^ k) i j) fun k hk => by
      have hk' : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      refine bounded_mono92 ?_ (bounded_mul26 (bounded_mul26 (bounded_natCast k) (bounded_coeffVar N k))
        (bounded_companion_pow_entry N k i j))
      nlinarith
  simpa using h

theorem bounded_weighted_matrix_pow_entry (N E : ℕ) (i j : Fin N) :
    Bounded2 (E * ((N + 1) * (N + 1) + (N + 1) + N)) ((companionDerivativeMatrix N ^ E) i j) := by
  induction E generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs
    · exact bounded_one _
    · exact bounded_zero _
  | succ E ih =>
    rw [pow_succ]
    have h := bounded_matrix_mul_apply (fun i j => ih i j) (bounded_weighted_matrix_entry N) i j
    exact bounded_mono92 (by ring_nf; omega) h

theorem bounded_power_sum_polynomial (N E : ℕ) : Bounded2 (E * ((N + 1) * (N + 1) + (N + 1) + N) + N) (powerSumPolynomial N E) := by
  unfold powerSumPolynomial Matrix.trace
  simpa using bounded_sum12 Finset.univ (fun i => (companionDerivativeMatrix N ^ E).diag i) fun i _ =>
    bounded_weighted_matrix_pow_entry N E i i


theorem companion_row_sum_eq_pow_succ {S : Type} [CommRing S] {N : ℕ} (φ : MvPolynomial (Fin N) ℤ →+* S) (t : S)
    (ht : ∑ k ∈ Finset.range (N + 1), φ (coeffVar N k) * t ^ k = 0) :
    (companionMatrix2 N).map φ *ᵥ (fun k : Fin N => t ^ (k : ℕ)) = t • fun k : Fin N => t ^ (k : ℕ) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hd : (i : ℕ) + 1 = N
  · have hk : ∀ k : Fin N, φ (companionMatrix2 N i k) * t ^ (k : ℕ) = -(φ (MvPolynomial.X k) * t ^ (k : ℕ)) := by
      intro k
      have hNonzero : (i : ℕ) + 1 ≠ k := by omega
      simp only [companionMatrix2, hNonzero, eq_true hd, ↓reduceIte, map_neg, neg_mul]
    rw [Finset.sum_congr rfl fun k _ => hk k, Finset.sum_neg_distrib]
    have hsum : ∑ k : Fin N, φ (MvPolynomial.X k) * t ^ (k : ℕ) =
        ∑ k ∈ Finset.range N, φ (coeffVar N k) * t ^ k := by
      rw [← Fin.sum_univ_eq_sum_range (fun k => φ (coeffVar N k) * t ^ k)]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [coeffVar, k.isLt]
    have hN : coeffVar N N = 1 := by simp [coeffVar]
    rw [Finset.sum_range_succ, hN, map_one, one_mul] at ht
    rw [hsum, ← pow_succ', hd]
    linear_combination -ht
  · have hlt : (i : ℕ) + 1 < N := by omega
    rw [Finset.sum_eq_single ⟨(i : ℕ) + 1, hlt⟩]
    · simp [companionMatrix2, pow_succ,        mul_comm]
    · intro k _ hk
      have hNonzero : (i : ℕ) + 1 ≠ k := fun h => hk (Fin.ext h.symm)
      simp [companionMatrix2, hNonzero, hd]
    · simp

theorem companion_pow_mulVec_vandermonde {S : Type} [CommRing S] {N : ℕ} (φ : MvPolynomial (Fin N) ℤ →+* S) (t : S)
    (ht : ∑ k ∈ Finset.range (N + 1), φ (coeffVar N k) * t ^ k = 0) (k : ℕ) :
    ((companionMatrix2 N).map φ) ^ k *ᵥ (fun j : Fin N => t ^ (j : ℕ)) = t ^ k • fun j : Fin N => t ^ (j : ℕ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, companion_row_sum_eq_pow_succ φ t ht, Matrix.mulVec_smul, ih, smul_smul, pow_succ']

theorem weighted_matrix_mulVec_vandermonde {S : Type} [CommRing S] {N : ℕ} (φ : MvPolynomial (Fin N) ℤ →+* S) (t : S)
    (ht : ∑ k ∈ Finset.range (N + 1), φ (coeffVar N k) * t ^ k = 0) :
    (companionDerivativeMatrix N).map φ *ᵥ (fun j : Fin N => t ^ (j : ℕ)) =
      (∑ k ∈ Finset.range (N + 1), (k : S) * φ (coeffVar N k) * t ^ k) • fun j : Fin N => t ^ (j : ℕ) := by
  funext i
  have h := fun k => congrFun (companion_pow_mulVec_vandermonde φ t ht k) i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
  simp only [companionDerivativeMatrix, map_sum, map_mul, map_natCast, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk := h k
  rw [← Matrix.map_pow] at hk
  simp only [Matrix.map_apply] at hk
  simp only [mul_assoc, ← Finset.mul_sum, hk]

theorem weighted_matrix_pow_mulVec {S : Type} [CommRing S] {N : ℕ} (φ : MvPolynomial (Fin N) ℤ →+* S) (t : S)
    (ht : ∑ k ∈ Finset.range (N + 1), φ (coeffVar N k) * t ^ k = 0) (E : ℕ) :
    ((companionDerivativeMatrix N).map φ) ^ E *ᵥ (fun j : Fin N => t ^ (j : ℕ)) =
      (∑ k ∈ Finset.range (N + 1), (k : S) * φ (coeffVar N k) * t ^ k) ^ E • fun j : Fin N => t ^ (j : ℕ) := by
  induction E with
  | zero => simp
  | succ E ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, weighted_matrix_mulVec_vandermonde φ t ht, Matrix.mulVec_smul, ih, smul_smul, pow_succ']

theorem trace_eq_sum_eigenvalues2 {R : Type} [CommRing R] [IsDomain R] {N : ℕ} (x : Fin N → R)
    (hx : Function.Injective x) (M : Matrix (Fin N) (Fin N) R) (w : Fin N → R)
    (hM : ∀ i, M *ᵥ (fun k : Fin N => x i ^ (k : ℕ)) = w i • fun k : Fin N => x i ^ (k : ℕ)) :
    M.trace = ∑ i, w i := by
  set V : Matrix (Fin N) (Fin N) R := (Matrix.vandermonde x).transpose
  have hV : M * V = V * Matrix.diagonal w := by
    ext k i
    have h := congrFun (hM i) k
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
    rw [Matrix.mul_diagonal, Matrix.mul_apply]
    simp only [V, Matrix.transpose_apply, Matrix.vandermonde_apply, h]
    ring
  have hDetAux4 : V.det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hx
  refine mul_left_cancel₀ hDetAux4 ?_
  calc V.det * M.trace = (M * (V * V.adjugate)).trace := by
        rw [Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
    _ = (V * (Matrix.diagonal w * V.adjugate)).trace := by rw [← Matrix.mul_assoc, hV, Matrix.mul_assoc]
    _ = (Matrix.diagonal w * (V.adjugate * V)).trace := by rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
    _ = V.det * ∑ i, w i := by
        rw [Matrix.adjugate_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, Matrix.trace_diagonal,
          smul_eq_mul]

theorem derivative_eval_mul_self {R : Type} [CommRing R] (p : Polynomial R) {n : ℕ} (hp : p.natDegree ≤ n) (t : R) :
    (Polynomial.derivative p).eval t * t = ∑ k ∈ Finset.range (n + 1), (k : R) * p.coeff k * t ^ k := by
  rw [Polynomial.derivative_eval, Polynomial.sum_over_range' _ (fun k => by simp) (n + 1) (by omega),
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases k with _ | k
  · simp
  · simp only [Nat.add_sub_cancel, pow_succ]
    ring

theorem power_sum_polynomial_aeval_coeffs (N E : ℕ) :
    MvPolynomial.aeval (fun j : Fin N => (∏ i, (Polynomial.X - Polynomial.C (MvPolynomial.X i :
      MvPolynomial (Fin N) ℤ))).coeff j) (powerSumPolynomial N E) = ∑ i, lossWeight (MvPolynomial.X : Fin N → MvPolynomial (Fin N) ℤ) i ^ E := by
  set g : Polynomial (MvPolynomial (Fin N) ℤ) := ∏ i, (Polynomial.X - Polynomial.C (MvPolynomial.X i))
  set ψ : MvPolynomial (Fin N) ℤ →+* MvPolynomial (Fin N) ℤ :=
    (MvPolynomial.aeval fun j : Fin N => g.coeff j).toRingHom
  have hdeg : g.natDegree = N := by
    have h := Polynomial.natDegree_finsetProd_X_sub_C_eq_card Finset.univ
      (MvPolynomial.X : Fin N → MvPolynomial (Fin N) ℤ)
    rwa [Finset.card_univ, Fintype.card_fin] at h
  have hmonic : g.Monic := Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _
  have hcoeff : ∀ k ∈ Finset.range (N + 1), ψ (coeffVar N k) = g.coeff k := by
    intro k hk
    unfold coeffVar
    split_ifs with h
    · simp [ψ]
    · have hkLe : k = N := by simp at hk; omega
      have h1 := hmonic.coeff_natDegree
      rw [hdeg] at h1
      rw [hkLe, map_one, h1]
  have hRoot5 : ∀ i, ∑ k ∈ Finset.range (N + 1), ψ (coeffVar N k) * MvPolynomial.X i ^ k = 0 := by
    intro i
    rw [Finset.sum_congr rfl fun k hk => by rw [hcoeff k hk], ← Polynomial.eval_eq_sum_range' (by omega)]
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hPowProd : ∀ i, ∑ k ∈ Finset.range (N + 1), (k : MvPolynomial (Fin N) ℤ) * ψ (coeffVar N k) *
      MvPolynomial.X i ^ k = lossWeight MvPolynomial.X i := by
    intro i
    rw [lossWeight, derivative_eval_mul_self g hdeg.le]
    exact Finset.sum_congr rfl fun k hk => by rw [hcoeff k hk]
  have hStepError : ψ (powerSumPolynomial N E) = (((companionDerivativeMatrix N).map ψ) ^ E).trace := by
    rw [powerSumPolynomial, ← Matrix.map_pow]
    simp [Matrix.trace, map_sum]
  change ψ (powerSumPolynomial N E) = _
  rw [hStepError]
  refine trace_eq_sum_eigenvalues2 _ MvPolynomial.X_injective _ _ fun i => ?_
  rw [weighted_matrix_pow_mulVec ψ _ (hRoot5 i), hPowProd i]

theorem power_sum_polynomial_spec (N E : ℕ) : RepresentsLossWeightPowerSum E (powerSumPolynomial N E) := by
  intro S _ ε
  set c : Fin N → MvPolynomial (Fin N) ℤ := fun j =>
    (∏ i, (Polynomial.X - Polynomial.C (MvPolynomial.X i : MvPolynomial (Fin N) ℤ))).coeff j
  have hEpsBound14 : (fun j : Fin N => (∏ i, (Polynomial.X - Polynomial.C (ε i))).coeff j) =
      fun j => MvPolynomial.aeval ε (c j) := by
    funext j
    have h := rootDerivativePowerSumExistence.map_coeff_prod_X_sub_C (MvPolynomial.aeval ε : MvPolynomial (Fin N) ℤ →ₐ[ℤ] S).toRingHom
      MvPolynomial.X j
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X] at h
    exact h.symm
  rw [hEpsBound14, ← MvPolynomial.comp_aeval, AlgHom.comp_apply, power_sum_polynomial_aeval_coeffs]
  simp only [map_sum, map_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := rootDerivativePowerSumExistence.map_root_derivative_weight (MvPolynomial.aeval ε : MvPolynomial (Fin N) ℤ →ₐ[ℤ] S).toRingHom
    MvPolynomial.X i
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X] at h
  rw [h]

theorem linear_le_self_pow (N E : ℕ) :
    E * ((N + 1) * (N + 1) + (N + 1) + N) + N ≤ (N + E + 2) ^ (N + E + 2) := by
  rcases Nat.eq_zero_or_pos (N + E) with h | h
  · have hN : N = 0 := by omega
    have hE : E = 0 := by omega
    simp [hN, hE]
  · have h1 : (N + 1) * (N + 1) + (N + 1) + N ≤ (N + E + 2) * (N + E + 2) := by nlinarith
    have h2 : E * ((N + 1) * (N + 1) + (N + 1) + N) ≤ (N + E) * ((N + E + 2) * (N + E + 2)) :=
      Nat.mul_le_mul (by omega) h1
    have h3 : E * ((N + 1) * (N + 1) + (N + 1) + N) + N ≤ (N + E + 2) ^ 3 := by
      have h4 : (N + E + 2) ^ 3 = (N + E) * ((N + E + 2) * (N + E + 2)) + 2 * ((N + E + 2) * (N + E + 2)) := by ring
      rw [h4]
      nlinarith
    exact h3.trans (Nat.pow_le_pow_right (by omega) (by omega))

end powerSumPolynomialStep

open powerSumPolynomialStep in
theorem root_derivative_power_sum_bound : powerSumPolynomialStep := by
  intro G G' hG N E
  refine ⟨powerSumPolynomial N E, ArithmeticCore.V.Vojta.Size2.MonicRootAddMulBound.bounded_mono92 ?_ (bounded_power_sum_polynomial N E), power_sum_polynomial_spec N E⟩
  calc E * ((N + 1) * (N + 1) + (N + 1) + N) + N ≤ (N + E + 2) ^ (N + E + 2) := linear_le_self_pow N E
    _ ≤ G (N + E) := hG.1.2 (N + E)
    _ ≤ jump2 G (N + E) := Good.le_jump hG.1 (N + E)
    _ ≤ G' (N + E) := by simpa using hG.2 (N + E)

end ArithmeticCore.V.Vojta.TransferCertificate
