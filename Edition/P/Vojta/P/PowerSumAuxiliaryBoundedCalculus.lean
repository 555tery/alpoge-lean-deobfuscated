/- Reading edition
Develops degree and coefficient size bounds for flattened polynomials, Hasse derivatives,
scaled linear substitutions and cleared quotients, combining them into a cubic size bound
for an auxiliary representation.
-/

module
public import P.Vojta.T.TransferCertificateStepStatements
public import P.Vojta.P.PeriodRepresentationDenominatorClearing
public import P.Vojta.G.GrowthIterationAndJumpClosure
public import P.Arithmetic.S.SmallPolynomialClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.TransferCertificate
open AuxiliaryTheory ArithmeticCore.V ArithmeticCore.V.PeriodRepresentation ArithmeticCore.V.PeriodRepresentation.DenominatorClearing2 MvPolynomial
open ArithmeticCore.UniformSelection.PolyNorms (coeffNatAbsSum5 coeff_l1_norm_mul_le coeff_l1_norm_pow_le coeff_l1_norm_prod_le coeff_l1_norm_sum_le coeff_l1_norm_monomial
  coeff_l1_norm_zero coeff_l1_norm_neg)
open Fintype (card)

namespace powerSumAuxiliaryStep

variable {κ : Type}

theorem bounded_mono {g g' : ℕ} {P : MvPolynomial κ ℤ} (h : g ≤ g') (hP : Bounded2 g P) : Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem bounded_mul29 {a b : ℕ} {P Q : MvPolynomial κ ℤ} (hP : Bounded2 a P) (hQ : Bounded2 b Q) :
    Bounded2 (a + b) (P * Q) :=
  ⟨(totalDegree_mul P Q).trans (add_le_add hP.1 hQ.1),
    (coeff_l1_norm_mul_le P Q).trans (by rw [pow_add]; exact Nat.mul_le_mul hP.2 hQ.2)⟩

theorem bounded_pow {a : ℕ} {P : MvPolynomial κ ℤ} (hP : Bounded2 a P) (k : ℕ) : Bounded2 (k * a) (P ^ k) :=
  ⟨(totalDegree_pow P k).trans (Nat.mul_le_mul_left k hP.1),
    (coeff_l1_norm_pow_le P k).trans (by rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left hP.2 k)⟩

theorem bounded_prod14 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial κ ℤ) (h : ι → ℕ)
    (hf : ∀ i ∈ s, Bounded2 (h i) (f i)) : Bounded2 (∑ i ∈ s, h i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact bounded_mul29 (hf a (Finset.mem_insert_self a s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem bounded_sum11 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial κ ℤ) {k : ℕ} (hf : ∀ i ∈ s, Bounded2 k (f i)) :
    Bounded2 (k + s.card) (∑ i ∈ s, f i) := by
  refine ⟨(totalDegree_finsetSum s f).trans (Finset.sup_le fun i hi => (hf i hi).1.trans (Nat.le_add_right _ _)),
    (coeff_l1_norm_sum_le s f).trans ?_⟩
  calc ∑ i ∈ s, coeffNatAbsSum5 (f i) ≤ ∑ _i ∈ s, 2 ^ k := Finset.sum_le_sum fun i hi => (hf i hi).2
    _ = s.card * 2 ^ k := by simp
    _ ≤ 2 ^ k * 2 ^ s.card := by rw [mul_comm]; exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
    _ = 2 ^ (k + s.card) := (pow_add _ _ _).symm

theorem bounded_C {a : ℕ} {m : ℤ} (h : m.natAbs ≤ 2 ^ a) : Bounded2 a (C m : MvPolynomial κ ℤ) :=
  ⟨(totalDegree_C m).le.trans (Nat.zero_le _), by show coeffNatAbsSum5 (C m : MvPolynomial κ ℤ) ≤ _; rw [C_apply, coeff_l1_norm_monomial]; exact h⟩

theorem bounded_zero {a : ℕ} : Bounded2 a (0 : MvPolynomial κ ℤ) := by
  simpa using bounded_C (κ := κ) (a := a) (m := 0) (by simp)

theorem bounded_one {a : ℕ} : Bounded2 a (1 : MvPolynomial κ ℤ) := by
  simpa using bounded_C (κ := κ) (a := a) (m := 1) (by simpa using Nat.one_le_two_pow)

theorem bounded_X (i : κ) : Bounded2 1 (X i : MvPolynomial κ ℤ) :=
  ⟨(totalDegree_X i).le, by show coeffNatAbsSum5 (X i : MvPolynomial κ ℤ) ≤ _; rw [X, coeff_l1_norm_monomial]; norm_num⟩

theorem bounded_neg2 {a : ℕ} {P : MvPolynomial κ ℤ} (hP : Bounded2 a P) : Bounded2 a (-P) :=
  ⟨(totalDegree_neg P).le.trans hP.1, by show coeffNatAbsSum5 (-P) ≤ _; rw [coeff_l1_norm_neg]; exact hP.2⟩

theorem bounded_rename18 {τ : Type} (f : κ → τ) {a : ℕ} {P : MvPolynomial κ ℤ} (hP : Bounded2 a P) :
    Bounded2 a (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  show coeffNatAbsSum5 (rename f P) ≤ _
  refine le_trans ?_ hP.2
  conv_lhs => rw [P.as_sum, map_sum]
  refine (coeff_l1_norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun m _ => ?_))
  rw [rename_monomial, coeff_l1_norm_monomial]


theorem univariateCoefficientBound_hasseDeriv {b : ℕ} {a : Polynomial (MvPolynomial κ ℤ)} (ha : UnivariateCoefficientBound b a) (j : ℕ) :
    UnivariateCoefficientBound (b + b) (Polynomial.hasseDeriv j a) := by
  refine ⟨(Polynomial.natDegree_hasseDeriv_le a j).trans (by have := ha.1; omega), fun k => ?_⟩
  rw [Polynomial.hasseDeriv_coeff]
  by_cases hk : k + j ≤ b
  · have hc : (((k + j).choose j : ℕ) : MvPolynomial κ ℤ) = C (((k + j).choose j : ℕ) : ℤ) := by simp
    rw [hc]
    refine bounded_mul29 (bounded_C ?_) (ha.2 _)
    rw [Int.natAbs_natCast]
    exact (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) hk)
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have := ha.1; omega), mul_zero]
    exact bounded_zero

theorem univariateCoefficientBound_C2 {a : ℕ} {P : MvPolynomial κ ℤ} (hP : Bounded2 a P) : UnivariateCoefficientBound a (Polynomial.C P) :=
  ⟨by simp, fun k => by rw [Polynomial.coeff_C]; split_ifs; exacts [hP, bounded_zero]⟩

theorem univariateCoefficientBound_X {a : ℕ} (ha : 1 ≤ a) : UnivariateCoefficientBound a (Polynomial.X : Polynomial (MvPolynomial κ ℤ)) :=
  ⟨Polynomial.natDegree_X_le.trans ha, fun k => by
    rw [Polynomial.coeff_X]; split_ifs; exacts [bounded_one, bounded_zero]⟩

theorem univariateCoefficientBound_mono7 {a a' : ℕ} (h : a ≤ a') {p : Polynomial (MvPolynomial κ ℤ)} (hp : UnivariateCoefficientBound a p) :
    UnivariateCoefficientBound a' p :=
  ⟨hp.1.trans h, fun k => bounded_mono h (hp.2 k)⟩

theorem periodRepresentationBound_mono {a a' : ℕ} {α ι ω ψ : Type} {𝒞 : PeriodRepresentation α ι ω ψ} (h : a ≤ a') (hC : periodRepresentationBound a 𝒞) :
    periodRepresentationBound a' 𝒞 :=
  ⟨bounded_mono h hC.1, univariateCoefficientBound_mono7 h hC.2.1, fun f i => univariateCoefficientBound_mono7 h (hC.2.2.1 f i),
    fun f => univariateCoefficientBound_mono7 h (hC.2.2.2 f)⟩

variable {γ σ ν : Type}

theorem bounded_flattenPolynomial {a : Polynomial (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)} {b d : ℕ} (hd : a.natDegree ≤ d)
    (ha : ∀ k, Bounded2 b (a.coeff k)) : Bounded2 (b + d + (d + 1)) (flattenPolynomial a : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ) := by
  rw [flattenPolynomial, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hd)]
  have h := bounded_sum11 (Finset.range (d + 1))
    (fun k => genericFiberProjection γ σ ν (a.coeff k) * (X (.inr (.inr none)) : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ) ^ k)
    (k := b + d) fun k hk => by
      have hk' := Finset.mem_range.1 hk
      refine bounded_mono ?_ (bounded_mul29 (bounded_rename18 _ (ha k)) (bounded_pow (bounded_X _) k))
      omega
  simpa using h

theorem bounded_flatten {a : Polynomial (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)} {b : ℕ} (ha : UnivariateCoefficientBound b a) :
    Bounded2 (4 * b + 1) (flattenPolynomial a : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ) :=
  bounded_mono (by omega) (bounded_flattenPolynomial ha.1 fun k => bounded_mono (Nat.le_add_right b b) (ha.2 k))

theorem bounded_flatten_hasse_deriv {a : Polynomial (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)} {b : ℕ} (ha : UnivariateCoefficientBound b a)
    (j : ℕ) : Bounded2 (4 * b + 1) (flattenPolynomial (Polynomial.hasseDeriv j a) : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ) :=
  bounded_mono (by omega) (bounded_flattenPolynomial (d := b) ((Polynomial.natDegree_hasseDeriv_le a j).trans
    (by have := ha.1; omega)) (univariateCoefficientBound_hasseDeriv ha j).2)

theorem bounded_flattened_derivative {ζ φ : Type} (𝒜 : PeriodRepresentation γ (σ ⊕ ν) ζ φ) {b : ℕ} (hW : UnivariateCoefficientBound b 𝒜.W) :
    Bounded2 (4 * b + 1) (flattenedDerivative 𝒜) := by
  have h := bounded_flatten_hasse_deriv (γ := γ) (σ := σ) (ν := ν) hW 1
  rwa [Polynomial.hasseDeriv_one'] at h

theorem bounded_genericFiberProjection2 {a : ℕ} {P : MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ} (hP : Bounded2 a P) : Bounded2 a (genericFiberProjection γ σ ν P) :=
  bounded_rename18 _ hP


theorem aeval_scaled_linear_eq_sum {ι : Type} [Fintype ι] (τ : MvPolynomial ι ℤ) (y : ι → MvPolynomial κ ℤ) :
    (MvPolynomial.aeval (fun j => Polynomial.C (y j) * Polynomial.X) τ : Polynomial (MvPolynomial κ ℤ)) =
      ∑ α ∈ τ.support, Polynomial.C (C (τ.coeff α) * ∏ j, y j ^ α j) * Polynomial.X ^ (∑ j, α j) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Polynomial.C_mul, map_prod]
  simp only [Polynomial.C_pow, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have h : (algebraMap ℤ (Polynomial (MvPolynomial κ ℤ))) (τ.coeff α) = Polynomial.C (C (τ.coeff α)) := by simp
  rw [h]
  ring

theorem degree_le_of_mem_support3 {ι : Type} [Fintype ι] {τ : MvPolynomial ι ℤ} {b : ℕ} (hτ : Bounded2 b τ)
    {α : ι →₀ ℕ} (hα : α ∈ τ.support) : ∑ j, α j ≤ b := by
  have h := le_totalDegree hα
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
  exact h.trans hτ.1

theorem natDegree_aeval_C_mul_X_le {ι : Type} [Fintype ι] {τ : MvPolynomial ι ℤ} (y : ι → MvPolynomial κ ℤ) {b : ℕ}
    (hτ : Bounded2 b τ) :
    (MvPolynomial.aeval (fun j => Polynomial.C (y j) * Polynomial.X) τ : Polynomial (MvPolynomial κ ℤ)).natDegree ≤ b := by
  rw [aeval_scaled_linear_eq_sum]
  exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun α hα =>
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (degree_le_of_mem_support3 hτ hα)

theorem bounded_coeff_aeval_scaled_linear {ι : Type} [Fintype ι] {τ : MvPolynomial ι ℤ} {y : ι → MvPolynomial κ ℤ} {b Y : ℕ}
    (hτ : Bounded2 b τ) (hy : ∀ j, Bounded2 Y (y j)) (k : ℕ) :
    Bounded2 (b + b * Y) ((MvPolynomial.aeval (fun j => Polynomial.C (y j) * Polynomial.X) τ :
      Polynomial (MvPolynomial κ ℤ)).coeff k) := by
  have hq : ∀ α ∈ τ.support, Bounded2 (b * Y) (∏ j, y j ^ α j) := fun α hα => by
    refine bounded_mono ?_ (bounded_prod14 Finset.univ _ (fun j => α j * Y) fun j _ => bounded_pow (hy j) _)
    rw [← Finset.sum_mul]
    exact Nat.mul_le_mul_right _ (degree_le_of_mem_support3 hτ hα)
  rw [aeval_scaled_linear_eq_sum, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun α hα => ?_), (coeff_l1_norm_sum_le _ _).trans ?_⟩
  · split_ifs
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      exact (hq α hα).1.trans (Nat.le_add_left _ _)
    · simp
  · calc ∑ α ∈ τ.support, coeffNatAbsSum5 (if k = ∑ j, α j then C (τ.coeff α) * ∏ j, y j ^ α j else 0)
        ≤ ∑ α ∈ τ.support, (τ.coeff α).natAbs * 2 ^ (b * Y) := Finset.sum_le_sum fun α hα => by
          split_ifs
          · refine (coeff_l1_norm_mul_le _ _).trans (Nat.mul_le_mul (le_of_eq ?_) (hq α hα).2)
            rw [C_apply, coeff_l1_norm_monomial]
          · simp [coeff_l1_norm_zero]
      _ = coeffNatAbsSum5 τ * 2 ^ (b * Y) := by rw [← Finset.sum_mul]; rfl
      _ ≤ 2 ^ b * 2 ^ (b * Y) := Nat.mul_le_mul_right _ hτ.2
      _ = 2 ^ (b + b * Y) := (pow_add _ _ _).symm

variable {ζ φ : Type} (𝒜 : PeriodRepresentation γ (σ ⊕ ν) ζ φ) (M : ℕ) (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ)

theorem bounded_signed_hasse_numerator {b : ℕ} (hW : UnivariateCoefficientBound b 𝒜.W) (j : Fin 𝒜.W.natDegree) :
    Bounded2 ((𝒜.W.natDegree - j) * (4 * b + 1)) (signedHasseNumerator 𝒜 j) := by
  have h := bounded_mul29 (bounded_mul29 (bounded_pow (bounded_neg2 (bounded_one (κ := γ ⊕ (σ ⊕ Option ν)) (a := 0)))
    (𝒜.W.natDegree - j)) (bounded_flatten_hasse_deriv hW (𝒜.W.natDegree - j)))
    (bounded_pow (bounded_flatten (ν := ν) hW) (𝒜.W.natDegree - j - 1))
  refine bounded_mono (le_of_eq ?_) h
  have hj := j.isLt
  calc _ = (1 + (𝒜.W.natDegree - j - 1)) * (4 * b + 1) := by ring
    _ = _ := by rw [show 1 + (𝒜.W.natDegree - j - 1) = 𝒜.W.natDegree - j by omega]

theorem bounded_numerator_mul_derivative_pow {b : ℕ} (hW : UnivariateCoefficientBound b 𝒜.W) (j : Fin 𝒜.W.natDegree) :
    Bounded2 (𝒜.W.natDegree * (4 * b + 1)) (signedHasseNumerator 𝒜 j * flattenedDerivative 𝒜 ^ (j : ℕ)) := by
  refine bounded_mono (le_of_eq ?_) (bounded_mul29 (bounded_signed_hasse_numerator 𝒜 hW j) (bounded_pow (bounded_flattened_derivative 𝒜 hW) j))
  have hj := j.isLt
  rw [← add_mul, Nat.sub_add_cancel hj.le]

theorem bounded_cleared_substitution {b Y A : ℕ} (hτ : Bounded2 b τ) (hy : ∀ j, Bounded2 Y (signedHasseNumerator 𝒜 j * flattenedDerivative 𝒜 ^ (j : ℕ)))
    (hw : Bounded2 A (flattenedDerivative 𝒜)) :
    Bounded2 (b + b * Y + b * (𝒜.W.natDegree * A) + (b + 1)) (clearedSubstitution2 𝒜 τ) := by
  have hm : (scaledSubstitutionPolynomial 𝒜 τ).natDegree ≤ b := natDegree_aeval_C_mul_X_le _ hτ
  have h := bounded_sum11 (Finset.range ((scaledSubstitutionPolynomial 𝒜 τ).natDegree + 1))
    (fun k => (scaledSubstitutionPolynomial 𝒜 τ).coeff k * (flattenedDerivative 𝒜 ^ 𝒜.W.natDegree) ^ ((scaledSubstitutionPolynomial 𝒜 τ).natDegree - k))
    (k := b + b * Y + b * (𝒜.W.natDegree * A)) fun k _ => by
      refine bounded_mono ?_ (bounded_mul29 (bounded_coeff_aeval_scaled_linear hτ hy k) (bounded_pow (bounded_pow hw _) _))
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ ((Nat.sub_le _ k).trans hm)) _
  rw [Finset.card_range] at h
  exact bounded_mono (by omega) h

theorem bounded_prod_flatten {b : ℕ} (hβ : ∀ f, UnivariateCoefficientBound b (𝒜.β f)) (s : Finset φ) :
    Bounded2 (s.card * (4 * b + 1)) (∏ f ∈ s, flattenPolynomial (𝒜.β f)) := by
  have h := bounded_prod14 s (fun f => flattenPolynomial (𝒜.β f)) (fun _ => 4 * b + 1) fun f _ => bounded_flatten (hβ f)
  simpa using h

theorem cubic_sum_le_cube (g : ℕ) :
    g + (2 * g + 1) * (4 * g + 1) + g * (4 * g + 1) + (g + g * (g * (4 * g + 1)) + g * (g * (4 * g + 1)) + (g + 1)) +
      (4 * g + 1) + g * (4 * g + 1) ≤ 32 * (g + 1) ^ 3 := by
  nlinarith [Nat.zero_le g, Nat.zero_le (g * g), Nat.zero_le (g * g * g)]

variable [Fintype φ]

theorem periodRepresentationBound_baseProof {g : ℕ} (hg : M + card φ ≤ g) (hS : periodRepresentationBound g 𝒜) (hτ : Bounded2 g τ) :
    periodRepresentationBound (32 * (g + 1) ^ 3) (base_proof 𝒜 M τ) := by
  have hN : 𝒜.W.natDegree ≤ g := hS.2.1.1
  have hex : to_exp_poly 𝒜 M ≤ 2 * g + 1 := by unfold to_exp_poly; omega
  have hw := bounded_flattened_derivative 𝒜 hS.2.1
  have hD : Bounded2 g (genericFiberProjection γ σ ν 𝒜.D) := bounded_genericFiberProjection2 hS.1
  have hW : ∀ e ≤ to_exp_poly 𝒜 M, Bounded2 ((2 * g + 1) * (4 * g + 1)) (flattenedDerivative 𝒜 ^ e) := fun e he =>
    bounded_mono (Nat.mul_le_mul_right _ (he.trans hex)) (bounded_pow hw e)
  have hB : ∀ s : Finset φ, Bounded2 (g * (4 * g + 1)) (∏ f ∈ s, flattenPolynomial (𝒜.β f)) := fun s => by
    refine bounded_mono (Nat.mul_le_mul_right _ ?_) (bounded_prod_flatten 𝒜 hS.2.2.2 s)
    have := Finset.card_le_univ s
    omega
  have hT : Bounded2 (g + g * (g * (4 * g + 1)) + g * (g * (4 * g + 1)) + (g + 1)) (clearedSubstitution2 𝒜 τ) := by
    refine bounded_mono ?_ (bounded_cleared_substitution 𝒜 τ hτ (bounded_numerator_mul_derivative_pow 𝒜 hS.2.1) hw)
    have h1 : 𝒜.W.natDegree * (4 * g + 1) ≤ g * (4 * g + 1) := Nat.mul_le_mul_right _ hN
    have h2 := Nat.mul_le_mul_left g h1
    omega
  have hU : Bounded2 (g * (g * (4 * g + 1))) ((flattenedDerivative 𝒜 ^ 𝒜.W.natDegree) ^ (scaledSubstitutionPolynomial 𝒜 τ).natDegree) := by
    refine bounded_mono ?_ (bounded_pow (bounded_pow hw _) _)
    have hm : (scaledSubstitutionPolynomial 𝒜 τ).natDegree ≤ g := natDegree_aeval_C_mul_X_le _ hτ
    exact Nat.mul_le_mul hm (Nat.mul_le_mul_right _ hN)
  have hV : ∀ j ≤ M, Bounded2 (g * (4 * g + 1)) ((-flattenPolynomial 𝒜.W) ^ j) := fun j hj => by
    refine bounded_mono (Nat.mul_le_mul_right _ ?_) (bounded_pow (bounded_neg2 (bounded_flatten hS.2.1)) j)
    omega
  have hC : ∀ j, Bounded2 (g * (4 * g + 1)) (signedHasseNumerator 𝒜 j) := fun j => by
    refine bounded_mono (Nat.mul_le_mul_right _ ?_) (bounded_signed_hasse_numerator 𝒜 hS.2.1 j)
    omega
  refine periodRepresentationBound_mono (cubic_sum_le_cube g) ⟨?_, univariateCoefficientBound_X (by omega), fun f w => univariateCoefficientBound_C2 ?_,
    fun f => univariateCoefficientBound_C2 ?_⟩
  · refine bounded_mono ?_ (bounded_mul29 (bounded_mul29 (bounded_mul29 hD (hW _ le_rfl)) (hB _)) hT)
    omega
  · rcases w with j | ⟨_ | i, j⟩ | u
    · refine bounded_mono ?_
        (bounded_mul29 (bounded_mul29 (bounded_mul29 (bounded_mul29 hD (hW _ (Nat.sub_le _ _))) (hB _)) hT) (hC j))
      omega
    · refine bounded_mono ?_ (bounded_mul29 (bounded_mul29 (bounded_mul29 (bounded_mul29 (bounded_mul29 hD
        (hW _ (Nat.sub_le _ _))) (hB _)) hT) (bounded_flatten_hasse_deriv (hS.2.2.2 f) j))
        (hV j (Nat.lt_succ_iff.mp j.isLt)))
      omega
    · refine bounded_mono ?_ (bounded_mul29 (bounded_mul29 (bounded_mul29 (bounded_mul29 (hW _ (Nat.sub_le _ _))
        (hB _)) hT) (bounded_flatten_hasse_deriv (hS.2.2.1 f i) j)) (hV j (Nat.lt_succ_iff.mp j.isLt)))
      omega
    · refine bounded_mono ?_ (bounded_mul29 (bounded_mul29 (bounded_mul29 hD (hW _ le_rfl)) (hB _)) hU)
      omega
  · refine bounded_mono ?_
      (bounded_mul29 (bounded_mul29 (bounded_mul29 (hW _ le_rfl) (hB _)) hT) (bounded_flatten (hS.2.2.2 f)))
    omega


theorem cube_le_lift {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) : 32 * (g + 1) ^ 3 ≤ G' g := by
  have hG := hL.1
  have h1 : g + 1 ≤ G^[2] g := hG.up (i := 1) (by simpa using hG.lowerTail g) (by norm_num)
  have h3 : 3 ≤ G^[2] g := le_trans (by norm_num) (hG.thousand_le_iterate g)
  have h32 : 32 ≤ G^[3] g := hG.up (le_trans (by norm_num) (hG.thousand_le_iterate g)) (by norm_num)
  have hp : (g + 1) ^ 3 ≤ G^[3] g := hG.twice_pow_le h1 h3
  exact hL.le (hG.val_prod_le_add h32 hp) (by norm_num)

end powerSumAuxiliaryStep

theorem power_sum_auxiliary_of_lift : powerSumAuxiliaryStep := by
  intro G G' hL γ σ ν ζ φ _ _ 𝒜 M g τ hg hS hτ
  exact ⟨DenominatorClearing2.base_proof 𝒜 M τ, powerSumAuxiliaryStep.periodRepresentationBound_mono (powerSumAuxiliaryStep.cube_le_lift hL g)
    (powerSumAuxiliaryStep.periodRepresentationBound_baseProof 𝒜 M τ (by omega) hS hτ), DenominatorClearing2.cleared_representation_spec 𝒜 M τ⟩

end ArithmeticCore.V.Vojta.TransferCertificate
