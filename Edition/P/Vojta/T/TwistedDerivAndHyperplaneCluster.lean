/- Reading edition
Develops twisted derivations on multivariate polynomials, residue-field character
additivity, logarithmic-derivative identities, and a hyperplane-substitution lemma showing
that matching linear-form cluster coefficients sum to zero.
-/

module
public import P.Vojta.L.LogDerivApproxAndTransferStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly
open MvPolynomial

namespace ResidueSumStatement

variable {Ω : Type} [Field Ω] {c : ℕ}

def exponentWeight2 (ρ : Fin c → Ω) (α : Fin c →₀ ℕ) : Ω := ∑ j, (α j : Ω) * ρ j

lemma weight_add (ρ : Fin c → Ω) (a b : Fin c →₀ ℕ) :
    exponentWeight2 ρ (a + b) = exponentWeight2 ρ a + exponentWeight2 ρ b := by
  simp [exponentWeight2, add_mul, Finset.sum_add_distrib]

lemma exponent_weight_single_one (ρ : Fin c → Ω) (j : Fin c) : exponentWeight2 ρ (Finsupp.single j 1) = ρ j := by
  simp [exponentWeight2, Finsupp.single_apply]

lemma exponent_weight_zero (ρ : Fin c → Ω) : exponentWeight2 ρ 0 = 0 := by simp [exponentWeight2]

def frobeniusRootMatrix [CharZero Ω] (D : Derivation ℚ Ω Ω) (ρ : Fin c → Ω) :
    MvPolynomial (Fin c) Ω →+ MvPolynomial (Fin c) Ω :=
  (Finsupp.liftAddHom fun α =>
    (monomial α).toAddMonoidHom.comp
      (D.toLinearMap.toAddMonoidHom + AddMonoidHom.mulLeft (exponentWeight2 ρ α))).comp
    AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom

lemma twisted_deriv_monomial [CharZero Ω] (D : Derivation ℚ Ω Ω) (ρ : Fin c → Ω) (α : Fin c →₀ ℕ)
    (x : Ω) :
    frobeniusRootMatrix D ρ (monomial α x) = monomial α (D x + exponentWeight2 ρ α * x) := by
  simp [frobeniusRootMatrix, MvPolynomial.monomial]

lemma twisted_deriv_const [CharZero Ω] (D : Derivation ℚ Ω Ω) (ρ : Fin c → Ω) (x : Ω) :
    frobeniusRootMatrix D ρ (C x) = C (D x) := by
  rw [C_apply, twisted_deriv_monomial, exponent_weight_zero, zero_mul, add_zero, ← C_apply]

lemma twisted_deriv_one [CharZero Ω] (D : Derivation ℚ Ω Ω) (ρ : Fin c → Ω) :
    frobeniusRootMatrix D ρ (1 : MvPolynomial (Fin c) Ω) = 0 := by
  rw [← C_1, C_apply, twisted_deriv_monomial, Derivation.map_one_eq_zero, exponent_weight_zero]
  simp

lemma twisted_deriv_mul [CharZero Ω] (D : Derivation ℚ Ω Ω) (ρ : Fin c → Ω)
    (f g : MvPolynomial (Fin c) Ω) :
    frobeniusRootMatrix D ρ (f * g) = f * frobeniusRootMatrix D ρ g + g * frobeniusRootMatrix D ρ f := by
  refine MvPolynomial.induction_on' f (fun a x => ?_) (fun p q hp hq => ?_)
  · refine MvPolynomial.induction_on' g (fun b y => ?_) (fun p q hp hq => ?_)
    · rw [monomial_mul_monomial, twisted_deriv_monomial, twisted_deriv_monomial, twisted_deriv_monomial,
        monomial_mul_monomial, monomial_mul_monomial,
        add_comm b a, ← map_add, weight_add, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      congr 1
      ring
    · rw [mul_add, map_add, hp, hq, map_add]
      ring
  · rw [add_mul, map_add, hp, hq, map_add]
    ring

lemma twisted_deriv_prod [CharZero Ω] (D : Derivation ℚ Ω Ω) (ρ : Fin c → Ω) {ι : Type}
    [DecidableEq ι]
    (s : Finset ι) (f : ι → MvPolynomial (Fin c) Ω) :
    frobeniusRootMatrix D ρ (∏ l ∈ s, f l) = ∑ l ∈ s, frobeniusRootMatrix D ρ (f l) * ∏ k ∈ s.erase l, f k := by
  induction s using Finset.induction_on with
  | empty => simp [twisted_deriv_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, twisted_deriv_mul, ih, Finset.sum_insert ha, Finset.erase_insert ha,
      Finset.mul_sum, add_comm]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun l hl => ?_
      have hla : l ≠ a := fun h => ha (h ▸ hl)
      rw [Finset.erase_insert_of_ne hla.symm,
        Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h))]
      ring

lemma coeff_weighted_derivation [CharZero Ω] (D : Derivation ℚ Ω Ω) (ρ : Fin c → Ω)
    (f : MvPolynomial (Fin c) Ω)
    (α : Fin c →₀ ℕ) : (frobeniusRootMatrix D ρ f).coeff α = D (f.coeff α) + exponentWeight2 ρ α * f.coeff α := by
  classical
  refine MvPolynomial.induction_on' f (fun b x => ?_) (fun p q hp hq => ?_)
  · rw [twisted_deriv_monomial, coeff_monomial, coeff_monomial]
    split_ifs with h
    · subst h; rfl
    · simp
  · simp [hp, hq]
    ring

def affineLinearForm2 {R : Type} [CommRing R] (b₀ : R) (b : Fin c → R) : MvPolynomial (Fin c) R :=
  C b₀ + ∑ j, C (b j) * X j

lemma map_affine_linear_form {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (b₀ : R)
    (b : Fin c → R) :
    map f (affineLinearForm2 b₀ b) = affineLinearForm2 (f b₀) (fun j => f (b j)) := by
  simp [affineLinearForm2]

lemma twisted_deriv_affine_form [CharZero Ω] (D : Derivation ℚ Ω Ω) (ρ : Fin c → Ω) (b₀ : Ω)
    (b : Fin c → Ω) :
    frobeniusRootMatrix D ρ (affineLinearForm2 b₀ b) = affineLinearForm2 (D b₀) (fun j => D (b j) + ρ j * b j) := by
  simp only [affineLinearForm2, map_add, map_sum, C_mul_X_eq_monomial, twisted_deriv_monomial, exponent_weight_single_one, twisted_deriv_const]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [add_mul, C_mul_X_eq_monomial, C_mul_X_eq_monomial]

lemma affine_form_add_mul_sub (b₀ e₀ hp0Mem t : Ω) (b e b' : Fin c → Ω) :
    affineLinearForm2 b₀ b + C t * affineLinearForm2 e₀ e - affineLinearForm2 hp0Mem b' =
      affineLinearForm2 (b₀ + t * e₀ - hp0Mem) (fun j => b j + t * e j - b' j) := by
  simp only [affineLinearForm2, map_add, map_sub, map_mul, add_mul, sub_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.mul_sum, mul_add, mul_assoc]
  ring


section Valued

variable {Ω : Type} [Field Ω] (O : ValuationSubring Ω)

lemma valuation_mul_lt_one_of_le_of_lt {a b : Ω} (ha : O.valuation a ≤ 1) (hb : O.valuation b < 1) :
    O.valuation (a * b) < 1 := by
  rw [map_mul]
  calc O.valuation a * O.valuation b ≤ 1 * O.valuation b := by gcongr
    _ = O.valuation b := one_mul _
    _ < 1 := hb

lemma valuation_lt_one_iff_residue_zero (x : O) :
    O.valuation (x : Ω) < 1 ↔ IsLocalRing.residue O x = 0 := by
  rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]

variable {O} {N : ℕ} (𝒲 : ValuationCharData O N)

open Classical in
def chSubring {O : ValuationSubring Ω} {N : ℕ} (𝒲 : ValuationCharData O N) (y : Ω) : O :=
  if h : 𝒲.ch y ∈ O then ⟨𝒲.ch y, h⟩ else 0

lemma coe_ch_subring {y : Ω} (hy : y ∈ 𝒲.H) : (chSubring 𝒲 y : Ω) = 𝒲.ch y := by
  unfold chSubring
  split_ifs with h
  · rfl
  · exact absurd (𝒲.integral y hy) h

def chResidue {O : ValuationSubring Ω} {N : ℕ} (𝒲 : ValuationCharData O N) (y : Ω) :
    IsLocalRing.ResidueField O :=
  IsLocalRing.residue O (chSubring 𝒲 y)

lemma ne_zero_of_mem_h {y : Ω} (hy : y ∈ 𝒲.H) : y ≠ 0 := fun h => 𝒲.ne_zero (h ▸ hy)

lemma mem_and_ch_residue_zero_of_valuation_one {y : Ω} (hy : O.valuation y = 1) : y ∈ 𝒲.H ∧ chResidue 𝒲 y = 0 := by
  obtain ⟨hH, hs⟩ := 𝒲.unit y hy
  refine ⟨hH, (valuation_lt_one_iff_residue_zero O _).1 ?_⟩
  rwa [coe_ch_subring 𝒲 hH]

lemma mul_mem_and_ch_residue_mul {y y' : Ω} (hy : y ∈ 𝒲.H) (hy' : y' ∈ 𝒲.H) :
    y * y' ∈ 𝒲.H ∧ chResidue 𝒲 (y * y') = chResidue 𝒲 y + chResidue 𝒲 y' := by
  obtain ⟨hm, hs⟩ := 𝒲.mul y hy y' hy'
  refine ⟨hm, ?_⟩
  have h0 : IsLocalRing.residue O (chSubring 𝒲 (y * y') - chSubring 𝒲 y - chSubring 𝒲 y') = 0 := by
    refine (valuation_lt_one_iff_residue_zero O _).1 ?_
    simpa [coe_ch_subring 𝒲 hm, coe_ch_subring 𝒲 hy, coe_ch_subring 𝒲 hy'] using hs
  simp only [map_sub] at h0
  unfold chResidue
  linear_combination h0

lemma one_mem' : (1 : Ω) ∈ 𝒲.H ∧ chResidue 𝒲 1 = 0 := mem_and_ch_residue_zero_of_valuation_one 𝒲 (map_one _)

lemma neg_one_mem_and_ch_residue : (-1 : Ω) ∈ 𝒲.H ∧ chResidue 𝒲 (-1) = 0 :=
  mem_and_ch_residue_zero_of_valuation_one 𝒲 (by rw [Valuation.map_neg, map_one])

lemma inv_mem_and_ch_residue_inv {y : Ω} (hy : y ∈ 𝒲.H) : y⁻¹ ∈ 𝒲.H ∧ chResidue 𝒲 y⁻¹ = -chResidue 𝒲 y := by
  have hi := 𝒲.inv y hy
  refine ⟨hi, ?_⟩
  have h := (mul_mem_and_ch_residue_mul 𝒲 hy hi).2
  rw [mul_inv_cancel₀ (ne_zero_of_mem_h 𝒲 hy), (one_mem' 𝒲).2] at h
  linear_combination -h

lemma pow_mem_and_ch_residue_pow {y : Ω} (hy : y ∈ 𝒲.H) (k : ℕ) :
    y ^ k ∈ 𝒲.H ∧ chResidue 𝒲 (y ^ k) = k * chResidue 𝒲 y := by
  induction k with
  | zero => simpa using one_mem' 𝒲
  | succ k ih =>
    obtain ⟨hm, he⟩ := mul_mem_and_ch_residue_mul 𝒲 ih.1 hy
    rw [pow_succ]
    refine ⟨hm, ?_⟩
    rw [he, ih.2]
    push_cast
    ring

lemma prod_mem_and_ch_residue_prod {ι : Type} (s : Finset ι) (f : ι → Ω) (hf : ∀ i ∈ s, f i ∈ 𝒲.H) :
    (∏ i ∈ s, f i) ∈ 𝒲.H ∧ chResidue 𝒲 (∏ i ∈ s, f i) = ∑ i ∈ s, chResidue 𝒲 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem' 𝒲
  | insert a s ha ih =>
    have ih' := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    obtain ⟨hm, he⟩ := mul_mem_and_ch_residue_mul 𝒲 (hf a (Finset.mem_insert_self a s)) ih'.1
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact ⟨hm, by rw [he, ih'.2]⟩

lemma valuation_mul_ch_lt_one {b : Ω} (hb : b ∈ O) (hH : b ∈ 𝒲.H) : O.valuation (b * 𝒲.ch b) < 1 := by
  have hle := (O.valuation_le_one_iff b).2 hb
  rcases hle.lt_or_eq with hlt | heq
  · rw [mul_comm]
    exact valuation_mul_lt_one_of_le_of_lt O ((O.valuation_le_one_iff _).2 (𝒲.integral b hH)) hlt
  · exact valuation_mul_lt_one_of_le_of_lt O hle (𝒲.unit b heq).2

lemma valuation_mul_lift_lt_one {b : Ω} (hb : b ∈ O) (hH : b ∈ 𝒲.H) (T : O)
    (hT : IsLocalRing.residue O T = chResidue 𝒲 b) : O.valuation (b * T) < 1 := by
  have h1 : O.valuation ((T : Ω) - 𝒲.ch b) < 1 := by
    rw [← coe_ch_subring 𝒲 hH]
    refine (valuation_lt_one_iff_residue_zero O (T - chSubring 𝒲 b)).2 ?_
    rw [map_sub, hT, chResidue, sub_self]
  have h2 : b * T = b * ((T : Ω) - 𝒲.ch b) + b * 𝒲.ch b := by ring
  rw [h2]
  exact Valuation.map_add_lt _ (valuation_mul_lt_one_of_le_of_lt O ((O.valuation_le_one_iff b).2 hb) h1)
    (valuation_mul_ch_lt_one 𝒲 hb hH)

end Valued

section PolynomialEvaluation2

variable {Ω : Type} [Field Ω] [CharZero Ω] (D : Derivation ℚ Ω Ω)

lemma log_deriv_mul8 {x y : Ω} (hx : x ≠ 0) (hy : y ≠ 0) :
    D (x * y) / (x * y) = D x / x + D y / y := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

lemma log_deriv_inv4 {x : Ω} (hx : x ≠ 0) : D x⁻¹ / x⁻¹ = -(D x / x) := by
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp

lemma log_deriv_pow3 {x : Ω} (hx : x ≠ 0) (k : ℕ) : D (x ^ k) / x ^ k = k * (D x / x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, log_deriv_mul8 D (pow_ne_zero k hx) hx, ih]
    push_cast
    ring

lemma log_deriv_prod2 {ι : Type} (s : Finset ι) (f : ι → Ω) (hf : ∀ i ∈ s, f i ≠ 0) :
    D (∏ i ∈ s, f i) / ∏ i ∈ s, f i = ∑ i ∈ s, D (f i) / f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ih' := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      log_deriv_mul8 D (hf a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.2 fun i hi => hf i (Finset.mem_insert_of_mem hi)), ih']

end PolynomialEvaluation2

section Reduction2

variable {K : Type} [Field K] {c : ℕ}

lemma aeval_rowForm_eq_mul (y : Fin c → K) (b₀ : K) (b : Fin c → K) :
    aeval y (affineLinearForm2 b₀ b) = b₀ + ∑ j, b j * y j := by
  simp [affineLinearForm2]

lemma sum_affine_linear_form_zero {ι : Type} (s : Finset ι) (a : ι → Fin c → K) :
    ∑ l ∈ s, affineLinearForm2 0 (a l) = affineLinearForm2 0 (fun j => ∑ l ∈ s, a l j) := by
  simp only [affineLinearForm2, map_zero, zero_add, map_sum, Finset.sum_mul]
  exact Finset.sum_comm

def hyperplaneSubst (κ : Fin c → K) (j₀ : Fin c) (j : Fin c) : MvPolynomial (Fin c) K :=
  if j = j₀ then C (-(κ j₀)⁻¹) * (1 + ∑ j' ∈ Finset.univ.erase j₀, C (κ j') * X j') else X j

lemma aeval_hyperplane_subst_self (κ : Fin c → K) (j₀ : Fin c) (hκ : κ j₀ ≠ 0) :
    aeval (hyperplaneSubst κ j₀) (affineLinearForm2 1 κ) = 0 := by
  rw [affineLinearForm2, map_add, map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
  have hs : ∑ j ∈ Finset.univ.erase j₀, aeval (hyperplaneSubst κ j₀) (C (κ j) * X j) =
      ∑ j' ∈ Finset.univ.erase j₀, C (κ j') * X j' := by
    refine Finset.sum_congr rfl fun j hj => ?_
    simp [hyperplaneSubst, Finset.ne_of_mem_erase hj]
  rw [hs]
  have hC : C (κ j₀) * C (-(κ j₀)⁻¹) = (-1 : MvPolynomial (Fin c) K) := by
    rw [← map_mul, mul_neg, mul_inv_cancel₀ hκ, map_neg, map_one]
  simp only [hyperplaneSubst, ↓reduceIte, map_mul, aeval_C, aeval_X, algebraMap_eq, map_one]
  linear_combination (1 + ∑ j' ∈ Finset.univ.erase j₀, C (κ j') * X j') * hC

lemma affine_coeff_eq_of_hyperplane_subst (κ : Fin c → K) (j₀ : Fin c) (hκ : κ j₀ ≠ 0) (b₀ : K)
    (b : Fin c → K) (h : aeval (hyperplaneSubst κ j₀) (affineLinearForm2 b₀ b) = 0) : ∀ j, b j = b₀ * κ j := by
  classical
  have hx : ∀ x : Fin c → K,
      b₀ + b j₀ * (-(κ j₀)⁻¹ * (1 + ∑ j' ∈ Finset.univ.erase j₀, κ j' * x j'))
      + ∑ j ∈ Finset.univ.erase j₀, b j * x j = 0 := by
    intro x
    have h1 := congrArg (aeval x) h
    rw [← AlgHom.comp_apply, comp_aeval, aeval_rowForm_eq_mul, map_zero] at h1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)] at h1
    have hs : ∑ j ∈ Finset.univ.erase j₀, b j * aeval x (hyperplaneSubst κ j₀ j) =
        ∑ j ∈ Finset.univ.erase j₀, b j * x j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      simp [hyperplaneSubst, Finset.ne_of_mem_erase hj]
    rw [hs] at h1
    simpa [hyperplaneSubst, ← add_assoc] using h1
  have h0 := hx 0
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at h0
  have hb₀ : b j₀ = b₀ * κ j₀ := by
    field_simp at h0
    linear_combination -h0
  intro j
  by_cases hj : j = j₀
  · subst hj; exact hb₀
  have h1 := hx (Pi.single j 1)
  have hs1 : ∑ j' ∈ Finset.univ.erase j₀, κ j' * (Pi.single j (1 : K) : Fin c → K) j' = κ j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'; simp [hj']
    · intro hj'; exact absurd (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩) hj'
  have hSumErase : ∑ j' ∈ Finset.univ.erase j₀, b j' * (Pi.single j (1 : K) : Fin c → K) j' = b j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'; simp [hj']
    · intro hj'; exact absurd (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩) hj'
  rw [hs1, hSumErase, hb₀] at h1
  field_simp at h1
  linear_combination h1

lemma cluster_coeff_sum_eq_zero {n : ℕ} (L : Fin n → MvPolynomial (Fin c) K) (a : Fin n → Fin c → K)
    (S : Finset (Fin n)) (κ : Fin c → K) (j₀ : Fin c) (hκ : κ j₀ ≠ 0)
    (hS : ∀ l ∈ S, L l = affineLinearForm2 1 κ)
    (hT : ∀ l ∉ S, ∃ b₀ b, L l = affineLinearForm2 b₀ b ∧ ¬ ∀ j, b j = b₀ * κ j)
    (hsum : ∑ l, affineLinearForm2 0 (a l) * ∏ k ∈ Finset.univ.erase l, L k = 0) :
    ∑ l ∈ S, a l j₀ = 0 := by
  classical
  have hFormNe : affineLinearForm2 1 κ ≠ 0 := fun h => by
    have := congrArg (aeval (0 : Fin c → K)) h
    rw [aeval_rowForm_eq_mul, map_zero] at this
    simp at this
  have hEvalNe : ∀ l ∉ S, aeval (hyperplaneSubst κ j₀) (L l) ≠ 0 := by
    intro l hl h
    obtain ⟨b₀, b, hL, hb⟩ := hT l hl
    rw [hL] at h
    exact hb (affine_coeff_eq_of_hyperplane_subst κ j₀ hκ b₀ b h)
  have hLNe : ∀ l ∉ S, L l ≠ 0 := fun l hl h => hEvalNe l hl (by rw [h, map_zero])
  set m := S.card
  have hProdSplit : ∏ k, L k = affineLinearForm2 1 κ ^ m * ∏ k ∈ Sᶜ, L k := by
    rw [← Finset.prod_mul_prod_compl S, Finset.prod_congr rfl hS, Finset.prod_const]
  rcases S.eq_empty_or_nonempty with hS0 | hNonzero
  · simp [hS0]
  have hPowSplit : affineLinearForm2 1 κ ^ m = affineLinearForm2 1 κ ^ (m - 1) * affineLinearForm2 1 κ := by
    rw [← pow_succ, Nat.sub_add_cancel (Finset.card_pos.2 hNonzero)]
  have hProdEraseS : ∀ l ∈ S,
      ∏ k ∈ Finset.univ.erase l, L k = affineLinearForm2 1 κ ^ (m - 1) * ∏ k ∈ Sᶜ, L k := by
    intro l hl
    apply mul_right_cancel₀ hFormNe
    have h1 : (∏ k ∈ Finset.univ.erase l, L k) * L l = ∏ k, L k :=
      Finset.prod_erase_mul _ _ (Finset.mem_univ l)
    rw [hS l hl, hProdSplit, hPowSplit] at h1
    rw [h1]
    ring
  have hProdEraseCompl : ∀ l ∈ Sᶜ,
      ∏ k ∈ Finset.univ.erase l, L k = affineLinearForm2 1 κ ^ m * ∏ k ∈ Sᶜ.erase l, L k := by
    intro l hl
    apply mul_right_cancel₀ (hLNe l (Finset.mem_compl.1 hl))
    rw [Finset.prod_erase_mul _ _ (Finset.mem_univ l), hProdSplit, mul_assoc,
      Finset.prod_erase_mul _ _ hl]
  have hsplit : ∑ l, affineLinearForm2 0 (a l) * ∏ k ∈ Finset.univ.erase l, L k = affineLinearForm2 1 κ ^ (m - 1) *
      (affineLinearForm2 0 (fun j => ∑ l ∈ S, a l j) * ∏ k ∈ Sᶜ, L k +
        affineLinearForm2 1 κ * ∑ l ∈ Sᶜ, affineLinearForm2 0 (a l) * ∏ k ∈ Sᶜ.erase l, L k) := by
    have e1 : ∑ l ∈ S, affineLinearForm2 0 (a l) * ∏ k ∈ Finset.univ.erase l, L k =
        ∑ l ∈ S, affineLinearForm2 0 (a l) * (affineLinearForm2 1 κ ^ (m - 1) * ∏ k ∈ Sᶜ, L k) :=
      Finset.sum_congr rfl fun l hl => by rw [hProdEraseS l hl]
    have e2 : ∑ l ∈ Sᶜ, affineLinearForm2 0 (a l) * ∏ k ∈ Finset.univ.erase l, L k =
        ∑ l ∈ Sᶜ, affineLinearForm2 0 (a l) * (affineLinearForm2 1 κ ^ m * ∏ k ∈ Sᶜ.erase l, L k) :=
      Finset.sum_congr rfl fun l hl => by rw [hProdEraseCompl l hl]
    rw [← Finset.sum_add_sum_compl S, e1, e2, ← sum_affine_linear_form_zero, mul_add, Finset.sum_mul,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun l _ => by ring
    · exact Finset.sum_congr rfl fun l _ => by rw [hPowSplit]; ring
  rw [hsplit] at hsum
  have h2 := (mul_eq_zero.1 hsum).resolve_left (pow_ne_zero _ hFormNe)
  have h3 := congrArg (aeval (hyperplaneSubst κ j₀)) h2
  rw [map_add, map_mul, map_mul, aeval_hyperplane_subst_self κ j₀ hκ, zero_mul, add_zero, map_zero] at h3
  have hR : aeval (hyperplaneSubst κ j₀) (∏ k ∈ Sᶜ, L k) ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun l hl => hEvalNe l (Finset.mem_compl.1 hl)
  have h4 := (mul_eq_zero.1 h3).resolve_right hR
  simpa using affine_coeff_eq_of_hyperplane_subst κ j₀ hκ 0 _ h4 j₀

end Reduction2

end ResidueSumStatement

end ArithmeticCore.V.AtlasAssembly
