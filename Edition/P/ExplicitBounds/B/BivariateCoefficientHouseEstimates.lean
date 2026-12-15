/- Reading edition
Combines coefficient house bounds for products and partial derivatives to bound two
families of specialized coefficients logarithmically in terms of the original coefficient
bound.
-/

import P.ExplicitBounds.C.CurveNormsDerivativesAndDehomogenization
import P.ExplicitBounds.B.BivariateRelationMatrixRanks
import P.ExplicitBounds.B.BivariatePolynomialHouseNorms

noncomputable section

namespace ArithBounds.Curves2

open NumberField Polynomial Module AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

section
variable {F : Type} [Field F] [NumberField F]

def HasCoeffHouseBound (P : (𝓞 F)[X][X]) (B : ℝ) : Prop := ∀ e : ℕ × ℕ, house ((bivariateCoeff P e : 𝓞 F) : F)
    ≤ B

private theorem HasCoeffHouseBound.bound_nonneg {P : (𝓞 F)[X][X]} {B : ℝ} (h : HasCoeffHouseBound P B) :
    0 ≤ B :=
  (house_coe_nonneg _).trans (h (0, 0))

private theorem house_mul_nat_le {c : 𝓞 F} {B : ℝ} (n : ℕ) (h : house (c : F) ≤ B) :
    house ((c * n : 𝓞 F) : F) ≤ n * B := by
  refine (house_coe_mul_le _ _).trans ?_
  rw [show ((n : 𝓞 F) : F) = n by simp, house_natCast, mul_comm]
  gcongr

private theorem house_antidiagonal_sum_le {i A : ℕ} {B : ℝ} (hB : 0 ≤ B) (f : ℕ × ℕ → 𝓞 F)
    (h0 : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal i, A < x.1 → f x = 0)
    (hf : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal i, house ((f x : 𝓞 F) : F) ≤ B) :
    house ((∑ x ∈ Finset.HasAntidiagonal.antidiagonal i, f x : 𝓞 F) : F) ≤ (A + 1) * B := by
  rw [← Finset.sum_filter_of_ne (p := fun x => x.1 ≤ A) fun x hx h => not_lt.1 (mt (h0 x hx) h)]
  refine (house_sum_le_card_mul _ _ fun x hx => hf x (Finset.mem_filter.1 hx).1).trans ?_
  gcongr
  have : ((Finset.HasAntidiagonal.antidiagonal i).filter fun x => x.1 ≤ A).card ≤
      (Finset.range (A + 1)).card :=
    Finset.card_le_card_of_injOn Prod.fst (fun x hx => by simp_all) fun x hx y hy h => by
      simp at hx hy
      exact Prod.ext h (by omega)
  exact_mod_cast this.trans (Finset.card_range _).le

theorem HasCoeffHouseBound.mono {P : (𝓞 F)[X][X]} {B B' : ℝ} (h : HasCoeffHouseBound P B) (hB : B ≤ B') :
    HasCoeffHouseBound P B' :=
  fun e => (h e).trans hB

theorem HasCoeffHouseBound.add {P Q : (𝓞 F)[X][X]} {B C : ℝ} (hP : HasCoeffHouseBound P B) (hQ :
    HasCoeffHouseBound Q C) :
    HasCoeffHouseBound (P + Q) (B + C) := fun e => by
  rw [bivariateCoeff_add]
  exact (house_coe_add_le _ _).trans (add_le_add (hP e) (hQ e))

theorem HasCoeffHouseBound.neg2 {P : (𝓞 F)[X][X]} {B : ℝ} (hP : HasCoeffHouseBound P B) : HasCoeffHouseBound
    (-P) B := fun e => by
  rw [bivariateCoeff_neg, house_coe_neg]
  exact hP e

theorem HasCoeffHouseBound.sub2 {P Q : (𝓞 F)[X][X]} {B C : ℝ} (hP : HasCoeffHouseBound P B) (hQ :
    HasCoeffHouseBound Q C) :
    HasCoeffHouseBound (P - Q) (B + C) := by
  rw [sub_eq_add_neg]
  exact hP.add hQ.neg2

theorem HasCoeffHouseBound.mul {P Q : (𝓞 F)[X][X]} {A T : ℕ} {B C : ℝ} (hProps2 : HasBidegreeBound A T P) (hP :
    HasCoeffHouseBound P B)
    (hQ : HasCoeffHouseBound Q C) : HasCoeffHouseBound (P * Q) ((A + 1) * (T + 1) * (B * C)) := by
  rintro ⟨i, j⟩
  have hBC := mul_nonneg hP.bound_nonneg hQ.bound_nonneg
  simp only [bivariateCoeff, coeff_mul, finsetSum_coeff]
  rw [mul_assoc]
  refine house_antidiagonal_sum_le (mul_nonneg (by positivity) hBC) _
    (fun x _ hx => by simp [coeff_eq_zero_of_natDegree_lt (hProps2.1.trans_lt hx)]) fun x _ => ?_
  refine house_antidiagonal_sum_le hBC _
    (fun y _ hy => by simp [coeff_eq_zero_of_natDegree_lt ((hProps2.2 x.1).trans_lt hy)]) fun y _ => ?_
  exact (house_coe_mul_le _ _).trans
    (mul_le_mul (hP (x.1, y.1)) (hQ (x.2, y.2)) (house_coe_nonneg _) hP.bound_nonneg)

theorem HasCoeffHouseBound.derivative2 {P : (𝓞 F)[X][X]} {A T : ℕ} {B : ℝ} (hProps2 : HasBidegreeBound A T P) (hP
    : HasCoeffHouseBound P B) :
    HasCoeffHouseBound (Polynomial.derivative P) (A * B) := by
  rintro ⟨i, j⟩
  simp only [bivariateCoeff, coeff_derivative]
  rcases le_or_gt (i + 1) A with hi | hi
  · rw [← Nat.cast_succ, coeff_mul_natCast]
    exact (house_mul_nat_le _ (hP (i + 1, j))).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hP.bound_nonneg)
  · simp [coeff_eq_zero_of_natDegree_lt (hProps2.1.trans_lt hi), house_zero2,
      mul_nonneg (Nat.cast_nonneg A) hP.bound_nonneg]

theorem HasCoeffHouseBound.coeffDerivative {P : (𝓞 F)[X][X]} {A T : ℕ} {B : ℝ} (hProps2 : HasBidegreeBound A T P)
    (hP : HasCoeffHouseBound P B) :
    HasCoeffHouseBound (coeffDerivative P) (T * B) := by
  rintro ⟨i, j⟩
  simp only [bivariateCoeff, coeff_coeff_derivative, coeff_derivative]
  rcases le_or_gt (j + 1) T with hj | hj
  · rw [← Nat.cast_succ]
    exact (house_mul_nat_le _ (hP (i, j + 1))).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hP.bound_nonneg)
  · simp [coeff_eq_zero_of_natDegree_lt ((hProps2.2 i).trans_lt hj), house_zero2,
      mul_nonneg (Nat.cast_nonneg T) hP.bound_nonneg]

private theorem monomial_coeff_house_le_one (e : ℕ × ℕ) :
    HasCoeffHouseBound (bivariateMonomial e : (𝓞 F)[X][X]) 1 := fun f => by
  rw [specialized_coeff_bivariate_monomial]
  split_ifs <;> simp [house_one2, house_zero2]

private theorem dehomogenized_coeff_house_le_exp {a N : ℕ} {G : (MvPolynomial (Fin 2) (𝓞 F))[X]}
    {Λ : ℝ} (hG : WeightedMonicFormOverRing a N G)
    (hΛ : ∀ i m, Real.log (max 1 (house (((G.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) :
    HasCoeffHouseBound (dehomogenizeOverRing G) (Real.exp Λ) := by
  classical
  rintro ⟨i, j⟩
  rw [specialized_coeff_dehomogenize, ← Finset.sum_filter]
  have hcard : ((G.coeff i).support.filter fun m => j = m 1).card ≤ 1 := by
    refine Finset.card_le_one.2 fun m hm m' hm' => ?_
    rw [Finset.mem_filter] at hm hm'
    have h := (support_index_and_degree_eq hG hm.1).2
    have h' := (support_index_and_degree_eq hG hm'.1).2
    ext k
    fin_cases k <;> simp <;> omega
  refine (house_sum_le_card_mul _ _ fun m _ => le_exp_of_log_max_le (hΛ i m)).trans ?_
  exact mul_le_of_le_one_left (Real.exp_pos _).le (by exact_mod_cast hcard)

end

private theorem quadratic_term_le_house_factor {n m : ℝ} (hn : 0 ≤ n) (hm : 0 ≤ m) (E : ℝ) :
    4 * ((n + 1) * (m + 1)) ^ 2 * n ^ 2 * m * E ^ 2 ≤ 64 * (n + 1) ^ 6 * (m + 1) ^ 4 * E ^ 2 := by
  have hx : 1 ≤ n + 1 := by linarith
  have hy : 1 ≤ m + 1 := by linarith
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg E)
  calc 4 * ((n + 1) * (m + 1)) ^ 2 * n ^ 2 * m
      ≤ 4 * ((n + 1) * (m + 1)) ^ 2 * (n + 1) ^ 2 * (m + 1) := by gcongr <;> linarith
    _ = 4 * ((n + 1) ^ 4 * (m + 1) ^ 3) := by ring
    _ ≤ 64 * ((n + 1) ^ 6 * (m + 1) ^ 4) := by gcongr <;> norm_num
    _ = 64 * (n + 1) ^ 6 * (m + 1) ^ 4 := by ring

private theorem linear_term_le_house_factor {n m c E : ℝ} (hn : 0 ≤ n) (hm : 0 ≤ m)
    (hc : c ≤ n + 1) (hE : 1 ≤ E) :
    (n + 1) * (m + 1) * (c * E) ≤ 64 * (n + 1) ^ 6 * (m + 1) ^ 4 * E ^ 2 := by
  have hx : 1 ≤ n + 1 := by linarith
  have hy : 1 ≤ m + 1 := by linarith
  calc (n + 1) * (m + 1) * (c * E) ≤ (n + 1) * (m + 1) * ((n + 1) * E) := by gcongr
    _ = 1 * ((n + 1) ^ 2 * (m + 1) ^ 1 * E ^ 1) := by ring
    _ ≤ 64 * ((n + 1) ^ 6 * (m + 1) ^ 4 * E ^ 2) := by gcongr <;> norm_num
    _ = 64 * (n + 1) ^ 6 * (m + 1) ^ 4 * E ^ 2 := by ring

section

def degreeConstant2 (a N : ℕ) : ℕ := 64 * (N + 1) ^ 6 * (a * N + 1) ^ 4

end

theorem specialized_log_house_bounds :
    ∀ (a N : ℕ) (F : Type) [Field F] [NumberField F] (poly4 : (MvPolynomial (Fin 2) (𝓞 F))[X]) (Λ : ℝ),
      0 ≤ Λ →
      WeightedMonicFormOverRing a N poly4 → (∀ i m, Real.log (max 1 (house (((poly4.coeff i).coeff m : 𝓞 F) :
          F))) ≤ Λ) →
      (∀ i j, Real.log (max 1 (house ((differentialRelationMatrix a N (dehomogenizeOverRing poly4) i j : 𝓞 F) : F)))
          ≤
        2 * Λ + Real.log (degreeConstant2 a N)) ∧
      (∀ i j, Real.log (max 1 (house ((derivativeSyzygyMatrix a N (dehomogenizeOverRing poly4) i j :
          𝓞
        F) : F))) ≤ 2 * Λ + Real.log (degreeConstant2 a N)) := by
  intro a N F _ _ poly4 Λ hΛ hG hGAux
  set E := Real.exp Λ
  set n : ℝ := (N : ℝ)
  set m : ℝ := ((a * N : ℕ) : ℝ)
  have hE : 1 ≤ E := Real.one_le_exp hΛ
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hK : (degreeConstant2 a N : ℝ) = 64 * (n + 1) ^ 6 * (m + 1) ^ 4 := by
    simp [degreeConstant2, n, m]
  have hHouseEstimate : ∀ x : 𝓞 F, house (x : F) ≤ degreeConstant2 a N * E ^ 2 →
      Real.log (max 1 (house (x : F))) ≤ 2 * Λ + Real.log (degreeConstant2 a N) := fun x hx => by
    have hK1 : (1 : ℝ) ≤ degreeConstant2 a N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (by
      simp [degreeConstant2])
    refine logHouse_le_of_le_exp (by positivity [Real.log_nonneg hK1]) ?_
    rwa [Real.exp_add, Real.exp_log (by positivity), mul_comm, show (2 : ℝ) * Λ = (2 : ℕ) * Λ by
      norm_num, Real.exp_nat_mul]
  have hProps2 := dehomogenized_bidegree_bound hG
  have hGrowth := dehomogenized_coeff_house_le_exp hG hGAux
  have hg := hGrowth.derivative2 hProps2
  have ht := hGrowth.coeffDerivative hProps2
  have hGrowthLeft := hProps2.derivative2
  have hGrowthRight := hProps2.coeffDerivative
  have hk : ∀ k, HasBidegreeBound N (a * N) (bivariateMonomial (gridIndex (N - 1) (a * N) k) : (𝓞 F)[X][X]) :=
    fun k => (bidegree_bound_bivariate_monomial _).mono ((gridIndex_le k).1.trans (Nat.sub_le _ _))
      (gridIndex_le k).2
  have hu := fun k => monomial_coeff_house_le_one (F := F) (gridIndex (N - 1) (a * N) k)
  have hPolynomialEstimate : ∀ {P : (𝓞 F)[X][X]} {c : ℝ}, c ≤ n + 1 →
      HasCoeffHouseBound P ((n + 1) * (m + 1) * (c * E)) →
      HasCoeffHouseBound P (degreeConstant2 a N * E ^ 2) := fun hc hP =>
    hP.mono (hK ▸ linear_term_le_house_factor hn hm hc hE)
  refine ⟨fun o c => hHouseEstimate _ ?_, fun o c => hHouseEstimate _ ?_⟩
  · induction c using Fin.addCases with
    | left c =>
      simp only [differentialRelationMatrix, Fin.addCases_left, iteratedWronskian, mixedWronskian]
      have hGrowthProduct := (hg.mul hGrowthLeft ((hu c).coeffDerivative (hk c))).sub2
        (ht.mul hGrowthRight ((hu c).derivative2 (hk c)))
      have hGrowthCombined := (hg.mul hGrowthLeft (hg.coeffDerivative hGrowthLeft)).sub2 (ht.mul hGrowthRight
          (hg.derivative2 hGrowthLeft))
      refine ((hg.mul hGrowthLeft hGrowthProduct).sub2 ((hu c).mul (hk c) hGrowthCombined)).mono ?_ _
      rw [hK]
      exact (le_of_eq (by ring)).trans (quadratic_term_le_house_factor hn hm E)
    | right c =>
      simp only [differentialRelationMatrix, Fin.addCases_right]
      exact hPolynomialEstimate (c := 1) (by linarith)
        ((hGrowth.mul hProps2 (monomial_coeff_house_le_one _)).neg2.mono (le_of_eq (by ring))) _
  · induction c using Fin.addCases with
    | left c =>
      simp only [derivativeSyzygyMatrix, Fin.addCases_left]
      exact hPolynomialEstimate (c := 1) (by linarith) (((hu c).mul (hk c) hGrowth).mono (le_of_eq (by ring))) _
    | right c =>
      simp only [derivativeSyzygyMatrix, Fin.addCases_right]
      exact hPolynomialEstimate (c := n) (by linarith) (((hu c).mul (hk c) hg).mono (le_of_eq (by ring))) _

end ArithBounds.Curves2
