/- Reading edition
Decomposes two-variable Witt exponents into digit rows, computes slot degrees and log
weights, and uses a weighted counting inequality on exponent sets to find a nonzero
polynomial meeting all vanishing constraints.
-/

import P.AuxiliaryPolynomials.W.WittPolynomialCertificateChain
import P.AuxiliaryPolynomials.M.MultiindexGeometricSeriesFactorization

open MvPolynomial

noncomputable section
namespace ArithmeticCore.AuxiliaryPolynomials
open AuxiliaryTheory.CoordinateModels.WittPolynomials

namespace existsVanishingPolynomial

variable {m : ℕ}

def coord2 (l : Fin 2) (j : Fin (m + 1)) : CoordIndex (constantDepth 2 (m + 1)) := ⟨(l, j), j.2⟩

def digitRow (b : WittMultiIndex (constantDepth 2 (m + 1))) (l : Fin 2) (j : Fin (m + 1)) : ℕ := b (coord2 l j)

def mkExponent (c : ℕ) (α : Fin m → ℕ) (c' : ℕ) (α' : Fin m → ℕ) : WittMultiIndex (constantDepth 2 (m + 1)) :=
  Finsupp.equivFunOnFinite.symm fun v =>
    (![(Fin.cons c α : Fin (m + 1) → ℕ), (Fin.cons c' α' : Fin (m + 1) → ℕ)] v.1.1) ⟨v.1.2, v.2⟩

theorem digitRow_mkExponent_zero (c : ℕ) (α : Fin m → ℕ) (c' : ℕ) (α' : Fin m → ℕ) :
    digitRow (mkExponent c α c' α') 0 = Fin.cons c α := rfl

theorem digitRow_mkExponent_one (c : ℕ) (α : Fin m → ℕ) (c' : ℕ) (α' : Fin m → ℕ) :
    digitRow (mkExponent c α c' α') 1 = Fin.cons c' α' := rfl

theorem digitRow_zero_zero (b : WittMultiIndex (constantDepth 2 (m + 1))) :
    digitRow b 0 0 = b ⟨(0, 0), Nat.succ_pos m⟩ := rfl

theorem ext_digitRow {b b' : WittMultiIndex (constantDepth 2 (m + 1))} (h : ∀ l, digitRow b l = digitRow b' l) :
    b = b' := by
  ext ⟨⟨l, j⟩, hj⟩
  exact congrFun (h l) ⟨j, hj⟩

theorem eq_mkExponent_digitRow (b : WittMultiIndex (constantDepth 2 (m + 1))) :
    b = mkExponent (digitRow b 0 0) (Fin.tail (digitRow b 0))
      (digitRow b 1 0) (Fin.tail (digitRow b 1)) := by
  refine ext_digitRow fun l => ?_
  fin_cases l
  · exact (Fin.cons_self_tail (digitRow b 0)).symm
  · exact (Fin.cons_self_tail (digitRow b 1)).symm

theorem mkExponent_digitRow_eq (b : WittMultiIndex (constantDepth 2 (m + 1))) {c c' : ℕ} (hc : c = digitRow b 0 0)
    (hc' : c' = digitRow b 1 0) :
    mkExponent c (Fin.tail (digitRow b 0)) c' (Fin.tail (digitRow b 1)) = b := by
  subst hc hc'
  exact (eq_mkExponent_digitRow b).symm

theorem weight_eq_sum_coordinates {M : Type*} [AddCommMonoid M] (w : CoordIndex (constantDepth 2 (m + 1)) → M)
    (b : WittMultiIndex (constantDepth 2 (m + 1))) :
    Finsupp.weight w b = ∑ l : Fin 2, ∑ j : Fin (m + 1), digitRow b l j • w (coord2 l j) := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv
    { toFun := fun v => (v.1.1, ⟨v.1.2, v.2⟩)
      invFun := fun x => ⟨(x.1, x.2), x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

theorem slotDegree_eq_sum (p : ℕ) (b : WittMultiIndex (constantDepth 2 (m + 1))) (l : Fin 2) :
    slotDegree p b l = ∑ j : Fin (m + 1), digitRow b l j * p ^ (j : ℕ) := by
  rw [slotDegree, weight_eq_sum_coordinates]
  fin_cases l <;> simp [coord2]

theorem slotDegree_eq_head_add (p : ℕ) (b : WittMultiIndex (constantDepth 2 (m + 1))) (l : Fin 2) :
    slotDegree p b l = digitRow b l 0 + tailSlotDegree p (Fin.tail (digitRow b l)) := by
  rw [slotDegree_eq_sum, Fin.sum_univ_succ, tailSlotDegree]
  simp [Fin.tail, mul_comm]

theorem slotDegree_mkExponent (p : ℕ) (c : ℕ) (α : Fin m → ℕ) (c' : ℕ) (α' : Fin m → ℕ) :
    slotDegree p (mkExponent c α c' α') 0 = c + tailSlotDegree p α ∧
      slotDegree p (mkExponent c α c' α') 1 = c' + tailSlotDegree p α' := by
  refine ⟨?_, ?_⟩ <;>
    simp only [slotDegree_eq_head_add, digitRow_mkExponent_zero, digitRow_mkExponent_one, Fin.cons_zero,
      Fin.tail_cons]

theorem levelWeightedDegree_eq_tail_sum (p : ℕ) (b : WittMultiIndex (constantDepth 2 (m + 1))) :
    levelWeightedDegree p m b = tailLevelWeightedDegree p (Fin.tail (digitRow b 0)) + tailLevelWeightedDegree p
        (Fin.tail (digitRow b 1)) := by
  rw [levelWeightedDegree, weight_eq_sum_coordinates, Fin.sum_univ_two, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [tailLevelWeightedDegree, Fin.tail, coord2, mul_comm]

theorem levelWeightedDegree_mkExponent (p : ℕ) (c : ℕ) (α : Fin m → ℕ) (c' : ℕ) (α' : Fin m → ℕ) :
    levelWeightedDegree p m (mkExponent c α c' α') = tailLevelWeightedDegree p α + tailLevelWeightedDegree p α' := by
  rw [levelWeightedDegree_eq_tail_sum, digitRow_mkExponent_zero, digitRow_mkExponent_one, Fin.tail_cons,
    Fin.tail_cons]

theorem compatible_pairing_sum_formula (p : ℕ) (hp : p ≠ 0) (ω : Fin 2 → ℝ) (b : WittMultiIndex (constantDepth 2 (m + 1))) :
    indexWeight p ω b = (ω 0 * slotDegree p b 0 + ω 1 * slotDegree p b 1) / (p : ℝ) ^ m := by
  have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp
  rw [indexWeight, weight_eq_sum_coordinates, slotDegree_eq_sum, slotDegree_eq_sum, Fin.sum_univ_two]
  simp only [coordWeight, constantDepth, coord2, nsmul_eq_mul]
  push_cast
  rw [add_div, Finset.mul_sum, Finset.mul_sum, Finset.sum_div, Finset.sum_div]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ => ?_ <;> field_simp <;> ring

theorem lt_of_weighted_ineq {baseDim pairing2 c s u e0 : ℕ} (hcs : c = baseDim + pairing2 + s)
    (h : (e0 + 2 + 1) * c < (e0 + 2 - 1) * baseDim + (c + u)) : baseDim + (e0 + 2) * (pairing2 + s) < u := by
  subst hcs
  simp only [Nat.add_succ_sub_one] at h
  nlinarith

section Linear
variable {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

private theorem monomial_eq_smul (a : WittMultiIndex dep) (t : K) : monomial a t = t • monomial a 1 := by
  rw [smul_monomial, smul_eq_mul, mul_one]

theorem coeff_linear_sum_monomial {A : Type*} (f : CoordPolynomial K dep →ₗ[K] CoordPolynomial K dep) (u :
    A →₀ K) (g : A → WittMultiIndex dep)
    (b : WittMultiIndex dep) :
    (f (u.sum fun a t => monomial (g a) t)).coeff b =
      u.sum fun a t => t * (f (monomial (g a) 1)).coeff b := by
  simp only [Finsupp.sum, map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [monomial_eq_smul, map_smul, coeff_smul, smul_eq_mul]

theorem exists_up_of_mem_map_support (f : CoordPolynomial K dep →ₗ[K] CoordPolynomial K dep) (Q :
    CoordPolynomial K dep) {b : WittMultiIndex dep}
    (hb : b ∈ (f Q).support) : ∃ a ∈ Q.support, b ∈ (f (monomial a 1)).support := by
  rw [mem_support_iff, Q.as_sum, map_sum, coeff_sum] at hb
  obtain ⟨a, ha, hNonzero⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
  rw [monomial_eq_smul, map_smul, coeff_smul, smul_eq_mul] at hNonzero
  exact ⟨a, ha, mem_support_iff.2 (right_ne_zero_of_mul hNonzero)⟩

end Linear

private def isoExponent (p N : ℕ) (x : ℕ × (Fin m → ℕ) × (Fin m → ℕ)) : WittMultiIndex (constantDepth 2 (m + 1)) :=
  mkExponent x.1 x.2.1 (N * p ^ m - x.1 - tailSlotDegree p x.2.1 - tailSlotDegree p x.2.2) x.2.2

private def chartExponent (p D i N : ℕ) (x : (ℕ × ℕ) × (Fin m → ℕ) × (Fin m → ℕ)) :
    WittMultiIndex (constantDepth 2 (m + 1)) :=
  mkExponent (D * p ^ m + i * p ^ m + x.1.2) x.2.1
    (N * p ^ m - (D * p ^ m + i * p ^ m + x.1.2) - tailSlotDegree p x.2.2) x.2.2

private def pairWeightSum (p m D i : ℕ) {q : ℕ} (c : Fin q × (LowSlotExponents p m D i ⊕ ChartExponents p m D i)) : ℕ :=
  Sum.elim (fun x => tailLevelWeightedDegree p x.1.2.1 + tailLevelWeightedDegree p x.1.2.2) (fun x =>
      tailLevelWeightedDegree p x.1.2.1 + tailLevelWeightedDegree p x.1.2.2)
    c.2

private def constraintCoeff (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m D i N : ℕ) {q : ℕ}
    (B' : Fin q → Matrix (Fin 2) (Fin 2) (WittVector p K))
    (c : Fin q × (LowSlotExponents p m D i ⊕ ChartExponents p m D i)) (a : CandidateExponents p m N) : K :=
  Sum.elim
    (fun x => (wittMatrixSubstitution p K m (B' c.1) (monomial (isoExponent p N a.1) 1)).coeff (isoExponent p N x.1))
    (fun x => (chart2 p K m (x.1.1.1 + 2) (wittMatrixSubstitution p K m (B' c.1)
      (monomial (isoExponent p N a.1) 1))).coeff (chartExponent p D i N x.1)) c.2

private theorem constraint_weight_lt_total (hBound19 : countingInequality) {p m q D i N : ℕ} {T : ℝ} (hp : 2 ≤ p)
    (hq : 2 ≤ q) (hT : 0 < T) (hm : 1 ≤ m) (hi : 1 ≤ i) (hHarmonicBalance : HarmonicDegreeBound q m D i N T) :
    ∑' c : Fin q × (LowSlotExponents p m D i ⊕ ChartExponents p m D i), geometricRatio p m T ^ pairWeightSum p m D i c <
      ∑' a : CandidateExponents p m N, geometricRatio p m T ^ (tailLevelWeightedDegree p a.1.2.1 +
          tailLevelWeightedDegree p a.1.2.2) := by
  refine lt_of_eq_of_lt ?_ (hBound19 q p m D i N T hq hp hT hm hi hHarmonicBalance)
  rw [ENNReal.tsum_prod', tsum_congr fun _ => Summable.tsum_sum ENNReal.summable ENNReal.summable]
  simp only [pairWeightSum, Sum.elim_inl, Sum.elim_inr, tsum_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

private theorem constraint_weight_le_of_coeff_ne_zero (hframe : FrameSubstitutionWeightBounds) (hChartWeightBounds :
    ChartSubstitutionWeightBounds) {p : ℕ}
    [Fact p.Prime] {K : Type} [Field K] [CharP K p] {D i N q : ℕ}
    (B' : Fin q → Matrix (Fin 2) (Fin 2) (WittVector p K))
    (c : Fin q × (LowSlotExponents p m D i ⊕ ChartExponents p m D i)) (a : CandidateExponents p m N)
    (h : constraintCoeff p K m D i N B' c a ≠ 0) :
    pairWeightSum p m D i c ≤ tailLevelWeightedDegree p a.1.2.1 + tailLevelWeightedDegree p a.1.2.2 := by
  obtain ⟨v, x | x⟩ := c
  · have hx := (hframe p K m (B' v) _ _ (mem_support_iff.2 h)).2
    simpa only [pairWeightSum, Sum.elim_inl, isoExponent, levelWeightedDegree_mkExponent] using hx
  · obtain ⟨b, hb, hx⟩ :=
      exists_up_of_mem_map_support (chart2 p K m (x.1.1.1 + 2)).toLinearMap _ (mem_support_iff.2 h)
    have hx' := ((hChartWeightBounds p K m (x.1.1.1 + 2) b).1 _ hx).2.2.trans (hframe p K m (B' v) _ b hb).2
    simpa only [pairWeightSum, Sum.elim_inr, isoExponent, chartExponent, levelWeightedDegree_mkExponent] using hx'

section Poly
variable {K : Type} [Field K] {p N : ℕ}

private def combinePoly (p N : ℕ) (u : CandidateExponents p m N →₀ K) : CoordPolynomial K (constantDepth 2 (m + 1)) :=
  u.sum fun a t => monomial (isoExponent p N a.1) t

private theorem isoExponent_injective :
    Function.Injective fun a : CandidateExponents p m N => isoExponent p N a.1 := by
  intro a a' h
  have h0 := congrArg (fun b => digitRow b 0) h
  have h1 := congrArg (fun b => digitRow b 1) h
  simp only [isoExponent, digitRow_mkExponent_zero, digitRow_mkExponent_one, Fin.cons_inj]
    at h0 h1
  exact Subtype.ext (Prod.ext h0.1 (Prod.ext h0.2 h1.2))

private theorem coeff_combinePoly (u : CandidateExponents p m N →₀ K) (a : CandidateExponents p m N) :
    (combinePoly p N u).coeff (isoExponent p N a.1) = u a := by
  rw [combinePoly, Finsupp.sum, coeff_sum, Finset.sum_eq_single a]
  · simp [coeff_monomial]
  · exact fun a' _ hNonzero => by simp [coeff_monomial, isoExponent_injective.ne hNonzero]
  · exact fun ha => by simp [Finsupp.notMem_support_iff.1 ha]

private theorem combinePoly_ne_zero {u : CandidateExponents p m N →₀ K} (hu : u ≠ 0) : combinePoly p N u ≠ 0 := by
  obtain ⟨a, ha⟩ : ∃ a, u a ≠ 0 := by simpa using DFunLike.ne_iff.1 hu
  intro h
  exact ha (by simpa [h] using (coeff_combinePoly u a).symm)

private theorem slotDegree_sum_of_mem_support {u : CandidateExponents p m N →₀ K} {b : WittMultiIndex (constantDepth 2 (m + 1))}
    (hb : b ∈ (combinePoly p N u).support) : slotDegree p b 0 + slotDegree p b 1 = N * p ^ m := by
  rw [mem_support_iff, combinePoly, Finsupp.sum, coeff_sum] at hb
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
  obtain rfl : isoExponent p N a.1 = b := by
    by_contra hNonzero
    exact ha (by simp [coeff_monomial, hNonzero])
  obtain ⟨h0, h1⟩ := slotDegree_mkExponent p a.1.1 a.1.2.1
    (N * p ^ m - a.1.1 - tailSlotDegree p a.1.2.1 - tailSlotDegree p a.1.2.2) a.1.2.2
  rw [isoExponent, h0, h1]
  have := a.2
  omega

end Poly

section Bounds
variable {K : Type} [Field K] {p D i N : ℕ} {Q : CoordPolynomial K (constantDepth 2 (m + 1))}

private theorem mem_exactWeight_of_iso [Fact p.Prime]
    (hiso : ∀ b ∈ Q.support, slotDegree p b 0 + slotDegree p b 1 = N * p ^ m) : Q ∈ exactWeight p _ K 1 N := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  refine mem_exactWeight_iff.2 fun b hb => ?_
  have h : (slotDegree p b 0 : ℝ) + slotDegree p b 1 = N * (p : ℝ) ^ m := by exact_mod_cast hiso b hb
  have hp' : (p : ℝ) ^ m ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp)
  rw [compatible_pairing_sum_formula p hp, Pi.one_apply, Pi.one_apply, one_mul, one_mul, h, mul_div_cancel_right₀ _ hp']

private theorem slotDegree_ge_of_coeff_zero (hiso : ∀ b ∈ Q.support, slotDegree p b 0 + slotDegree p b 1 = N * p ^ m)
    (hLowSlotExclusion : ∀ x : LowSlotExponents p m D i, Q.coeff (isoExponent p N x.1) = 0) :
    ∀ b ∈ Q.support, (D + i) * p ^ m ≤ slotDegree p b 0 := by
  intro b hb
  by_contra hlt
  push Not at hlt
  have hbt := hiso b hb
  rw [slotDegree_eq_head_add] at hlt
  have h0 := hLowSlotExclusion ⟨(digitRow b 0 0, Fin.tail (digitRow b 0), Fin.tail (digitRow b 1)), hlt⟩
  have hc' : N * p ^ m - digitRow b 0 0 - tailSlotDegree p (Fin.tail (digitRow b 0)) -
      tailSlotDegree p (Fin.tail (digitRow b 1)) = digitRow b 1 0 := by
    rw [slotDegree_eq_head_add, slotDegree_eq_head_add] at hbt
    omega
  rw [isoExponent, mkExponent_digitRow_eq b rfl hc'] at h0
  exact (mem_support_iff.1 hb) h0

private theorem mem_weightAtLeast_of_bound [Fact p.Prime]
    (hLowSlotExclusion : ∀ b ∈ Q.support, (D + i) * p ^ m ≤ slotDegree p b 0) : Q ∈ weightAtLeast p _ K
        (indicatorWeight2 {0}) (D + i) := by
  have hp : p.Prime := Fact.out
  refine mem_weightedDegGeOne.2 fun b hb => ?_
  rw [compatible_pairing_sum_formula p hp.ne_zero, le_div_iff₀ (pow_pos (Nat.cast_pos.2 hp.pos) m)]
  simp only [indicatorWeight2, Fin.isValue, Finset.mem_singleton, ↓reduceIte, one_mul, one_ne_zero, zero_mul,
    add_zero]
  exact_mod_cast hLowSlotExclusion b hb

private theorem chartOrderBound_of_coeff_zero (hChartWeightBounds : ChartSubstitutionWeightBounds) [Fact p.Prime] [CharP K p]
    (hiso : ∀ b ∈ Q.support, slotDegree p b 0 + slotDegree p b 1 = N * p ^ m)
    (hLowSlotExclusion : ∀ b ∈ Q.support, (D + i) * p ^ m ≤ slotDegree p b 0)
    (hChartCoefficientsZero : ∀ x : ChartExponents p m D i, (chart2 p K m (x.1.1.1 + 2) Q).coeff (chartExponent p D i N x.1) = 0)
    {e : ℕ} (he : 1 ≤ e) : chartOrderBound p K m e ((e - 1) * (D * p ^ m)) Q := by
  intro b hb
  obtain ⟨a, ha, hb'⟩ := exists_up_of_mem_map_support (chart2 p K m e).toLinearMap _ hb
  obtain ⟨hc, h1, -⟩ := (hChartWeightBounds p K m e a).1 b hb'
  rcases Nat.lt_or_ge e 2 with hECase | hECase
  · obtain rfl : e = 1 := by omega
    simpa using (hChartWeightBounds p K m 1 a).2 b hb'
  · obtain ⟨e0, rfl⟩ : ∃ e0, e = e0 + 2 := ⟨e - 2, by omega⟩
    have hlo : D * p ^ m + i * p ^ m ≤ slotDegree p a 0 := by
      rw [← add_mul]
      exact hLowSlotExclusion a ha
    have hia := hiso a ha
    rw [← digitRow_zero_zero] at hc ⊢
    obtain ⟨s, hs⟩ : ∃ s, digitRow b 0 0 = D * p ^ m + i * p ^ m + s :=
      ⟨slotDegree p a 0 - (D * p ^ m + i * p ^ m), by rw [hc]; omega⟩
    by_contra hlt
    push Not at hlt
    rw [slotDegree_eq_head_add p b 0] at hlt
    have h0 := hChartCoefficientsZero ⟨((e0, s), Fin.tail (digitRow b 0), Fin.tail (digitRow b 1)), lt_of_weighted_ineq hs hlt⟩
    have hb1 := slotDegree_eq_head_add p b 1
    have hc' : N * p ^ m - (D * p ^ m + i * p ^ m + s) - tailSlotDegree p (Fin.tail (digitRow b 1)) =
        digitRow b 1 0 := by
      omega
    rw [chartExponent, mkExponent_digitRow_eq b hs.symm hc'] at h0
    exact (mem_support_iff.1 hb) h0

end Bounds

end existsVanishingPolynomial

open existsVanishingPolynomial

theorem existsPolynomialWithSupport : vanishingPolynomialReduction := by
  intro hBound19 hframe hChartWeightBounds p _ K _ _ m q D i N T B' hq hT hm hi hHarmonicBalance
  have hp : p.Prime := Fact.out
  obtain ⟨u, hu0, hu⟩ := WittAuxiliary.exists_nonzero_solution_of_mass_lt (k := K)
    (fun a : CandidateExponents p m N => tailLevelWeightedDegree p a.1.2.1 + tailLevelWeightedDegree p a.1.2.2) (pairWeightSum p m D i)
    (ENNReal.ofReal_pos.2 (Real.exp_pos _)) (geometric_ratio_lt_one hp.two_le hT)
    (constraint_weight_lt_total hBound19 hp.two_le hq hT hm hi hHarmonicBalance) (constraintCoeff p K m D i N B')
    (constraint_weight_le_of_coeff_ne_zero hframe hChartWeightBounds B')
  have hiso : ∀ v, ∀ b ∈ (wittMatrixSubstitution p K m (B' v) (combinePoly p N u)).support,
      slotDegree p b 0 + slotDegree p b 1 = N * p ^ m := by
    intro v b hb
    obtain ⟨a, ha, hb⟩ := exists_up_of_mem_map_support (wittMatrixSubstitution p K m (B' v)).toLinearMap _ hb
    rw [(hframe p K m (B' v) a b hb).1]
    exact slotDegree_sum_of_mem_support ha
  have hLowSlotExclusion v := slotDegree_ge_of_coeff_zero (hiso v) fun x =>
    (coeff_linear_sum_monomial (wittMatrixSubstitution p K m (B' v)).toLinearMap u _ _).trans (hu (v, .inl x))
  refine ⟨combinePoly p N u, combinePoly_ne_zero hu0,
    mem_exactWeight_of_iso fun b => slotDegree_sum_of_mem_support,
    fun v => ⟨mem_weightAtLeast_of_bound (hLowSlotExclusion v), fun e he => ?_⟩⟩
  refine chartOrderBound_of_coeff_zero hChartWeightBounds (hiso v) (hLowSlotExclusion v) (fun x => ?_) he
  exact (coeff_linear_sum_monomial ((chart2 p K m (x.1.1.1 + 2)).comp (wittMatrixSubstitution p K m (B' v))).toLinearMap u _
    _).trans (hu (v, .inr x))

end ArithmeticCore.AuxiliaryPolynomials
