/- Reading edition
Decomposes Witt monomial exponents into two digit rows and combines counting, matrix
action and substitution support estimates to establish existence of a vanishing
polynomial.
-/

import P.AuxiliaryPolynomials.W.WittPolynomialCertificateChainPart2

open MvPolynomial
open scoped ENNReal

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

theorem ext_digitRow {b b' : WittMultiIndex (constantDepth 2 (m + 1))} (h : ∀ l, digitRow b l = digitRow b' l) : b = b' := by
  ext ⟨⟨l, j⟩, hj⟩
  exact congrFun (h l) ⟨j, hj⟩

theorem eq_mkExponent_digitRow (b : WittMultiIndex (constantDepth 2 (m + 1))) :
    b = mkExponent (digitRow b 0 0) (Fin.tail (digitRow b 0)) (digitRow b 1 0) (Fin.tail (digitRow b 1)) := by
  refine ext_digitRow fun l => ?_
  fin_cases l
  · exact (Fin.cons_self_tail (digitRow b 0)).symm
  · exact (Fin.cons_self_tail (digitRow b 1)).symm

theorem weight_eq_sum_coordinates {M : Type*} [AddCommMonoid M] (w : CoordIndex (constantDepth 2 (m + 1)) →
    M) (b : WittMultiIndex (constantDepth 2 (m + 1))) :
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
    slotDegree p (mkExponent c α c' α') 0 = c + tailSlotDegree p α ∧ slotDegree p (mkExponent c α c' α') 1 =
        c' + tailSlotDegree p α' := by
  refine ⟨?_, ?_⟩ <;> simp only [slotDegree_eq_head_add, digitRow_mkExponent_zero, digitRow_mkExponent_one, Fin.cons_zero, Fin.tail_cons]

theorem levelWeightedDegree_eq_tail_sum (p : ℕ) (b : WittMultiIndex (constantDepth 2 (m + 1))) :
    levelWeightedDegree p m b = tailLevelWeightedDegree p (Fin.tail (digitRow b 0)) + tailLevelWeightedDegree p
        (Fin.tail (digitRow b 1)) := by
  rw [levelWeightedDegree, weight_eq_sum_coordinates, Fin.sum_univ_two, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [tailLevelWeightedDegree, Fin.tail, coord2, mul_comm]

theorem levelWeightedDegree_mkExponent (p : ℕ) (c : ℕ) (α : Fin m → ℕ) (c' : ℕ) (α' : Fin m → ℕ) :
    levelWeightedDegree p m (mkExponent c α c' α') = tailLevelWeightedDegree p α + tailLevelWeightedDegree p α' := by
  rw [levelWeightedDegree_eq_tail_sum, digitRow_mkExponent_zero, digitRow_mkExponent_one, Fin.tail_cons, Fin.tail_cons]

theorem compatible_pairing_sum_formula (p : ℕ) (hp : p ≠ 0) (ω : Fin 2 → ℝ) (b : WittMultiIndex (constantDepth 2 (m + 1))) :
    indexWeight p ω b = (ω 0 * slotDegree p b 0 + ω 1 * slotDegree p b 1) / (p : ℝ) ^ m := by
  have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp
  rw [indexWeight, weight_eq_sum_coordinates, slotDegree_eq_sum, slotDegree_eq_sum, Fin.sum_univ_two]
  simp only [coordWeight, constantDepth, coord2, nsmul_eq_mul]
  push_cast
  rw [add_div, Finset.mul_sum, Finset.mul_sum, Finset.sum_div, Finset.sum_div]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ => ?_ <;> field_simp <;> ring


theorem digitRow_zero_zero (b : WittMultiIndex (constantDepth 2 (m + 1))) : digitRow b 0 0 = b ⟨(0, 0), Nat.succ_pos m⟩ := by
  simp [digitRow, coord2]

theorem mkExponent_digitRow_eq (b : WittMultiIndex (constantDepth 2 (m + 1))) {c c' : ℕ} (hc : c =
    digitRow b 0 0) (hc' : c' = digitRow b 1 0) :
    mkExponent c (Fin.tail (digitRow b 0)) c' (Fin.tail (digitRow b 1)) = b := by
  subst hc hc'
  exact (eq_mkExponent_digitRow b).symm

theorem lt_of_weighted_ineq {baseDim pairing2 c s u e0 : ℕ} (hcs : c = baseDim + pairing2 + s)
    (h : (e0 + 2 + 1) * c < (e0 + 2 - 1) * baseDim + (c + u)) : baseDim + (e0 + 2) * (pairing2 + s) < u := by
  subst hcs
  have he : e0 + 2 - 1 = e0 + 1 := rfl
  rw [he] at h
  nlinarith

section Linear
variable {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem coeff_linear_sum_monomial {A : Type*} (f : CoordPolynomial K dep →ₗ[K] CoordPolynomial K dep) (u :
    A →₀ K) (g : A → WittMultiIndex dep) (b : WittMultiIndex dep) :
    (f (u.sum fun a t => monomial (g a) t)).coeff b = u.sum fun a t => t * (f (monomial (g a) 1)).coeff b := by
  simp only [Finsupp.sum, map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h : monomial (g a) (u a) = u a • monomial (g a) (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [h, map_smul, coeff_smul, smul_eq_mul]

theorem exists_up_of_mem_map_support (f : CoordPolynomial K dep →ₗ[K] CoordPolynomial K dep) (Q :
    CoordPolynomial K dep) {b : WittMultiIndex dep}
    (hb : b ∈ (f Q).support) : ∃ a ∈ Q.support, b ∈ (f (monomial a 1)).support := by
  have hQ : f Q = ∑ a ∈ Q.support, Q.coeff a • f (monomial a 1) := by
    conv_lhs => rw [Q.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← map_smul, smul_monomial, smul_eq_mul, mul_one]
  rw [mem_support_iff, hQ, coeff_sum] at hb
  obtain ⟨a, ha, hNonzero⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
  rw [coeff_smul, smul_eq_mul] at hNonzero
  exact ⟨a, ha, mem_support_iff.2 (right_ne_zero_of_mul hNonzero)⟩

end Linear

end existsVanishingPolynomial

open existsVanishingPolynomial

theorem existsPolynomialWithSupport : vanishingPolynomialReduction := by
  intro count frame substitutionSupport p _ K _ _ m q D i N T B' hq hT hm hi width_params_exist
  classical
  have hp : p.Prime := Fact.out
  have hp0 : p ≠ 0 := hp.ne_zero
  have hy0 : 0 < geometricRatio p m T := ENNReal.ofReal_pos.2 (Real.exp_pos _)
  have hy1 : geometricRatio p m T < 1 := by
    refine ENNReal.ofReal_lt_one.2 (Real.exp_lt_one_iff.2 ?_)
    exact div_neg_of_neg_of_pos (by norm_num) (mul_pos hT (pow_pos (Nat.cast_pos.2 hp.pos) m))
  let indexEmbed2 : CandidateExponents p m N → WittMultiIndex (constantDepth 2 (m + 1)) := fun a =>
    mkExponent a.1.1 a.1.2.1 (N * p ^ m - a.1.1 - tailSlotDegree p a.1.2.1 - tailSlotDegree p a.1.2.2) a.1.2.2
  let M : Fin q × (LowSlotExponents p m D i ⊕ ChartExponents p m D i) → CandidateExponents p m N → K := fun c a =>
    Sum.elim
      (fun x => (wittMatrixSubstitution p K m (B' c.1) (monomial (indexEmbed2 a) 1)).coeff
        (mkExponent x.1.1 x.1.2.1 (N * p ^ m - x.1.1 - tailSlotDegree p x.1.2.1 - tailSlotDegree p x.1.2.2) x.1.2.2))
      (fun x => (chart2 p K m (x.1.1.1 + 2) (wittMatrixSubstitution p K m (B' c.1) (monomial (indexEmbed2 a) 1))).coeff
        (mkExponent (D * p ^ m + i * p ^ m + x.1.1.2) x.1.2.1
          (N * p ^ m - (D * p ^ m + i * p ^ m + x.1.1.2) - tailSlotDegree p x.1.2.2) x.1.2.2)) c.2
  let level : Fin q × (LowSlotExponents p m D i ⊕ ChartExponents p m D i) → ℕ := fun c =>
    Sum.elim (fun x => tailLevelWeightedDegree p x.1.2.1 + tailLevelWeightedDegree p x.1.2.2) (fun x =>
        tailLevelWeightedDegree p x.1.2.1 + tailLevelWeightedDegree p x.1.2.2) c.2
  have hCount : ∑' c, geometricRatio p m T ^ level c <
      ∑' a : CandidateExponents p m N, geometricRatio p m T ^ (tailLevelWeightedDegree p a.1.2.1 +
          tailLevelWeightedDegree p a.1.2.2) := by
    refine lt_of_eq_of_lt ?_ (count q p m D i N T hq hp.two_le hT hm hi width_params_exist)
    have hs : ∀ v : Fin q, ∑' s : LowSlotExponents p m D i ⊕ ChartExponents p m D i, geometricRatio p m T ^ level (v, s) =
        ∑' x : LowSlotExponents p m D i, geometricRatio p m T ^ (tailLevelWeightedDegree p x.1.2.1 + tailLevelWeightedDegree p x.1.2.2) +
          ∑' x : ChartExponents p m D i, geometricRatio p m T ^ (tailLevelWeightedDegree p x.1.2.1 +
              tailLevelWeightedDegree p x.1.2.2) := fun _ =>
      Summable.tsum_sum ENNReal.summable ENNReal.summable
    rw [ENNReal.tsum_prod', tsum_congr hs, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hM : ∀ c a, M c a ≠ 0 → level c ≤ tailLevelWeightedDegree p a.1.2.1 + tailLevelWeightedDegree p a.1.2.2 := by
    rintro ⟨v, x | x⟩ a h
    · have hb := mem_support_iff.2 h
      have := (frame p K m (B' v) (indexEmbed2 a) _ hb).2
      show tailLevelWeightedDegree p x.1.2.1 + tailLevelWeightedDegree p x.1.2.2 ≤ _
      simpa only [indexEmbed2, levelWeightedDegree_mkExponent] using this
    · have hb := mem_support_iff.2 h
      obtain ⟨b', hb', hb⟩ := exists_up_of_mem_map_support (chart2 p K m (x.1.1.1 + 2)).toLinearMap _ hb
      have h1 := ((substitutionSupport p K m (x.1.1.1 + 2) b').1 _ hb).2.2
      have h2 := (frame p K m (B' v) (indexEmbed2 a) b' hb').2
      show tailLevelWeightedDegree p x.1.2.1 + tailLevelWeightedDegree p x.1.2.2 ≤ _
      simpa only [indexEmbed2, levelWeightedDegree_mkExponent] using h1.trans h2
  obtain ⟨u, hu0, hu⟩ := WittAuxiliary.exists_nonzero_solution_of_mass_lt (k := K) (fun a : CandidateExponents p m N =>
      tailLevelWeightedDegree p a.1.2.1 + tailLevelWeightedDegree p a.1.2.2)
    level hy0 hy1 hCount M hM
  set P : CoordPolynomial K (constantDepth 2 (m + 1)) := u.sum fun a t => monomial (indexEmbed2 a) t with hP
  have hcoeff : ∀ (f : CoordPolynomial K (constantDepth 2 (m + 1)) →ₗ[K] CoordPolynomial K (constantDepth 2 (m + 1))) b,
      (f P).coeff b = u.sum fun a t => t * (f (monomial (indexEmbed2 a) 1)).coeff b :=
    fun f b => coeff_linear_sum_monomial f u indexEmbed2 b
  have hLow4 : ∀ v (x : LowSlotExponents p m D i),
      (wittMatrixSubstitution p K m (B' v) P).coeff
        (mkExponent x.1.1 x.1.2.1 (N * p ^ m - x.1.1 - tailSlotDegree p x.1.2.1 - tailSlotDegree p x.1.2.2) x.1.2.2) = 0 := fun v x =>
    (hcoeff (wittMatrixSubstitution p K m (B' v)).toLinearMap _).trans (hu (v, .inl x))
  have hUpperEstimate : ∀ v (x : ChartExponents p m D i),
      (chart2 p K m (x.1.1.1 + 2) (wittMatrixSubstitution p K m (B' v) P)).coeff
        (mkExponent (D * p ^ m + i * p ^ m + x.1.1.2) x.1.2.1
          (N * p ^ m - (D * p ^ m + i * p ^ m + x.1.1.2) - tailSlotDegree p x.1.2.2) x.1.2.2) = 0 := fun v x =>
    (hcoeff ((chart2 p K m (x.1.1.1 + 2)).comp (wittMatrixSubstitution p K m (B' v))).toLinearMap _).trans (hu (v, .inr x))
  have hEmbedInj2 : Function.Injective indexEmbed2 := by
    intro a a' h
    have h0 := congrArg (fun b => digitRow b 0) h
    have h1 := congrArg (fun b => digitRow b 1) h
    simp only [indexEmbed2, digitRow_mkExponent_zero, digitRow_mkExponent_one, Fin.cons_inj] at h0 h1
    exact Subtype.ext (Prod.ext h0.1 (Prod.ext h0.2 h1.2))
  have hSupport11 : ∀ b ∈ P.support, ∃ a, b = indexEmbed2 a := by
    intro b hb
    rw [mem_support_iff, show P.coeff b = _ from hcoeff LinearMap.id b, Finsupp.sum] at hb
    obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
    refine ⟨a, ?_⟩
    by_contra hNonzero
    simp [coeff_monomial, Ne.symm hNonzero] at ha
  have hP0 : P ≠ 0 := by
    obtain ⟨a0, ha0⟩ : ∃ a, u a ≠ 0 := by
      by_contra h
      push Not at h
      exact hu0 (Finsupp.ext h)
    intro h
    have := hcoeff LinearMap.id (indexEmbed2 a0)
    rw [LinearMap.id_apply, h, Finsupp.sum, Finset.sum_eq_single a0] at this
    · simp at this
      exact ha0 this.symm
    · intro a _ hNonzero
      simp [coeff_monomial, hEmbedInj2.ne hNonzero]
    · intro h'
      simp [Finsupp.notMem_support_iff.1 h']
  have hiso : ∀ b ∈ P.support, slotDegree p b 0 + slotDegree p b 1 = N * p ^ m := by
    intro b hb
    obtain ⟨a, rfl⟩ := hSupport11 b hb
    obtain ⟨h0, h1⟩ := slotDegree_mkExponent p a.1.1 a.1.2.1 (N * p ^ m - a.1.1 - tailSlotDegree p a.1.2.1 -
        tailSlotDegree p a.1.2.2) a.1.2.2
    simp only [indexEmbed2]
    rw [h0, h1]
    have := a.2
    omega
  have hDegreeSum : ∀ v, ∀ b ∈ (wittMatrixSubstitution p K m (B' v) P).support, slotDegree p b 0 + slotDegree p b 1 = N * p ^ m := by
    intro v b hb
    obtain ⟨a, ha, hb⟩ := exists_up_of_mem_map_support (wittMatrixSubstitution p K m (B' v)).toLinearMap P hb
    rw [(frame p K m (B' v) a b hb).1]
    exact hiso a ha
  have hDegreeLower : ∀ v, ∀ b ∈ (wittMatrixSubstitution p K m (B' v) P).support, (D + i) * p ^ m ≤ slotDegree p b 0 := by
    intro v b hb
    by_contra hlt
    push Not at hlt
    have hbt := hDegreeSum v b hb
    rw [slotDegree_eq_head_add] at hlt
    have h0 := hLow4 v ⟨(digitRow b 0 0, Fin.tail (digitRow b 0), Fin.tail (digitRow b 1)), hlt⟩
    have hc' : N * p ^ m - digitRow b 0 0 - tailSlotDegree p (Fin.tail (digitRow b 0)) - tailSlotDegree p
        (Fin.tail (digitRow b 1)) = digitRow b 1 0 := by
      rw [slotDegree_eq_head_add, slotDegree_eq_head_add] at hbt
      omega
    rw [mkExponent_digitRow_eq b rfl hc'] at h0
    exact (mem_support_iff.1 hb) h0
  refine ⟨P, hP0, ?_, fun v => ⟨?_, ?_⟩⟩
  · rw [exactWeight, mem_restrictSupport_iff]
    intro b hb
    have h' : (slotDegree p b 0 : ℝ) + slotDegree p b 1 = N * (p : ℝ) ^ m := by exact_mod_cast hiso b (Finset.mem_coe.1 hb)
    show indexWeight p 1 b = N
    rw [compatible_pairing_sum_formula p hp0]
    simp only [Pi.one_apply, one_mul]
    rw [h']
    field_simp
  · rw [weightAtLeast, mem_restrictSupport_iff]
    intro b hb
    have h := hDegreeLower v b (Finset.mem_coe.1 hb)
    show _ ≤ indexWeight p (indicatorWeight2 {0}) b
    rw [compatible_pairing_sum_formula p hp0, le_div_iff₀ (by positivity)]
    simp [indicatorWeight2]
    exact_mod_cast h
  · intro e he b hb
    obtain ⟨a, ha, hb'⟩ := exists_up_of_mem_map_support (chart2 p K m e).toLinearMap _ hb
    obtain ⟨hc, h1, -⟩ := (substitutionSupport p K m e a).1 b hb'
    rcases Nat.lt_or_ge e 2 with hECase | hECase
    · obtain rfl : e = 1 := by omega
      simpa using (substitutionSupport p K  m 1 a).2 b hb'
    · obtain ⟨e0, rfl⟩ : ∃ e0, e = e0 + 2 := ⟨e - 2, by omega⟩
      have hlo : D * p ^ m + i * p ^ m ≤ slotDegree p a 0 := by
        rw [← add_mul]
        exact hDegreeLower v a ha
      have hia := hDegreeSum v a ha
      rw [← digitRow_zero_zero] at hc ⊢
      obtain ⟨s, hs⟩ : ∃ s, digitRow b 0 0 = D * p ^ m + i * p ^ m + s :=
        ⟨slotDegree p a 0 - (D * p ^ m + i * p ^ m), by rw [hc]; omega⟩
      by_contra hlt
      push Not at hlt
      rw [slotDegree_eq_head_add p b 0] at hlt
      have hLabelBound := lt_of_weighted_ineq hs hlt
      have h0 := hUpperEstimate v ⟨((e0, s), Fin.tail (digitRow b 0), Fin.tail (digitRow b 1)), hLabelBound⟩
      dsimp only at h0
      have hb1 := slotDegree_eq_head_add p b 1
      have hc' : N * p ^ m - (D * p ^ m + i * p ^ m + s) - tailSlotDegree p (Fin.tail (digitRow b 1)) = digitRow b 1 0 := by
        omega
      rw [mkExponent_digitRow_eq b hs.symm hc'] at h0
      exact (mem_support_iff.1 hb) h0

end ArithmeticCore.AuxiliaryPolynomials
