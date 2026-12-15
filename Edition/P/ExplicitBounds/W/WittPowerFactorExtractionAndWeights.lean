/- Reading edition
Extracts powers of zeroth Witt coordinates from evaluated monomials and uses support and
substitution weight bounds to establish the polynomial splitting result.
-/

import P.ExplicitBounds.W.WittWeightCountingAndFactorization
import P.CoordinateModels.W.WittWeightFiltrationsAndAnnihilators
import P.CoordinateModels.W.WittTaylorOperatorsAndTranslation
import P.CoordinateModels.R.ReindexingAndWeightFiltrations
import Q.AdditionalResults.T.TeichmullerScalingAndFilteredWitt

noncomputable section
namespace ArithBounds.SubspaceTheorem2.AuxiliaryPolynomial
open ArithmeticCore ArithmeticCore.Roth2 ArithmeticCore.Roth2.Subspace2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore

section ImportedGeneralCase
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem constant_witt_degree_zero {ι : Type} {dep : ι → ℕ} (Φ : WittAuxiliary.Filtration2 (CoordPolynomial K dep))
    (hΦ : ∀ c : K, C c ∈ Φ.F 0) (m : ℕ)
    (c : WittVector p K) : WittAuxiliary.HasWittDegreeBound Φ 0 m (WittVector.map (C : K →+* CoordPolynomial K dep) c) := fun j _ => by
  rw [WittVector.map_coeff, zero_mul]
  exact hΦ _

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem witt_variable_weight_degree_one (m : ℕ) (l : ι) :
    WittAuxiliary.HasWittDegreeBound (weightFiltration p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m
        (wittVariables p (fun _ : ι => m + 1) K l) :=
  (genericWitt_degreeBound (p := p) (dep := fun _ : ι => m + 1) (K := K) Finset.univ l m).of_eq2 (by simp)

private theorem weight_at_most_of_filtration_mem {m : ℕ} {P : CoordPolynomial K fun _ : ι => m + 1} {x : ℤ} {γ : ℝ}
    (hP : P ∈ (weightFiltration p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F x)
    (hx : (x : ℝ) * p / (p : ℝ) ^ (m + 1) ≤ γ) :
    P ∈ weightAtMost p (fun _ : ι => m + 1) K 1 γ := by
  have h := SevenSlotEmbedding.mem_weightAtMost_of_filtration (p := p) (fun _ => le_rfl) hP
  simp only [SevenSlotEmbedding.indicatorWeight_univ] at h
  exact mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 h a ha).trans hx

private theorem filtration_mem_of_weight_at_most {m l : ℕ} {P : CoordPolynomial K fun _ : ι => m + 1}
    (hP : P ∈ weightAtMost p (fun _ : ι => m + 1) K 1 ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (m + 1))) :
    P ∈ (weightFiltration p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F (1 * (p : ℤ) ^ l) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  refine WittAuxiliary.mem_weightFiltration_iff.2 fun a ha => ?_
  rw [WittAuxiliary.weight_nat_cast, one_mul]
  have h1 := scaled_weight_eq_index_weight_mul (p := p) (dep := fun _ : ι => m + 1) (n := m + 1)
      (fun _ => le_rfl) Finset.univ a
  simp only [SevenSlotEmbedding.indicatorWeight_univ] at h1
  have h2 : indexWeight p 1 a ≤ (p : ℝ) ^ (l + 1) / (p : ℝ) ^ (m + 1) := mem_weightAtMost_iff.1 hP a ha
  have h4 : (Finsupp.weight (scaledCoordWeight p (m + 1) Finset.univ) a : ℝ) * p ≤ (p : ℝ) ^ l * p := by
    rw [h1, ← pow_succ]
    calc indexWeight p 1 a * (p : ℝ) ^ (m + 1) ≤ (p : ℝ) ^ (l + 1) / (p : ℝ) ^ (m + 1) * (p :
          ℝ) ^ (m + 1) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (p : ℝ) ^ (l + 1) := div_mul_cancel₀ _ (by positivity)
  have h3 : (Finsupp.weight (scaledCoordWeight p (m + 1) Finset.univ) a : ℝ) ≤ (p : ℝ) ^ l :=
      le_of_mul_le_mul_right h4 hp
  exact_mod_cast h3

private theorem ev_mem_scaled_weight_at_most {ι' : Type} [Fintype ι'] [DecidableEq ι'] {m : ℕ}
    (z : CoordinateFamily p ι (CoordPolynomial K fun _ : ι' => m + 1)) (c : ℕ)
    (hz : ∀ l, WittAuxiliary.HasWittDegreeBound (weightFiltration p (fun _ : ι' => m + 1) K (m + 1) Finset.univ) (c : ℤ) m (z l))
    {Q : CoordPolynomial K fun _ : ι => m + 1} {γ : ℝ} (hQ : Q ∈ weightAtMost p (fun _ : ι => m + 1) K 1 γ) :
    ev K (fun _ : ι => m + 1) z Q ∈ weightAtMost p (fun _ : ι' => m + 1) K 1 (c * γ) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hmem : ev K (fun _ : ι => m + 1) z Q ∈
      (weightFiltration p (fun _ : ι' => m + 1) K (m + 1) Finset.univ).F ((c : ℤ) * ⌊γ * (p : ℝ) ^ m⌋) := by
    show aeval (fun v : CoordIndex (fun _ : ι => m + 1) => (z v.1.1).coeff v.1.2) Q ∈ _
    refine WittAuxiliary.Filtration2.aeval_mem_of_weight_le _ SevenSlotEmbedding.filtration_mono (fun c' =>
        SevenSlotEmbedding.algebraMap_mem_weightFiltration_zero c')
      (fun v : CoordIndex (fun _ : ι => m + 1) => (c : ℤ) * (scaledCoordWeight p (m + 1) Finset.univ v : ℤ)) _ _ Q
      (fun v _ => ?_) (fun a ha => ?_)
    · have h := hz v.1.1 v.1.2 (Nat.le_of_lt_succ v.2)
      have hw : (scaledCoordWeight p (m + 1) Finset.univ v : ℤ) = (p : ℤ) ^ v.1.2 := by simp [scaledCoordWeight]
      rw [hw]
      exact h
    · have h1 := scaled_weight_eq_index_weight_mul (p := p) (dep := fun _ : ι => m + 1) (n := m + 1)
          (fun _ => le_rfl) Finset.univ a
      simp only [SevenSlotEmbedding.indicatorWeight_univ] at h1
      have h2 : indexWeight p 1 a ≤ γ := mem_weightAtMost_iff.1 hQ a ha
      have h3 : (Finsupp.weight (scaledCoordWeight p (m + 1) Finset.univ) a : ℝ) ≤ γ * (p : ℝ) ^ m := by
        have h4 : (Finsupp.weight (scaledCoordWeight p (m + 1) Finset.univ) a : ℝ) * p ≤ γ * (p : ℝ) ^ m * p := by
          rw [h1, mul_assoc, ← pow_succ]
          exact mul_le_mul_of_nonneg_right h2 (by positivity)
        exact le_of_mul_le_mul_right h4 hp
      have h5 : (Finsupp.weight (scaledCoordWeight p (m + 1) Finset.univ) a : ℤ) ≤ ⌊γ * (p : ℝ) ^ m⌋ :=
        Int.le_floor.2 (by exact_mod_cast h3)
      have hWeightEq : Finsupp.weight (fun v : CoordIndex (fun _ : ι => m + 1) =>
          (c : ℤ) * (scaledCoordWeight p (m + 1) Finset.univ v : ℤ)) a =
          (c : ℤ) * (Finsupp.weight (scaledCoordWeight p (m + 1) Finset.univ) a : ℤ) := by
        simp [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, Nat.cast_sum, mul_left_comm]
      rw [hWeightEq]
      exact mul_le_mul_of_nonneg_left h5 (by positivity)
  refine weight_at_most_of_filtration_mem hmem ?_
  have hf := Int.floor_le (γ * (p : ℝ) ^ m)
  push_cast
  calc (c : ℝ) * ⌊γ * (p : ℝ) ^ m⌋ * p / (p : ℝ) ^ (m + 1) ≤
        c * (γ * (p : ℝ) ^ m) * p / (p : ℝ) ^ (m + 1) := by
        gcongr
    _ = c * γ := by field_simp; ring

private theorem monomial_mem_weight_at_most {κ : Type} {dep : κ → ℕ} (b : WittMultiIndex dep) (x : K) :
    monomial b x ∈ weightAtMost p dep K 1 (indexWeight p 1 b) :=
  mem_weightAtMost_iff.2 fun a ha => by rw [Finset.mem_singleton.1 (support_monomial_subset ha)]

omit [Fintype ι] [DecidableEq ι] in
private theorem prod_pow_mem_weight_at_most {m : ℕ} {κ : Type} (s : Finset κ) (f : κ → CoordPolynomial K fun _ : ι => m + 1)
    (e : κ → ℕ)
    (g : κ → ℝ) (hf : ∀ k ∈ s, f k ^ e k ∈ weightAtMost p (fun _ : ι => m + 1) K 1 (g k)) :
    ∏ k ∈ s, f k ^ e k ∈ weightAtMost p (fun _ : ι => m + 1) K 1 (∑ k ∈ s, g k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    refine mem_weightAtMost_iff.2 fun a ha => ?_
    have ha' : a ∈ (monomial (0 : WittMultiIndex fun _ : ι => m + 1) (1 : K)).support := ha
    rw [Finset.mem_singleton.1 (support_monomial_subset ha')]
    exact le_of_eq (map_zero _)
  | insert k s hk ih =>
    rw [Finset.prod_insert hk, Finset.sum_insert hk]
    exact mul_mem_weightAtMost (hf k (Finset.mem_insert_self k s))
        (ih fun l hl => hf l (Finset.mem_insert_of_mem hl))
end ImportedGeneralCase

section GaussianRayAgreement
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι]

private def zerothCoordIndex (m : ℕ) (l : ι) : CoordIndex fun _ : ι => m + 1 := ⟨(l, 0), Nat.succ_pos m⟩

omit [Fintype ι] [DecidableEq ι] in
private theorem zeroth_coeff_pow_weight_bound (m : ℕ) (l : ι) (e : ℕ) :
    (wittVariables p (fun _ : ι => m + 1) K l).coeff 0 ^ e ∈
      weightAtMost p (fun _ : ι => m + 1) K 1 ((e : ℝ) * p / (p : ℝ) ^ (m + 1)) := by
  rw [show (wittVariables p (fun _ : ι => m + 1) K l).coeff 0 =
      X (zerothCoordIndex m l) by simp [wittVariables, zerothCoordIndex], X_pow_eq_monomial]
  refine mem_weightAtMost_iff.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), indexWeight, Finsupp.weight_single, nsmul_eq_mul]
  exact le_of_eq
      (by simp only [coordWeight, zerothCoordIndex, Pi.one_apply, one_mul, zero_add, pow_one, mul_div_assoc])

private theorem witt_power_remainder_degree_bound (r m : ℕ) (l : ι) :
    WittAuxiliary.HasWittDegreeBound (weightFiltration p (fun _ : ι => m + 1) K (m + 1) Finset.univ) (m : ℤ) m
      (truncatedBinomialPower p r m (wittVariables p (fun _ : ι => m + 1) K l)) := by
  have hU := witt_variable_weight_degree_one (p := p) (K := K) m l
  have ht : WittAuxiliary.HasWittDegreeBound (weightFiltration p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m
      (WittVector.teichmuller p ((wittVariables p (fun _ : ι => m + 1) K l).coeff 0)) :=
    WittAuxiliary.HasWittDegreeBound.teichmuller2 (by simpa using hU 0 (Nat.zero_le m))
  have hs : WittAuxiliary.HasWittDegreeBound (weightFiltration p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m
      (wittVariables p (fun _ : ι => m + 1) K l - WittVector.teichmuller p
          ((wittVariables p (fun _ : ι => m + 1) K l).coeff 0)) := by
    rw [sub_eq_add_neg]
    exact hU.add ht.neg2
  refine WittAuxiliary.HasWittDegreeBound.sum2 fun i hi => ?_
  have hi' : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hC : WittAuxiliary.HasWittDegreeBound (weightFiltration p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 0 m
      ((r.choose i : ℕ) : WittVector p (CoordPolynomial K fun _ : ι => m + 1)) := by
    rw [← map_natCast (WittVector.map (C : K →+* CoordPolynomial K fun _ : ι => m + 1))]
    exact constant_witt_degree_zero _ (fun c => WittAuxiliary.C_mem_weightFiltration _ c) m _
  exact ((hC.mul (ht.pow (m - i))).mul (hs.pow i)).of_eq2 (by rw [Nat.cast_sub hi']; ring)

private theorem witt_pow_mul_coeff_factor [CharP K p] (hS : TruncatedWittPowerIdentity) {m r : ℕ} (hmLeR : m ≤ r) (l : ι)
    (W : WittVector p (CoordPolynomial K fun _ : ι => m + 1)) {j : ℕ} (hj : j ≤ m) :
    (wittVariables p (fun _ : ι => m + 1) K l ^ r * W).coeff j =
      (wittVariables p (fun _ : ι => m + 1) K l).coeff 0 ^ ((r - m) * p ^ j) *
        (truncatedBinomialPower p r m (wittVariables p (fun _ : ι => m + 1) K l) * W).coeff j := by
  have h := hS p (CoordPolynomial K fun _ : ι => m + 1) r m hmLeR (wittVariables p (fun _ : ι => m + 1) K l)
  have ht := WittAuxiliary.truncate_eq_iff_coeff.2 h
  have ht' : WittVector.truncate (m + 1) (wittVariables p (fun _ : ι => m + 1) K l ^ r * W) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p
          ((wittVariables p (fun _ : ι => m + 1) K l).coeff 0 ^ (r - m)) *
        (truncatedBinomialPower p r m (wittVariables p (fun _ : ι => m + 1) K l) * W)) := by
    rw [map_pow (WittVector.teichmuller p), ← mul_assoc, map_mul, map_mul, ht]
  rw [WittAuxiliary.truncate_eq_iff_coeff.1 ht' j hj, WittAuxiliary.teichmuller_mul_coeff2, ← pow_mul]

private theorem ev_monomial_witt_power_factor [CharP K p] (hS : TruncatedWittPowerIdentity) {N m r : ℕ} (hmLeR : m ≤ r)
    (u : Fin N → ι)
    (W : CoordinateFamily p (Fin N) (CoordPolynomial K fun _ : ι => m + 1)) (a : WittMultiIndex fun _ : Fin N => m + 1) :
    ev K (fun _ : Fin N => m + 1) (fun k => wittVariables p (fun _ : ι => m + 1) K (u k) ^ r * W k)
        (monomial a 1) =
      (∏ k, (wittVariables p (fun _ : ι => m + 1) K (u k)).coeff 0 ^ ((r - m) * slotDegree p a k)) *
        ev K (fun _ : Fin N => m + 1)
          (fun k => truncatedBinomialPower p r m (wittVariables p (fun _ : ι => m + 1) K (u k)) * W k)
              (monomial a 1) := by
  induction a using Finsupp.induction_linear with
  | zero =>
    rw [← C_apply, C_1, map_one, map_one, mul_one]
    refine (Finset.prod_eq_one fun k _ => ?_).symm
    rw [show slotDegree p (0 : WittMultiIndex fun _ : Fin N => m + 1) k = 0 from map_zero _, mul_zero, pow_zero]
  | add a b ha hb =>
    have hm : (monomial (a + b) (1 : K) : CoordPolynomial K fun _ : Fin N => m + 1) =
        monomial a 1 * monomial b 1 := by
      rw [monomial_mul, one_mul]
    have hSlotDegree2 : ∀ k, slotDegree p (a + b) k = slotDegree p a k + slotDegree p b k := fun k => map_add _ _ _
    have hConstCoeffProd : ∏ k, (wittVariables p (fun _ : ι => m + 1) K (u k)).coeff 0 ^ ((r - m) * slotDegree p (a + b) k) =
        (∏ k, (wittVariables p (fun _ : ι => m + 1) K (u k)).coeff 0 ^ ((r - m) * slotDegree p a k)) *
          ∏ k, (wittVariables p (fun _ : ι => m + 1) K (u k)).coeff 0 ^ ((r - m) * slotDegree p b k) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun k _ => by rw [hSlotDegree2 k, mul_add, pow_add]
    rw [hm, map_mul, map_mul, ha, hb, hConstCoeffProd]
    ring
  | single v e =>
    have hSlotDegree2 : ∀ k, slotDegree p (Finsupp.single v e) k = if v.1.1 = k then e * p ^ v.1.2 else 0 :=
        fun k => by
      rw [slotDegree, Finsupp.weight_single, smul_eq_mul, mul_ite, mul_zero]
    rw [← X_pow_eq_monomial, map_pow, map_pow, ev_X, ev_X]
    try beta_reduce
    rw [witt_pow_mul_coeff_factor p hS hmLeR (u v.1.1) (W v.1.1) (Nat.le_of_lt_succ v.2),
      Finset.prod_eq_single v.1.1 (fun k _ hk => by
          rw [hSlotDegree2, if_neg (Ne.symm hk), mul_zero, pow_zero])
        (fun h => absurd (Finset.mem_univ _) h), hSlotDegree2, if_pos rfl, mul_pow, ← pow_mul,
      mul_assoc, mul_comm (p ^ v.1.2) e]

private theorem support_coordinate_weight_lower_bound {N m c : ℕ} {Q : CoordPolynomial K fun _ : Fin N => m + 1} (k : Fin N)
    (hQ : Q ∈ weightAtLeast p (fun _ : Fin N => m + 1) K (indicatorWeight2 {k}) c) {a : WittMultiIndex fun _ : Fin N => m + 1}
    (ha : a ∈ Q.support) :
    p ^ m * c ≤ slotDegree p a k := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have h := mem_weightedDegGeOne.1 hQ a ha
  rw [indexWeight_eq_sum, Finset.sum_eq_single k (fun l _ hl => by simp [indicatorWeight2, hl])
    (fun h => absurd (Finset.mem_univ k) h)] at h
  simp only [indicatorWeight2, Finset.mem_singleton_self, ↓reduceIte, one_mul] at h
  have h2 : (c : ℝ) * (p : ℝ) ^ (m + 1) ≤ slotDegree p a k * p := (le_div_iff₀ (by positivity)).1 h
  have h3 : (c : ℝ) * (p : ℝ) ^ m ≤ slotDegree p a k :=
    le_of_mul_le_mul_right (by rw [mul_assoc, ← pow_succ]; exact h2) hp
  have h4 : ((p ^ m * c : ℕ) : ℝ) ≤ slotDegree p a k := by push_cast; linarith
  exact_mod_cast h4
end GaussianRayAgreement

theorem polynomial_split_of_witt_expansion : FactorizationFromPowerIdentity := by
  unfold FactorizationFromPowerIdentity WittSubstitutionFactorization
  intro hS p _ K _ _ ι _ _ N m r c u W Q γ hmLeR hW hQWeight hWeightAux
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hIndexSpec : ∀ k, WittAuxiliary.HasWittDegreeBound (weightFiltration p (fun _ : ι => m + 1) K (m + 1) Finset.univ)
      ((m + 1 : ℕ) : ℤ) m
      (truncatedBinomialPower p r m (wittVariables p (fun _ : ι => m + 1) K (u k)) * W k) := fun k =>
    ((witt_power_remainder_degree_bound p r m (u k)).mul (fun l hl =>
        filtration_mem_of_weight_at_most (hW k l (Nat.lt_succ_of_le hl)))).of_eq2
      (by push_cast; ring)
  refine ⟨∑ a ∈ Q.support, Q.coeff a • ((∏ k, (wittVariables p (fun _ : ι => m + 1) K (u k)).coeff 0 ^
      ((r - m) * (slotDegree p a k - p ^ m * c))) * ev K (fun _ : Fin N => m + 1)
        (fun k => truncatedBinomialPower p r m (wittVariables p (fun _ : ι => m + 1) K (u k)) * W k)
            (monomial a 1)), ?_, ?_⟩
  · refine Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _ ?_
    have hIndexWeightLe : indexWeight p 1 a ≤ γ := mem_weightAtMost_iff.1 hQWeight a ha
    have hIndexWeightNonneg : 0 ≤ indexWeight p 1 a := indexWeight_nonneg (fun _ => zero_le_one) a
    have hmem := mul_mem_weightAtMost
      (prod_pow_mem_weight_at_most Finset.univ (fun k => (wittVariables p (fun _ : ι => m + 1) K (u k)).coeff 0)
        (fun k => (r - m) * (slotDegree p a k - p ^ m * c))
        (fun k => (((r - m) * (slotDegree p a k - p ^ m * c) : ℕ) : ℝ) * p / (p : ℝ) ^ (m + 1))
        (fun k _ => zeroth_coeff_pow_weight_bound p m (u k) _))
      (ev_mem_scaled_weight_at_most _ (m + 1) hIndexSpec (monomial_mem_weight_at_most (p := p) a (1 : K)))
    have hsum : ∑ k, (((r - m) * (slotDegree p a k - p ^ m * c) : ℕ) : ℝ) * p / (p : ℝ) ^ (m + 1) ≤
        ((r - m : ℕ) : ℝ) * indexWeight p 1 a := by
      rw [indexWeight_eq_sum]
      simp only [Pi.one_apply, one_mul]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      have h1 : (((r - m) * (slotDegree p a k - p ^ m * c) : ℕ) : ℝ) ≤ ((r - m : ℕ) : ℝ) * slotDegree p a k := by
        exact_mod_cast Nat.mul_le_mul_left (r - m) (Nat.sub_le _ _)
      calc (((r - m) * (slotDegree p a k - p ^ m * c) : ℕ) : ℝ) * p / (p : ℝ) ^ (m + 1)
          ≤ ((r - m : ℕ) : ℝ) * slotDegree p a k * p / (p : ℝ) ^ (m + 1) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hp.le) (by positivity)
        _ = ((r - m : ℕ) : ℝ) * ((slotDegree p a k : ℝ) * p / (p : ℝ) ^ (m + 1)) := by ring
    have hr : ((r - m : ℕ) : ℝ) = r - m := Nat.cast_sub hmLeR
    have h5 : ((r : ℝ) + 1) * indexWeight p 1 a ≤ ((r : ℝ) + 1) * γ :=
        mul_le_mul_of_nonneg_left hIndexWeightLe (by positivity)
    refine mem_weightAtMost_iff.2 fun b hb => (mem_weightAtMost_iff.1 hmem b hb).trans ?_
    rw [hr] at hsum
    have hm1 : ((m + 1 : ℕ) : ℝ) = m + 1 := by push_cast; ring
    rw [hm1]
    nlinarith [hsum, h5, hIndexWeightNonneg]
  · have hmono : ∀ a : WittMultiIndex fun _ : Fin N => m + 1,
        (monomial a (Q.coeff a) : CoordPolynomial K fun _ : Fin N => m + 1) =
        Q.coeff a • monomial a 1 := fun a => by rw [smul_monomial, smul_eq_mul, mul_one]
    conv_lhs => rw [Q.as_sum, map_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [hmono, map_smul, mul_smul_comm, ev_monomial_witt_power_factor p hS hmLeR u W a, ← mul_assoc,
        ← Finset.prod_mul_distrib]
    congr 2
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [show wittFrobeniusSubstitution p (fun _ : ι => m + 1) K (X (u k)) =
        (wittVariables p (fun _ : ι => m + 1) K (u k)).coeff 0 ^ p ^ m from by
      rw [wittFrobeniusSubstitution, aeval_X, Nat.add_sub_cancel], ← pow_mul, ← pow_add]
    congr 1
    have hle := Nat.mul_le_mul_left (r - m) (support_coordinate_weight_lower_bound p k (hWeightAux k) ha)
    rw [mul_tsub, show p ^ m * ((r - m) * c) = (r - m) * (p ^ m * c) by ring, Nat.add_sub_of_le hle]

end ArithBounds.SubspaceTheorem2.AuxiliaryPolynomial
