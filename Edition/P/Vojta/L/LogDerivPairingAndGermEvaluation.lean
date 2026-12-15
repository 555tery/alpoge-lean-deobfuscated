/- Reading edition
Proves coefficient L1-norm bounds, point-evaluation compatibility on germs, K-linearity
and Lie-bracket expansion for logarithmic-derivative pairings and associated two-forms,
and germ-bound closure under algebraic operations.
-/

module
public import P.Vojta.C.CutWeightAndSizedElementBasics

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly
open Matrix Height ArithmeticCore.V.Vojta ArithmeticCore.V.AbcCriteria MvPolynomial
open ArithmeticCore.UniformSelection.PolyNorms (Small2 coeffNatAbsSum5)
open ArithmeticCore.V.AtlasAssembly.CutWeightBasics
open Fintype (card)

namespace ContactApproximationReduction

section Norm
variable {σ : Type}

theorem coeff_l1_norm_add_le (P Q : MvPolynomial σ ℤ) : coeffNatAbsSum5 (P + Q) ≤ coeffNatAbsSum5 P + coeffNatAbsSum5 Q := by
  classical
  unfold coeffNatAbsSum5
  calc ∑ m ∈ (P + Q).support, ((P + Q).coeff m).natAbs
      ≤ ∑ m ∈ P.support ∪ Q.support, ((P + Q).coeff m).natAbs :=
        Finset.sum_le_sum_of_subset_of_nonneg support_add (fun _ _ _ => Nat.zero_le _)
    _ ≤ ∑ m ∈ P.support ∪ Q.support, ((P.coeff m).natAbs + (Q.coeff m).natAbs) :=
        Finset.sum_le_sum fun m _ => by
          rw [show (P + Q).coeff m = P.coeff m + Q.coeff m by simp]; exact Int.natAbs_add_le _ _
    _ = ∑ m ∈ P.support, (P.coeff m).natAbs + ∑ m ∈ Q.support, (Q.coeff m).natAbs := by
        rw [Finset.sum_add_distrib]
        congr 1
        · exact (Finset.sum_subset (s₁ := P.support) Finset.subset_union_left
            (fun m _ hm => by simp [MvPolynomial.notMem_support_iff.mp hm])).symm
        · exact (Finset.sum_subset (s₁ := Q.support) Finset.subset_union_right
            (fun m _ hm => by simp [MvPolynomial.notMem_support_iff.mp hm])).symm

theorem coeff_l1_norm_neg (P : MvPolynomial σ ℤ) : coeffNatAbsSum5 (-P) = coeffNatAbsSum5 P := by
  simp [coeffNatAbsSum5, support_neg]

theorem coeff_l1_norm_var (i : σ) : coeffNatAbsSum5 (X i : MvPolynomial σ ℤ) = 1 := by
  classical
  simp [coeffNatAbsSum5, support_X, coeff_X]

theorem coeff_l1_norm_var_mul_var (i j : σ) : coeffNatAbsSum5 (X i * X j : MvPolynomial σ ℤ) = 1 := by
  classical
  rw [MvPolynomial.X, MvPolynomial.X, monomial_mul_monomial, mul_one]
  simp [coeffNatAbsSum5, support_monomial, coeff_monomial]

theorem coeff_l1_norm_sum_var_le {κ : Type} [Fintype κ] :
    coeffNatAbsSum5 (∑ i : κ, X i : MvPolynomial κ ℤ) ≤ card κ := by
  classical
  rw [Finset.card_univ.symm]
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => simp [coeffNatAbsSum5]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    exact (coeff_l1_norm_add_le _ _).trans (by rw [coeff_l1_norm_var]; omega)

theorem small_of_degree_le_two_and_coeff_l1_norm_le {X M a : ℕ} (hX : 2 ≤ X) (haM : a ≤ M) (P : MvPolynomial σ ℤ)
    (hd : P.totalDegree ≤ 2)
    (hn : coeffNatAbsSum5 P ≤ a + 2) : Small2 X (size M) P := by
  refine ⟨hd.trans (two_le_size5 M), hn.trans ?_⟩
  have h1 : M < 2 ^ M := Nat.lt_two_pow_self
  have h2 : 2 ^ M < 2 ^ 2 ^ M := Nat.lt_two_pow_self
  have h3 : size M < X ^ size M := Nat.lt_pow_self (by omega)
  unfold size at h3 ⊢
  omega
end Norm

section weightedSimplex
variable {𝒢 : Germ ℚ} {a X M : ℕ}

theorem locally_realizable_of_level_add_weight_le2 {M' k k' : ℕ} (h : 𝒢.Admissible4 a X M k) (ha : a ≤ M')
    (hle : M' + endpointCutWeight a k' ≤ M + endpointCutWeight a k) :
    𝒢.Admissible4 a X M' k' := by
  obtain ⟨h1, -, h3, h4⟩ := h
  exact ⟨h1, ha, h3, fun H hH hS => h4 H hH ⟨hS.1.trans (size_mono12 hle),
    hS.2.trans (Nat.pow_le_pow_right (by omega) (size_mono12 hle))⟩⟩

variable (hR : GermBasicProperties)
include hR

theorem weighted_simplex_mul3 (hs : 𝒢.s ≤ a) (haM : a ≤ M) (hX : 2 ≤ X) (ha : 1 ≤ a) {f g : 𝒢.K}
    (hf : 𝒢.weightedSimplex X M f) (hg : 𝒢.weightedSimplex X M g) : 𝒢.weightedSimplex X (M + endpointCutWeight a 1) (f * g) := by
  have h := (hR ℚ 𝒢 a X M).2.2.2.1 (Fin 2) ![f, g] (MvPolynomial.X 0 * MvPolynomial.X 1) hs haM hX
    (by simp only [Fintype.card_fin]
        exact (Nat.pow_le_pow_right (by norm_num) ha).trans' (by norm_num))
    (fun l => by fin_cases l <;> simpa) (small_of_degree_le_two_and_coeff_l1_norm_le hX haM _ ((totalDegree_mul _ _).trans (by simp))
      (by rw [coeff_l1_norm_var_mul_var]; omega))
  simpa using h

theorem weighted_simplex_sub2 (hs : 𝒢.s ≤ a) (haM : a ≤ M) (hX : 2 ≤ X) (ha : 1 ≤ a) {f g : 𝒢.K}
    (hf : 𝒢.weightedSimplex X M f) (hg : 𝒢.weightedSimplex X M g) : 𝒢.weightedSimplex X (M + endpointCutWeight a 1) (f - g) := by
  have h := (hR ℚ 𝒢 a X M).2.2.2.1 (Fin 2) ![f, g] (MvPolynomial.X 0 - MvPolynomial.X 1) hs haM hX
    (by simp only [Fintype.card_fin]
        exact (Nat.pow_le_pow_right (by norm_num) ha).trans' (by norm_num))
    (fun l => by fin_cases l <;> simpa) (small_of_degree_le_two_and_coeff_l1_norm_le hX haM _ ((totalDegree_sub _ _).trans (by simp))
      (by rw [sub_eq_add_neg]
          refine (coeff_l1_norm_add_le _ _).trans ?_
          rw [coeff_l1_norm_neg, coeff_l1_norm_var, coeff_l1_norm_var]
          omega))
  simpa using h

theorem germ_bound_sum (hs : 𝒢.s ≤ a) (haM : a ≤ M) (hX : 2 ≤ X) {κ : Type} [Fintype κ] (hκ : card κ ≤ a)
    {t : κ → 𝒢.K} (ht : ∀ i, 𝒢.weightedSimplex X M (t i)) : 𝒢.weightedSimplex X (M + endpointCutWeight a 1) (∑ i, t i) := by
  have h := (hR ℚ 𝒢 a X M).2.2.2.1 κ t (∑ i, MvPolynomial.X i) hs haM hX
    (hκ.trans Nat.lt_two_pow_self.le) ht
    (small_of_degree_le_two_and_coeff_l1_norm_le hX haM _ ((totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => by simp))
      (coeff_l1_norm_sum_var_le.trans (by omega)))
  simpa using h

theorem weighted_simplex_derivation {f : 𝒢.K} {d : Derivation ℚ 𝒢.K 𝒢.K} (hr : 𝒢.Admissible4 a X M 2) (hf : 𝒢.weightedSimplex X M f)
    (hd : ∀ i, 𝒢.weightedSimplex X M (d (𝒢.T i))) : 𝒢.weightedSimplex X (M + endpointCutWeight a 2) (d f) :=
  (hR ℚ 𝒢 a X M).2.2.2.2.2.1 f d hr hf hd

theorem weighted_simplex_inv {f : 𝒢.K} (hr : 𝒢.Admissible4 a X M 0) (hf : 𝒢.weightedSimplex X M f) : 𝒢.weightedSimplex X (M + 1) f⁻¹ :=
  ((hR ℚ 𝒢 a X M).2.2.2.2.1 f hr hf).2

theorem val_ne_zero_of_weighted_simplex {f : 𝒢.K} (hr : 𝒢.Admissible4 a X M 0) (hf : 𝒢.weightedSimplex X M f) (h : f ≠ 0) :
    𝒢.z.val f ≠ 0 :=
  ((hR ℚ 𝒢 a X M).2.2.2.2.1 f hr hf).1 h

end weightedSimplex


section Values
variable {𝒢 : Germ ℚ}

theorem val_eq_phi_of_mem8 {y : 𝒢.K} (h : y ∈ 𝒢.z.A) : 𝒢.z.val y = 𝒢.z.φ ⟨y, h⟩ := by
  simp [RationalPoint2.val, h]

theorem mem_and_val_add {y y' : 𝒢.K} (h : y ∈ 𝒢.z.A) (h' : y' ∈ 𝒢.z.A) :
    𝒢.z.val (y + y') = 𝒢.z.val y + 𝒢.z.val y' := by
  rw [val_eq_phi_of_mem8 h, val_eq_phi_of_mem8 h', val_eq_phi_of_mem8 (add_mem h h'), ← map_add]; rfl

theorem mem_and_val_mul {y y' : 𝒢.K} (h : y ∈ 𝒢.z.A) (h' : y' ∈ 𝒢.z.A) :
    𝒢.z.val (y * y') = 𝒢.z.val y * 𝒢.z.val y' := by
  rw [val_eq_phi_of_mem8 h, val_eq_phi_of_mem8 h', val_eq_phi_of_mem8 (mul_mem h h'), ← map_mul]; rfl

theorem val_sub_of_mem2 {y y' : 𝒢.K} (h : y ∈ 𝒢.z.A) (h' : y' ∈ 𝒢.z.A) :
    𝒢.z.val (y - y') = 𝒢.z.val y - 𝒢.z.val y' := by
  rw [val_eq_phi_of_mem8 h, val_eq_phi_of_mem8 h', val_eq_phi_of_mem8 (sub_mem h h'), ← map_sub]; rfl

theorem val_zero2 : 𝒢.z.val 0 = 0 := by
  rw [val_eq_phi_of_mem8 (zero_mem _), ← map_zero 𝒢.z.φ]; rfl

theorem val_one2 : 𝒢.z.val 1 = 1 := by
  rw [val_eq_phi_of_mem8 (one_mem _), ← map_one 𝒢.z.φ]; rfl

theorem sum_mem_and_val_sum6 {β : Type} (s : Finset β) {t : β → 𝒢.K} (h : ∀ j, t j ∈ 𝒢.z.A) :
    (∑ j ∈ s, t j) ∈ 𝒢.z.A ∧ 𝒢.z.val (∑ j ∈ s, t j) = ∑ j ∈ s, 𝒢.z.val (t j) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp [val_zero2]⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact ⟨add_mem (h i) ih.1, by rw [mem_and_val_add (h i) ih.1, ih.2]⟩

theorem val_inv_of_mem {y : 𝒢.K} (h : y ∈ 𝒢.z.A) (h' : y⁻¹ ∈ 𝒢.z.A) : 𝒢.z.val y⁻¹ = (𝒢.z.val y)⁻¹ := by
  by_cases hy : y = 0
  · simp [hy, val_zero2]
  · refine (eq_inv_of_mul_eq_one_right ?_)
    rw [← mem_and_val_mul h h', mul_inv_cancel₀ hy, val_one2]

theorem inv_mem_of_val_ne_zero {y : 𝒢.K} (h : y ∈ 𝒢.z.A) (hWitness : 𝒢.z.val y ≠ 0) : y⁻¹ ∈ 𝒢.z.A :=
  𝒢.isLocal y h hWitness

theorem mem_and_val_int_cast (n : ℤ) : (n : 𝒢.K) ∈ 𝒢.z.A ∧ 𝒢.z.val (n : 𝒢.K) = n := by
  refine ⟨intCast_mem _ n, ?_⟩
  rw [val_eq_phi_of_mem8 (intCast_mem _ n), show (⟨(n : 𝒢.K), intCast_mem _ n⟩ : 𝒢.z.A) = (n : 𝒢.z.A) from
    Subtype.ext (by simp), map_intCast]

theorem mem_and_val_rat_cast (q : ℚ) : (q : 𝒢.K) ∈ 𝒢.z.A ∧ 𝒢.z.val (q : 𝒢.K) = q := by
  obtain ⟨hn, hNormV⟩ := mem_and_val_int_cast (𝒢 := 𝒢) q.num
  obtain ⟨hd, hWeightEq⟩ := mem_and_val_int_cast (𝒢 := 𝒢) q.den
  have hdNonneg : 𝒢.z.val ((q.den : ℤ) : 𝒢.K) ≠ 0 := by rw [hWeightEq]; exact_mod_cast q.den_ne_zero
  have hi := inv_mem_of_val_ne_zero hd hdNonneg
  have hq : (q : 𝒢.K) = (q.num : 𝒢.K) * ((q.den : ℤ) : 𝒢.K)⁻¹ := by
    rw [Rat.cast_def, div_eq_mul_inv]; norm_cast
  rw [hq]
  refine ⟨mul_mem hn hi, ?_⟩
  rw [mem_and_val_mul hn hi, val_inv_of_mem hd hi, hNormV, hWeightEq]
  push_cast
  rw [← div_eq_mul_inv, Rat.num_div_den]

theorem mem_and_val_rat_mul (q : ℚ) {y : 𝒢.K} (h : y ∈ 𝒢.z.A) :
    (q : 𝒢.K) * y ∈ 𝒢.z.A ∧ 𝒢.z.val ((q : 𝒢.K) * y) = q * 𝒢.z.val y := by
  obtain ⟨hq, hqv⟩ := mem_and_val_rat_cast (𝒢 := 𝒢) q
  exact ⟨mul_mem hq h, by rw [mem_and_val_mul hq h, hqv]⟩

theorem sum_rat_smul_derivation_apply {β : Type} [Fintype β] (e : β → ℚ) (v : β → Derivation ℚ 𝒢.K 𝒢.K) (y : 𝒢.K) :
    (∑ j, e j • v j) y = ∑ j, (e j : 𝒢.K) * v j y := by
  rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  simp [Derivation.coeFnAddMonoidHom_apply, Derivation.smul_apply, Rat.smul_def]

theorem val_linear_combination {β : Type} [Fintype β] (e : β → ℚ) (v : β → Derivation ℚ 𝒢.K 𝒢.K) {y : 𝒢.K}
    (h : ∀ j, v j y ∈ 𝒢.z.A) :
    (∑ j, e j • v j) y ∈ 𝒢.z.A ∧ 𝒢.z.val ((∑ j, e j • v j) y) = ∑ j, e j * 𝒢.z.val (v j y) := by
  rw [sum_rat_smul_derivation_apply]
  obtain ⟨h1, h2⟩ := sum_mem_and_val_sum6 (𝒢 := 𝒢) Finset.univ fun j => (mem_and_val_rat_mul (e j) (h j)).1
  exact ⟨h1, by rw [h2]; exact Finset.sum_congr rfl fun j _ => (mem_and_val_rat_mul (e j) (h j)).2⟩

theorem val_det_of_mem {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n 𝒢.K)
    (h : ∀ i j, M i j ∈ 𝒢.z.A) :
    𝒢.z.val M.det = (M.map 𝒢.z.val).det := by
  let MeasureStatement : Matrix n n 𝒢.z.A := Matrix.of fun i j => ⟨M i j, h i j⟩
  have hM : M = 𝒢.z.A.subtype.mapMatrix MeasureStatement := by ext i j; rfl
  have hDetAux4 : M.det = 𝒢.z.A.subtype MeasureStatement.det := by rw [hM, RingHom.map_det]
  have hmem : 𝒢.z.A.subtype MeasureStatement.det ∈ 𝒢.z.A := MeasureStatement.det.2
  rw [hDetAux4, val_eq_phi_of_mem8 hmem, show (⟨𝒢.z.A.subtype MeasureStatement.det, hmem⟩ : 𝒢.z.A) = MeasureStatement.det from rfl,
    RingHom.map_det]
  congr 1
  ext i j
  simp [MeasureStatement, val_eq_phi_of_mem8 (h i j)]

end Values

section Approximation3
variable {K ι : Type} [Field K] [CharZero K] [Fintype ι]

def logDerivPairingLinearMap (f g : ι → K) : Derivation ℚ K K →ₗ[K] K where
  toFun := logDerivPairing f g
  map_add' d e := by
    simp only [logDerivPairing, Derivation.add_apply, add_div, mul_add, Finset.sum_add_distrib]
  map_smul' k d := by
    simp only [logDerivPairing, Derivation.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem rat_smul_derivation_eq_cast (q : ℚ) (d : Derivation ℚ K K) : q • d = (q : K) • d := by
  ext y; simp [Derivation.smul_apply, Rat.smul_def]

theorem log_deriv_pairing_rat_smul (f g : ι → K) (q : ℚ) (d : Derivation ℚ K K) :
    logDerivPairing f g (q • d) = (q : K) * logDerivPairing f g d := by
  rw [rat_smul_derivation_eq_cast]; exact (logDerivPairingLinearMap f g).map_smul _ _

theorem log_deriv_pairing_sum (f g : ι → K) {β : Type} (s : Finset β) (d : β → Derivation ℚ K K) :
    logDerivPairing f g (∑ j ∈ s, d j) = ∑ j ∈ s, logDerivPairing f g (d j) := map_sum (logDerivPairingLinearMap f g) d s

theorem log_deriv_pairing_neg (f g : ι → K) (d : Derivation ℚ K K) : logDerivPairing f g (-d) = -logDerivPairing f g d :=
  map_neg (logDerivPairingLinearMap f g) d

theorem log_deriv_pairing_div_const (f g : ι → K) (c : K) (d : Derivation ℚ K K) :
    logDerivPairing f (fun i => g i / c) d = c⁻¹ * logDerivPairing f g d := by
  simp only [logDerivPairing, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem log_deriv_pairing_eq_of_mem_span {κ' : Type} [Fintype κ'] (f g : ι → K) (f' g' : κ' → K) {β : Type}
    (b : β → Derivation ℚ K K) (h : ∀ x, logDerivPairing f g (b x) = logDerivPairing f' g' (b x))
    {d : Derivation ℚ K K} (hd : d ∈ Submodule.span K (Set.range b)) :
    logDerivPairing f g d = logDerivPairing f' g' d :=
  LinearMap.eqOn_span (f := logDerivPairingLinearMap f g) (g := logDerivPairingLinearMap f' g')
    (by rintro _ ⟨x, rfl⟩; exact h x) hd

end Approximation3

section Internal2
variable {𝒢 : Germ ℚ} {κ : Type} [Fintype κ]

theorem val_log_deriv_pairing (F G : κ → 𝒢.K) (d : Derivation ℚ 𝒢.K 𝒢.K) (hG : ∀ i, G i ∈ 𝒢.z.A)
    (hd : ∀ i, d (F i) ∈ 𝒢.z.A) (hF : ∀ i, F i ∈ 𝒢.z.A) (hF' : ∀ i, (F i)⁻¹ ∈ 𝒢.z.A) :
    𝒢.z.val (logDerivPairing F G d) = ∑ i, 𝒢.z.val (G i) * (𝒢.z.val (d (F i)) / 𝒢.z.val (F i)) := by
  have he : logDerivPairing F G d = ∑ i, G i * (d (F i) * (F i)⁻¹) := by simp [logDerivPairing, div_eq_mul_inv]
  have hm : ∀ i, d (F i) * (F i)⁻¹ ∈ 𝒢.z.A := fun i => mul_mem (hd i) (hF' i)
  rw [he, (sum_mem_and_val_sum6 Finset.univ fun i => mul_mem (hG i) (hm i)).2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mem_and_val_mul (hG i) (hm i), mem_and_val_mul (hd i) (hF' i), val_inv_of_mem (hF i) (hF' i), div_eq_mul_inv]

theorem mem_and_val_log_deriv_two_form (F G : κ → 𝒢.K) (v h : Derivation ℚ 𝒢.K 𝒢.K) (hValFormula2 : ∀ i, v (G i) ∈ 𝒢.z.A)
    (hHGMem : ∀ i, h (G i) ∈ 𝒢.z.A) (hVFMem : ∀ i, v (F i) ∈ 𝒢.z.A) (hHFMem : ∀ i, h (F i) ∈ 𝒢.z.A)
    (hF : ∀ i, F i ∈ 𝒢.z.A) (hF' : ∀ i, (F i)⁻¹ ∈ 𝒢.z.A) :
    logDifferentialPairing F G v h ∈ 𝒢.z.A ∧ 𝒢.z.val (logDifferentialPairing F G v h) =
      ∑ i, (𝒢.z.val (h (G i)) * (𝒢.z.val (v (F i)) / 𝒢.z.val (F i)) -
        𝒢.z.val (v (G i)) * (𝒢.z.val (h (F i)) / 𝒢.z.val (F i))) := by
  have he : logDifferentialPairing F G v h =
      ∑ i, (h (G i) * (v (F i) * (F i)⁻¹) - v (G i) * (h (F i) * (F i)⁻¹)) := by
    simp [logDifferentialPairing, div_eq_mul_inv]
  have hm : ∀ i, h (G i) * (v (F i) * (F i)⁻¹) - v (G i) * (h (F i) * (F i)⁻¹) ∈ 𝒢.z.A := fun i =>
    sub_mem (mul_mem (hHGMem i) (mul_mem (hVFMem i) (hF' i))) (mul_mem (hValFormula2 i) (mul_mem (hHFMem i) (hF' i)))
  obtain ⟨h1, h2⟩ := sum_mem_and_val_sum6 Finset.univ hm
  rw [he]
  refine ⟨h1, h2.trans (Finset.sum_congr rfl fun i _ => ?_)⟩
  rw [val_sub_of_mem2 (mul_mem (hHGMem i) (mul_mem (hVFMem i) (hF' i)))
      (mul_mem (hValFormula2 i) (mul_mem (hHFMem i) (hF' i))),
    mem_and_val_mul (hHGMem i) (mul_mem (hVFMem i) (hF' i)), mem_and_val_mul (hValFormula2 i) (mul_mem (hHFMem i) (hF' i)),
    mem_and_val_mul (hVFMem i) (hF' i), mem_and_val_mul (hHFMem i) (hF' i), val_inv_of_mem (hF i) (hF' i), div_eq_mul_inv,
    div_eq_mul_inv]

variable {a X M : ℕ} (hR : GermBasicProperties)
include hR

theorem germ_bound_log_deriv_pairing (hs : 𝒢.s ≤ a) (haM : a ≤ M) (hX : 2 ≤ X) (ha : 1 ≤ a) (hκ : card κ ≤ a)
    (hr : 𝒢.Admissible4 a X M 2) {F G : κ → 𝒢.K} (hF : ∀ i, 𝒢.weightedSimplex X M (F i)) (hG : ∀ i, 𝒢.weightedSimplex X M (G i))
    {v : Derivation ℚ 𝒢.K 𝒢.K} (hWitness : ∀ j, 𝒢.weightedSimplex X M (v (𝒢.T j))) :
    𝒢.weightedSimplex X (M + endpointCutWeight a 2 + 4 * endpointCutWeight a 1) (logDerivPairing F G v) := by
  have hr0 : 𝒢.Admissible4 a X M 0 :=
    locally_realizable_of_level_add_weight_le2 hr haM (by have := endpoint_cut_weight_mono_right3 a (show 0 ≤ 2 by omega); omega)
  have h1 : 1 ≤ endpointCutWeight a 2 := one_le_endpoint_cut_weight a 2
  have hVFMem : ∀ i, 𝒢.weightedSimplex X (M + endpointCutWeight a 2) (v (F i)) := fun i => weighted_simplex_derivation hR hr (hF i) hWitness
  have hFi : ∀ i, 𝒢.weightedSimplex X (M + endpointCutWeight a 2) (F i)⁻¹ := fun i =>
    weighted_simplex_mono (by omega) le_rfl (by omega) (weighted_simplex_inv hR hr0 (hF i))
  have ht : ∀ i, 𝒢.weightedSimplex X (M + endpointCutWeight a 2 + endpointCutWeight a 1 + endpointCutWeight a 1) (G i * (v (F i) * (F i)⁻¹)) :=
    fun i =>
    weighted_simplex_mul3 hR hs (by omega) hX ha (weighted_simplex_mono (by omega) le_rfl (by omega) (hG i))
      (weighted_simplex_mul3 hR hs (by omega) hX ha (hVFMem i) (hFi i))
  have hsum := germ_bound_sum hR hs (by omega) hX hκ ht
  have he : logDerivPairing F G v = ∑ i, G i * (v (F i) * (F i)⁻¹) := by simp [logDerivPairing, div_eq_mul_inv]
  rw [he]
  exact weighted_simplex_mono (by omega) le_rfl (by omega) hsum

theorem germ_bound_log_deriv_two_form (hs : 𝒢.s ≤ a) (haM : a ≤ M) (hX : 2 ≤ X) (ha : 1 ≤ a) (hκ : card κ ≤ a)
    (hr : 𝒢.Admissible4 a X M 2) {F G : κ → 𝒢.K} (hF : ∀ i, 𝒢.weightedSimplex X M (F i)) (hG : ∀ i, 𝒢.weightedSimplex X M (G i))
    {v h : Derivation ℚ 𝒢.K 𝒢.K} (hWitness : ∀ j, 𝒢.weightedSimplex X M (v (𝒢.T j)))
    (hh : ∀ j, 𝒢.weightedSimplex X M (h (𝒢.T j))) :
    𝒢.weightedSimplex X (M + endpointCutWeight a 2 + 4 * endpointCutWeight a 1) (logDifferentialPairing F G v h) := by
  have hr0 : 𝒢.Admissible4 a X M 0 :=
    locally_realizable_of_level_add_weight_le2 hr haM (by have := endpoint_cut_weight_mono_right3 a (show 0 ≤ 2 by omega); omega)
  have h1 : 1 ≤ endpointCutWeight a 2 := one_le_endpoint_cut_weight a 2
  have hFi : ∀ i, 𝒢.weightedSimplex X (M + endpointCutWeight a 2) (F i)⁻¹ := fun i =>
    weighted_simplex_mono (by omega) le_rfl (by omega) (weighted_simplex_inv hR hr0 (hF i))
  have hq : ∀ (d e : Derivation ℚ 𝒢.K 𝒢.K), (∀ j, 𝒢.weightedSimplex X M (d (𝒢.T j))) →
      (∀ j, 𝒢.weightedSimplex X M (e (𝒢.T j))) →
      ∀ i, 𝒢.weightedSimplex X (M + endpointCutWeight a 2 + endpointCutWeight a 1 + endpointCutWeight a 1) (d (G i) * (e (F i) * (F i)⁻¹)) :=
    fun d e hd he i => weighted_simplex_mul3 hR hs (by omega) hX ha
      (weighted_simplex_mono (by omega) le_rfl (by omega) (weighted_simplex_derivation hR hr (hG i) hd))
      (weighted_simplex_mul3 hR hs (by omega) hX ha (weighted_simplex_derivation hR hr (hF i) he) (hFi i))
  have ht := fun i => weighted_simplex_sub2 hR hs (by omega) hX ha (hq h v hh hWitness i) (hq v h hWitness hh i)
  have hsum := germ_bound_sum hR hs (by omega) hX hκ ht
  have he : logDifferentialPairing F G v h =
      ∑ i, (h (G i) * (v (F i) * (F i)⁻¹) - v (G i) * (h (F i) * (F i)⁻¹)) := by
    simp [logDifferentialPairing, div_eq_mul_inv]
  rw [he]
  exact weighted_simplex_mono (by omega) le_rfl (by omega) hsum

end Internal2

theorem lie_rat_smul_left {K : Type} [Field K] [CharZero K] (q : ℚ) (d e : Derivation ℚ K K) :
    ⁅q • d, e⁆ = q • ⁅d, e⁆ := by
  ext t
  simp only [Derivation.commutator_apply, Derivation.smul_apply, smul_sub,
    Derivation.map_smul_of_tower]

theorem lie_rat_smul_right {K : Type} [Field K] [CharZero K] (q : ℚ) (d e : Derivation ℚ K K) :
    ⁅d, q • e⁆ = q • ⁅d, e⁆ := by
  ext t
  simp only [Derivation.commutator_apply, Derivation.smul_apply, smul_sub,
    Derivation.map_smul_of_tower]

theorem log_deriv_pairing_lie_sum_block {K κ : Type} [Field K] [CharZero K] [Fintype κ] {r c : ℕ} (f g : κ → K)
    (b : (Fin r ⊕ Fin c) ⊕ Unit → Derivation ℚ K K)
    (hPairingBracketZero : ∀ a x, logDerivPairing f g ⁅b (.inl (.inl a)), b (.inl x)⁆ = 0)
    (xCoeffs otherCoeffs : Fin r → ℚ) (y y' : Fin c → ℚ) :
    logDerivPairing f g ⁅∑ x, Sum.elim xCoeffs y x • b (.inl x), ∑ x, Sum.elim otherCoeffs y' x • b (.inl x)⁆ =
      ∑ i, ∑ j, (y i : K) * ((y' j : K) * logDerivPairing f g ⁅b (.inl (.inr i)), b (.inl (.inr j))⁆) := by
  have hAnti3 : ∀ i a, logDerivPairing f g ⁅b (.inl (.inr i)), b (.inl (.inl a))⁆ = 0 := fun i a => by
    rw [← lie_skew, log_deriv_pairing_neg, hPairingBracketZero, neg_zero]
  have hBounds2 : ∀ d : Derivation ℚ K K, logDerivPairing f g ⁅d, ∑ x, Sum.elim otherCoeffs y' x • b (.inl x)⁆ =
      ∑ x, ((Sum.elim otherCoeffs y' x : ℚ) : K) * logDerivPairing f g ⁅d, b (.inl x)⁆ := fun d => by
    rw [lie_sum, log_deriv_pairing_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [lie_rat_smul_right, log_deriv_pairing_rat_smul]
  rw [sum_lie, log_deriv_pairing_sum, Fintype.sum_sum_type]
  have h1 : ∀ a, logDerivPairing f g
      ⁅Sum.elim xCoeffs y (.inl a) • b (.inl (.inl a)), ∑ x, Sum.elim otherCoeffs y' x • b (.inl x)⁆ = 0 := by
    intro a
    rw [lie_rat_smul_left, log_deriv_pairing_rat_smul, hBounds2, Finset.sum_eq_zero fun x _ => by rw [hPairingBracketZero, mul_zero],
      mul_zero]
  rw [Finset.sum_eq_zero fun a _ => h1 a, zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lie_rat_smul_left, log_deriv_pairing_rat_smul, hBounds2, Fintype.sum_sum_type,
    Finset.sum_eq_zero fun a _ => by rw [hAnti3, mul_zero], zero_add, Finset.mul_sum]
  rfl

theorem matrix_bound_antitone4 {ι κ β : Type} [Fintype κ] [Fintype β] [DecidableEq β] {x : ι → ℚ}
    {V : Matrix κ ι ℚ} {U : Matrix β ι ℚ} {G G' : ℝ} (h : DeterminantDecayBound x V U G) (hle : G' ≤ G) :
    DeterminantDecayBound x V U G' := by
  obtain ⟨o, h1, h2, h3⟩ := h
  exact ⟨o, h1, hle.trans h2, h3⟩

theorem derivation_int_mul {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K) (n : ℤ) (t : K) :
    D (n * t) = n * D t := by
  rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]

theorem mem_and_val_int_mul {𝒢 : Germ ℚ} (n : ℤ) {y : 𝒢.K} (h : y ∈ 𝒢.z.A) :
    (n : 𝒢.K) * y ∈ 𝒢.z.A ∧ 𝒢.z.val ((n : 𝒢.K) * y) = n * 𝒢.z.val y := by
  have := mem_and_val_rat_mul (𝒢 := 𝒢) (n : ℚ) h
  push_cast at this
  exact this


end ContactApproximationReduction
end ArithmeticCore.V.AtlasAssembly
