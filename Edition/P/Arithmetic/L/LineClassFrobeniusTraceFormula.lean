/- Reading edition
Constructs a line class representative dual to the selected pivot and computes its
weighted pth power pairing using coefficients of trace polynomials.
-/

module
public import P.Arithmetic.C.ChartBranchRealizationAndFrameValues
public import P.Arithmetic.L.LineClassChartData
public import P.Arithmetic.T.TraceCoefficientResidueRepresentatives
public import P.Arithmetic.F.FrobeniusResiduePairingWitnesses

@[expose] public section

noncomputable section

open coordinateData.V FunctionFields Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {s : WeightedBasisSetup} {φ k : Type} [Field k] [IsAlgClosed k]

def LineClassSelection.frobeniusTraceExponents (c : LineClassSelection s φ) (p : ℕ) (f : φ) (l : Fin (weightSpaceDimension s.σ.g 4)) {m : ℕ}
    (τ : Fin m → Fin (weightSpaceDimension s.σ.g 4)) (i : WeightedBasisIndex s.σ.g) : ExtendedBasisIndex s.σ.g → ℕ :=
  ∑ n, Pi.single (s.pivotBasisIndex (τ n)) 1 + Pi.single (.inl i) 1 + Pi.single (.inr true) (p - 1) +
    fun j => p * c.to_exp_poly f l j

theorem LineClassSelection.sum_frobeniusTraceExponents_le (c : LineClassSelection s φ) (p : ℕ) (f : φ) (l : Fin (weightSpaceDimension s.σ.g 4)) {m : ℕ}
    (τ : Fin m → Fin (weightSpaceDimension s.σ.g 4)) (i : WeightedBasisIndex s.σ.g) :
    ∑ j, c.frobeniusTraceExponents p f l τ i j ≤ m + 1 + p + p * (Fintype.card (ExtendedBasisIndex s.σ.g) * s.traceExponentCount) := by
  have hSingle : ∀ (a : ExtendedBasisIndex s.σ.g) (v : ℕ), ∑ j, (Pi.single a v : ExtendedBasisIndex s.σ.g → ℕ) j = v :=
    fun a v => by simp [Pi.single_apply]
  have hAuxStep : ∑ j, p * (c.to_exp_poly f l j : ℕ) ≤ p * (Fintype.card (ExtendedBasisIndex s.σ.g) * s.traceExponentCount) := by
    rw [← Finset.mul_sum]
    refine Nat.mul_le_mul_left _ ((Finset.sum_le_sum fun j _ => (c.to_exp_poly f l j).isLt.le).trans ?_)
    simp
  simp only [LineClassSelection.frobeniusTraceExponents, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_apply]
  rw [Finset.sum_comm]
  simp only [hSingle, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  have : p - 1 ≤ p := Nat.sub_le p 1
  linarith

private theorem prod_pow_single2 {ι M : Type} [Fintype ι] [DecidableEq ι] [CommMonoid M] (u : ι → M) (a : ι)
    (n : ℕ) : ∏ j, u j ^ (Pi.single a n : ι → ℕ) j = u a ^ n := by
  simp [Pi.single_apply, pow_ite]

omit [IsAlgClosed k] in
private theorem trace_mul_const_eq_aeval_smul {K : Type} [Field K] [Algebra k K] {T w : K} {Q : k[X]}
    (hQ : Algebra.trace k⟮T⟯ K w = aeval (AdjoinSimple.gen k T) Q) (a : k) :
    Algebra.trace k⟮T⟯ K (algebraMap k K a * w) = aeval (AdjoinSimple.gen k T) (a • Q) := by
  rw [← Algebra.smul_def, LinearMap.map_smul_of_tower, hQ, map_smul]

namespace LineClassChart

variable (t : LineClassChart s φ k) (c : LineClassSelection s φ) (C : RectangleRealization t.base.core)

abbrev fourCanonicalBasisValue (a : Fin (weightSpaceDimension s.σ.g 4)) : C.K :=
  t.base.basisValue C ⟨PluricanonicalIndex.four2 s.σ.g s.σ.two_le, a⟩

def lineClassRepresentative (f : φ) : Place2 k C.K → C.K :=
  ∑ l, (t.base.invU * t.base.scale33 ^ (8 * c.ε f) * t.M f l) •
    traceCoeffRepresentative k C.ξ 4 (t.base.lineParameter2 C (c.line f l))
      (t.base.lineDenominatorValue C (c.line f l) ^ 4 *
        ∏ j, t.base.extendedFrameValues C (t.classes.scale f) (c.line f l) j ^ (c.to_exp_poly f l j : ℕ)) (c.index f l)

variable {t c} (h : t.Valid2 c)
include h

omit [IsAlgClosed k] in
private theorem Valid2.qInv_ne_zero : t.base.scale33 ≠ 0 :=
  right_ne_zero_of_mul_eq_one h.base.mulInvQ

omit [IsAlgClosed k] in
private theorem Valid2.q_pow_mul_qInv_pow (n : ℕ) : t.base.q ^ n * t.base.scale33 ^ n = 1 := by
  rw [← mul_pow, h.base.mulInvQ, one_pow]

omit [IsAlgClosed k] in
private theorem Valid2.pivot_scale_ne_zero (f : φ) (a : Fin (weightSpaceDimension s.σ.g 4)) :
    t.classes.scale f (s.pivotBasisIndex a) ≠ 0 := fun h0 =>
  pow_ne_zero (8 * c.ε f) h.qInv_ne_zero (by rw [← h.thetaMulScale f a, h0, mul_zero])

private theorem Valid2.basis_pairing_eq_scaled_trace_coeff (f : φ) (l a : Fin (weightSpaceDimension s.σ.g 4)) :
    residueSum k C.ξ (t.fourCanonicalBasisValue C a • traceCoeffRepresentative k C.ξ 4 (t.base.lineParameter2 C (c.line f l))
      (t.base.lineDenominatorValue C (c.line f l) ^ 4 *
        ∏ j, t.base.extendedFrameValues C (t.classes.scale f) (c.line f l) j ^ (c.to_exp_poly f l j : ℕ)) (c.index f l)) =
      (t.classes.scale f (s.pivotBasisIndex a))⁻¹ *
        ((t.classes.table f (c.line f l)).τ (c.hIntIndicator f l a)).coeff (c.index f l) := by
  set η := c.line f l
  set sc := t.classes.scale f
  set u := t.base.extendedFrameValues C sc η
  set T := t.base.lineParameter2 C η
  set μ := t.base.lineDenominatorValue C η
  have hx := t.base.base_parameter_separating C
  have hT : IsSeparatingElement k T := h.base.line_coordinate_separating C η
  have hD : derivativeWrt k C.ξ T ≠ 0 := (isSeparating_iff_derivative_ne_zero hx).1 hT
  have hFourK := h.pivot_scale_ne_zero f a
  have hu : u (s.pivotBasisIndex a) * derivativeWrt k C.ξ T ^ 4 =
      algebraMap k C.K (sc (s.pivotBasisIndex a)) * t.fourCanonicalBasisValue C a * μ ^ 4 :=
    h.base.extendedFrameValues_basis_identity C sc η _
  have hH : Algebra.trace k⟮T⟯ C.K (∏ j, u j ^ (c.hIntIndicator f l a j : ℕ)) =
      aeval (AdjoinSimple.gen k T) ((t.classes.table f η).τ (c.hIntIndicator f l a)) :=
    (h.base.grade_exposed_of_table_compatible C (h.classes f η (c.line_family_mem_cone f l))).trace (c.hIntIndicator f l a)
  have hProdBound : ∏ j, u j ^ (c.hIntIndicator f l a j : ℕ) = u (s.pivotBasisIndex a) * ∏ j, u j ^ (c.to_exp_poly f l j : ℕ) := by
    simp_rw [c.indicator_eq2, pow_add, Finset.prod_mul_distrib, pow_ite, pow_one, pow_zero, Finset.prod_ite_eq',
      Finset.mem_univ, ite_true, mul_comm]
  have he : t.fourCanonicalBasisValue C a / derivativeWrt k C.ξ T ^ 4 * (μ ^ 4 * ∏ j, u j ^ (c.to_exp_poly f l j : ℕ)) =
      algebraMap k C.K (sc (s.pivotBasisIndex a))⁻¹ * ∏ j, u j ^ (c.hIntIndicator f l a j : ℕ) := by
    rw [hProdBound, map_inv₀]
    have hSwapAux : algebraMap k C.K (sc (s.pivotBasisIndex a)) ≠ 0 := (_root_.map_ne_zero _).2 hFourK
    field_simp
    linear_combination (-(∏ j, u j ^ (c.to_exp_poly f l j : ℕ))) * hu
  rw [pairing_eq_trace_coeff hx hT (h' := t.fourCanonicalBasisValue C a / derivativeWrt k C.ξ T ^ 4)
    (div_mul_cancel₀ _ (pow_ne_zero _ hD)).symm (by rw [he]; exact trace_mul_const_eq_aeval_smul hH _),
    coeff_smul, smul_eq_mul]

theorem Valid2.representative_dual_to_pivot (f : φ) :
    RepresentsResiduePairings k C.ξ (t.fourCanonicalBasisValue C) (fun a => if a = c.pivot then 1 else 0) (t.lineClassRepresentative c C f) := by
  have hx := t.base.base_parameter_separating C
  refine ⟨Submodule.sum_mem _ fun l _ => adeles_smul_mem (trace_coeff_representative_mem _ _ _ _ _) _, fun a => ?_⟩
  rw [LineClassChart.lineClassRepresentative, residue_pairing_sum_smul hx (fun l => trace_coeff_representative_mem _ _ _ _ _)]
  simp_rw [h.basis_pairing_eq_scaled_trace_coeff C f]
  have hFourK := h.pivot_scale_ne_zero f a
  have e : ∀ l, t.base.invU * t.base.scale33 ^ (8 * c.ε f) * t.M f l *
      ((t.classes.scale f (s.pivotBasisIndex a))⁻¹ *
        ((t.classes.table f (c.line f l)).τ (c.hIntIndicator f l a)).coeff (c.index f l)) =
      t.base.invU * t.base.scale33 ^ (8 * c.ε f) * (t.classes.scale f (s.pivotBasisIndex a))⁻¹ *
        (t.M f l * ((t.classes.table f (c.line f l)).τ (c.hIntIndicator f l a)).coeff (c.index f l)) := fun l => by ring
  simp_rw [e]
  rw [← Finset.mul_sum, h.dual f a]
  split_ifs
  · calc _ = (t.base.U * t.base.invU) * (t.base.q ^ (8 * c.ε f) * t.base.scale33 ^ (8 * c.ε f)) *
          (t.classes.scale f (s.pivotBasisIndex a) * (t.classes.scale f (s.pivotBasisIndex a))⁻¹) := by ring
      _ = 1 := by rw [h.base.mulInvU, h.q_pow_mul_qInv_pow, mul_inv_cancel₀ hFourK, one_mul, one_mul]
  · rw [mul_zero]

private theorem Valid2.frobenius_pairing_single_term {p : ℕ} [Fact p.Prime] [CharP k p] (f : φ)
    (l : Fin (weightSpaceDimension s.σ.g 4)) {m : ℕ} (τ : Fin m → Fin (weightSpaceDimension s.σ.g 4)) (i : WeightedBasisIndex s.σ.g)
    (hi : 6 ≤ i.1.1) (hi' : i.1.1 ≤ 9) (hm : 4 * m + i.1.1 + p = p * 4 + 1) {Q : k[X]}
    (hQ : Algebra.trace k⟮t.base.lineParameter2 C (c.line f l)⟯ C.K
        (∏ j, t.base.extendedFrameValues C (t.classes.scale f) (c.line f l) j ^ c.frobeniusTraceExponents p f l τ i j) =
      aeval (AdjoinSimple.gen k (t.base.lineParameter2 C (c.line f l))) Q) :
    residueSum k C.ξ (((∏ n, t.fourCanonicalBasisValue C (τ n)) * t.base.basisValue C i) •
        traceCoeffRepresentative k C.ξ 4 (t.base.lineParameter2 C (c.line f l))
          (t.base.lineDenominatorValue C (c.line f l) ^ 4 *
            ∏ j, t.base.extendedFrameValues C (t.classes.scale f) (c.line f l) j ^ (c.to_exp_poly f l j : ℕ)) (c.index f l) ^ p) =
      (∏ n, t.θ f (τ n)) * ((t.base.q ^ (8 * c.ε f)) ^ m * t.base.q ^ (c.A * c.ε f)) *
        Q.coeff (p * (c.index f l + 1) - 1) := by
  set η := c.line f l
  set sc := t.classes.scale f
  set u := t.base.extendedFrameValues C sc η
  set T := t.base.lineParameter2 C η
  set μ := t.base.lineDenominatorValue C η
  set E := ∏ j, u j ^ (c.to_exp_poly f l j : ℕ)
  set a := algebraMap k C.K
  have hx := t.base.base_parameter_separating C
  have hT : IsSeparatingElement k T := h.base.line_coordinate_separating C η
  have hD : derivativeWrt k C.ξ T ≠ 0 := (isSeparating_iff_derivative_ne_zero hx).1 hT
  have hμ0 : μ ≠ 0 := h.base.line_denominator_value_ne_zero C η
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hExpNeg : ∀ b, t.fourCanonicalBasisValue C b * μ ^ 4 =
      a (t.θ f b * t.base.q ^ (8 * c.ε f)) * u (s.pivotBasisIndex b) * derivativeWrt k C.ξ T ^ 4 := by
    intro b
    have hb : u (s.pivotBasisIndex b) * derivativeWrt k C.ξ T ^ 4 = a (sc (s.pivotBasisIndex b)) * t.fourCanonicalBasisValue C b * μ ^ 4 :=
      h.base.extendedFrameValues_basis_identity C sc η _
    have key : t.θ f b * t.base.q ^ (8 * c.ε f) * sc (s.pivotBasisIndex b) = 1 := by
      have h2 : t.θ f b * sc (s.pivotBasisIndex b) = t.base.scale33 ^ (8 * c.ε f) := h.thetaMulScale f b
      rw [mul_right_comm, h2, mul_comm, h.q_pow_mul_qInv_pow]
    calc t.fourCanonicalBasisValue C b * μ ^ 4 =
          a (t.θ f b * t.base.q ^ (8 * c.ε f) * sc (s.pivotBasisIndex b)) * t.fourCanonicalBasisValue C b * μ ^ 4 := by
          rw [key, map_one, one_mul]
      _ = a (t.θ f b * t.base.q ^ (8 * c.ε f)) * (a (sc (s.pivotBasisIndex b)) * t.fourCanonicalBasisValue C b * μ ^ 4) := by
          rw [map_mul]; ring
      _ = _ := by rw [← hb]; ring
  have haux : t.base.basisValue C i * μ ^ i.1.1 =
      a (t.base.q ^ (c.A * c.ε f)) * u (.inl i) * derivativeWrt k C.ξ T ^ i.1.1 := by
    have hb : u (.inl i) * derivativeWrt k C.ξ T ^ i.1.1 = a (sc (.inl i)) * t.base.basisValue C i * μ ^ i.1.1 :=
      h.base.extendedFrameValues_basis_identity C sc η i
    have key : t.base.q ^ (c.A * c.ε f) * sc (.inl i) = 1 := by
      have h2 : sc (.inl i) = t.base.scale33 ^ (c.A * c.ε f) := h.weightRange f i hi hi'
      rw [h2, h.q_pow_mul_qInv_pow]
    calc t.base.basisValue C i * μ ^ i.1.1 =
          a (t.base.q ^ (c.A * c.ε f) * sc (.inl i)) * t.base.basisValue C i * μ ^ i.1.1 := by
          rw [key, map_one, one_mul]
      _ = a (t.base.q ^ (c.A * c.ε f)) * (a (sc (.inl i)) * t.base.basisValue C i * μ ^ i.1.1) := by
          rw [map_mul]; ring
      _ = _ := by rw [← hb]; ring
  have hProdBound : (∏ n, t.fourCanonicalBasisValue C (τ n)) * μ ^ (4 * m) =
      a ((∏ n, t.θ f (τ n)) * (t.base.q ^ (8 * c.ε f)) ^ m) * (∏ n, u (s.pivotBasisIndex (τ n))) *
        derivativeWrt k C.ξ T ^ (4 * m) := by
    have e : ∀ z : C.K, z ^ (4 * m) = ∏ _n : Fin m, z ^ 4 := fun z => by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
    have eq : (t.base.q ^ (8 * c.ε f)) ^ m = ∏ _n : Fin m, t.base.q ^ (8 * c.ε f) := by simp
    rw [e, e, eq, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, map_prod, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun n _ => by rw [hExpNeg, map_mul]
  have hmAux : u (.inr true) = μ := by
    have h1 : u (.inr true) = a (sc (.inr true)) * μ := t.base.extendedFrameValues_inr_true C sc η
    have h2 : sc (.inr true) = 1 := h.scaleInrTrue f
    rw [h1, h2, map_one, one_mul]
  have hW : ∏ j, u j ^ c.frobeniusTraceExponents p f l τ i j =
      (∏ n, u (s.pivotBasisIndex (τ n))) * u (.inl i) * μ ^ (p - 1) * E ^ p := by
    simp only [LineClassSelection.frobeniusTraceExponents, Pi.add_apply, pow_add, Finset.prod_mul_distrib, Finset.sum_apply]
    simp_rw [← Finset.prod_pow_eq_pow_sum]
    rw [Finset.prod_comm]
    simp_rw [prod_pow_single2, pow_one, hmAux, pow_mul', Finset.prod_pow]
    rfl
  have hMainBound : (∏ n, t.fourCanonicalBasisValue C (τ n)) * t.base.basisValue C i * (μ ^ 4 * E) ^ p =
      a ((∏ n, t.θ f (τ n)) * (t.base.q ^ (8 * c.ε f)) ^ m) * a (t.base.q ^ (c.A * c.ε f)) *
        (∏ j, u j ^ c.frobeniusTraceExponents p f l τ i j) * derivativeWrt k C.ξ T ^ (4 * m + i.1.1) := by
    apply mul_right_cancel₀ (pow_ne_zero (4 * m + i.1.1) hμ0)
    have hμp : (μ ^ 4) ^ p = μ ^ (p - 1) * μ ^ (4 * m + i.1.1) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    have hBezout3 : ∀ z : C.K, z ^ (4 * m + i.1.1) = z ^ (4 * m) * z ^ i.1.1 := fun z => pow_add _ _ _
    rw [hW, mul_pow, hμp, hBezout3 μ, hBezout3 (derivativeWrt k C.ξ T)]
    linear_combination (μ ^ (p - 1) * E ^ p * μ ^ (4 * m) * μ ^ i.1.1 * t.base.basisValue C i * μ ^ i.1.1) *
        hProdBound +
      (μ ^ (p - 1) * E ^ p * μ ^ (4 * m) * μ ^ i.1.1 * a ((∏ n, t.θ f (τ n)) * (t.base.q ^ (8 * c.ε f)) ^ m) *
        (∏ n, u (s.pivotBasisIndex (τ n))) * derivativeWrt k C.ξ T ^ (4 * m)) * haux
  have hQ' : Algebra.trace k⟮T⟯ C.K ((∏ n, t.fourCanonicalBasisValue C (τ n)) * t.base.basisValue C i /
      derivativeWrt k C.ξ T ^ (4 * m + i.1.1) * (μ ^ 4 * E) ^ p) =
      aeval (AdjoinSimple.gen k T)
        (((∏ n, t.θ f (τ n)) * (t.base.q ^ (8 * c.ε f)) ^ m * t.base.q ^ (c.A * c.ε f)) • Q) := by
    rw [div_mul_eq_mul_div, hMainBound, mul_div_cancel_right₀ _ (pow_ne_zero _ hD), ← map_mul]
    exact trace_mul_const_eq_aeval_smul hQ _
  rw [pth_power_pairing_eq_trace_coeff p hx hT hm (div_mul_cancel₀ _ (pow_ne_zero _ hD)).symm hQ', coeff_smul,
    smul_eq_mul]
  ring

theorem Valid2.frobenius_pairing_eq_trace_sum {p : ℕ} [Fact p.Prime] [CharP k p] (f : φ) {m r : ℕ}
    (τ : Fin m → Fin (weightSpaceDimension s.σ.g 4)) (i : WeightedBasisIndex s.σ.g) (hi : 6 ≤ i.1.1) (hi' : i.1.1 ≤ 9)
    (hm : 4 * m + i.1.1 + p = p * 4 + 1) (hr : 8 * p = 8 * m + c.A + p + r)
    {Q : Fin (weightSpaceDimension s.σ.g 4) → k[X]}
    (hQ : ∀ l, Algebra.trace k⟮t.base.lineParameter2 C (c.line f l)⟯ C.K
        (∏ j, t.base.extendedFrameValues C (t.classes.scale f) (c.line f l) j ^ c.frobeniusTraceExponents p f l τ i j) =
      aeval (AdjoinSimple.gen k (t.base.lineParameter2 C (c.line f l))) (Q l)) :
    residueSum k C.ξ (((∏ n, t.fourCanonicalBasisValue C (τ n)) * t.base.basisValue C i) • t.lineClassRepresentative c C f ^ p) =
      t.convolveMatrix c f ^ p * ((t.base.scale33 ^ c.ε f) ^ r * (∏ n, t.θ f (τ n)) *
        ∑ l, t.M f l ^ p * (Q l).coeff (p * (c.index f l + 1) - 1)) := by
  have hx := t.base.base_parameter_separating C
  have key : (t.base.scale33 ^ (8 * c.ε f)) ^ p * ((t.base.q ^ (8 * c.ε f)) ^ m * t.base.q ^ (c.A * c.ε f)) =
      (t.base.scale33 ^ c.ε f) ^ p * (t.base.scale33 ^ c.ε f) ^ r := by
    have e1 : (t.base.scale33 ^ (8 * c.ε f)) ^ p =
        t.base.scale33 ^ (c.ε f * (8 * m + c.A)) * ((t.base.scale33 ^ c.ε f) ^ p * (t.base.scale33 ^ c.ε f) ^ r) := by
      rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
      congr 1
      calc 8 * c.ε f * p = c.ε f * (8 * p) := by ring
        _ = _ := by rw [hr]; ring
    have e2 : (t.base.q ^ (8 * c.ε f)) ^ m * t.base.q ^ (c.A * c.ε f) = t.base.q ^ (c.ε f * (8 * m + c.A)) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      ring
    rw [e1, e2]
    linear_combination ((t.base.scale33 ^ c.ε f) ^ p * (t.base.scale33 ^ c.ε f) ^ r) *
      h.q_pow_mul_qInv_pow (c.ε f * (8 * m + c.A))
  rw [LineClassChart.lineClassRepresentative, residue_pairing_sum_smul_pow p hx (fun l => trace_coeff_representative_mem _ _ _ _ _), LineClassChart.convolveMatrix,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [h.frobenius_pairing_single_term C f l τ i hi hi' hm (hQ l)]
  linear_combination (t.base.invU ^ p * t.M f l ^ p * (∏ n, t.θ f (τ n)) *
    (Q l).coeff (p * (c.index f l + 1) - 1)) * key

end LineClassChart

end ArithmeticCore.FrobeniusProjectiveFiltration
