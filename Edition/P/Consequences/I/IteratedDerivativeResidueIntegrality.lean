/- Reading edition
Proves that iterated derivations of curve basis functions stay regular at a place with
nonarchimedean residue absolute value at most one when multiplication table polynomials
and discriminant values are integral.
-/

module
public import P.Consequences.C.CurvePointIntegralityReductions
public import P.Consequences.T.TraceDualBasisDerivationFormulas

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open NumberField Module Polynomial ArithmeticCore.V ArithmeticCore.V.Vojta StatementData

namespace DerivResidueIntegrality

section Ring
variable {F : Type} [Field F] (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w)

private def unitBallSubring4 : Subring F where
  carrier := {a | w a ≤ 1}
  mul_mem' {a b} ha hb := by
    change w (a * b) ≤ 1
    change w a ≤ 1 at ha
    change w b ≤ 1 at hb
    rw [map_mul]
    nlinarith [w.nonneg a, w.nonneg b]
  one_mem' := by simp
  add_mem' {a b} ha hb := (hw a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa [AbsoluteValue.map_neg] using ha

private def integralPolySubring : Subring F[X] := (mapRingHom (unitBallSubring4 w hw).subtype).range

private lemma mem_integralPolySubring_iff {p : F[X]} : p ∈ integralPolySubring w hw ↔ ∀ n, w (p.coeff n) ≤ 1 := by
  rw [integralPolySubring, mem_map_range, Subring.range_subtype]
  rfl

private lemma derivative_mem_integralPolySubring {p : F[X]} (hp : p ∈ integralPolySubring w hw) : derivative p ∈
    integralPolySubring w hw := by
  rw [mem_integralPolySubring_iff] at *
  intro n
  rw [coeff_derivative]
  exact (unitBallSubring4 w hw).mul_mem (hp _)
    ((unitBallSubring4 w hw).add_mem (natCast_mem (unitBallSubring4 w hw) n) (unitBallSubring4 w hw).one_mem)

private lemma constant_mem_of_le_one {a : F} (ha : w a ≤ 1) : C a ∈ integralPolySubring w hw := by
  rw [mem_integralPolySubring_iff]
  intro n
  rw [coeff_C]
  split_ifs
  · exact ha
  · simp

private lemma eval_le_one_of_mem {p : F[X]} (hp : p ∈ integralPolySubring w hw) {c : F} (hc : w c ≤ 1) :
    w (p.eval c) ≤ 1 := by
  obtain ⟨p', rfl⟩ := hp
  have e : (mapRingHom (unitBallSubring4 w hw).subtype p').eval c =
      (unitBallSubring4 w hw).subtype (p'.eval ⟨c, hc⟩) := by
    rw [coe_mapRingHom, eval_map, ← eval₂_hom]
    rfl
  rw [e]
  exact (p'.eval ⟨c, hc⟩).2

private lemma det_and_adjugate_mem_integralPoly {n : ℕ} (M : Matrix (Fin n) (Fin n) F[X])
    (hM : ∀ i j, M i j ∈ integralPolySubring w hw) :
    M.det ∈ integralPolySubring w hw ∧ ∀ i j, M.adjugate i j ∈ integralPolySubring w hw := by
  choose M' hM' using hM
  have e : M = (mapRingHom (unitBallSubring4 w hw).subtype).mapMatrix (Matrix.of M') := by
    ext i j : 1
    exact (hM' i j).symm
  refine ⟨⟨(Matrix.of M').det, ?_⟩, fun i j => ⟨(Matrix.of M').adjugate i j, ?_⟩⟩
  · rw [RingHom.map_det, ← e]
  · rw [e, ← RingHom.map_adjugate]
    rfl

variable (m : ℕ) (T : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → F[X])

private lemma dual_deriv_poly_mem_integralPoly (hT : ∀ l l' a, T l l' a ∈ integralPolySubring w hw)
    (hm : w ((m + 1 : F))⁻¹ ≤ 1) (l : Fin (m + 1)) (k : ℕ) (a : Fin (m + 1)) :
    dualDerivPolyCoeff m T l k a ∈ integralPolySubring w hw := by
  have hC := constant_mem_of_le_one w hw hm
  obtain ⟨hDetAux4, hadj⟩ := det_and_adjugate_mem_integralPoly w hw (traceTableMatrix m T) fun i j => hT i j 0
  have hDual : ∀ l a, dualBasisPolyMatrix m T l a ∈ integralPolySubring w hw := fun l a => by
    simp only [dualBasisPolyMatrix, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul]
    exact (integralPolySubring w hw).mul_mem hC (hadj _ _)
  have hderiv : ∀ l a, basisDerivPolyMatrix m T l a ∈ integralPolySubring w hw := fun l a => by
    simp only [basisDerivPolyMatrix, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.of_apply]
    refine (integralPolySubring w hw).mul_mem hC (Subring.sum_mem _ fun j _ => (integralPolySubring w hw).mul_mem
      (Subring.sum_mem _ fun b _ => Subring.sum_mem _ fun c _ =>
        (integralPolySubring w hw).mul_mem (derivative_mem_integralPolySubring w hw (hT _ _ _)) (hT _ _ _)) (hadj _ _))
  induction k generalizing a with
  | zero => exact hDual l a
  | succ k ih =>
    simp only [dualDerivPolyCoeff]
    refine (integralPolySubring w hw).add_mem ((integralPolySubring w hw).sub_mem
      ((integralPolySubring w hw).mul_mem (derivative_mem_integralPolySubring w hw (ih a)) hDetAux4)
      ((integralPolySubring w hw).mul_mem ((integralPolySubring w hw).mul_mem (natCast_mem (integralPolySubring w hw) _) (ih a))
        (derivative_mem_integralPolySubring w hw hDetAux4)))
      (Subring.sum_mem _ fun b _ => (integralPolySubring w hw).mul_mem (ih b) (hderiv b a))

end Ring


section Values
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private theorem value_add_mul_algebra_map (hV : PlaceResidueProperties) (O : points2 F K) :
    (∀ x ∈ O.1, ∀ y ∈ O.1, residueValue O (x + y) = residueValue O x + residueValue O y) ∧
    (∀ x ∈ O.1, ∀ y ∈ O.1, residueValue O (x * y) = residueValue O x * residueValue O y) ∧
    ∀ c : F, residueValue O (algebraMap F K c) = c := by
  obtain ⟨φ, hφ, hc, -⟩ := (hV F K).1 O
  refine ⟨fun x hx y hy => ?_, fun x hx y hy => ?_, hc⟩
  · rw [← hφ ⟨x + y, add_mem hx hy⟩, ← hφ ⟨x, hx⟩, ← hφ ⟨y, hy⟩, ← map_add]
    rfl
  · rw [← hφ ⟨x * y, mul_mem hx hy⟩, ← hφ ⟨x, hx⟩, ← hφ ⟨y, hy⟩, ← map_mul]
    rfl

variable (w : AbsoluteValue F ℝ) (𝓑 : IntegralBasisData F K) (O : points2 F K)

private def AllDerivsIntegral (f : K) : Prop := ∀ n : ℕ, 𝓑.D^[n] f ∈ O.1 ∧ w (residueValue O (𝓑.D^[n] f)) ≤ 1

variable {w 𝓑 O}

omit [NumberField F] in
private lemma AllDerivsIntegral.deriv3 {f : K} (hf : AllDerivsIntegral w 𝓑 O f) : AllDerivsIntegral w 𝓑 O (𝓑.D f) := fun n => by
  rw [← Function.iterate_succ_apply]
  exact hf (n + 1)

omit [NumberField F] in
private lemma AllDerivsIntegral.of_deriv {f : K} (hf : f ∈ O.1) (hWitness : w (residueValue O f) ≤ 1)
    (hd : AllDerivsIntegral w 𝓑 O (𝓑.D f)) : AllDerivsIntegral w 𝓑 O f
  | 0 => ⟨hf, hWitness⟩
  | n + 1 => by
    rw [Function.iterate_succ_apply]
    exact hd n

private lemma AllDerivsIntegral.const (hV : PlaceResidueProperties) {c : F} (hc : w c ≤ 1) :
    AllDerivsIntegral w 𝓑 O (algebraMap F K c) := by
  refine AllDerivsIntegral.of_deriv (O.2.1 c) (by rwa [(value_add_mul_algebra_map hV O).2.2]) fun n => ?_
  rw [Derivation.map_algebraMap, iterate_map_zero]
  refine ⟨O.1.zero_mem, ?_⟩
  rw [← (algebraMap F K).map_zero, (value_add_mul_algebra_map hV O).2.2, map_zero]
  exact zero_le_one

private lemma AllDerivsIntegral.add (hV : PlaceResidueProperties) (hw : IsNonarchimedean w) {f g : K}
    (hf : AllDerivsIntegral w 𝓑 O f) (hg : AllDerivsIntegral w 𝓑 O g) : AllDerivsIntegral w 𝓑 O (f + g) := fun n => by
  rw [iterate_map_add]
  refine ⟨add_mem (hf n).1 (hg n).1, ?_⟩
  rw [(value_add_mul_algebra_map hV O).1 _ (hf n).1 _ (hg n).1]
  exact (hw _ _).trans (max_le (hf n).2 (hg n).2)

private lemma AllDerivsIntegral.mul (hV : PlaceResidueProperties) (hw : IsNonarchimedean w) {f g : K}
    (hf : AllDerivsIntegral w 𝓑 O f) (hg : AllDerivsIntegral w 𝓑 O g) : AllDerivsIntegral w 𝓑 O (f * g) := by
  intro n
  induction n generalizing f g with
  | zero =>
    have hfNeZero2 : f ∈ O.1 ∧ w (residueValue O f) ≤ 1 := hf 0
    have hg0 : g ∈ O.1 ∧ w (residueValue O g) ≤ 1 := hg 0
    refine ⟨mul_mem hfNeZero2.1 hg0.1, ?_⟩
    change w (residueValue O (f * g)) ≤ 1
    rw [(value_add_mul_algebra_map hV O).2.1 _ hfNeZero2.1 _ hg0.1, map_mul]
    nlinarith [hfNeZero2.2, hg0.2, w.nonneg (residueValue O f), w.nonneg (residueValue O g)]
  | succ n ih =>
    rw [Function.iterate_succ_apply, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have h1 := ih hf hg.deriv3
    have h2 := ih hg hf.deriv3
    rw [iterate_map_add]
    refine ⟨add_mem h1.1 h2.1, ?_⟩
    rw [(value_add_mul_algebra_map hV O).1 _ h1.1 _ h2.1]
    exact (hw _ _).trans (max_le h1.2 h2.2)

private lemma AllDerivsIntegral.pow (hV : PlaceResidueProperties) (hw : IsNonarchimedean w) {f : K}
    (hf : AllDerivsIntegral w 𝓑 O f) (k : ℕ) : AllDerivsIntegral w 𝓑 O (f ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero, ← (algebraMap F K).map_one]
    exact AllDerivsIntegral.const hV (by simp)
  | succ k ih => rw [pow_succ]; exact ih.mul hV hw hf

end Values

section Dual
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private theorem aeval_mem_and_value_eq_eval2 (hV : PlaceResidueProperties) (O : points2 F K) {t : K} (ht : t ∈ O.1) (p : F[X]) :
    aeval t p ∈ O.1 ∧ residueValue O (aeval t p) = p.eval (residueValue O t) := by
  obtain ⟨hAddRelation, hmul, hc⟩ := value_add_mul_algebra_map hV O
  have hPowBound8 : ∀ n : ℕ, t ^ n ∈ O.1 ∧ residueValue O (t ^ n) = residueValue O t ^ n := by
    intro n
    induction n with
    | zero => exact ⟨by rw [pow_zero]; exact O.1.one_mem, by simpa using hc 1⟩
    | succ n ih =>
      refine ⟨by rw [pow_succ]; exact mul_mem ih.1 ht, ?_⟩
      rw [pow_succ, hmul _ ih.1 _ ht, ih.2, pow_succ]
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    refine ⟨by rw [map_add]; exact add_mem hp.1 hq.1, ?_⟩
    rw [map_add, hAddRelation _ hp.1 _ hq.1, hp.2, hq.2, eval_add]
  | monomial n a =>
    have ha : algebraMap F K a ∈ O.1 := O.2.1 a
    rw [aeval_monomial, eval_monomial]
    exact ⟨mul_mem ha (hPowBound8 n).1, by rw [hmul _ ha _ (hPowBound8 n).1, hc, (hPowBound8 n).2]⟩

private theorem sum_mem_and_value_sum2 (hV : PlaceResidueProperties) (O : points2 F K) {ι : Type} (s : Finset ι) (f : ι → K)
    (hf : ∀ i, f i ∈ O.1) :
    (∑ i ∈ s, f i) ∈ O.1 ∧ residueValue O (∑ i ∈ s, f i) = ∑ i ∈ s, residueValue O (f i) := by
  classical
  obtain ⟨hAddRelation, -, hc⟩ := value_add_mul_algebra_map hV O
  induction s using Finset.induction_on with
  | empty => exact ⟨by rw [Finset.sum_empty]; exact O.1.zero_mem, by simpa using hc 0⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨add_mem (hf a) ih.1, by rw [hAddRelation _ (hf a) _ ih.1, ih.2]⟩

private theorem value_iterate_derivation_dual (hV : PlaceResidueProperties) (𝓑 : IntegralBasisData F K) (O : points2 F K)
    (hD : ∀ f ∈ O.1, 𝓑.D f ∈ O.1) (ht : 𝓑.t ∈ O.1) (hω : ∀ a, 𝓑.ω a ∈ O.1)
    (hDual : ∀ a, 𝓑.dual a ∈ O.1)
    (hΔ : (traceTableDet 𝓑.m 𝓑.table).eval (residueValue O 𝓑.t) ≠ 0) (l : Fin (𝓑.m + 1)) (k : ℕ) :
    residueValue O (𝓑.D^[k] (𝓑.dual l)) =
      (∑ a, (dualDerivPolyCoeff 𝓑.m 𝓑.table l k a).eval (residueValue O 𝓑.t) * residueValue O (𝓑.ω a)) /
        (traceTableDet 𝓑.m 𝓑.table).eval (residueValue O 𝓑.t) ^ (k + 1) := by
  obtain ⟨-, hmul, -⟩ := value_add_mul_algebra_map hV O
  have hIterate : ∀ j, 𝓑.D^[j] (𝓑.dual l) ∈ O.1 := by
    intro j
    induction j with
    | zero => exact hDual l
    | succ j ih => rw [Function.iterate_succ_apply']; exact hD _ ih
  have hDeltaLtP : ∀ n : ℕ, aeval 𝓑.t (traceTableDet 𝓑.m 𝓑.table) ^ n ∈ O.1 ∧
      residueValue O (aeval 𝓑.t (traceTableDet 𝓑.m 𝓑.table) ^ n) =
        (traceTableDet 𝓑.m 𝓑.table).eval (residueValue O 𝓑.t) ^ n := by
    intro n
    rw [← map_pow]
    obtain ⟨h1, h2⟩ := aeval_mem_and_value_eq_eval2 hV O ht (traceTableDet 𝓑.m 𝓑.table ^ n)
    exact ⟨h1, by rw [h2, eval_pow]⟩
  have hPointwise : ∀ a, aeval 𝓑.t (dualDerivPolyCoeff 𝓑.m 𝓑.table l k a) * 𝓑.ω a ∈ O.1 := fun a =>
    mul_mem (aeval_mem_and_value_eq_eval2 hV O ht _).1 (hω a)
  have h := congrArg (residueValue O) (traceTableDet_pow_mul_iter_deriv_dual 𝓑 l k)
  rw [hmul _ (hDeltaLtP (k + 1)).1 _ (hIterate k), (hDeltaLtP (k + 1)).2,
    (sum_mem_and_value_sum2 hV O Finset.univ _ hPointwise).2] at h
  rw [eq_div_iff (pow_ne_zero _ hΔ), mul_comm, h]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hmul _ (aeval_mem_and_value_eq_eval2 hV O ht _).1 _ (hω a), (aeval_mem_and_value_eq_eval2 hV O ht _).2]

theorem iter_deriv_basis_mem_and_abs_le_one (hV : PlaceResidueProperties) (𝓑 : IntegralBasisData F K) (y : K) (H : ℝ) (O : points2 F K)
    (hP : IsGoodPoint 𝓑 y H O) (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w)
    (hT : ∀ l l' a j, w ((𝓑.table l l' a).coeff j) ≤ 1) (hm : w ((𝓑.m + 1 : F))⁻¹ ≤ 1)
    (hSlotAdd : w (residueValue O 𝓑.t) ≤ 1) (hOmegaWeightLeOne : ∀ a, w (residueValue O (𝓑.ω a)) ≤ 1)
    (hDeltaBound21 : w ((traceTableDet 𝓑.m 𝓑.table).eval (residueValue O 𝓑.t))⁻¹ ≤ 1) (b : 𝓑.Index2) (n : ℕ) :
    𝓑.D^[n] (𝓑.s b) ∈ O.1 ∧ w (residueValue O (𝓑.D^[n] (𝓑.s b))) ≤ 1 := by
  obtain ⟨hStandard, hdisc, hcAux3⟩ := hP
  have htMemO : 𝓑.t ∈ O.1 := (hcAux3 𝓑.t (Or.inl rfl)).1
  have hω : ∀ a, 𝓑.ω a ∈ O.1 := fun a => (hcAux3 (𝓑.ω a) (Or.inr (Or.inr (Or.inl ⟨a, rfl⟩)))).1
  have hDual : ∀ a, 𝓑.dual a ∈ O.1 := fun a =>
    (hcAux3 (𝓑.dual a) (Or.inr (Or.inr (Or.inr ⟨a, rfl⟩)))).1
  have hΔ : (traceTableDet 𝓑.m 𝓑.table).eval (residueValue O 𝓑.t) ≠ 0 := hdisc
  have hPolyBound4 : ∀ l k a, dualDerivPolyCoeff 𝓑.m 𝓑.table l k a ∈ integralPolySubring w hw := fun l k a =>
    dual_deriv_poly_mem_integralPoly w hw 𝓑.m 𝓑.table (fun l l' a => (mem_integralPolySubring_iff w hw).2 (hT l l' a)) hm l k a
  have hDualProp : ∀ l, AllDerivsIntegral w 𝓑 O (𝓑.dual l) := by
    intro l k
    have hk : 𝓑.D^[k] (𝓑.dual l) ∈ O.1 := by
      induction k with
      | zero => exact hDual l
      | succ j ih => rw [Function.iterate_succ_apply']; exact hStandard _ ih
    refine ⟨hk, ?_⟩
    rw [value_iterate_derivation_dual hV 𝓑 O hStandard htMemO hω hDual hΔ l k, div_eq_mul_inv, map_mul, ← inv_pow,
      map_pow]
    have hnum : w (∑ a, (dualDerivPolyCoeff 𝓑.m 𝓑.table l k a).eval (residueValue O 𝓑.t) *
        residueValue O (𝓑.ω a)) ≤ 1 :=
      (unitBallSubring4 w hw).sum_mem fun a _ => (unitBallSubring4 w hw).mul_mem (eval_le_one_of_mem w hw (hPolyBound4 l k a) hSlotAdd)
        (hOmegaWeightLeOne a)
    have hPowBound8 : w ((traceTableDet 𝓑.m 𝓑.table).eval (residueValue O 𝓑.t))⁻¹ ^ (k + 1) ≤ 1 :=
      pow_le_one₀ (w.nonneg _) hDeltaBound21
    have h0 := pow_nonneg (w.nonneg ((traceTableDet 𝓑.m 𝓑.table).eval (residueValue O 𝓑.t))⁻¹) (k + 1)
    nlinarith [w.nonneg (∑ a, (dualDerivPolyCoeff 𝓑.m 𝓑.table l k a).eval (residueValue O 𝓑.t) *
        residueValue O (𝓑.ω a))]
  have hTProp3 : AllDerivsIntegral w 𝓑 O 𝓑.t := by
    refine AllDerivsIntegral.of_deriv htMemO hSlotAdd ?_
    rw [𝓑.hTrans4, ← (algebraMap F K).map_one]
    exact AllDerivsIntegral.const hV (by simp)
  exact ((hTProp3.pow hV hw _).mul hV hw (hDualProp b.1)) n

end Dual

end DerivResidueIntegrality

end ArithmeticResults.Curves2
