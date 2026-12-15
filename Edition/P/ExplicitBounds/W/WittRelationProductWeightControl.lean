/- Reading edition
Uses weighted homogeneity of Witt products and bounds on dehomogenized monomials to
analyze the transformed product of a relation polynomial and a bounded multiplier.
-/

import P.ExplicitBounds.W.WittHomogenizationAlgebra
import P.ExplicitBounds.S.SubstitutionDegreeBounds
import P.ExplicitBounds.W.WittWeightFiltrations
import P.ExplicitBounds.T.TruncatedWittInverseAndSpecialization
import P.ExplicitBounds.W.WittMultiplicationMonomialWeights
import P.CoordinateModels.R.ReindexingAndWeightFiltrations

open scoped NNReal BigOperators
noncomputable section
namespace ArithBounds.WeightedHomogenization
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

variable {ι κ φ : Type} {n s k : ℕ}

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ} {τ : ι → ℝ}

private theorem weight_at_most_mono {L : Type} {dep : L → ℕ} {ω : L → ℝ} {x y : ℝ} (h : x ≤ y) :
    weightAtMost p dep K ω x ≤ weightAtMost p dep K ω y :=
  fun _ hQ => mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hQ a ha).trans h

omit [Fact p.Prime] in
private theorem map_mem_of_monomials_mem {L A : Type} [CommRing A] [Algebra K A]
    (ψ : MvPolynomial L K →ₐ[K] A) {Z : Submodule K A} {B : MvPolynomial L K}
    (h : ∀ a ∈ B.support, ψ (monomial a 1) ∈ Z) : ψ B ∈ Z := by
  rw [B.as_sum, map_sum]
  refine Z.sum_mem fun a ha => ?_
  rw [← mul_one (B.coeff a), ← smul_eq_mul, ← smul_monomial, map_smul]
  exact Z.smul_mem _ (h a ha)

private theorem coordWeight_mul_pow {L : Type} (v : CoordIndex fun _ : L => m + 1) :
    coordWeight p v * (p : ℝ) ^ m = (p : ℝ) ^ v.1.2 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [coordWeight]
  field_simp
  ring

private theorem coordWeight_eq_pow_div {L : Type} (v : CoordIndex fun _ : L => m + 1) :
    coordWeight p v = (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m :=
  eq_div_of_mul_eq (pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m).ne' (coordWeight_mul_pow v)

omit [Fact p.Prime] in
private theorem index_weight_const {L : Type} {dep : L → ℕ} (c : ℝ) (a : WittMultiIndex dep) :
    indexWeight p (fun _ => c) a = c * indexWeight p 1 a := by
  simp only [indexWeight, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, Pi.one_apply, nsmul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem indexWeight_mul_pow_eq_tupleWeight (a : WittMultiIndex fun _ : LiftedVar ι φ s => m + 1) :
    indexWeight p (liftedWeight (m + 1) k τ) a * (p : ℝ) ^ m = tupleWeight p (m + 1) k τ a := by
  induction a using Finsupp.induction_linear with
  | zero => simp [indexWeight, tupleWeight]
  | add a b ha hb => rw [multiIndexWeight_add, add_mul, ha, hb, tupleWeight, tupleWeight,
      tupleWeight, map_add, Nat.cast_add]
  | single v c =>
    have e : liftedWeight (m + 1) k τ v.1.1 = tupleSlotWeight (m + 1) k τ v.1.1 := by
      rcases v.1.1 with l | l | l <;> simp [liftedWeight, tupleSlotWeight]
    rw [SevenSlotEmbedding.multiIndexWeight_single, tupleWeight, Finsupp.weight_single, mul_assoc, mul_assoc,
      coordWeight_mul_pow, e, smul_eq_mul]
    push_cast
    rfl

private theorem mem_tupleWeightAtMost_iff {N : ℕ} {F : CoordPolynomial K fun _ : LiftedVar ι φ s => m + 1} :
    F ∈ tupleWeightAtMost p K (m + 1) k τ N ↔ F ∈ weightAtMost p _ K (liftedWeight (m + 1) k τ) (N / (p : ℝ) ^ m) := by
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  refine forall₂_congr fun a _ => ?_
  change tupleWeight p (m + 1) k τ a ≤ N ↔ indexWeight p _ a ≤ _
  rw [le_div_iff₀ hp, indexWeight_mul_pow_eq_tupleWeight, Nat.cast_le]

omit [Fact p.Prime] in
private theorem dehomogenize_mem_tupleWeightAtMost {N : ℕ} {T : CoordPolynomial K fun _ : LiftedVar ι φ s => m + 1}
    (h : T ∈ tupleWeightExact p K (m + 1) k τ N) :
    dehomogenize K (m + 1) m.succ_pos T ∈ tupleWeightAtMost p K (m + 1) k τ N := by
  classical
  have key := (WittAuxiliary.weightFiltration2 K fun v : CoordIndex (fun _ : LiftedVar ι φ s => m + 1) =>
      ((tupleSlotWeight (m + 1) k τ v.1.1 * p ^ v.1.2 : ℕ) : ℤ)).aeval_mem_of_homogeneous (WittAuxiliary.C_mem_weightFiltration _)
    (fun v => ((tupleSlotWeight (m + 1) k τ v.1.1 * p ^ v.1.2 : ℕ) : ℤ))
    (fun v => dehomogenize K (m + 1) m.succ_pos (X v)) N T (fun v _ => by
      rw [dehomogenize, aeval_X]
      split_ifs
      · exact WittAuxiliary.weightFiltration_monotone _ (Int.natCast_nonneg _) (WittAuxiliary.Filtration2.one _)
      · exact WittAuxiliary.X_mem_weightFiltration _ v)
    fun a ha => by rw [WittAuxiliary.weight_nat_cast]; exact congrArg _ (h ha)
  intro a ha
  have e : aeval (fun v => dehomogenize K (m + 1) m.succ_pos (X v)) T =
      dehomogenize K (m + 1) m.succ_pos T :=
    DFunLike.congr_fun (algHom_ext fun v => aeval_X _ v) T
  have := WittAuxiliary.mem_weightFiltration_iff.1 (e ▸ key) a ha
  rw [WittAuxiliary.weight_nat_cast] at this
  exact Int.ofNat_le.1 this

private theorem roundedWeight_le_of_le_quarter (n k : ℕ) (τ : ι → ℝ) (l : ι) (h : τ l ≤ 1 / 4) :
    scaledWeight n k τ l ≤ (n + 1) * k ^ 2 := by
  rw [scaledWeight, Nat.ceil_le, scaleFactor2]
  push_cast
  nlinarith [show (0 : ℝ) ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 by positivity]

private theorem weightedDegree_le_totalDegree_mul {L : Type} (w : L → ℕ) (U : MvPolynomial L ℤ) (B : ℕ)
    (hw : ∀ l, w l ≤ B) : weightedDegree w U ≤ U.totalDegree * B := by
  refine Finset.sup_le fun a ha => ?_
  calc Finsupp.weight w a = ∑ l ∈ a.support, a l * w l := by
        simp [Finsupp.weight_apply, Finsupp.sum]
    _ ≤ ∑ l ∈ a.support, a l * B := Finset.sum_le_sum fun l _ => Nat.mul_le_mul_left _ (hw l)
    _ = (∑ l ∈ a.support, a l) * B := (Finset.sum_mul ..).symm
    _ ≤ U.totalDegree * B := Nat.mul_le_mul_right _ (le_totalDegree ha)

private def rightWeight (κ : Type) : κ ⊕ κ → ℝ := Sum.elim (fun _ => 0) fun _ => 1

private def pairedProduct (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ) (κ : Type) :
    CoordinateFamily p κ (CoordPolynomial K fun _ : κ ⊕ κ => m + 1) :=
  fun i => wittVariables p _ K (.inl i) * wittVariables p _ K (.inr i)

private theorem pairedProduct_coeff_homogeneous (ω : κ ⊕ κ → ℝ) (i : κ) {j : ℕ}
    (hj : j < m + 1) :
    IsWeightedHomogeneous (fun v : CoordIndex (fun _ : κ ⊕ κ => m + 1) => ω v.1.1 * coordWeight p v)
      ((pairedProduct p K m κ i).coeff j)
      ((ω (.inl i) + ω (.inr i)) * ((p : ℝ) ^ j / (p : ℝ) ^ m)) := by
  classical
  have hf : ∀ (b : Fin 2) (t : ℕ) (ht : t < m + 1),
      Function.uncurry ![(wittVariables p (fun _ : κ ⊕ κ => m + 1) K (.inl i)).coeff,
        (wittVariables p (fun _ : κ ⊕ κ => m + 1) K (.inr i)).coeff] (b, t) =
        X (⟨(![Sum.inl i, Sum.inr i] b, t), ht⟩ : CoordIndex fun _ : κ ⊕ κ => m + 1) := by
    intro b t ht
    fin_cases b <;> simp [wittVariables, Nat.lt_succ_iff.1 ht] <;> rfl
  rw [pairedProduct, WittVector.mul_coeff, WittVector.peval, aeval_def, eval₂_eq]
  refine IsWeightedHomogeneous.sum _ _ _ fun d hd => ?_
  have hw := fun b => ArithBounds.wittMul_support_weight_and_vanishing p j hd b
  have hle : ∀ x ∈ d.support, x.2 ≤ j := fun x hx =>
    not_lt.1 fun h => Finsupp.mem_support_iff.1 hx ((hw x.1).2 x.2 h)
  have hsum : ∀ b : Fin 2, ∑ t ∈ Finset.range (j + 1),
      d (b, t) • (ω (![Sum.inl i, Sum.inr i] b) * ((p : ℝ) ^ t / (p : ℝ) ^ m)) =
        ω (![Sum.inl i, Sum.inr i] b) * ((p : ℝ) ^ j / (p : ℝ) ^ m) := fun b => by
    have h := congrArg (Nat.cast : ℕ → ℝ) (hw b).1
    push_cast at h
    rw [← h, Finset.sum_div, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by rw [nsmul_eq_mul]; ring
  have key : ∑ x ∈ d.support,
      d x • (ω (![Sum.inl i, Sum.inr i] x.1) * ((p : ℝ) ^ x.2 / (p : ℝ) ^ m)) =
        (ω (.inl i) + ω (.inr i)) * ((p : ℝ) ^ j / (p : ℝ) ^ m) := by
    rw [Finset.sum_subset (s₂ := Finset.univ ×ˢ Finset.range (j + 1))
      (fun x hx => Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2
        (Nat.lt_succ_of_le (hle x hx))⟩)
      (fun x _ hx => by rw [Finsupp.notMem_support_iff.1 hx, zero_smul]),
      Finset.sum_product, Fin.sum_univ_two, hsum, hsum]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have h := (isWeightedHomogeneous_C (fun v : CoordIndex (fun _ : κ ⊕ κ => m + 1) => ω v.1.1 * coordWeight p v)
    (((WittVector.wittMul p j).coeff d : ℤ) : K)).mul
      (IsWeightedHomogeneous.prod d.support (fun x => Function.uncurry
        ![(wittVariables p (fun _ : κ ⊕ κ => m + 1) K (.inl i)).coeff,
          (wittVariables p (fun _ : κ ⊕ κ => m + 1) K (.inr i)).coeff] x ^ d x)
        (fun x => d x • (ω (![Sum.inl i, Sum.inr i] x.1) * ((p : ℝ) ^ x.2 / (p : ℝ) ^ m)))
        fun x hx => by
        obtain ⟨b, t⟩ := x
        rw [hf b t ((hle _ hx).trans_lt hj)]
        have := (isWeightedHomogeneous_X K (fun v : CoordIndex (fun _ : κ ⊕ κ => m + 1) =>
          ω v.1.1 * coordWeight p v) ⟨(![Sum.inl i, Sum.inr i] b, t), (hle _ hx).trans_lt hj⟩).pow (d (b, t))
        convert this using 2
        · rfl
        · exact congrArg (HMul.hMul _) (coordWeight_eq_pow_div (p := p) (⟨(![Sum.inl i, Sum.inr i] b, t),
            (hle _ hx).trans_lt hj⟩ : CoordIndex fun _ : κ ⊕ κ => m + 1)).symm)
  rw [zero_add, key, map_intCast] at h
  rwa [eq_intCast]

private theorem pairedProduct_monomial_homogeneous (ω : κ ⊕ κ → ℝ)
    (a : WittMultiIndex fun _ : κ => m + 1) :
    IsWeightedHomogeneous (fun v : CoordIndex (fun _ : κ ⊕ κ => m + 1) => ω v.1.1 * coordWeight p v)
      (ev K _ (pairedProduct p K m κ) (monomial a 1))
      (indexWeight p (fun i => ω (.inl i) + ω (.inr i)) a) := by
  rw [monomial_eq, C_1, one_mul, Finsupp.prod, map_prod]
  simp only [map_pow, ev_X]
  convert IsWeightedHomogeneous.prod a.support _ _ fun v _ =>
    (pairedProduct_coeff_homogeneous (K := K) ω v.1.1 v.2).pow (a v) using 1
  simp only [indexWeight, Finsupp.weight_apply, Finsupp.sum, coordWeight_eq_pow_div]

private theorem exists_weighted_monomial_factors {b : CoordinateFamily p κ (CoordPolynomial K fun _ : LiftedVar ι φ s => m + 1)}
    {r : CoordinateFamily p (LiftedEqIdx κ φ s) (CoordPolynomial K fun _ : LiftedVar ι φ s => m + 1)} {e : κ → ℕ} {c : ℕ}
    (he : ∀ i, e i ≤ c)
    (hb : ∀ i, ∀ j < m + 1, (b i).coeff j ∈ tupleWeightAtMost p K (m + 1) k τ (m * p ^ j) ⊓
      restrictSupport K {a : WittMultiIndex (fun _ : LiftedVar ι φ s => m + 1) |
        ∀ v, a v ≠ 0 → v.1.1 = homogVar ∧ 0 < v.1.2})
    (hr : ∀ i, ∀ j < m + 1, (r (.inl i)).coeff j ∈ tupleWeightExact p K (m + 1) k τ (e i * p ^ j))
    (a : WittMultiIndex fun _ : κ ⊕ κ => m + 1) :
    ∃ (N : ℕ) (β : CoordPolynomial K fun _ : LiftedVar ι φ s => m + 1)
      (a' : WittMultiIndex fun _ : LiftedEqIdx κ φ s => m + 1),
      ev K _ (Sum.elim b fun i =>
          WittVector.map (dehomogenize K (m + 1) m.succ_pos).toRingHom (r (.inl i)))
          (monomial a 1) =
        dehomogenize K (m + 1) m.succ_pos (ev K _ r (monomial a' 1)) * β ∧
      ev K _ r (monomial a' 1) ∈ tupleWeightExact p K (m + 1) k τ N ∧
      indexWeight p 1 a' = indexWeight p (rightWeight κ) a ∧ (N : ℝ) ≤ c * indexWeight p 1 a * (p : ℝ) ^ m ∧
      β ∈ weightAtMost p _ K (liftedWeight (m + 1) k τ) (m * indexWeight p 1 a) ∧
      β ∈ weightAtMost p _ K 1 (m * indexWeight p 1 a) := by
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have one : ∀ (ω : LiftedVar ι φ s → ℝ) {x : ℝ}, 0 ≤ x →
      (1 : CoordPolynomial K fun _ : LiftedVar ι φ s => m + 1) ∈ weightAtMost p _ K ω x := fun ω x hx => by
    have h := pow_mem_weight_le (Q := (0 : CoordPolynomial K fun _ : LiftedVar ι φ s => m + 1)) (γ := x) (p := p)
      (ω := ω) (Submodule.zero_mem _) 0
    rw [pow_zero, Nat.cast_zero, zero_mul] at h
    exact weight_at_most_mono hx h
  have one' : ev K (fun _ : LiftedEqIdx κ φ s => m + 1) r (monomial 0 1) ∈
      tupleWeightExact p K (m + 1) k τ 0 := fun x hx => by
    classical
    rw [monomial_zero', C_1, map_one] at hx
    rw [Finset.mem_singleton.1 (support_monomial_subset (s := 0) (a := (1 : K)) hx)]
    exact map_zero (Finsupp.weight _)
  have hm : a ∈ AddSubmonoid.closure
      (Set.range fun v => (Finsupp.single v 1 : WittMultiIndex fun _ : κ ⊕ κ => m + 1)) := by
    induction a using Finsupp.induction_linear with
    | zero => exact zero_mem _
    | add a b ha hb => exact add_mem ha hb
    | single v c =>
      rw [← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single]
      exact nsmul_mem (AddSubmonoid.subset_closure (Set.mem_range_self v)) c
  induction hm using AddSubmonoid.closure_induction with
  | zero => exact ⟨0, 1, 0, by simp, one', by simp [indexWeight], by simp [indexWeight], one _ (by simp [indexWeight]),
      one _ (by simp [indexWeight])⟩
  | add x y _ _ hx hy =>
    obtain ⟨N, β, a', e1, e2, hLeftCombined, hLeftConstraint, hLeftSpec, hLeftWeight⟩ := hx
    obtain ⟨N', β', a'', f1, f2, hNAux, hBetaAux, haAux, hWitnessEq⟩ := hy
    have sp : ∀ {σ : Type} (u v : σ →₀ ℕ),
        (monomial (u + v) 1 : MvPolynomial σ K) = monomial u 1 * monomial v 1 :=
      fun u v => by rw [monomial_mul_monomial, one_mul]
    refine ⟨N + N', β * β', a' + a'', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [sp, sp, map_mul, map_mul, map_mul, e1, f1]
      ring
    · rw [sp, map_mul]
      intro z hz
      obtain ⟨u, hu, v, hv, rfl⟩ := exists_add_of_mem_mul_support hz
      exact (map_add _ u v).trans (congrArg₂ (· + ·) (e2 hu) (f2 hv))
    · rw [multiIndexWeight_add, multiIndexWeight_add, hLeftCombined, hNAux]
    · rw [multiIndexWeight_add, Nat.cast_add]
      linarith
    · rw [multiIndexWeight_add, mul_add]
      exact mul_mem_weightAtMost hLeftSpec haAux
    · rw [multiIndexWeight_add, mul_add]
      exact mul_mem_weightAtMost hLeftWeight hWitnessEq
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    have hd := coordWeight_mul_pow (p := p) v
    have h0 := (coord_weight_pos (p := p) v).le
    simp only [SevenSlotEmbedding.multiIndexWeight_single v, Nat.cast_one, one_mul, Pi.one_apply]
    rw [show (monomial (Finsupp.single v 1) 1 : CoordPolynomial K fun _ : κ ⊕ κ => m + 1) = X v from rfl, ev_X]
    generalize hv : coordWeight p v = d at hd h0
    obtain ⟨⟨i | i, j⟩, hj⟩ := v
    · have h1 := mem_tupleWeightAtMost_iff.1 (hb i j hj).1
      rw [Nat.cast_mul, Nat.cast_pow, ← hd, ← mul_assoc, mul_div_cancel_right₀ _ hp.ne'] at h1
      refine ⟨0, (b i).coeff j, 0, by simp, one', by simp [indexWeight, rightWeight],
        by rw [Nat.cast_zero]; positivity, h1,
        mem_weightAtMost_iff.2 fun z hz => le_trans (le_of_eq ?_) (mem_weightAtMost_iff.1 h1 z hz)⟩
      simp only [indexWeight, Finsupp.weight_apply, Finsupp.sum]
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [((hb i j hj).2 hz w (Finsupp.mem_support_iff.1 hw)).1]
      rfl
    · obtain ⟨w, hw⟩ : ∃ w : CoordIndex fun _ : LiftedEqIdx κ φ s => m + 1, w.1 = (.inl i, j) :=
        ⟨⟨(.inl i, j), hj⟩, rfl⟩
      have hEvalSingle : ev K (fun _ : LiftedEqIdx κ φ s => m + 1) r (monomial (Finsupp.single w 1) 1) =
          (r (.inl i)).coeff j := by
        rw [show (monomial (Finsupp.single w 1) 1 : CoordPolynomial K fun _ : LiftedEqIdx κ φ s => m + 1) =
          X w from rfl, ev_X, hw]
      refine ⟨e i * p ^ j, 1, Finsupp.single w 1, by rw [hEvalSingle, mul_one]; rfl, hEvalSingle ▸ hr i j hj, ?_, ?_,
        one _ (by positivity), one _ (by positivity)⟩
      · rw [SevenSlotEmbedding.multiIndexWeight_single, ← hv]
        simp [rightWeight, coordWeight, hw]
      · rw [mul_assoc, hd, Nat.cast_mul, Nat.cast_pow]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (he i)) (by positivity)

end

theorem transformed_relation_mul_bound (hn : 0 < n) (hnk : n ≤ k) {τ : ι → ℝ} (ρ : κ → MvPolynomial ι ℤ)
    (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4)
    (hρ : ∀ i, (ρ i).totalDegree ≤ k) {c : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ι => n}
    (hc : c ∈ ArithmeticCore.relationSpace p (PrimeCoordinates.PrimeFieldClosure p) n k (relationFamily p n ρ)) {A : CoordPolynomial
      (PrimeCoordinates.PrimeFieldClosure p) fun _ : ι => n}
    (hA : A ∈ weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) 1 k) :
    weightedHomogenization (s := s) (φ := φ) p (PrimeCoordinates.PrimeFieldClosure p) n k τ (c * A) ∈
        weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) (liftedWeight n k τ) (extendedDegreeBound n k) ∧
      homogenizeToDegree p (PrimeCoordinates.PrimeFieldClosure p) n k hn τ (extendedDegreeBound n k)
          (weightedHomogenization (s := s) p (PrimeCoordinates.PrimeFieldClosure p) n k τ (c * A)) ∈
        ArithmeticCore.relationSpace p (PrimeCoordinates.PrimeFieldClosure p) n (sizeBound k)
            (extendedRelationFamily (s := s) p n k τ ρ u) *
          weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) 1 (2 * (extendedDegreeBound n k : ℝ)) := by
  classical
  obtain ⟨B, hB, rfl⟩ := hc
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have hκ := fun l => roundedWeight_le_of_le_quarter (m + 1) k τ l (hτ l).2
  have hAWeight : A ∈ weightAtMost p _ _ (fun l => (scaledWeight (m + 1) k τ l : ℝ))
      (((m + 1 + 1) * k ^ 2 : ℕ) * k) := mem_weightAtMost_iff.2 fun a ha =>
    (indexWeight_mono (fun l => Nat.cast_le.2 (hκ l)) a).trans <| by
      rw [index_weight_const]
      exact mul_le_mul_of_nonneg_left (mem_weightAtMost_iff.1 hA a ha) (Nat.cast_nonneg _)
  obtain ⟨dA, hdA⟩ := substitution_degree_bound (s := s) (φ := φ) k τ (hn := hn) (hd := hA) (he := hAWeight)
  have fac := exists_weighted_monomial_factors (r := extendedRelationFamily (s := s) p (m + 1) k τ ρ u)
    (b := fun i => truncatedInversePower p _ (m + 1) (weightedDegree (scaledWeight (m + 1) k τ) (ρ i)))
    (c := k * ((m + 1 + 1) * k ^ 2))
    (fun i => (weightedDegree_le_totalDegree_mul _ (ρ i) _ hκ).trans (Nat.mul_le_mul_right _ (hρ i)))
    (fun i j hj => inverseSeries_coeff_mem _ (m + 1) k τ _ hj)
    (fun i j hj => liftedRelation_coeff_mem (m + 1) k τ ρ u i hj)
  have hDegreeSumLe : k * ((m + 1 + 1) * k ^ 2) * (2 * k) + (m + 1 + 1) * k ^ 2 * k + 3 * ((m + 1) * k) ≤
      extendedDegreeBound (m + 1) k := by
    have hPowLeFive : ∀ a ≤ 5, (m + 2) * k ^ a ≤ (m + 2) * k ^ 5 := fun a ha =>
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk ha)
    have h2 := hPowLeFive 4 (by norm_num)
    have h3 := hPowLeFive 3 (by norm_num)
    have h4 := hPowLeFive 1 (by norm_num)
    rw [extendedDegreeBound, scaleFactor2]
    nlinarith
  have hkLeBound : k ≤ sizeBound k := by
    have := Nat.le_self_pow (show 8 ≠ 0 by norm_num) k
    rw [sizeBound]
    omega
  have hLeft2 := fun i j (hj : j < m + 1) =>
    transformed_relation_coeff (s := s) (φ := φ) (p := p) k τ ρ i hj
  have hRight3 := fun i j (hj : j < m + 1) =>
    dehomogenize_extended_relation_coeff (s := s) (p := p) k τ ρ hn u i hj
  generalize weightedHomogenization (s := s) (φ := φ) p (PrimeCoordinates.PrimeFieldClosure p) (m + 1) k τ = Φ at dA hdA hLeft2 ⊢
  generalize hz : (Sum.elim (fun i => truncatedInversePower (ι := ι) (φ := φ) (s := s) p
    (PrimeCoordinates.PrimeFieldClosure p) (m + 1) (weightedDegree (scaledWeight (m + 1) k τ) (ρ i))) fun i =>
      WittVector.map (dehomogenize (PrimeCoordinates.PrimeFieldClosure p) (m + 1) m.succ_pos).toRingHom
        (extendedRelationFamily (s := s) p (m + 1) k τ ρ u (.inl i))) = z at fac
  have e : Φ.comp (ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : κ => m + 1) (relationFamily p (m + 1) ρ)) =
      (ev (PrimeCoordinates.PrimeFieldClosure p) _ z).comp (ev _ _ (pairedProduct p (PrimeCoordinates.PrimeFieldClosure p) m κ)) := by
    refine AlgHom.ext fun Q => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, ev_map_eq, ev_map_eq]
    refine DFunLike.congr_fun (ev_eq_of_truncate_eq fun i => ?_) Q
    have t := fun y => truncate_map_ev_genericWitt (K := PrimeCoordinates.PrimeFieldClosure p) (dep := fun _ : κ ⊕ κ => m + 1) z y
    have t1 := WittAuxiliary.truncate_eq_iff_coeff.2 fun j hj => hLeft2 i j (Nat.lt_succ_of_le hj)
    have t2 : WittVector.truncate (m + 1) (z (.inr i)) = WittVector.truncate (m + 1)
        (aeval (specializedVariables p (PrimeCoordinates.PrimeFieldClosure p) (m + 1)) (homogenizeWith (s := s)
          (scaledWeight (m + 1) k τ) (weightedDegree (scaledWeight (m + 1) k τ) (ρ i)) (ρ i))) :=
      WittAuxiliary.truncate_eq_iff_coeff.2 fun j hj => by rw [← hz]; exact hRight3 i j (Nat.lt_succ_of_le hj)
    refine t1.trans ?_
    simp only [CoordinateFamily.map, pairedProduct] at t ⊢
    rw [map_mul, map_mul, map_mul, t, t, t2, ← hz]
    rfl
  obtain ⟨Z, hZ⟩ : ∃ Z : Submodule (PrimeCoordinates.PrimeFieldClosure p) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p)
      fun _ : LiftedVar ι φ s => m + 1), ∀ X, X ∈ Z ↔
      X * Φ A ∈ weightAtMost p _ _ (liftedWeight (m + 1) k τ) (extendedDegreeBound (m + 1) k) ∧
        homogenizeToDegree p _ (m + 1) k hn τ (extendedDegreeBound (m + 1) k) (X * Φ A) ∈
          ArithmeticCore.relationSpace p _ (m + 1) (sizeBound k) (extendedRelationFamily (s := s) p (m + 1) k τ ρ u) *
            weightAtMost p _ _ 1 (2 * (extendedDegreeBound (m + 1) k : ℝ)) :=
    ⟨(weightAtMost p _ _ (liftedWeight (m + 1) k τ) (extendedDegreeBound (m + 1) k) ⊓
      (ArithmeticCore.relationSpace p _ (m + 1) (sizeBound k) (extendedRelationFamily (s := s) p (m + 1) k τ ρ u) *
        weightAtMost p _ _ 1 (2 * (extendedDegreeBound (m + 1) k : ℝ))).comap
      ({ toFun := homogenizeToDegree p _ (m + 1) k hn τ (extendedDegreeBound (m + 1) k)
         map_add' := homogenizeWitt_add _
         map_smul' := homogenizeWitt_smul _ } : _ →ₗ[PrimeCoordinates.PrimeFieldClosure p] _)).comap
        (LinearMap.mulRight _ (Φ A)),
      fun _ => Iff.rfl⟩
  rw [AlgHom.toLinearMap_apply, map_mul, ← hZ, ← AlgHom.comp_apply, e]
  refine map_mem_of_monomials_mem _ fun a ha => ?_
  rw [AlgHom.comp_apply]
  refine map_mem_of_monomials_mem _ fun b hb => ?_
  have lo : indexWeight p (rightWeight κ) b = indexWeight p 1 a :=
    (pairedProduct_monomial_homogeneous _ a (mem_support_iff.1 hb)).trans
      (by simp [rightWeight, index_weight_const])
  have hi : indexWeight p 1 b = 2 * indexWeight p 1 a :=
    (pairedProduct_monomial_homogeneous 1 a (mem_support_iff.1 hb)).trans
      (by rw [← index_weight_const]; norm_num)
  have haBound := mem_weightedDegGeOne.1 hB.1 a ha
  have hak := mem_weightAtMost_iff.1 hB.2 a ha
  obtain ⟨N, β, a', e1, e2, hLeftCombined, hLeftConstraint, hLeftSpec, hLeftWeight⟩ := fac b
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have n1 : (N : ℝ) / (p : ℝ) ^ m ≤ (k * ((m + 1 + 1) * k ^ 2) : ℕ) * (2 * (k : ℝ)) := by
    rw [div_le_iff₀ hp]
    refine hLeftConstraint.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      hp.le)
    linarith
  have n0 : 0 ≤ (N : ℝ) / (p : ℝ) ^ m := by positivity
  have hScaledWeightLe : (m : ℝ) * indexWeight p 1 b ≤ m * (2 * k) := mul_le_mul_of_nonneg_left (by linarith) m0
  have hCastLe := (Nat.cast_le (α := ℝ)).2 hDegreeSumLe
  have hCubicTermNonneg : (0 : ℝ) ≤ (m + 1 + 1) * k ^ 2 * k := by positivity
  have hLinearTermNonneg : (0 : ℝ) ≤ (m + 1) * k := by positivity
  push_cast at n1 hCastLe dA hdA
  obtain ⟨N', hN'⟩ : ∃ N', p ^ m * extendedDegreeBound (m + 1) k = N + N' :=
    Nat.exists_eq_add_of_le (by
      have : (N : ℝ) ≤ extendedDegreeBound (m + 1) k * (p : ℝ) ^ m := (div_le_iff₀ hp).1 (by linarith)
      rw [mul_comm]
      exact_mod_cast this)
  have hScaledNEq : (N' : ℝ) / (p : ℝ) ^ m = extendedDegreeBound (m + 1) k - N / (p : ℝ) ^ m := by
    rw [eq_sub_iff_add_eq, ← add_div, div_eq_iff hp.ne', add_comm, mul_comm]
    exact_mod_cast hN'.symm
  have hPhiAux := dehomogenize_mem_tupleWeightAtMost e2
  have hBetaPhiWeight : β * Φ A ∈ weightAtMost p _ _ (liftedWeight (m + 1) k τ) (N' / (p : ℝ) ^ m) :=
    weight_at_most_mono (by linarith) (mul_mem_weightAtMost hLeftSpec dA)
  rw [hZ, e1, mul_assoc]
  refine ⟨weight_at_most_mono (by linarith) (mul_mem_weightAtMost (mem_tupleWeightAtMost_iff.1 hPhiAux) hBetaPhiWeight), ?_⟩
  rw [homogenizeToDegree, Nat.add_sub_cancel, hN', homogenizeWitt_mul hPhiAux (mem_tupleWeightAtMost_iff.2 hBetaPhiWeight),
    homogenize_dehomogenize e2]
  refine Submodule.mul_mem_mul ⟨monomial a' 1, ⟨mem_weightedDegGeOne.2 fun x hx => ?_, mem_weightAtMost_iff.2 fun x hx => ?_⟩,
    rfl⟩ (weight_at_most_mono ?_ (homogenizeWitt_degree_bound (mul_mem_weightAtMost hLeftWeight hdA)))
  · rwa [Finset.mem_singleton.1 (support_monomial_subset hx), hLeftCombined, lo]
  · rw [Finset.mem_singleton.1 (support_monomial_subset hx), hLeftCombined, lo]
    exact hak.trans (by exact_mod_cast hkLeBound)
  · rw [Nat.add_sub_cancel]
    linarith

end ArithBounds.WeightedHomogenization
