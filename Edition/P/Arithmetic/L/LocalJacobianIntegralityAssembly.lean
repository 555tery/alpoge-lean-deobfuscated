/- Reading edition
Combines an ordered-monoid product bound and a valuative integrality lemma for weighted
polynomial sums of products to prove the local Jacobian integrality step for imported
models.
-/

import P.Arithmetic.H.HeightBoundReductionChain
import P.Arithmetic.N.NumberFieldDerivationLifting
import P.Arithmetic.W.WeightedEquationValuationBound
import P.Arithmetic.P.PluriformJacobianEvaluation
import P.Arithmetic.F.FieldRangeTranscendenceBasis

namespace ArithmeticCore.ImportedLogarithmicSpecialAck.LocalJacobianIntegrality

variable {K : Type} [Field K]

theorem prod_le_of_le_one {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {n : ℕ} (g : Fin n → Γ)
    (hg : ∀ j, g j ≤ 1) (j : Fin n) : ∏ j', g j' ≤ g j := by
  rw [← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ j)]
  exact mul_le_of_le_one_right' (Finset.prod_le_one fun j' _ => hg j')

theorem finite_bddAbove (O : ValuationSubring K) {ι₁ : Type} [Fintype ι₁] {n m : ℕ} {t : ι₁ → ℕ} {level : ℕ}
    (hLevelPos5 : 0 < level) (c : ∀ i, Fin (t i) → K) (z : ∀ i, Fin (t i) → Fin m → Fin n → K)
    (wt : ∀ i, Fin (t i) → Fin m → Fin n → ℕ) (q : ∀ i, Fin (t i) → Fin m → K)
    (hc : ∀ i a, O.valuation (c i a) ^ level ≤ ∏ e, ∏ j, O.valuation (z i a e j) ^ wt i a e j)
    (Good : K → Prop) (x₀ : K) (hx₀ : x₀ ≠ 0) (hGrowth14 : Good x₀)
    (hValuationBound4 : ∀ i a e, ∃ y, Good y ∧
      (∏ j, O.valuation (z i a e j) ^ wt i a e j) * O.valuation (q i a e) ^ level ≤ O.valuation y) :
    ∃ y, Good y ∧ y ≠ 0 ∧ ∀ i, (∑ a, c i a * ∏ e, q i a e) ^ level / y ^ m ∈ O := by
  classical
  choose y hy hYValuation using hValuationBound4
  let g : Option (Σ i, Fin (t i) × Fin m) → K := fun r => match r with
    | none => x₀
    | some ⟨i, a, e⟩ => if y i a e = 0 then x₀ else y i a e
  have hg0 : ∀ r, g r ≠ 0 := by
    rintro (_ | ⟨i, a, e⟩)
    · exact hx₀
    · simp only [g]
      split_ifs with h
      exacts [hx₀, h]
  have hgLe : ∀ r, Good (g r) := by
    rintro (_ | ⟨i, a, e⟩)
    · exact hGrowth14
    · simp only [g]
      split_ifs
      exacts [hGrowth14, hy i a e]
  have hPointwiseLe : ∀ i a e, (∏ j, O.valuation (z i a e j) ^ wt i a e j) * O.valuation (q i a e) ^ level ≤
      O.valuation (g (some ⟨i, a, e⟩)) := by
    intro i a e
    simp only [g]
    split_ifs with h
    · have := hYValuation i a e
      rw [h, map_zero] at this
      exact this.trans zero_le
    · exact hYValuation i a e
  obtain ⟨r, hr⟩ := Finite.exists_max fun r => O.valuation (g r)
  refine ⟨g r, hgLe r, hg0 r, fun i => ?_⟩
  have hPointwise : ∀ a, O.valuation (c i a * ∏ e, q i a e) ^ level ≤ O.valuation (g r) ^ m := by
    intro a
    calc O.valuation (c i a * ∏ e, q i a e) ^ level
        = O.valuation (c i a) ^ level * ∏ e, O.valuation (q i a e) ^ level := by
          rw [map_mul, map_prod, mul_pow, Finset.prod_pow]
      _ ≤ (∏ e, ∏ j, O.valuation (z i a e j) ^ wt i a e j) * ∏ e, O.valuation (q i a e) ^ level :=
          mul_le_mul_left (hc i a) _
      _ = ∏ e, ((∏ j, O.valuation (z i a e j) ^ wt i a e j) * O.valuation (q i a e) ^ level) :=
          Finset.prod_mul_distrib.symm
      _ ≤ ∏ _e : Fin m, O.valuation (g r) :=
          Finset.prod_le_prod fun e _ => (hPointwiseLe i a e).trans (hr (some ⟨i, a, e⟩))
      _ = O.valuation (g r) ^ m := by simp
  have hpos : 0 < O.valuation (g r) ^ m := pow_pos (zero_lt_iff.2 ((map_ne_zero _).2 (hg0 r))) m
  rw [← ValuationSubring.valuation_le_one_iff, map_div₀, map_pow, map_pow, div_le_one₀ hpos]
  rcases isEmpty_or_nonempty (Fin (t i)) with h | h
  · simp [Finset.univ_eq_empty, zero_pow hLevelPos5.ne']
  · obtain ⟨a₀, ha₀⟩ := Finite.exists_max fun a => O.valuation (c i a * ∏ e, q i a e)
    exact (pow_le_pow_left' (Valuation.map_sum_le _ fun a _ => ha₀ a) level).trans (hPointwise a₀)

end ArithmeticCore.ImportedLogarithmicSpecialAck.LocalJacobianIntegrality

namespace ArithmeticCore.ImportedLogarithmicSpecialAck

open ArithmeticCore.V ArithmeticCore.V.SchemeSetting2 LocalJacobianIntegrality

theorem local_jacobian_integrality_step : LocalJacobianIntegralityStep := by
  intro hLAuxiliary2 hEAux k K _ _ _ _ Y Δ p m τ f P ι h τ₀ f₀ hFiberSum hbase O hConstantsIntegral
  classical
  subst h
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨-, hτ, -, hTauHalf, hDerivative⟩ := hbase
  have hτ' : ∀ i, ι (τ₀ i) = τ i := fun i => by simpa using hτ i
  choose t c z component2 hStepCases hc heq using fun i => hFiberSum.2.2 i O hConstantsIntegral
  let T : Finset K := Finset.univ.biUnion fun i =>
    Finset.univ.image fun q : Fin (t i) × Fin m × Fin P.n => z i q.1 q.2.1 q.2.2
  have hT : ∀ i a e j, z i a e j ∈ T := fun i a e j =>
    Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_image.2 ⟨(a, e, j), Finset.mem_univ _, rfl⟩⟩
  have hQAux4 : ∀ a : ℚ, algebraMap ℚ K a ∈ O := fun a => by simpa using hConstantsIntegral (a : k)
  obtain ⟨u', D, huPrimeMem, hDTau2, hJNonneg, hIndexJ⟩ := hLAuxiliary2 ℚ K O ι.toRatAlgHom.fieldRange P.n
    (fun i => ⟨ι (τ₀ i), ⟨τ₀ i, rfl⟩⟩) T hQAux4 (is_trans_basis_field_range ι τ₀ hTauHalf)
  choose u hu using fun i => AlgHom.mem_fieldRange.1 (huPrimeMem i)
  have hu' : ∀ i, ι (u i) = u' i := hu
  have hcomp : ∀ a y, D a (ι y) = ι (P.shiftDerivation a y) := fun a =>
    derivation_map_eq_of_trans_basis ι (D a) (P.shiftDerivation a) τ₀ hTauHalf fun i => by
      rw [show ι (τ₀ i) = ((⟨ι (τ₀ i), ⟨τ₀ i, rfl⟩⟩ : ι.toRatAlgHom.fieldRange) : K) from rfl, hDTau2 a i, hDerivative a i]
      split_ifs <;> simp
  set J := logJacobian4 D u' with hJDef2
  have hJComp : ι (P.logJacobian2 u) = J := by
    rw [hJDef2, logJacobian4, ← Matrix.det_transpose, StatementData.Pair.logJacobian2, RingHom.map_det]
    congr 1
    ext i a
    simp only [Matrix.transpose_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_div₀,
      ← hu', hcomp]
  let D' : Fin P.n → Derivation k K K := fun a => toNumberFieldDerivation (D a)
  obtain ⟨-, homogeneousEvaluation⟩ := hEAux k K P.n
  obtain ⟨ev, homogeneousEvaluation⟩ := homogeneousEvaluation m D'
  have hDerivTau : ∀ a i, D' a (τ i) = if a = i then 1 else 0 := fun a i => by
    rw [to_number_field_derivation_apply, ← hτ' i]
    exact hDTau2 a i
  have hJac : ∀ w : Fin P.n → K, logJacobian4 D' w = logJacobian4 D w := fun w => by
    simp [logJacobian4, D', to_number_field_derivation_apply]
  have hf : ∀ i, f i / J ^ m = ∑ a, c i a * ∏ e, (logJacobian4 D (z i a e) / J) := fun i => by
    rw [coeff_eq_sum_mul_prod_jacobian_det D' ev homogeneousEvaluation τ hDerivTau (f i) (c i) (z i) (heq i), Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_div_assoc]
    simp [hJac]
  have hPosVal : O.valuation J ≠ 0 := (map_ne_zero _).2 hJNonneg
  have hLt : ∀ i a e j, O.valuation (z i a e j) ^ (component2 i a e j).elim 0 Δ.weight ≤ 1 := fun i a e j => by
    have := hStepCases i a e j
    cases hl : component2 i a e j with
    | none => simp
    | some rankIndex =>
      rw [hl] at this
      rcases this with h | ⟨hw, -⟩
      · exact pow_le_one' (valuation_le_one_of_is_equation Δ O hConstantsIntegral h) _
      · simp [hw]
  have hqLower : ∀ i a e, O.valuation (logJacobian4 D (z i a e) / J) ≤ 1 := fun i a e => by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 hPosVal)]
    exact (hIndexJ _ fun j => hT i a e j).1
  have hProductEq8 : ∀ i a e, (∏ j, O.valuation (z i a e j) ^ (component2 i a e j).elim 0 Δ.weight) *
      O.valuation (logJacobian4 D (z i a e) / J) ^ Δ.level ≤ 1 := fun i a e =>
    mul_le_one' (Finset.prod_le_one fun j _ => hLt i a e j) (pow_le_one' (hqLower i a e) _)
  refine ⟨u, ?_⟩
  have hLBound : P.logJacobian2 u ≠ 0 := fun h0 => hJNonneg (by rw [← hJComp, h0, map_zero])
  by_cases hunit : ∀ i, O.valuation (u' i) = 1
  ·
    obtain ⟨y, rfl, hy0, hy⟩ := finite_bddAbove O Δ.levelPos c z (fun i a e j => (component2 i a e j).elim 0 Δ.weight)
      (fun i a e => logJacobian4 D (z i a e) / J) hc (· = 1) 1 one_ne_zero rfl
      fun i a e => ⟨1, rfl, by simpa using hProductEq8 i a e⟩
    refine ⟨1, hLBound, one_ne_zero, fun i => ?_, Or.inl ⟨fun i => by rw [hu']; exact hunit i, rfl⟩⟩
    rw [hJComp, hf]
    exact hy i
  · push Not at hunit
    obtain ⟨i₀, hi₀⟩ := hunit
    have hu0 : u' i₀ ≠ 0 := fun h0 => hJNonneg (Matrix.det_eq_zero_of_column_eq_zero i₀ fun a => by simp [h0])
    obtain ⟨x₀, hxZeroNe, hx₀⟩ : ∃ x₀ : K, x₀ ≠ 0 ∧ O.valuation x₀ < 1 := by
      rcases lt_or_gt_of_ne hi₀ with hlt | hgt
      · exact ⟨u' i₀, hu0, hlt⟩
      · refine ⟨(u' i₀)⁻¹, inv_ne_zero hu0, ?_⟩
        rw [map_inv₀]
        exact inv_lt_one_of_one_lt₀ hgt
    let Good : K → Prop := fun y => ∃ x, O.valuation x < 1 ∧
      (y = x ^ Δ.level ∨ ∃ j, Δ.IsLocalEquationValue O j x ∧ y = x ^ Δ.weight j)
    have hValuationBound4 : ∀ i a e, ∃ y, Good y ∧ (∏ j, O.valuation (z i a e j) ^ (component2 i a e j).elim 0 Δ.weight) *
        O.valuation (logJacobian4 D (z i a e) / J) ^ Δ.level ≤ O.valuation y := by
      intro i a e
      by_cases hex : ∃ j, O.valuation (z i a e j) ≠ 1
      ·
        obtain ⟨j, hj⟩ := hex
        have hlj := hStepCases i a e j
        cases hl : component2 i a e j with
        | none => rw [hl] at hlj; exact absurd hlj hj
        | some rankIndex =>
          rw [hl] at hlj
          obtain hlj | ⟨hw, x, hx, hx1⟩ := hlj
          swap
          · exact ⟨x ^ Δ.weight rankIndex, ⟨x, hx1, Or.inr ⟨rankIndex, hx, rfl⟩⟩, by simpa [hw] using hProductEq8 i a e⟩
          replace hj := lt_of_le_of_ne (valuation_le_one_of_is_equation Δ O hConstantsIntegral hlj) hj
          refine ⟨z i a e j ^ Δ.weight rankIndex, ⟨z i a e j, hj, Or.inr ⟨rankIndex, hlj, rfl⟩⟩, ?_⟩
          calc _ ≤ (∏ j', O.valuation (z i a e j') ^ (component2 i a e j').elim 0 Δ.weight) * 1 :=
                mul_le_mul_right (pow_le_one' (hqLower i a e) _) _
            _ ≤ O.valuation (z i a e j) ^ (component2 i a e j).elim 0 Δ.weight := by
                rw [mul_one]
                exact prod_le_of_le_one _ (fun j' => hLt i a e j') j
            _ = O.valuation (z i a e j ^ Δ.weight rankIndex) := by rw [hl, map_pow]; rfl
      ·
        push Not at hex
        have hu1 : ∀ j, O.valuation (z i a e j) = 1 := hex
        have hlt : O.valuation (logJacobian4 D (z i a e) / J) < 1 := by
          rw [map_div₀, div_lt_one₀ (zero_lt_iff.2 hPosVal)]
          exact (hIndexJ _ fun j => hT i a e j).2 ⟨i₀, hi₀⟩ hu1
        refine ⟨(logJacobian4 D (z i a e) / J) ^ Δ.level, ⟨_, hlt, Or.inl rfl⟩, ?_⟩
        simp [hu1, map_pow]
    obtain ⟨y, hYAlgOfSize, hy0, hy⟩ := finite_bddAbove O Δ.levelPos c z (fun i a e j => (component2 i a e j).elim 0 Δ.weight)
      (fun i a e => logJacobian4 D (z i a e) / J) hc Good (x₀ ^ Δ.level) (pow_ne_zero _ hxZeroNe)
      ⟨x₀, hx₀, Or.inl rfl⟩ hValuationBound4
    refine ⟨y, hLBound, hy0, fun i => ?_, Or.inr hYAlgOfSize⟩
    rw [hJComp, hf]
    exact hy i

end ArithmeticCore.ImportedLogarithmicSpecialAck
