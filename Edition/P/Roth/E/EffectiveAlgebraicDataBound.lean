/- Reading edition
Builds a computable bound so every integer linear recurrence has its
exponential-polynomial data in a number field of degree at most k!, with integral,
house-bounded roots and coefficients and a common denominator.
-/

import P.Roth.C.ClassificationProofPlanStatements
import P.Roth.R.RecurrenceSequenceIterationFacts
import P.Roth.S.ShiftOperatorRecurrenceSolutions
import P.Roth.E.ExponentialPolynomialInterpolationBounds
import P.Roth.E.ExponentialPolynomialInitialVanishing
import P.Roth.R.RecurrenceRootIntegralityBound
import P.Roth.E.ExponentialPolynomialProgressionBounds
import P.Roth.S.SkolemPeriodAndBoundComputability
import P.Roth.N.NumberFieldTorsionOrderBound

noncomputable section

namespace ArithmeticCore.Roth2.Positivity2

open ArithmeticCore.Roth2.Subspace2 Polynomial

theorem charPoly_monic_natDegree {k : ℕ} (a : Fin k → ℤ) :
    (recurrenceCharPoly2 a).Monic ∧ (recurrenceCharPoly2 a).natDegree = k := by
  have hlt := degree_sum_fin_lt (fun i : Fin k => (a i : ℚ))
  refine ⟨monic_X_pow_sub hlt, ?_⟩
  unfold recurrenceCharPoly2
  apply natDegree_eq_of_degree_eq_some
  rw [degree_sub_eq_left_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow]

theorem charPoly_map_eq_reversed_map {k : ℕ} (a : Fin k → ℤ) (F : Type*) [Field F] [CharZero F] :
    (reverseStateCharacteristicPolynomial k fun i => a (Fin.rev i)).map (Int.castRingHom F) =
      (recurrenceCharPoly2 a).map (algebraMap ℚ F) := by
  unfold reverseStateCharacteristicPolynomial recurrenceCharPoly2
  simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
    Polynomial.map_mul, Polynomial.map_C, eq_intCast, map_intCast]
  congr 1
  exact Fintype.sum_equiv Fin.revPerm _ _ fun i => by simp

theorem isLinearRecurrence_cast {k : ℕ} {a : Fin k → ℤ} {u : ℕ → ℤ} (h : IsLinearRecurrence2 a u)
    (R : Type*) [CommRing R] : SatisfiesReverseStateRecurrence k (fun i => a (Fin.rev i)) fun m => (u m : R) := by
  intro m
  simp only
  rw [h m]
  push_cast
  exact Fintype.sum_equiv Fin.revPerm _ _ fun i => by simp

theorem torsionBound_mono {a b : ℕ} (h : a ≤ b) : torsionBound2 a ≤ torsionBound2 b := by
  unfold torsionBound2
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · obtain rfl : a = 0 := by omega
    exact le_rfl
  · calc (2 * a) ^ (a + 1) ≤ (2 * b) ^ (a + 1) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (2 * b) ^ (b + 1) := Nat.pow_le_pow_right (by omega) (by omega)

theorem root_of_unity_pow_skolemPeriod {K : Type} [Field K] [NumberField K] {k : ℕ}
    (hK : Module.finrank ℚ K ≤ k.factorial) {ζ : K} (hζ : ∃ m : ℕ, 0 < m ∧ ζ ^ m = 1) :
    ζ ^ skolemResiduePeriod k = 1 := by
  obtain ⟨L, hLBound, hFamily, hVanish2⟩ := exists_bounded_torsion_exponent K
  obtain ⟨d, hd⟩ := Nat.dvd_factorial hLBound (hFamily.trans (torsionBound_mono hK))
  rw [skolemResiduePeriod, hd, pow_mul, hVanish2 ζ hζ, one_pow]

theorem exists_numberField_expPoly_repr {k H : ℕ} {a : Fin k → ℤ} {u : ℕ → ℤ}
    (hu : BoundedRecurrenceData k H a u) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (σ : K →+* ℂ) (τ : K →+* K) (n : ℕ)
      (α : Fin n → K) (μ : Fin n → ℕ) (D : K) (P : Fin n → K[X]),
      Module.finrank ℚ K ≤ k.factorial ∧ (∀ x, σ (τ x) = starRingEnd ℂ (σ x)) ∧
      Function.Injective α ∧ (∀ i, α i ≠ 0) ∧ (∀ i, IsIntegralWithHouseBound (H + 1) (α i)) ∧
      ∑ i, μ i = k ∧ (∀ i, 0 < μ i) ∧ (∀ i, ∃ j, α j = τ (α i) ∧ μ j = μ i) ∧ D ≠ 0 ∧
      IsIntegralWithHouseBound (polyCoeffBound k H) D ∧ (∀ i, (P i).natDegree < μ i) ∧
      (∀ i j, IsIntegralWithHouseBound (polyCoeffBound k H) ((P i).coeff j)) ∧
      ∀ m, D * (u m : K) = exponentialPolynomialValue α P m := by
  classical
  obtain ⟨hrec, h0, ha, hu0⟩ := hu
  obtain ⟨hfm, hfDegree⟩ := charPoly_monic_natDegree a
  set f := recurrenceCharPoly2 a with hf
  have hsplit : (f.map (algebraMap ℚ ℂ)).Splits := IsAlgClosed.splits _
  let M : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (f.rootSet ℂ)
  have hSAux5 : IsSplittingField ℚ M f := IntermediateField.adjoin_rootSet_isSplittingField hsplit
  have : FiniteDimensional ℚ M := IsSplittingField.finiteDimensional M f
  have : NumberField M := NumberField.mk
  have hdeg : Module.finrank ℚ M ≤ k.factorial := by
    rw [(IsSplittingField.algEquiv M f).toLinearEquiv.finrank_eq]
    have : CharZero f.SplittingField :=
      charZero_of_injective_algebraMap (algebraMap ℚ f.SplittingField).injective
    have hSplit7 : (f.map (algebraMap ℚ f.SplittingField)).Splits := SplittingField.splits f
    have : Fact ((f.map (algebraMap ℚ f.SplittingField)).Splits) := ⟨hSplit7⟩
    have : IsGalois ℚ f.SplittingField := { }
    have h1 : Nat.card f.Gal = Module.finrank ℚ f.SplittingField :=
      IsGalois.card_aut_eq_finrank ℚ f.SplittingField
    rw [← h1]
    calc Nat.card f.Gal ≤ Nat.card (Equiv.Perm (f.rootSet f.SplittingField)) :=
          Nat.card_le_card_of_injective _ (Polynomial.Gal.galActionHom_injective f _)
      _ = (Nat.card (f.rootSet f.SplittingField)).factorial := Nat.card_perm
      _ ≤ k.factorial := Nat.factorial_le (by
          rw [← hfDegree, Nat.card_coe_set_eq]; exact ncard_rootSet_le f _)
  let c : ℂ →ₐ[ℚ] ℂ := (starRingEnd ℂ).toRatAlgHom
  have hconj : ∀ x ∈ M, starRingEnd ℂ x ∈ M := by
    intro x hx
    have hMapEq12 : M.map c ≤ M := by
      change (IntermediateField.adjoin ℚ (f.rootSet ℂ)).map c ≤ _
      rw [IntermediateField.adjoin_map, IntermediateField.adjoin_le_iff]
      rintro _ ⟨z, hz, rfl⟩
      apply IntermediateField.subset_adjoin
      rw [mem_rootSet] at hz ⊢
      refine ⟨hz.1, ?_⟩
      rw [Polynomial.aeval_algHom_apply, hz.2, map_zero]
    exact hMapEq12 ⟨x, hx, rfl⟩
  let σ : M →+* ℂ := (IntermediateField.val M).toRingHom
  let τ : M →+* M := ((starRingEnd ℂ).comp σ).codRestrict M (fun x => hconj _ x.2)
  have hστ : ∀ x, σ (τ x) = starRingEnd ℂ (σ x) := fun x => rfl
  set g := f.map (algebraMap ℚ M) with hg
  have hgSplits : g.Splits := IsSplittingField.splits M f
  have hgDegree : g.natDegree = k := by rw [hg, natDegree_map, hfDegree]
  have hgCard : Multiset.card g.roots = k := by rw [← hgSplits.natDegree_eq_card_roots, hgDegree]
  have hg0 : g ≠ 0 := (hfm.map (algebraMap ℚ M)).ne_zero
  have hSign5 : (reverseStateCharacteristicPolynomial k fun i => a (Fin.rev i)).map (Int.castRingHom M) = g :=
    charPoly_map_eq_reversed_map a M
  have hRealization : ∀ x : M, aeval x (reverseStateCharacteristicPolynomial k fun i => a (Fin.rev i)) = g.eval x := fun x => by
    rw [← hSign5]; exact (eval_map_algebraMap _ _).symm
  let S := g.roots.toFinset
  let e := S.equivFin.symm
  let α : Fin S.card → M := fun s => e s
  have hinj : Function.Injective α := Subtype.val_injective.comp e.injective
  have hRoot5 : ∀ s, g.eval (α s) = 0 := fun s =>
    (mem_roots hg0).1 (Multiset.mem_toFinset.1 (e s).2)
  have hNonzero : ∀ s, α s ≠ 0 := fun s h => by
    have := hRoot5 s
    rw [h, ← coeff_zero_eq_eval_zero, hg, coeff_map] at this
    exact h0 ((map_eq_zero_iff _ (algebraMap ℚ M).injective).1 this)
  have hRootBound : ∀ s, IsIntegralWithHouseBound (H + 1) (α s) := fun s =>
    recurrence_root_integral_bounded M k H _ (fun i => ha _) (α s) (by rw [hRealization]; exact hRoot5 s)
  let μ : Fin S.card → ℕ := fun s => g.roots.count (α s)
  have hμ : ∑ s, μ s = k := by
    rw [← hgCard, ← Multiset.toFinset_sum_count_eq,
      ← Finset.sum_coe_sort S (fun b => g.roots.count b)]
    exact Equiv.sum_comp e (fun b : S => g.roots.count (b : M))
  have hMuPos : ∀ s, 0 < μ s := fun s => Multiset.count_pos.2 (Multiset.mem_toFinset.1 (e s).2)
  obtain ⟨D, P, hD, hDBound6, hNatDegEq, hPc, hPe⟩ := interpolation_bound_of_uniqueness exp_poly_initial_vanishing M k H _ α
    μ (fun i : Fin k => u i) hinj hNonzero hRootBound hμ (fun i => hu0 i i.2)
  have hPrimePowLe : ∀ s, (P s).natDegree < μ s := fun s => by
    by_cases h : P s = 0
    · simp [h, hMuPos s]
    · exact (natDegree_lt_iff_degree_lt h).2 (hNatDegEq s)
  have h1 : SatisfiesReverseStateRecurrence k (fun i => a (Fin.rev i)) fun m => D * (u m : M) := by
    intro m
    have := isLinearRecurrence_cast hrec M m
    simp only at this ⊢
    rw [this, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hExp : ∀ m : ℕ, exponentialPolynomialValue α P m =
      ∑ s, ∑ j ∈ Finset.range (μ s), (P s).coeff j * ((m : M) ^ j * α s ^ m) := by
    intro m
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [eval_eq_sum_range' (hPrimePowLe s), Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h2 : SatisfiesReverseStateRecurrence k (fun i => a (Fin.rev i)) (exponentialPolynomialValue α P) := by
    intro m
    simp only [hExp, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    have := polyExpSeq_satisfies_recurrence M k (fun i => a (Fin.rev i)) (α s) (μ s) (hNonzero s)
      (by rw [hSign5]; simp only [μ]; rw [count_roots]; exact pow_rootMultiplicity_dvd _ _) j
      (Finset.mem_range.1 hj) m
    simp only at this
    rw [this, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have imported_bound_spec := rec_seq_initial_recurrence_unique.2 M k (fun i => a (Fin.rev i)) _ _ h1 h2
    (fun m hm => hPe ⟨m, hm⟩)
  have hTauSize : g.map τ = g := by
    rw [hg, Polynomial.map_map]
    congr 1
    exact RingHom.ext_rat _ _
  have hTauRoot : ∀ x : M, g.eval x = 0 → g.eval (τ x) = 0 := fun x hx => by
    rw [← hTauSize, eval_map, eval₂_hom, hx, map_zero]
  have hRootCountInvariant : ∀ x : M, g.roots.count (τ x) = g.roots.count x := fun x => by
    have hMapEq12 : g.roots.map τ = g.roots := by
      rw [roots_map_of_injective_of_card_eq_natDegree τ.injective (by rw [hgCard, hgDegree]), hTauSize]
    calc g.roots.count (τ x) = (g.roots.map τ).count (τ x) := by rw [hMapEq12]
      _ = g.roots.count x := Multiset.count_map_eq_count' _ _ τ.injective x
  have hTauAlpha : ∀ s, ∃ t, α t = τ (α s) ∧ μ t = μ s := fun s => by
    have hm : τ (α s) ∈ S := Multiset.mem_toFinset.2 ((mem_roots hg0).2 (hTauRoot _ (hRoot5 s)))
    have hα : α (e.symm ⟨τ (α s), hm⟩) = τ (α s) := by simp [α]
    refine ⟨e.symm ⟨τ (α s), hm⟩, hα, ?_⟩
    simp only [μ]
    rw [hα, hRootCountInvariant]
  exact ⟨M, inferInstance, inferInstance, σ, τ, S.card, α, μ, D, P, hdeg, hστ, hinj, hNonzero, hRootBound, hμ,
    hMuPos, hTauAlpha, hD, hDBound6, hPrimePowLe, hPc, fun m => congrFun imported_bound_spec m⟩


theorem houseBound_mono {K : Type*} [Field K] {R R' : ℝ} {x : K} (h : R ≤ R')
    (hx : IsIntegralWithHouseBound R x) : IsIntegralWithHouseBound R' x :=
  ⟨hx.1, fun φ => (hx.2 φ).trans h⟩

theorem ringHom_map_expPolySum {F E : Type*} [Field F] [Field E] (φ : F →+* E) {n : ℕ} (α : Fin n → F)
    (P : Fin n → F[X]) (m : ℕ) :
    φ (exponentialPolynomialValue α P m) = exponentialPolynomialValue (fun i => φ (α i)) (fun i => (P i).map φ) m := by
  unfold exponentialPolynomialValue
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, eval_map, ← map_natCast φ m, eval₂_hom]

def algebraicDataBound (k H : ℕ) : ℕ :=
  polyCoeffBound k H + (H + 1) ^ skolemResiduePeriod k + zeroThreshold k H

theorem algebraicDataBound_spec : AlgebraicDataBoundWith algebraicDataBound := by
  intro k H a u hu
  obtain ⟨K, _, _, σ, τ, n, α, μ, D, P, hdeg, hστ, hinj, hNonzero, hRootBound, hμ, hMuPos, -, hD, hDBound6, hPrimePowLe,
    hPc, hPe⟩ := exists_numberField_expPoly_repr hu
  refine ⟨K, inferInstance, inferInstance, σ, τ, hdeg, hστ, fun r hr => ?_⟩
  have hL : 0 < skolemResiduePeriod k := Nat.factorial_pos _
  have hKAux8 : ∀ i, μ i ≤ k := fun i =>
    hμ ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hnk : n ≤ k := by
    calc n = ∑ _i : Fin n, 1 := by simp
      _ ≤ ∑ i, μ i := Finset.sum_le_sum fun i _ => hMuPos i
      _ = k := hμ
  obtain ⟨n', β, Q, -, hβ, hQNonneg, -, hBetaBound, hQb, hQe⟩ := exp_poly_progression_bound K k H
    (skolemResiduePeriod k) (polyCoeffBound k H) n α P hnk hinj hNonzero hRootBound
    (fun i => (hPrimePowLe i).trans_le (hKAux8 i)) hPc hL (fun ζ hζ => root_of_unity_pow_skolemPeriod hdeg hζ) r hr
  have hB1 : (polyCoeffBound k H : ℝ) ≤ algebraicDataBound k H := by
    exact_mod_cast (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have hTwoLe : (((H + 1) ^ skolemResiduePeriod k : ℕ) : ℝ) ≤ algebraicDataBound k H := by
    exact_mod_cast (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have hProbBound : (zeroSetConst k H (skolemResiduePeriod k) (polyCoeffBound k H) : ℝ) ≤
      algebraicDataBound k H := by
    exact_mod_cast Nat.le_add_left _ _
  have hSigmaDNe : σ D ≠ 0 := (map_ne_zero σ).2 hD
  refine ⟨n', β, Q, D, hD, houseBound_mono hB1 hDBound6,
    fun i => houseBound_mono hTwoLe (hBetaBound i),
    fun i j => houseBound_mono hProbBound (hQb i j), ?_, fun i => (map_ne_zero σ).2 (hβ.1 i),
    fun i => ?_, fun m => ?_⟩
  · intro i j h
    by_contra hij
    apply hβ.2 i j hij 1 one_pos
    rw [σ.injective h, pow_one, div_self (hβ.1 j)]
  · exact mul_ne_zero (C_ne_zero.2 (inv_ne_zero hSigmaDNe))
      ((Polynomial.map_ne_zero_iff σ.injective).2 (hQNonneg i))
  · have hσ := congrArg σ ((hPe (skolemResiduePeriod k * m + r)).trans (hQe m))
    rw [map_mul, map_intCast, ringHom_map_expPolySum] at hσ
    unfold exponentialPolynomialValue at hσ ⊢
    simp only [eval_mul, eval_C, mul_assoc, ← Finset.mul_sum]
    rw [← hσ, ← mul_assoc, inv_mul_cancel₀ hSigmaDNe, one_mul]

theorem primrec_nat_pow4 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := by
  refine (Primrec.nat_rec (f := fun _ : ℕ => 1) (g := fun a p => p.2 * a) (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)).of_eq fun a b => ?_
  induction b with
  | zero => rfl
  | succ b ih => simp only [ih, pow_succ]

theorem primrec_factorial : Primrec Nat.factorial := by
  refine (Primrec.nat_rec' (f := id) (g := fun _ : ℕ => 1) (h := fun _ p => (p.1 + 1) * p.2)
    Primrec.id (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1))
      (Primrec.snd.comp Primrec.snd))).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp only [id, Nat.factorial_succ] at ih ⊢; rw [ih]

theorem algebraicDataBound_computable : Computable₂ algebraicDataBound := by
  have add : ∀ {f g : ℕ × ℕ → ℕ}, Computable f → Computable g → Computable fun p => f p + g p :=
    fun hf hg => Primrec.nat_add.to_comp.comp hf hg
  have mul : ∀ {f g : ℕ × ℕ → ℕ}, Computable f → Computable g → Computable fun p => f p * g p :=
    fun hf hg => Primrec.nat_mul.to_comp.comp hf hg
  have pow : ∀ {f g : ℕ × ℕ → ℕ}, Computable f → Computable g → Computable fun p => f p ^ g p :=
    fun hf hg => primrec_nat_pow4.to_comp.comp hf hg
  have hk : Computable fun p : ℕ × ℕ => p.1 := Computable.fst
  have hH : Computable fun p : ℕ × ℕ => p.2 := Computable.snd
  have hL : Computable fun p : ℕ × ℕ => skolemResiduePeriod p.1 :=
    (computable_skolem_period_and_bounds (fun _ _ _ => 0) (fun _ _ => 0) (Computable.const 0)
      (Computable.const 0)).1.comp hk
  have hC : Computable fun p : ℕ × ℕ => polyCoeffBound p.1 p.2 := by
    unfold polyCoeffBound
    exact mul (primrec_factorial.to_comp.comp hk)
      (pow (mul (pow hk hk) (pow (add hH (.const 1)) hk)) hk)
  have hS : Computable fun p : ℕ × ℕ => zeroThreshold p.1 p.2 := by
    unfold zeroThreshold zeroSetConst
    exact mul (mul (mul (pow hk (.const 2)) (pow (add hH (.const 1)) hL))
      (pow (mul (.const 2) hL) hk)) hC
  exact add (add hC (pow (add hH (.const 1)) hL)) hS

theorem algebraic_data_bound_effective : AlgebraicDataBoundEffective :=
  ⟨algebraicDataBound, algebraicDataBound_computable, algebraicDataBound_spec⟩

end ArithmeticCore.Roth2.Positivity2
