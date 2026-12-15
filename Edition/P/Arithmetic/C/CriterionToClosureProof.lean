/- Reading edition
Produces for each element of bounded size a separable bounded polynomial relation,
normalizes it to a monic one with controlled coefficients, and deduces algebraicity used
in the closure step.
-/

module
public import P.Arithmetic.S.ShiftChainIterationAndJacobianBounds
public import P.Arithmetic.I.IntegralityOfRootLogDerivatives
public import P.Vojta.B.BoundedIntegerPolynomialClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.EffectiveTranscendence
open StatementData MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.EffectiveHeights.LiftedPairHeightBounds ArithmeticCore.EffectiveDerivationBounds.Algebraic2
open Fintype (card)

namespace CriterionToClosureStep

variable {M γ : Type} [Field M] [CharZero M]

theorem aeval_option_elim_eq_eval_map (x : M) (y : γ → M) (H : MvPolynomial (Option γ) ℤ) :
    aeval (fun o : Option γ => o.elim x y) H = ((optionEquivLeft ℤ γ H).map (aeval y).toRingHom).eval x := by
  induction H using MvPolynomial.induction_on with
  | C r => simp [optionEquivLeft_C]
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => cases o <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some]

theorem aeval_int_injective {y : γ → M} (hy : AlgebraicIndependent ℚ y) :
    Function.Injective (aeval y : MvPolynomial γ ℤ →ₐ[ℤ] M) :=
  hy.restrictScalars (K := ℚ) (algebraMap ℤ ℚ).injective_int

theorem bounded_nsmul3 {σ : Type} {g h c : ℕ} {F : MvPolynomial σ ℤ} (hF : Bounded2 g F) (hc : c ≤ 2 ^ h) :
    Bounded2 (h + g) (c • F) := by
  have hC : Bounded2 h (C (c : ℤ) : MvPolynomial σ ℤ) :=
    (polynomial_bound_properties2 σ σ h h 0 0).2.2.2.1 c (by simpa using hc)
  have e : c • F = C (c : ℤ) * F := by rw [map_natCast, nsmul_eq_mul]
  rw [e]
  exact (polynomial_bound_properties2 σ σ h g (C (c : ℤ)) F).2.2.2.2.2.2.1 hC hF

theorem bounded_coeff_iterate_derivative {g : ℕ} {Q : Polynomial (MvPolynomial γ ℤ)} (hQ : UnivariateCoefficientBound g Q)
    (j n : ℕ) : Bounded2 (g * g + g) ((Polynomial.derivative^[j] Q).coeff n) := by
  rw [Polynomial.coeff_iterate_derivative]
  by_cases h0 : Q.coeff (n + j) = 0
  · rw [h0, smul_zero]
    exact (polynomial_bound_properties2 γ γ _ 0 0 0).2.1
  have hle : n + j ≤ g := (Polynomial.le_natDegree_of_ne_zero h0).trans hQ.1
  refine bounded_nsmul3 (hQ.2 _) ?_
  calc (n + j).descFactorial j ≤ (n + j) ^ j := Nat.descFactorial_le_pow _ _
    _ ≤ (2 ^ g) ^ j := Nat.pow_le_pow_left (hle.trans Nat.lt_two_pow_self.le) j
    _ ≤ (2 ^ g) ^ g := Nat.pow_le_pow_right (Nat.two_pow_pos g) (by omega)
    _ = 2 ^ (g * g) := by rw [← pow_mul]

theorem exists_separable_bounded_relation {y : γ → M} (hy : AlgebraicIndependent ℚ y) {g : ℕ} {x : M} (hx : AlgOfSize2 g y x) :
    ∃ P : Polynomial (MvPolynomial γ ℤ), P.natDegree ≤ g ∧
      (∀ j n, Bounded2 (g * g + g) ((Polynomial.derivative^[j] P).coeff n)) ∧ aeval y P.leadingCoeff ≠ 0 ∧
        (P.map (aeval y).toRingHom).eval x = 0 ∧ (P.map (aeval y).toRingHom).derivative.eval x ≠ 0 := by
  classical
  obtain ⟨H, hHNonneg, hErrorBound, hHx⟩ := hx
  set Q := optionEquivLeft ℤ γ H with hQEq2
  have hQ : UnivariateCoefficientBound g Q := (polynomial_bound_properties2 γ γ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 H hErrorBound
  set f : MvPolynomial γ ℤ →+* M := (aeval y).toRingHom with hfDef
  have hf : Function.Injective f := aeval_int_injective hy
  have hQNonneg : Q ≠ 0 := fun h => hHNonneg ((optionEquivLeft ℤ γ).injective (h.trans (map_zero _).symm))
  set qMap := Q.map f with hQMapDef
  have hQAux25 : qMap ≠ 0 := by rw [Ne, hQMapDef, Polynomial.map_eq_zero_iff hf]; exact hQNonneg
  have hQEvalZero3 : qMap.eval x = 0 := by rw [hQMapDef, hfDef, ← aeval_option_elim_eq_eval_map]; exact hHx
  have ex : ∃ j, (Polynomial.derivative^[j] qMap).eval x ≠ 0 := by
    refine ⟨qMap.natDegree, ?_⟩
    have hdeg : (Polynomial.derivative^[qMap.natDegree] qMap).natDegree ≤ 0 :=
      (Polynomial.natDegree_iterate_derivative qMap qMap.natDegree).trans (by omega)
    rw [Polynomial.eq_C_of_natDegree_le_zero hdeg, Polynomial.eval_C, Polynomial.coeff_iterate_derivative,
      zero_add, Nat.descFactorial_self]
    exact smul_ne_zero (Nat.factorial_ne_zero _) (Polynomial.leadingCoeff_ne_zero.2 hQAux25)
  have hm0 : Nat.find ex ≠ 0 := fun h => (h ▸ Nat.find_spec ex) hQEvalZero3
  set k := Nat.find ex - 1
  have hk : (Polynomial.derivative^[k] qMap).eval x = 0 := not_not.1 (Nat.find_min ex (by omega))
  have hkBound5 : (Polynomial.derivative (Polynomial.derivative^[k] qMap)).eval x ≠ 0 := by
    rw [← Function.iterate_succ_apply' Polynomial.derivative k qMap]
    have hk' : k.succ = Nat.find ex := by omega
    rw [hk']
    exact Nat.find_spec ex
  have hPm : (Polynomial.derivative^[k] Q).map f = Polynomial.derivative^[k] qMap :=
    (Polynomial.iterate_derivative_map Q f k).symm
  have hP0 : Polynomial.derivative^[k] Q ≠ 0 := by
    rintro h
    rw [h, Polynomial.map_zero] at hPm
    rw [← hPm, Polynomial.derivative_zero, Polynomial.eval_zero] at hkBound5
    exact hkBound5 rfl
  refine ⟨Polynomial.derivative^[k] Q, (Polynomial.natDegree_iterate_derivative Q k).trans (by have := hQ.1; omega),
    fun j n => ?_, ?_, by rw [hPm]; exact hk, by rw [hPm]; exact hkBound5⟩
  · rw [← Function.iterate_add_apply]
    exact bounded_coeff_iterate_derivative hQ _ n
  · have := hf.ne (Polynomial.leadingCoeff_ne_zero.2 hP0)
    rwa [map_zero] at this

theorem normalized_map_monic {y : γ → M} {P : Polynomial (MvPolynomial γ ℤ)} (hl : aeval y P.leadingCoeff ≠ 0) :
    (P.map (aeval y).toRingHom * Polynomial.C (aeval y P.leadingCoeff)⁻¹).Monic := by
  have e : (P.map (aeval y).toRingHom).leadingCoeff = aeval y P.leadingCoeff :=
    Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ hl
  rw [← e]
  exact Polynomial.monic_mul_leadingCoeff_inv fun h => hl (by rw [← e, h, Polynomial.leadingCoeff_zero])

theorem normalized_coeff_quotOfSize {y : γ → M} {s : ℕ} {P : Polynomial (MvPolynomial γ ℤ)} (hb : ∀ n, Bounded2 s (P.coeff n))
    (hl : aeval y P.leadingCoeff ≠ 0) (n : ℕ) :
    QuotOfSize2 s y ((P.map (aeval y).toRingHom * Polynomial.C (aeval y P.leadingCoeff)⁻¹).coeff n) := by
  refine ⟨P.coeff n, P.leadingCoeff, hb n, hb _, hl, ?_⟩
  rw [Polynomial.coeff_mul_C, Polynomial.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  field_simp

theorem is_algebraic_of_alg_of_size {y : γ → M} (hy : AlgebraicIndependent ℚ y) {g : ℕ} {x : M} (hx : AlgOfSize2 g y x) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) x := by
  obtain ⟨H, hHNonneg, -, hHx⟩ := hx
  by_contra h
  have hind := (hy.option_iff_transcendental x).2 h
  have hMapEq12 : MvPolynomial.map (algebraMap ℤ ℚ) H = 0 :=
    hind (by rw [MvPolynomial.aeval_map_algebraMap, map_zero]; exact hHx)
  exact hHNonneg (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (hMapEq12.trans (map_zero _).symm))

theorem is_algebraic_aeval_option_elim {y : γ → M} {x : M} (hx : IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) x)
    (F : MvPolynomial (Option γ) ℤ) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) (aeval (fun o : Option γ => o.elim x y) F) := by
  induction F using MvPolynomial.induction_on with
  | C r =>
    simpa using isAlgebraic_algebraMap (A := M) (r : Algebra.adjoin ℚ (Set.range y))
  | add p q hp hq =>
    rw [map_add]
    exact hp.add hq
  | mul_X p o hp =>
    rw [map_mul]
    refine hp.mul ?_
    cases o with
    | none => simpa using hx
    | some i =>
      simpa using isAlgebraic_algebraMap (A := M)
        (⟨y i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Algebra.adjoin ℚ (Set.range y))

theorem twice_quadratic_add_two_le_growth {a : ℕ} {G : ℕ → ℕ} (hT : ShiftChainCondition a G) (g : ℕ) : 2 * (g * g + g) + 2 ≤ G g := by
  refine le_trans ?_ ((Nat.pow_le_pow_left (by omega : g + 2 ≤ a + g + 2) 4).trans (hT.pow_four_le g))
  have h : (g + 2) ^ 4 = (g + 2) ^ 2 * (g + 2) ^ 2 := by ring
  have h2 : 2 ≤ (g + 2) ^ 2 := le_trans (by omega : 2 ≤ g + 2) (Nat.le_self_pow (by norm_num) _)
  have h3 : 2 * (g * g + g) + 2 ≤ (g + 2) ^ 2 * 2 := by
    rw [show (g + 2) ^ 2 = (g + 2) * (g + 2) by ring]
    nlinarith
  rw [h]
  exact h3.trans (Nat.mul_le_mul_left _ h2)

end CriterionToClosureStep

open CriterionToClosureStep in
theorem criterion_to_closure_step2 : CriterionToClosureStep := by
  intro hUpperEstimate alg_of_size_finite_card_le2 a G G' hStep17 M γ ι _ _ _ O n g t e ξ R hO ht hn he hR
  have hT := hStep17.1
  set y : γ → M := t ∘ e with hyDef
  have hy : AlgebraicIndependent ℚ y := ht.1.comp e he
  have additionLawsExistIff := hT.field M n t ht hn
  have hγ : card γ ≤ a := (Fintype.card_le_of_injective e he).trans (by rw [Fintype.card_fin]; exact hn)
  have coef : ∀ D : Derivation ℚ M M, (∀ j, ∃ q : ℚ, D (ξ j) = q • ξ j) → ∀ {s : ℕ} {c : M}, s ≤ G' g → c ≠ 0 →
      QuotOfSize2 s y c → (c ∈ R ∨ c⁻¹ ∈ R) ∧ IsIntegral R (D c / c) := by
    rintro D hD s c hs hc ⟨u, v, hu, hWitness, hNz2, huv⟩
    have hu0 : aeval y u ≠ 0 := fun h => hc ((mul_eq_zero.1 (huv.trans h)).resolve_left hNz2)
    have hq : QuotOfSize2 (G' g) y c := ⟨u, v, polynomial_bound_mono hs hu, polynomial_bound_mono hs hWitness, hNz2, huv⟩
    have hq5 : QuotOfSize2 (G' g) y c⁻¹ :=
      ⟨v, u, polynomial_bound_mono hs hWitness, polynomial_bound_mono hs hu, hu0, by rw [← huv, mul_assoc, mul_inv_cancel₀ hc, mul_one]⟩
    refine ⟨?_, (hR.2.2.2 D hD).2 c hq⟩
    rcases O.mem_or_inv_mem c with h | h
    · exact Or.inl (hR.2.2.1 c hq h)
    · exact Or.inr (hR.2.2.1 c⁻¹ hq5 h)
  have hlog : ∀ D : Derivation ℚ M M, (∀ j, ∃ q : ℚ, D (ξ j) = q • ξ j) → ∀ x : M, AlgOfSize2 g y x →
      IsIntegral R (D x / x) := by
    intro D hD x hx
    by_cases hx0 : x = 0
    · rw [hx0, div_zero]
      exact isIntegral_zero
    obtain ⟨P, hPdeg, hPb, hPl, hPx, hNatDegEq⟩ := exists_separable_bounded_relation hy hx
    set p := P.map (aeval y).toRingHom * Polynomial.C (aeval y P.leadingCoeff)⁻¹ with hPEq9
    have hpPow : p.Monic := normalized_map_monic hPl
    have hpx : p.eval x = 0 := by rw [hPEq9, Polynomial.eval_mul, hPx, zero_mul]
    have hpd : p.derivative.eval x = (P.map (aeval y).toRingHom).derivative.eval x * (aeval y P.leadingCoeff)⁻¹ := by
      rw [hPEq9, Polynomial.derivative_mul, Polynomial.derivative_C, mul_zero, add_zero, Polynomial.eval_mul,
        Polynomial.eval_C]
    have hd : p.derivative.eval x ≠ 0 := by
      rw [hpd]
      exact mul_ne_zero hNatDegEq (inv_ne_zero hPl)
    set A : MvPolynomial (Option γ) ℤ := rename some P.leadingCoeff with hADef2
    set B : MvPolynomial (Option γ) ℤ := X none * (optionEquivLeft ℤ γ).symm (Polynomial.derivative P) with hBDef4
    have hUpper4 : aeval (fun o : Option γ => o.elim x y) A = aeval y P.leadingCoeff := by
      rw [hADef2, aeval_rename]
      rfl
    have hGramLower : aeval (fun o : Option γ => o.elim x y) B = x * (P.map (aeval y).toRingHom).derivative.eval x := by
      rw [hBDef4, map_mul, aeval_X, aeval_option_elim_eq_eval_map, AlgEquiv.apply_symm_apply, ← Polynomial.derivative_map]
      rfl
    have hB0 : aeval (fun o : Option γ => o.elim x y) B ≠ 0 := by
      rw [hGramLower]
      exact mul_ne_zero hx0 hNatDegEq
    have hBA : aeval (fun o : Option γ => o.elim x y) B * (x * p.derivative.eval x)⁻¹ =
        aeval (fun o : Option γ => o.elim x y) A := by
      rw [hGramLower, hUpper4, hpd]
      field_simp
    have hsA : Bounded2 (g * g + g) A :=
      (polynomial_bound_properties2 γ (Option γ) (g * g + g) 0 P.leadingCoeff 0).2.2.2.2.2.2.2.2.2.1 (hPb 0 P.natDegree) some
    have hsB : Bounded2 (2 * (g * g + g) + 2) B := by
      have hB' : Bounded2 (2 * (g * g + g) + 1) ((optionEquivLeft ℤ γ).symm (Polynomial.derivative P)) := by
        refine (polynomial_bound_properties2 γ γ (g * g + g) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ ?_
        rw [AlgEquiv.apply_symm_apply]
        exact ⟨(Polynomial.natDegree_derivative_le P).trans ((Nat.sub_le _ _).trans (hPdeg.trans (Nat.le_add_left _ _))),
          fun k => hPb 1 k⟩
      have hX1 : Bounded2 1 (X none : MvPolynomial (Option γ) ℤ) := (polynomial_bound_properties2 (Option γ) (Option γ) 1 1 0 0).2.2.1 none
      have := (polynomial_bound_properties2 (Option γ) (Option γ) 1 (2 * (g * g + g) + 1) (X none) _).2.2.2.2.2.2.1 hX1 hB'
      rwa [show 1 + (2 * (g * g + g) + 1) = 2 * (g * g + g) + 2 by ring] at this
    have hAtomCount2 := twice_quadratic_add_two_le_growth hT g
    have hquot : QuotOfSize2 (G g) (fun o : Option γ => o.elim x y) (x * p.derivative.eval x)⁻¹ :=
      ⟨A, B, polynomial_bound_mono (by linarith) hsA, polynomial_bound_mono hAtomCount2 hsB, hB0, hBA⟩
    have hxt : AlgOfSize2 g t x := by
      obtain ⟨H, hHNonneg, hErrorBound, hHx⟩ := hx
      refine ⟨rename (Option.map e) H, fun h => hHNonneg (rename_injective _ (Option.map_injective he)
        (h.trans (map_zero _).symm)), (polynomial_bound_properties2 (Option γ) (Option (Fin n)) g 0 H 0).2.2.2.2.2.2.2.2.2.1 hErrorBound _, ?_⟩
      have hcomp : (fun o : Option (Fin n) => o.elim x t) ∘ Option.map e = fun o : Option γ => o.elim x y := by
        funext o
        cases o <;> rfl
      rw [aeval_rename, hcomp]
      exact hHx
    have am := hT.independence3 ⟨M, Fin n, t, ht.1⟩ g x x hxt hxt
    have hwt : ∀ l, AlgOfSize2 (G g) t ((fun o : Option γ => o.elim x y) l) := by
      rintro (_ | i)
      · exact alg_of_size_mono2 (hT.le_growth_iterate 1 g) hxt
      · exact am.2.2.2.2.1 (e i)
    have hcard : card (Option γ) ≤ (a + 2) ^ 2 := by
      rw [Fintype.card_option]
      nlinarith
    have hValBetaLt := additionLawsExistIff.quot (G g) (Option γ) _ _ hcard hwt hquot
    have halg : IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) (x * p.derivative.eval x)⁻¹ := by
      have hxa := is_algebraic_of_alg_of_size hy hx
      have hBetaEq : (x * p.derivative.eval x)⁻¹ =
          aeval (fun o : Option γ => o.elim x y) A / aeval (fun o : Option γ => o.elim x y) B :=
        eq_div_of_mul_eq hB0 (by rw [mul_comm]; exact hBA)
      rw [hBetaEq, div_eq_mul_inv]
      exact (is_algebraic_aeval_option_elim hxa A).mul (IsAlgebraic.inv_iff.2 (is_algebraic_aeval_option_elim hxa B))
    have hBetaY := additionLawsExistIff.base (G (G g)) γ y _ hy (fun l => alg_of_size_mono2 (hT.le_growth_iterate 1 _) (hwt (some l))) hValBetaLt halg
    obtain ⟨Q, -, hQb, hQl, hQx, -⟩ := exists_separable_bounded_relation hy hBetaY
    set q := Q.map (aeval y).toRingHom * Polynomial.C (aeval y Q.leadingCoeff)⁻¹ with hqDef
    have hqm : q.Monic := normalized_map_monic hQl
    have hEvalQ2 : q.eval (x * p.derivative.eval x)⁻¹ = 0 := by rw [hqDef, Polynomial.eval_mul, hQx, zero_mul]
    have hs1 : g * g + g ≤ G' g := by
      have h1 : G g ≤ G' g := hStep17.le (i := 1) (b := g) (b' := g) (by norm_num) le_rfl
      linarith
    have hSqrtLe4 : G (G (G g)) * G (G (G g)) + G (G (G g)) ≤ G' g := by
      have h4 : G (G (G (G g))) ≤ G' g := hStep17.le (i := 4) (b := g) (b' := g) (by norm_num) le_rfl
      have := twice_quadratic_add_two_le_growth hT (G (G (G g)))
      linarith
    refine integral_log_deriv_of_simple_root D hUpperEstimate hR.1 (hR.2.2.2 D hD).1 hpPow hqm ?_ hx0 hpx hd hEvalQ2
    rintro c (hc | hc) <;> obtain ⟨k, hk, rfl⟩ := Polynomial.mem_coeffs_iff.1 hc
    · exact coef D hD hs1 (Polynomial.mem_support_iff.1 hk) (normalized_coeff_quotOfSize (fun n => hPb 0 n) hPl k)
    · exact coef D hD hSqrtLe4 (Polynomial.mem_support_iff.1 hk) (normalized_coeff_quotOfSize (fun n => hQb 0 n) hQl k)
  have hfin : {x | AlgOfSize2 g y x ∧ x ∈ O}.Finite := (alg_of_size_finite_card_le2 M γ g y hy).1.subset fun x hx => hx.1
  set T := hfin.toFinset
  have hMemT : ∀ x, x ∈ (T : Set M) ↔ AlgOfSize2 g y x ∧ x ∈ O := fun x => by simp [T]
  let O' : Subalgebra ℚ M := { O.toSubring with algebraMap_mem' := hO }
  have hsup : R ⊔ Algebra.adjoin ℚ (T : Set M) = Algebra.adjoin ℚ ((R : Set M) ∪ T) := by
    rw [Algebra.adjoin_union, Algebra.adjoin_eq]
  refine ⟨R ⊔ Algebra.adjoin ℚ (T : Set M), hR.1.sup (Subalgebra.fg_adjoin_finset T), fun r hr => ?_,
    fun s hs hsMem => le_sup_right (a := R) (Algebra.subset_adjoin ((hMemT s).2 ⟨hs, hsMem⟩)),
    fun D hD => ⟨fun r hr => ?_, fun s hs => isIntegral_of_le4 le_sup_left (hlog D hD s hs)⟩⟩
  · exact (sup_le (fun r hr => hR.2.1 r hr) (Algebra.adjoin_le fun z hz => ((hMemT z).1 hz).2) :
      R ⊔ Algebra.adjoin ℚ (T : Set M) ≤ O') hr
  · rw [hsup] at hr
    induction hr using Algebra.adjoin_induction with
    | mem r hr =>
      rcases hr with hr | hr
      · exact isIntegral_of_le4 le_sup_left ((hR.2.2.2 D hD).1 r hr)
      · obtain ⟨hrs, -⟩ := (hMemT r).1 hr
        by_cases h0 : r = 0
        · rw [h0, map_zero]
          exact isIntegral_zero
        rw [show D r = r * (D r / r) by field_simp]
        exact (isIntegral_of_mem5 (le_sup_right (a := R) (Algebra.subset_adjoin hr))).mul
          (isIntegral_of_le4 le_sup_left (hlog D hD r hrs))
    | algebraMap q =>
      rw [Derivation.map_algebraMap]
      exact isIntegral_zero
    | add u v _ _ hu hWitness =>
      rw [map_add]
      exact hu.add hWitness
    | mul u v hu' hv' hu hWitness =>
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      rw [← hsup] at hu' hv'
      exact ((isIntegral_of_mem5 hu').mul hWitness).add ((isIntegral_of_mem5 hv').mul hu)

end ArithmeticCore.EffectiveTranscendence
