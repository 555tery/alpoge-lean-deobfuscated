/- Reading edition
Defines relative asymptotic rank functionals, constructs separating monotone functionals
via a cone limit argument, converts them into logarithmic tensor valuations, and proves
that asymptotic restriction is characterized by all asymptotically monotone tensor
valuations.
-/

module

public import P.Auxiliary.A.AsymptoticRestrictionOfTensorSums
public import P.Auxiliary.L.LogComplexityFunctionals
import P.Auxiliary.S.SubexponentialDiagonalRestriction

@[expose] public section

open Finset

namespace AuxiliaryTheory.OrderDual

open TensorRestrictions (Cone FiniteTensor ofFunction AsympRestriction SubFamily asympRestriction_cone)

theorem exists_cone_func_mul_le {M : Type*} [Mul M] [One M] {c : M → ℝ} {C : Set (M → ℝ)} (hC : Cone c C) (S T : M) {l : ℝ}
    (hl : 0 ≤ l) (p : ℕ → M → ℝ) (hp : ∀ m, p m ∈ C) (h1 : ∀ m, 1 ≤ p (m + 1) 1)
    (step : ∀ m W, l * p (m + 1) (T * W) ≤ p m (S * W)) :
    ∃ f ∈ C, f 1 = 1 ∧ ∀ W, l * f (T * W) ≤ f (S * W) := by
  have nn : ∀ m W, 0 ≤ p m W := fun m W => (hC.rowSchedule _ (hp m) W).1
  obtain ⟨f, hf, f1, hR⟩ := hC.ultralimitFiltration {r | ∃ W, r = (l, T * W, 1, S * W)} (fun r => l * p 0 r.2.1) fun ε hε => by
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    have hB : (N : ℝ) ≤ (∑ m ∈ range (N + 1), p m) 1 := by
      rw [sum_range_succ', Pi.add_apply, Finset.sum_apply]
      have := sum_le_sum fun m (_ : m ∈ range N) => h1 m
      simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at this
      linarith [nn 0 1]
    refine ⟨_, hC.sum2 p hp (N + 1), lt_of_lt_of_le (lt_trans (by positivity) hN) hB, ?_⟩
    rintro _ ⟨W, rfl⟩
    have hStepSum := sum_le_sum fun m (_ : m ∈ range N) => step m W
    have hOneLeSum : 1 ≤ ε * (∑ m ∈ range (N + 1), p m) 1 := by
      rw [div_lt_iff₀ hε] at hN
      nlinarith
    have hMulBound := mul_le_mul_of_nonneg_left hOneLeSum (mul_nonneg hl (nn 0 (T * W)))
    generalize (∑ m ∈ range (N + 1), p m) 1 = B at *
    simp only [Finset.sum_apply]
    rw [sum_range_succ', sum_range_succ, mul_add, mul_sum]
    linarith [nn N (S * W)]
  exact ⟨f, hf, f1, fun W => by simpa using hR _ ⟨W, rfl⟩⟩

variable {V : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)] {O : GrowthClass}

noncomputable def ν (O : GrowthClass) (B : (∀ v, Y v) → ℚ) (U : FiniteTensor ℚ V) : ℝ :=
  (sInf {J : ℕ | AsympRestricts O U.f (tensor2 (diagonalIndicator (A := Fin J) univ) B)} : ℕ)

variable [Inhabited V] {B : (∀ v, Y v) → ℚ}

omit [Inhabited V] in
theorem nu_le_of_asympRestricts {U : FiniteTensor ℚ V} {J : ℕ} (h : AsympRestricts O U.f (tensor2 (diagonalIndicator (A :=
    Fin J) univ) B)) : ν O B U ≤ J :=
  Nat.cast_le.2 (Nat.sInf_le h)

theorem exists_nu_eq_nat (hB : Integral B) (h0 : B ≠ 0) (U : FiniteTensor ℚ V) :
    ∃ J : ℕ, ν O B U = J ∧ AsympRestricts O U.f (tensor2 (diagonalIndicator (A := Fin J) univ) B) :=
  ⟨_, rfl, Nat.sInf_mem (s := {J : ℕ | AsympRestricts O U.f (tensor2 (diagonalIndicator (A := Fin J) univ) B)})
    ⟨_, AsympRestricts.of_ratRestricts ((integral_diagonal _).tensor2 hB) (TensorValuationExtension.RestrictsWithDiagonal.card U.f h0)⟩⟩

theorem nu_subadditive_mono (hB : Integral B) (h0 : B ≠ 0) : AsympRestriction (ν O B) where
  mono S U h := by
    obtain ⟨J, e, hU⟩ := exists_nu_eq_nat (O := O) hB h0 U
    exact e ▸ nu_le_of_asympRestricts (hU.ratRestricts_trans ((integral_diagonal _).tensor2 hB) h)
  add A _ F G := by
    obtain ⟨J, e, hF⟩ := exists_nu_eq_nat (O := O) hB h0 (ofFunction F)
    obtain ⟨J', e', hG⟩ := exists_nu_eq_nat (O := O) hB h0 (ofFunction G)
    rw [e, e', ← Nat.cast_add]
    exact nu_le_of_asympRestricts (asymp_restricts_add hB h0 hF hG)
  zero A _ := le_antisymm
    ((nu_le_of_asympRestricts (J := 0) (AsympRestricts.of_ratRestricts ((integral_diagonal _).tensor2 hB)
        (intRestricts_zero _).upper_companion)).trans_eq Nat.cast_zero)
    (Nat.cast_nonneg _)

theorem asympRestricts_tensor_left_trans {X' : V → Type} [∀ v, Fintype (X' v)] {S : (∀ v, X v) → ℚ} {T : (∀ v, X' v) → ℚ}
    {U : (∀ v, Z v) → ℚ} (hB : Integral B) (h : AsympRestricts O S T) (h' : AsympRestricts O (tensor2 T U) B) :
        AsympRestricts O (tensor2 S U) B := by
  obtain ⟨q, hq, hU⟩ := exists_integral_scaling U
  have back := RatRestricts.smul (q : ℚ)⁻¹ ((q : ℚ) • U)
  rw [inv_smul_smul₀ (by positivity)] at back
  exact ((h.tensor2 _ hU).trans hB (h'.ratRestricts_trans hB ((RatRestricts.refl2 T).tensor2
      (RatRestricts.smul _ U)))).ratRestricts_trans hB ((RatRestricts.refl2 S).tensor2 back)

def asympRestrictsRelations (O : GrowthClass) (V : Type) [Fintype V] [DecidableEq V] :
    Set (ℝ × FiniteTensor ℚ V × ℝ × FiniteTensor ℚ V) :=
  {r | ∃ S T : FiniteTensor ℚ V, AsympRestricts O S.f T.f ∧ r = (1, S, 1, T)}

theorem nu_respects_relations (hB : Integral B) (h0 : B ≠ 0) :
    ∀ r ∈ asympRestrictsRelations O V, ∀ U, r.1 * ν O B (r.2.1 * U) ≤ r.2.2.1 * ν O B (r.2.2.2 * U) := by
  rintro _ ⟨S, T, h, rfl⟩ U
  obtain ⟨J, e, hU⟩ := exists_nu_eq_nat (O := O) hB h0 (T * U)
  rw [one_mul, one_mul, e]
  exact nu_le_of_asympRestricts (asympRestricts_tensor_left_trans ((integral_diagonal _).tensor2 hB) h hU)

theorem nu_tensorPow_step_le {A A' : Type} [Fintype A] [Fintype A'] (S : (V → A) → ℚ) {T : (V → A') → ℚ} (hT : Integral T)
    (h0 : T ≠ 0) (m : ℕ) (W : FiniteTensor ℚ V) :
    ν O (scale2 (m + 1) T) (ofFunction (scale2 (m + 1) S) * (ofFunction T * W)) ≤ ν O (scale2 m T)
        (ofFunction (scale2 m S) * (ofFunction S * W)) := by
  obtain ⟨J, e, h⟩ := exists_nu_eq_nat (O := O) (hT.scale2 m) (tensorPow_ne_zero h0 m) (ofFunction (scale2 m S) * (ofFunction S * W))
  have hint := (integral_diagonal (A := Fin J) univ).tensor2 (hT.scale2 (m + 1))
  rw [e]
  refine nu_le_of_asympRestricts (((h.tensor2 T hT).trans_ratRestricts hint ?_).ratRestricts_trans hint ?_)
  · exact (tensor_assoc2 ..).1.upper_companion.trans ((RatRestricts.refl2 _).tensor2
      (((RatRestricts.refl2 _).tensor2 (tensorPow_one T).2.upper_companion).trans (tensorPow_add T m 1).2.upper_companion))
  · refine RatRestricts.sub' (S := tensor2 (scale2 (m + 1) S) (tensor2 T W.f)) (T := tensor2 (tensor2 (scale2 m S) (tensor2 S W.f)) T)
      (fun _ z => ((Fin.tail z.1, z.1 0, z.2.2), z.2.1)) fun x => ?_
    simp only [tensor2, scale2, Fin.prod_univ_succ, Fin.tail]
    ring

theorem exists_separating_functional {A A' : Type} [Fintype A] [Fintype A'] {S : (V → A) → ℚ} {T : (V → A') → ℚ} (hT : Integral T)
    (h0 : T ≠ 0) (h : ¬AsympRestricts O S T) :
    ∃ φ : FiniteTensor ℚ V → ℝ, SubFamily φ ∧ φ (ofFunction T) < φ (ofFunction S) ∧ ∀ S' T' : FiniteTensor ℚ V,
        AsympRestricts O S'.f T'.f → φ S' ≤ φ T' := by
  obtain ⟨η, hη, hEtaProp⟩ : ∃ η : ℝ, 0 < η ∧ ∀ m J : ℕ, 0 < m → (J : ℝ) ≤ Real.exp (η * m) →
      ¬AsympRestricts O (scale2 m S) (tensor2 (diagonalIndicator (A := Fin J) univ) (scale2 m T)) := by
    by_contra! hcon
    exact h (AsympRestricts.of_amortized_power_diagonal hT h0 hcon)
  have hl : 1 < Real.exp η := Real.one_lt_exp_iff.2 hη
  have hG := fun m => nu_subadditive_mono (O := O) (hT.scale2 m) (tensorPow_ne_zero h0 m)
  have hC := (asympRestriction_cone (K := ℚ) (V := V)).cut2 (asympRestrictsRelations O V)
  obtain ⟨f, hf, f1, hR⟩ := exists_cone_func_mul_le hC (ofFunction S) (ofFunction T) (Real.exp_pos η).le
    (fun m => (Real.exp η ^ m)⁻¹ • fun W => ν O (scale2 m T) (ofFunction (scale2 m S) * W))
    (fun m => hC.smul _ (hC.tr _ ⟨hG m, nu_respects_relations (hT.scale2 m) (tensorPow_ne_zero h0 m)⟩ _) _ (by positivity))
    (fun m => by
      obtain ⟨J, e, hEncode⟩ := exists_nu_eq_nat (O := O) (hT.scale2 (m + 1)) (tensorPow_ne_zero h0 _) (ofFunction (scale2 (m + 1) S))
      rw [Pi.smul_apply, smul_eq_mul, asympRestriction_cone.one _ (hG _), e, le_inv_mul_iff₀ (by positivity), mul_one,
        ← Real.exp_nat_mul, mul_comm]
      exact le_of_not_ge fun hc => hEtaProp _ J m.succ_pos hc hEncode)
    fun m W => by
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [← mul_assoc, show Real.exp η * (Real.exp η ^ (m + 1))⁻¹ = (Real.exp η ^ m)⁻¹ by rw [pow_succ]; field_simp]
      exact mul_le_mul_of_nonneg_left (nu_tensorPow_step_le S hT h0 m W) (by positivity)
  obtain ⟨φ, hφ, H⟩ := AsympRestriction.toFamily2 hf.1 f1 (insert (Real.exp η, ofFunction T, 1, ofFunction S)
      (asympRestrictsRelations O V)) (by
    rintro r (rfl | hr) W
    exacts [by simpa using hR W, hf.2 r hr W])
  refine ⟨φ, hφ, ?_, fun S' T' h' => by simpa using H _ (.inr ⟨S', T', h', rfl⟩)⟩
  obtain ⟨t, ht⟩ := Function.ne_iff.1 h0
  have h1 := hφ.one_le_height T t ht
  have h2 : Real.exp η * φ (ofFunction T) ≤ 1 * φ (ofFunction S) := H _ (.inl rfl)
  nlinarith

theorem exists_tensorValuation_of_point {φ : FiniteTensor ℚ V → ℝ} (hφ : SubFamily φ) (hMod3 : ∀ S T : FiniteTensor ℚ V,
    AsympRestricts O S.f T.f → φ S ≤ φ T) :
    ∃ F : TensorValuation V, F.AsympMonotone O ∧ ∀ x : LabeledTensor V, F.val x = Real.log (φ (ofFunction (push x.y x.T))) := by
  obtain ⟨F, hF⟩ := TensorValuation.exists_of_log_valuation hφ
  refine ⟨F, fun {V'} _ _ _ _ _ _ S T y _ _ hS _ h => ?_, hF⟩
  rcases isEmpty_or_nonempty V' with hV | hV
  · rw [F.preservesRelation2 S y fun v => isEmptyElim v, F.preservesRelation2 T y fun v => isEmptyElim v]
  obtain ⟨t, ht⟩ := Function.ne_iff.1 (push_ne_zero hS y)
  rw [hF, hF]
  exact Real.log_le_log (one_pos.trans_le (hφ.one_le_height _ t ht)) (hMod3 _ _ (h.push y))

theorem asympRestricts_of_forall_val_le {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hT : Integral T) (h0 : T ≠ 0)
    (h : ∀ F : TensorValuation V, F.AsympMonotone O → F.val (mkLabeled S id) ≤ F.val (mkLabeled T id)) : AsympRestricts O S T := by
  by_contra hcon
  have hIdBound := push_ne_zero h0 (id : V → V)
  obtain ⟨φ, hφ, hlt, hMod3⟩ := exists_separating_functional (O := O) (S := push id S) (hT.push id) hIdBound fun H =>
    hcon ((H.trans_ratRestricts hT (TensorValuationExtension.push_id_restricts T)).ratRestricts_trans hT
        (TensorValuationExtension.restricts_push_id S))
  obtain ⟨F, hF, hFProp⟩ := exists_tensorValuation_of_point hφ hMod3
  obtain ⟨t, ht⟩ := Function.ne_iff.1 hIdBound
  have hle := h F hF
  rw [hFProp, hFProp] at hle
  exact absurd hle (not_le.2 (Real.log_lt_log (one_pos.trans_le (hφ.one_le_height _ t ht)) hlt))

end AuxiliaryTheory.OrderDual
