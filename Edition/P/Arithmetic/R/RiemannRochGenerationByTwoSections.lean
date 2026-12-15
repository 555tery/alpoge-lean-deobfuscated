/- Reading edition
Characterizes nonvanishing of sections, bounds their zero sets by divisor degree, and
proves that two sections without common zeros generate a sufficiently large Riemann–Roch
space.
-/

module
public import P.Arithmetic.P.PlaneChartsAndHomogeneousEvaluation

@[expose] public section

noncomputable section

open coordinateData.V FunctionFields Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [hasGraphSizeBound k L]

theorem riemann_roch_eq_of_degree_ge {D : Divisor3 k L} (hD : 2 * (genus2 k L : ℤ) - 1 ≤ D.degree) :
    (divisorSpaceDimension D : ℤ) + genus2 k L = D.degree + 1 := by
  obtain ⟨_, W, hW⟩ := exists_differential_with_divisor (k := k) (F := L)
  have hc := hW.is_canonical_divisor
  have hDomainAux : divisorSpaceDimension (W - D) = 0 := by
    rw [divisorSpaceDimension, riemann_roch_eq_bot_of_degree_neg (by rw [map_sub, hc.indexWeight.1]; omega), finrank_bot]
  have := hc D
  omega

omit [IsAlgClosed k] [hasGraphSizeBound k L] in
theorem AttainsDivisorBound.ne_zero_of_ne_zero {A : Divisor3 k L} {s : L} {P : Place2 k L} (h : AttainsDivisorBound A s P) : s ≠ 0 := by
  rintro rfl
  unfold AttainsDivisorBound at h
  exact WithZero.exp_ne_zero (h.symm.trans (map_zero _))

omit [IsAlgClosed k] [hasGraphSizeBound k L] in
theorem nonvanishing_iff_order_eq {A : Divisor3 k L} {s : L} (hs : s ≠ 0) {P : Place2 k L} :
    AttainsDivisorBound A s P ↔ P.ord2 s = -A P := by
  rw [AttainsDivisorBound, P.v_eq_sum_V hs, WithZero.exp_inj, neg_eq_iff_eq_neg]

omit [IsAlgClosed k] [hasGraphSizeBound k L] in
theorem nonvanishing_iff_not_mem_sub_point {A : Divisor3 k L} {s : L} (hs : s ∈ combinedStageValue A) {P : Place2 k L} :
    AttainsDivisorBound A s P ↔ s ∉ combinedStageValue (A - point2 P) :=
  ⟨not_mem_sub_point_of_valuation_eq, valuation_eq_of_mem_not_mem_sub_point hs⟩

omit [IsAlgClosed k] [hasGraphSizeBound k L] in
theorem AttainsDivisorBound.mul {A B : Divisor3 k L} {s t : L} {P : Place2 k L} (h : AttainsDivisorBound A s P)
    (h' : AttainsDivisorBound B t P) :
    AttainsDivisorBound (A + B) (s * t) P := by
  unfold AttainsDivisorBound at *
  rw [map_mul, h, h', Finsupp.add_apply, WithZero.exp_add]

omit [IsAlgClosed k] [hasGraphSizeBound k L] in
theorem AttainsDivisorBound.pow {A : Divisor3 k L} {s : L} {P : Place2 k L} (h : AttainsDivisorBound A s P) (m : ℕ) :
    AttainsDivisorBound ((m : ℤ) • A) (s ^ m) P := by
  unfold AttainsDivisorBound at *
  rw [map_pow, h, Finsupp.smul_apply, WithZero.exp_zsmul, zpow_natCast]

theorem exists_zero_set_card_le_degree {A : Divisor3 k L} {s : L} (hs : s ∈ combinedStageValue A) (h0 : s ≠ 0) :
    ∃ Z : Finset (Place2 k L), (Z.card : ℤ) ≤ A.degree ∧ ∀ P, P ∈ Z ↔ ¬AttainsDivisorBound A s P := by
  have hE := Finsupp.le_def.1 ((mem_riemann_roch_iff_effective h0).1 hs)
  refine ⟨(principalDivisorOfFunction k s + A).support, ?_, fun P => ?_⟩
  · rw [← zero_add A.degree, ← degree_principal_divisor (k := k) s, ← map_add, Finsupp.degree_apply,
      Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_le_sum fun P hP => ?_
    have := hE P
    have := Finsupp.mem_support_iff.1 hP
    simp only [Finsupp.coe_zero, Pi.zero_apply] at *
    omega
  · rw [Finsupp.mem_support_iff, nonvanishing_iff_order_eq h0, Finsupp.add_apply, principal_divisor_apply]
    exact not_congr ⟨fun h => by omega, fun h => by omega⟩

theorem riemann_roch_eq_sup_of_no_common_zero {D D₁ D₂ : Divisor3 k L} {s s' : L} (hs : s ∈ combinedStageValue D₁)
    (hs' : s' ∈ combinedStageValue D₂)
    (h0 : s ≠ 0) (hAtZero : s' ≠ 0) (hVanish : ∀ P, AttainsDivisorBound D₁ s P ∨ AttainsDivisorBound D₂ s' P)
    (hD : 2 * (genus2 k L : ℤ) - 1 ≤ (D - D₁ - D₂).degree) :
    combinedStageValue D = (combinedStageValue (D - D₁)).map (LinearMap.mulLeft k s) ⊔ (combinedStageValue (D -
        D₂)).map (LinearMap.mulLeft k s') := by
  have hdeg {E : Divisor3 k L} {t : L} (ht : t ∈ combinedStageValue E) (hScalarCondition : t ≠ 0) : 0 ≤ E.degree :=
    not_lt.1 fun h => hScalarCondition (by simpa [riemann_roch_eq_bot_of_degree_neg h] using ht)
  have hle {E : Divisor3 k L} {t : L} (ht : t ∈ combinedStageValue E) : (combinedStageValue (D - E)).map
      (LinearMap.mulLeft k t) ≤ combinedStageValue D :=
    Submodule.map_le_iff_le_comap.2 fun f hf => by
      simpa using mul_mem_combinedStageValue ht hf
  have hrank {E : Divisor3 k L} {t : L} (hScalarCondition : t ≠ 0) :
      finrank k ((combinedStageValue (D - E)).map (LinearMap.mulLeft k t)) = coordinateData.V.divisorSpaceDimension (D - E) :=
    (Submodule.equivMapOfInjective _ (mul_right_injective₀ hScalarCondition) _).finrank_eq.symm
  have hinf : (combinedStageValue (D - D₁)).map (LinearMap.mulLeft k s) ⊓ (combinedStageValue (D - D₂)).map (LinearMap.mulLeft k s') ≤
      (combinedStageValue (D - D₁ - D₂)).map (LinearMap.mulLeft k (s * s')) := by
    rintro x ⟨⟨f, hf, rfl⟩, ⟨f', hf', hx⟩⟩
    simp only [LinearMap.mulLeft_apply] at hx ⊢
    have he : f' / s = f / s' := by
      rw [div_eq_div_iff h0 hAtZero, mul_comm, hx, mul_comm]
    refine ⟨f' / s, mem_riemann_roch_iff_valuation_le.2 fun P => ?_, by rw [LinearMap.mulLeft_apply, ← hx]; field_simp⟩
    rcases hVanish P with h | h
    · have e : (D - D₁ - D₂) P = (D - D₂) P - D₁ P := by simp only [Finsupp.sub_apply]; ring
      rw [e, WithZero.exp_sub, map_div₀, ← h, div_eq_mul_inv, div_eq_mul_inv]
      gcongr
      exact mem_riemann_roch_iff_valuation_le.1 hf' P
    · rw [he, Finsupp.sub_apply, WithZero.exp_sub, map_div₀, ← h, div_eq_mul_inv, div_eq_mul_inv]
      gcongr
      exact mem_riemann_roch_iff_valuation_le.1 hf P
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq ((combinedStageValue (D - D₁)).map (LinearMap.mulLeft k s))
    ((combinedStageValue (D - D₂)).map (LinearMap.mulLeft k s'))
  have hi := (Submodule.finrank_mono hinf).trans (Submodule.finrank_map_le _ _)
  rw [hrank h0, hrank hAtZero] at hsup
  have d₁ := hdeg hs h0
  have d₂ := hdeg hs' hAtZero
  have e := riemann_roch_eq_of_degree_ge hD
  simp only [map_sub] at hD
  have e₁ := riemann_roch_eq_of_degree_ge (D := D - D₁) (by rw [map_sub]; omega)
  have e₂ := riemann_roch_eq_of_degree_ge (D := D - D₂) (by rw [map_sub]; omega)
  have e₀ := riemann_roch_eq_of_degree_ge (D := D) (by omega)
  simp only [map_sub] at e e₁ e₂
  refine (Submodule.eq_of_le_of_finrank_le (sup_le (hle hs) (hle hs')) ?_).symm
  change coordinateData.V.divisorSpaceDimension D ≤ _
  change _ ≤ coordinateData.V.divisorSpaceDimension _ at hi
  omega

end ArithmeticCore.FrobeniusProjectiveFiltration
