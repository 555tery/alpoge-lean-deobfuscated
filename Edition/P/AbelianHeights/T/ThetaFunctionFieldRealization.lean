/- Reading edition
Realizes elements of the theta function field as functions on ℂ^g, introduces the filter
of conull open sets, and shows field operations hold eventually along it.
-/

module
public import P.AbelianHeights.R.RegularFormChartExpansionAssembly

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

namespace ThetaFunctionField

open MvPolynomial MeasureTheory Filter Topology

section Analytic

variable {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {L : Type} [Field L] {i : L →+* ℂ}
  {F : Type} [Field F] [Algebra L F] {ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F}
  {hM : 0 < M}

noncomputable abbrev thetaPolynomialEval2 (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (P : MvPolynomial (ThetaCharacteristic g M) L) : (Fin g → ℂ) → ℂ :=
  evalThetaPolynomial i τ (Equiv.refl _) (fun _ => 1) P

noncomputable abbrev realizeFieldElement (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F) (k : F) : (Fin g → ℂ) → ℂ :=
  evalFieldElement i τ (Equiv.refl _) (fun _ => 1) ρ k

theorem thetaPolyFun_mul (P Q : MvPolynomial (ThetaCharacteristic g M) L) (z : Fin g → ℂ) :
    thetaPolynomialEval2 i τ (P * Q) z = thetaPolynomialEval2 i τ P z * thetaPolynomialEval2 i τ Q z := by
  simp [thetaPolynomialEval2, evalThetaPolynomial, MvPolynomial.eval₂_mul]

theorem thetaPolyFun_add (P Q : MvPolynomial (ThetaCharacteristic g M) L) (z : Fin g → ℂ) :
    thetaPolynomialEval2 i τ (P + Q) z = thetaPolynomialEval2 i τ P z + thetaPolynomialEval2 i τ Q z := by
  simp [thetaPolynomialEval2, evalThetaPolynomial, MvPolynomial.eval₂_add]

theorem thetaPolyFun_eq_zero_of_ker (hρ : isThetaRealization L i τ M F ρ)
    {P : MvPolynomial (ThetaCharacteristic g M) L} (h : ρ P = 0) (z : Fin g → ℂ) :
    thetaPolynomialEval2 i τ P z = 0 := by
  have hP : P ∈ thetaRelationIdeal L i τ M := by
    rw [← show RingHom.ker ρ = thetaRelationIdeal L i τ M from hρ]
    exact h
  have h1 := congrFun (RingHom.mem_ker.1 hP) z
  rw [Pi.zero_apply, MvPolynomial.coe_eval₂Hom] at h1
  have h2 := MvPolynomial.eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
    ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) (fun c z => thetaSeries M τ z c) P
  have h3 : (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z).comp
      ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) = i := RingHom.ext fun _ => rfl
  rw [h3] at h2
  simp only [thetaPolynomialEval2, evalThetaPolynomial, Equiv.refl_apply, one_mul]
  rw [show (fun c => thetaSeries M τ z c) = (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z) ∘
    (fun c z => thetaSeries M τ z c) from rfl, ← h2]
  simpa using h1

theorem thetaPolyFun_differentiable
    (hθ : ∀ c, Differentiable ℂ fun z => thetaSeries M τ z c)
    (P : MvPolynomial (ThetaCharacteristic g M) L) : Differentiable ℂ (thetaPolynomialEval2 i τ P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have : thetaPolynomialEval2 i τ (MvPolynomial.C a : MvPolynomial (ThetaCharacteristic g M) L) =
        fun _ => i a :=
      funext fun z => by simp [evalThetaPolynomial]
    rw [this]
    exact differentiable_const _
  | add p q hp hq =>
    have : thetaPolynomialEval2 i τ (p + q) = fun z => thetaPolynomialEval2 i τ p z + thetaPolynomialEval2 i τ q z :=
      funext fun z => thetaPolyFun_add p q z
    rw [this]
    exact hp.add hq
  | mul_X p c hp =>
    have : thetaPolynomialEval2 i τ (p * MvPolynomial.X c) =
        fun z => thetaPolynomialEval2 i τ p z * thetaSeries M τ z c := by
      funext z
      rw [thetaPolyFun_mul]
      simp [thetaPolynomialEval2, evalThetaPolynomial]
    rw [this]
    exact hp.mul (hθ c)

theorem exists_fraction_repr2 {hM : 0 < M} (k : thetaFunctionField hM ρ) :
    ∃ P Q : MvPolynomial (ThetaCharacteristic g M) L, ρ Q ≠ 0 ∧ (k : F) = ρ P / ρ Q := by
  obtain ⟨k, hk⟩ := k
  simp only
  induction hk using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨c, rfl⟩ := hx
    by_cases h0 : ρ (MvPolynomial.X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)) = 0
    · exact ⟨0, 1, by simp, by simp [h0]⟩
    · exact ⟨MvPolynomial.X c, _, h0, rfl⟩
  | algebraMap x => exact ⟨MvPolynomial.C x, 1, by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, Q, hQ, rfl⟩ := hx
    obtain ⟨P', Q', hQ', rfl⟩ := hy
    exact ⟨P * Q' + P' * Q, Q * Q', by simp [hQ, hQ'], by
      rw [div_add_div _ _ hQ hQ']; simp only [map_add, map_mul]; ring⟩
  | inv x _ hx =>
    obtain ⟨P, Q, hQ, rfl⟩ := hx
    by_cases hP : ρ P = 0
    · exact ⟨0, 1, by simp, by simp [hP]⟩
    · exact ⟨Q, P, hP, by rw [inv_div]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨P, Q, hQ, rfl⟩ := hx
    obtain ⟨P', Q', hQ', rfl⟩ := hy
    exact ⟨P * P', Q * Q', by simp [hQ, hQ'], by rw [map_mul, map_mul, mul_div_mul_comm]⟩

structure AnalyticThetaCone (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F) : Prop where
  cone : isThetaRealization L i τ M F ρ
  differentiable : ∀ c, Differentiable ℂ fun z => thetaSeries M τ z c
  aeEvalNe : ∀ Q, Q ∉ thetaRelationIdeal L i τ M →
    ∀ᵐ z, MvPolynomial.eval₂ i (fun c => thetaSeries M τ z c) Q ≠ 0

def conullOpenFilter (g : ℕ) : Filter (Fin g → ℂ) where
  sets := {s | ∃ U, IsOpen U ∧ volume Uᶜ = 0 ∧ U ⊆ s}
  univ_sets := ⟨Set.univ, isOpen_univ, by simp, subset_rfl⟩
  sets_of_superset := fun ⟨U, hU, h0, hs⟩ hst => ⟨U, hU, h0, hs.trans hst⟩
  inter_sets := fun ⟨U, hU, h0, hs⟩ ⟨V, hV, hVZero, ht⟩ =>
    ⟨U ∩ V, hU.inter hV, by rw [Set.compl_inter]; exact measure_union_null h0 hVZero,
      Set.inter_subset_inter hs ht⟩

theorem eventually_eventually_nhds_conullOpen {p : (Fin g → ℂ) → Prop} (h : ∀ᶠ z in conullOpenFilter g, p z) :
    ∀ᶠ z in conullOpenFilter g, ∀ᶠ w in 𝓝 z, p w := by
  obtain ⟨U, hU, h0, hs⟩ := h
  exact ⟨U, hU, h0, fun z hz => Filter.mem_of_superset (hU.mem_nhds hz) hs⟩

theorem ae_of_eventually_conullOpen {p : (Fin g → ℂ) → Prop} (h : ∀ᶠ z in conullOpenFilter g, p z) :
    ∀ᵐ z, p z := by
  obtain ⟨U, _, h0, hs⟩ := h
  exact measure_mono_null (fun z hz => fun hU => hz (hs hU)) h0

theorem eventually_thetaPolyFun_ne_zero (hS : AnalyticThetaCone i τ ρ)
    {Q : MvPolynomial (ThetaCharacteristic g M) L} (hQ : ρ Q ≠ 0) :
    ∀ᶠ z in conullOpenFilter g, thetaPolynomialEval2 i τ Q z ≠ 0 := by
  have hrel : Q ∉ thetaRelationIdeal L i τ M := by
    rw [← show RingHom.ker ρ = thetaRelationIdeal L i τ M from hS.cone]
    exact hQ
  have hae := hS.aeEvalNe Q hrel
  have heq : ∀ z, thetaPolynomialEval2 i τ Q z =
      MvPolynomial.eval₂ i (fun c => thetaSeries M τ z c) Q := fun z => by
    simp [thetaPolynomialEval2, evalThetaPolynomial]
  refine ⟨{z | thetaPolynomialEval2 i τ Q z ≠ 0}, ?_, ?_, subset_rfl⟩
  · exact isOpen_ne_fun (thetaPolyFun_differentiable hS.differentiable Q).continuous continuous_const
  · rw [ae_iff] at hae
    convert hae using 2
    ext z
    simp [heq]

theorem eventually_realize_eq_div (hS : AnalyticThetaCone i τ ρ) {k : F}
    {P Q : MvPolynomial (ThetaCharacteristic g M) L} (hQ : ρ Q ≠ 0) (hk : k = ρ P / ρ Q) :
    ∀ᶠ z in conullOpenFilter g, thetaPolynomialEval2 i τ Q z ≠ 0 ∧
      realizeFieldElement i τ ρ k z = thetaPolynomialEval2 i τ P z / thetaPolynomialEval2 i τ Q z := by
  classical
  have hex : ∃ PQ : MvPolynomial (ThetaCharacteristic g M) L × MvPolynomial (ThetaCharacteristic g M) L,
      ρ PQ.2 ≠ 0 ∧ k = ρ PQ.1 / ρ PQ.2 := ⟨(P, Q), hQ, hk⟩
  have hspec := hex.choose_spec
  have hR : ∀ z, realizeFieldElement i τ ρ k z =
      thetaPolynomialEval2 i τ hex.choose.1 z / thetaPolynomialEval2 i τ hex.choose.2 z := by
    intro z
    simp only [realizeFieldElement, evalFieldElement]
    split_ifs
    rfl
  have hρ : ρ (hex.choose.1 * Q - P * hex.choose.2) = 0 := by
    have h2 : ρ hex.choose.1 / ρ hex.choose.2 = ρ P / ρ Q := hspec.2.symm.trans hk
    rw [div_eq_div_iff hspec.1 hQ] at h2
    rw [map_sub, map_mul, map_mul, h2, sub_self]
  have key : ∀ z, thetaPolynomialEval2 i τ hex.choose.1 z * thetaPolynomialEval2 i τ Q z =
      thetaPolynomialEval2 i τ P z * thetaPolynomialEval2 i τ hex.choose.2 z := by
    intro z
    have h0 := thetaPolyFun_eq_zero_of_ker hS.cone hρ z
    rw [← thetaPolyFun_mul, ← thetaPolyFun_mul]
    rw [← sub_eq_zero]
    simpa [thetaPolynomialEval2, evalThetaPolynomial, MvPolynomial.eval₂_sub] using h0
  filter_upwards [eventually_thetaPolyFun_ne_zero hS hQ, eventually_thetaPolyFun_ne_zero hS hspec.1]
    with z hz hz'
  refine ⟨hz, ?_⟩
  rw [hR z, div_eq_div_iff hz' hz]
  exact key z

abbrev realizeSubfieldElement (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (a : thetaFunctionField hM ρ) : (Fin g → ℂ) → ℂ :=
  evalFieldElement i τ (Equiv.refl _) (fun _ => 1) ρ (a : F)

theorem thetaPolyFun_neg (P : MvPolynomial (ThetaCharacteristic g M) L) (z : Fin g → ℂ) :
    thetaPolynomialEval2 i τ (-P) z = -thetaPolynomialEval2 i τ P z := by
  simp [thetaPolynomialEval2, evalThetaPolynomial, MvPolynomial.eval₂_neg]

theorem thetaPolyFun_C (l : L) (z : Fin g → ℂ) :
    thetaPolynomialEval2 i τ (MvPolynomial.C l : MvPolynomial (ThetaCharacteristic g M) L) z = i l := by
  simp [thetaPolynomialEval2, evalThetaPolynomial]

theorem eventually_realize_add (hS : AnalyticThetaCone i τ ρ) (a b : thetaFunctionField hM ρ) :
    ∀ᶠ z in conullOpenFilter g, realizeSubfieldElement i τ (a + b) z = realizeSubfieldElement i τ a z + realizeSubfieldElement i τ b z := by
  obtain ⟨P, Q, hQ, ha⟩ := exists_fraction_repr2 a
  obtain ⟨P', Q', hQ', hb⟩ := exists_fraction_repr2 b
  have hDenomNeZero8 : ρ (Q * Q') ≠ 0 := by rw [map_mul]; exact mul_ne_zero hQ hQ'
  have hab : ((a + b : thetaFunctionField hM ρ) : F) = ρ (P * Q' + P' * Q) / ρ (Q * Q') := by
    change (a : F) + (b : F) = _
    rw [ha, hb, div_add_div _ _ hQ hQ']
    simp only [map_add, map_mul]
    ring
  filter_upwards [eventually_realize_eq_div hS hQ ha, eventually_realize_eq_div hS hQ' hb,
    eventually_realize_eq_div hS hDenomNeZero8 hab] with z h1 h2 h3
  change realizeFieldElement i τ ρ _ z = realizeFieldElement i τ ρ _ z + realizeFieldElement i τ ρ _ z
  rw [h1.2, h2.2, h3.2, thetaPolyFun_add, thetaPolyFun_mul, thetaPolyFun_mul, thetaPolyFun_mul]
  have := h1.1
  have := h2.1
  field_simp

theorem eventually_realize_mul (hS : AnalyticThetaCone i τ ρ) (a b : thetaFunctionField hM ρ) :
    ∀ᶠ z in conullOpenFilter g, realizeSubfieldElement i τ (a * b) z = realizeSubfieldElement i τ a z * realizeSubfieldElement i τ b z := by
  obtain ⟨P, Q, hQ, ha⟩ := exists_fraction_repr2 a
  obtain ⟨P', Q', hQ', hb⟩ := exists_fraction_repr2 b
  have hDenomNeZero8 : ρ (Q * Q') ≠ 0 := by rw [map_mul]; exact mul_ne_zero hQ hQ'
  have hab : ((a * b : thetaFunctionField hM ρ) : F) = ρ (P * P') / ρ (Q * Q') := by
    change (a : F) * (b : F) = _
    rw [ha, hb, map_mul, map_mul, mul_div_mul_comm]
  filter_upwards [eventually_realize_eq_div hS hQ ha, eventually_realize_eq_div hS hQ' hb,
    eventually_realize_eq_div hS hDenomNeZero8 hab] with z h1 h2 h3
  change realizeFieldElement i τ ρ _ z = realizeFieldElement i τ ρ _ z * realizeFieldElement i τ ρ _ z
  rw [h1.2, h2.2, h3.2, thetaPolyFun_mul, thetaPolyFun_mul, mul_div_mul_comm]

theorem eventually_realize_neg (hS : AnalyticThetaCone i τ ρ) (a : thetaFunctionField hM ρ) :
    ∀ᶠ z in conullOpenFilter g, realizeSubfieldElement i τ (-a) z = -realizeSubfieldElement i τ a z := by
  obtain ⟨P, Q, hQ, ha⟩ := exists_fraction_repr2 a
  have hna : ((-a : thetaFunctionField hM ρ) : F) = ρ (-P) / ρ Q := by
    change -(a : F) = _
    rw [ha, map_neg, neg_div]
  filter_upwards [eventually_realize_eq_div hS hQ ha, eventually_realize_eq_div hS hQ hna] with z h1 h2
  change realizeFieldElement i τ ρ _ z = -realizeFieldElement i τ ρ _ z
  rw [h1.2, h2.2, thetaPolyFun_neg, neg_div]

theorem eventually_realize_inv (hS : AnalyticThetaCone i τ ρ) (a : thetaFunctionField hM ρ) :
    ∀ᶠ z in conullOpenFilter g, realizeSubfieldElement i τ a⁻¹ z = (realizeSubfieldElement i τ a z)⁻¹ := by
  obtain ⟨P, Q, hQ, ha⟩ := exists_fraction_repr2 a
  by_cases hP : ρ P = 0
  · have ha0 : (a : F) = 0 := by rw [ha, hP, zero_div]
    have hia : ((a⁻¹ : thetaFunctionField    hM ρ) : F) = ρ 0 / ρ 1 := by
      change (a : F)⁻¹ = _
      rw [ha0, map_zero, zero_div, inv_zero]
    have hRhoOneNeZero : ρ (1 : MvPolynomial (ThetaCharacteristic g M) L) ≠ 0 := by simp
    have ha' : (a : F) = ρ 0 / ρ 1 := by rw [ha0, map_zero, zero_div]
    filter_upwards [eventually_realize_eq_div       hS hRhoOneNeZero ha', eventually_realize_eq_div hS hRhoOneNeZero hia] with z h1 h2
    change realizeFieldElement i τ ρ _ z =    (realizeFieldElement i τ ρ _ z)⁻¹
    rw [h1.2, h2.2]
    simp [thetaPolynomialEval2, evalThetaPolynomial]
  · have hia : ((a⁻¹ : thetaFunctionField hM ρ) : F) = ρ Q / ρ P := by
      change (a : F)⁻¹ = _
      rw [ha, inv_div]
    filter_upwards [eventually_realize_eq_div hS hQ ha, eventually_realize_eq_div hS hP hia] with z h1 h2
    change realizeFieldElement i τ ρ _ z = (realizeFieldElement i τ ρ _ z)⁻¹
    rw [h1.2, h2.2, inv_div]

theorem eventually_realize_algebraMap (hS : AnalyticThetaCone i τ ρ) (l : L) :
    ∀ᶠ z in conullOpenFilter g,
      realizeSubfieldElement i τ (algebraMap L (thetaFunctionField hM ρ) l) z = i l := by
  have hRhoOneNeZero : ρ (1 : MvPolynomial (ThetaCharacteristic g M) L) ≠ 0 := by simp
  have hl : ((algebraMap L (thetaFunctionField hM ρ) l : thetaFunctionField hM ρ) : F) =
      ρ (MvPolynomial.C l) / ρ 1 := by
    rw [map_one, div_one, MvPolynomial.algHom_C]
    rfl
  filter_upwards [eventually_realize_eq_div hS hRhoOneNeZero hl] with z h1
  change realizeFieldElement i τ ρ _ z = _
  rw [h1.2, thetaPolyFun_C]
  simp [thetaPolynomialEval2, evalThetaPolynomial]

theorem eventually_realize_ne_zero (hS : AnalyticThetaCone i τ ρ) {a : thetaFunctionField hM ρ} (ha : a ≠ 0) :
    ∀ᶠ z in conullOpenFilter g, realizeSubfieldElement i τ a z ≠ 0 := by
  obtain ⟨P, Q, hQ, hPQ⟩ := exists_fraction_repr2 a
  have hP : ρ P ≠ 0 := by
    intro hP
    apply ha
    apply Subtype.ext
    change (a : F) = 0
    rw [hPQ, hP, zero_div]
  filter_upwards [eventually_realize_eq_div hS hQ hPQ, eventually_thetaPolyFun_ne_zero hS hP] with z h1 h2
  change realizeFieldElement i τ ρ _ z ≠ 0
  rw [h1.2]
  exact div_ne_zero h2 h1.1

theorem eventually_differentiableAt_realize (hS : AnalyticThetaCone i τ ρ) (a : thetaFunctionField hM ρ) :
    ∀ᶠ z in conullOpenFilter g, DifferentiableAt ℂ (realizeSubfieldElement i τ a) z := by
  obtain ⟨P, Q, hQ, hPQ⟩ := exists_fraction_repr2 a
  filter_upwards [eventually_eventually_nhds_conullOpen (eventually_realize_eq_div hS hQ hPQ)] with z hz
  have hd : DifferentiableAt ℂ (fun w => thetaPolynomialEval2 i τ P w * (thetaPolynomialEval2 i τ Q w)⁻¹) z :=
    ((thetaPolyFun_differentiable hS.differentiable P) z).mul
      (((thetaPolyFun_differentiable hS.differentiable Q) z).inv hz.self_of_nhds.1)
  exact hd.congr_of_eventuallyEq (hz.mono fun w hw => by
    change realizeFieldElement i τ ρ _ w = thetaPolynomialEval2 i τ P w * (thetaPolynomialEval2 i τ Q w)⁻¹
    rw [← div_eq_mul_inv]; exact hw.2)

theorem eventually_realize_sum (hS : AnalyticThetaCone i τ ρ) {ι : Type} (s : Finset ι)
    (f : ι → thetaFunctionField hM ρ) :
    ∀ᶠ z in conullOpenFilter g, realizeSubfieldElement i τ (∑ j ∈ s, f j) z = ∑ j ∈ s, realizeSubfieldElement i τ (f j) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [eventually_realize_algebraMap (hM := hM) hS 0] with z hz
    simpa using hz
  | @insert j s hj ih =>
    filter_upwards [ih, eventually_realize_add hS (f j) (∑ j ∈ s, f j)] with z h1 h2
    rw [Finset.sum_insert hj, Finset.sum_insert hj, h2, h1]

theorem eventually_realize_prod (hS : AnalyticThetaCone i τ ρ) {ι : Type} (s : Finset ι)
    (f : ι → thetaFunctionField hM ρ) :
    ∀ᶠ z in conullOpenFilter g, realizeSubfieldElement i τ (∏ j ∈ s, f j) z = ∏ j ∈ s, realizeSubfieldElement i τ (f j) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [eventually_realize_algebraMap (hM := hM) hS 1] with z hz
    simpa using hz
  | @insert j s hj ih =>
    filter_upwards [ih, eventually_realize_mul hS (f j) (∏ j ∈ s, f j)] with z h1 h2
    rw [Finset.prod_insert hj, Finset.prod_insert hj, h2, h1]

theorem eventually_realize_pow (hS : AnalyticThetaCone i τ ρ) (a : thetaFunctionField hM ρ) (n : ℕ) :
    ∀ᶠ z in conullOpenFilter g, realizeSubfieldElement i τ (a ^ n) z = realizeSubfieldElement i τ a z ^ n := by
  filter_upwards [eventually_realize_prod hS (Finset.range n) (fun _ => a)] with z hz
  simpa [Finset.prod_const, Finset.card_range] using hz

theorem eventually_realize_det (hS : AnalyticThetaCone i τ ρ) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (thetaFunctionField hM ρ)) :
    ∀ᶠ z in conullOpenFilter g,
      realizeSubfieldElement i τ A.det z = (Matrix.of fun j k => realizeSubfieldElement i τ (A j k) z).det := by
  classical
  have hP : ∀ᶠ z in conullOpenFilter g, ∀ σ : Equiv.Perm (Fin n),
      realizeSubfieldElement i τ (Equiv.Perm.sign σ • ∏ j, A (σ j) j) z =
        Equiv.Perm.sign σ • ∏ j, realizeSubfieldElement i τ (A (σ j) j) z := by
    rw [Filter.eventually_all]
    intro σ
    filter_upwards [eventually_realize_prod hS Finset.univ (fun j => A (σ j) j),
      eventually_realize_neg hS (∏ j, A (σ j) j)] with z h1 h2
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
    · rw [h, one_smul, one_smul, h1]
    · rw [h, Units.neg_smul, one_smul, Units.neg_smul, one_smul, h2, h1]
  filter_upwards [hP, eventually_realize_sum hS Finset.univ
    (fun σ : Equiv.Perm (Fin n) => Equiv.Perm.sign σ • ∏ j, A (σ j) j)] with z h1 h2
  rw [Matrix.det_apply, Matrix.det_apply, h2]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [h1 σ]
  simp only [Matrix.of_apply]

end Analytic

end ThetaFunctionField

end ArithmeticCore.AbelianHeights2
