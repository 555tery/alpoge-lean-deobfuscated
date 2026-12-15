/- Reading edition
Develops integer valuation arithmetic and separation arguments, then bounds the number of
distinct adapted valuations positive on an evaluated polynomial in a finite function field
extension.
-/

import Mathlib
import P.AdditionalResults.P.PolynomialEliminationAndCoreReduction

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.X.AdaptedValuationBounds

section Bounds13

variable {K : Type} [Field K]

noncomputable def intValuation2 (v : AddValuation K (WithTop ℤ)) (x : K) : ℤ := (v x).untopD 0

theorem valuation_eq_coe_int_valuation (v : AddValuation K (WithTop ℤ)) {x : K} (hx : x ≠ 0) :
    v x = (intValuation2 v x : WithTop ℤ) := by
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp ((AddValuation.ne_top_iff v).mpr hx)
  rw [intValuation2, ← hn, WithTop.untopD_coe]

theorem int_valuation_mul (v : AddValuation K (WithTop ℤ)) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    intValuation2 v (x * y) = intValuation2 v x + intValuation2 v y := by
  have h := v.map_mul x y
  rw [valuation_eq_coe_int_valuation v hx, valuation_eq_coe_int_valuation v hy, valuation_eq_coe_int_valuation v (mul_ne_zero hx hy)] at h
  exact_mod_cast h

theorem int_valuation_one (v : AddValuation K (WithTop ℤ)) : intValuation2 v 1 = 0 := by
  have h := valuation_eq_coe_int_valuation v one_ne_zero
  rw [AddValuation.map_one] at h
  exact_mod_cast h.symm

theorem int_valuation_inv (v : AddValuation K (WithTop ℤ)) {x : K} (hx : x ≠ 0) :
    intValuation2 v x⁻¹ = - intValuation2 v x := by
  have h := int_valuation_mul v hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, int_valuation_one] at h
  omega

theorem int_valuation_pow (v : AddValuation K (WithTop ℤ)) {x : K} (hx : x ≠ 0) (n : ℕ) :
    intValuation2 v (x ^ n) = n * intValuation2 v x := by
  induction n with
  | zero => simp [int_valuation_one]
  | succ n ih =>
    rw [pow_succ, int_valuation_mul v (pow_ne_zero _ hx) hx, ih]
    push_cast
    ring

theorem int_valuation_div (v : AddValuation K (WithTop ℤ)) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    intValuation2 v (x / y) = intValuation2 v x - intValuation2 v y := by
  rw [div_eq_mul_inv, int_valuation_mul v hx (inv_ne_zero hy), int_valuation_inv v hy]
  ring

theorem int_valuation_add_of_lt (v : AddValuation K (WithTop ℤ)) {x y : K} (hx : x ≠ 0) (h : v x < v y) :
    x + y ≠ 0 ∧ intValuation2 v (x + y) = intValuation2 v x := by
  have e := AddValuation.map_add_eq_of_lt_left v h
  have hxy : x + y ≠ 0 := by
    intro h0
    rw [h0, AddValuation.map_zero] at e
    exact (AddValuation.ne_top_iff v).mpr hx e.symm
  refine ⟨hxy, ?_⟩
  rw [valuation_eq_coe_int_valuation v hxy, valuation_eq_coe_int_valuation v hx] at e
  exact_mod_cast e

theorem uniformizer_ne_zero_and_int_value (v : AddValuation K (WithTop ℤ)) {π : K} (h : v π = 1) :
    π ≠ 0 ∧ intValuation2 v π = 1 := by
  have hπ : π ≠ 0 := by
    rintro rfl
    rw [AddValuation.map_zero] at h
    exact WithTop.top_ne_coe h
  refine ⟨hπ, ?_⟩
  have e := valuation_eq_coe_int_valuation v hπ
  rw [h] at e
  exact_mod_cast e.symm

theorem valuation_eq_of_ring_inclusion (v1 v2 : AddValuation K (WithTop ℤ)) (pivotElem hNeZero50 : K) (h1 : v1 pivotElem = 1)
    (h2 : v2 hNeZero50 = 1) (H : ∀ a : K, 0 ≤ v2 a → 0 ≤ v1 a) : v1 = v2 := by
  obtain ⟨hPiOneNeZero, e1⟩ := uniformizer_ne_zero_and_int_value v1 h1
  obtain ⟨hPiTwoNeZero, e2⟩ := uniformizer_ne_zero_and_int_value v2 h2
  have H' : ∀ a : K, a ≠ 0 → 0 ≤ intValuation2 v2 a → 0 ≤ intValuation2 v1 a := by
    intro a ha h
    have := H a (by rw [valuation_eq_coe_int_valuation v2 ha]; exact_mod_cast h)
    rw [valuation_eq_coe_int_valuation v1 ha] at this
    exact_mod_cast this
  have P : ∀ a : K, a ≠ 0 → 0 < intValuation2 v1 a → 0 < intValuation2 v2 a := by
    intro a ha h
    by_contra hc
    push Not at hc
    have := H' a⁻¹ (inv_ne_zero ha) (by rw [int_valuation_inv v2 ha]; omega)
    rw [int_valuation_inv v1 ha] at this
    omega
  have Z : ∀ y : K, y ≠ 0 → intValuation2 v2 y = 0 → intValuation2 v1 y = 0 := by
    intro y hy h
    have a1 := H' y hy (by omega)
    have a2 := H' y⁻¹ (inv_ne_zero hy) (by rw [int_valuation_inv v2 hy]; omega)
    rw [int_valuation_inv v1 hy] at a2
    omega
  have hπi : hNeZero50⁻¹ ≠ 0 := inv_ne_zero hPiTwoNeZero
  have hr : 0 < intValuation2 v2 pivotElem := P pivotElem hPiOneNeZero (by omega)
  have hs : 1 ≤ intValuation2 v1 hNeZero50 := by
    have h0 : 0 ≤ intValuation2 v1 hNeZero50 := H' hNeZero50 hPiTwoNeZero (by omega)
    by_contra hc
    have hz : intValuation2 v1 hNeZero50 = 0 := by omega
    have hx0 : pivotElem * hNeZero50⁻¹ ^ ((intValuation2 v2 pivotElem).toNat + 1) ≠ 0 := mul_ne_zero hPiOneNeZero (pow_ne_zero _ hπi)
    have hpos : 0 < intValuation2 v1 (pivotElem * hNeZero50⁻¹ ^ ((intValuation2 v2 pivotElem).toNat + 1)) := by
      rw [int_valuation_mul v1 hPiOneNeZero (pow_ne_zero _ hπi), int_valuation_pow v1 hπi, int_valuation_inv v1 hPiTwoNeZero, e1, hz]
      simp
    have h3 := P _ hx0 hpos
    rw [int_valuation_mul v2 hPiOneNeZero (pow_ne_zero _ hπi), int_valuation_pow v2 hπi, int_valuation_inv v2 hPiTwoNeZero, e2] at h3
    have h4 : ((intValuation2 v2 pivotElem).toNat : ℤ) = intValuation2 v2 pivotElem := Int.toNat_of_nonneg hr.le
    push_cast at h3
    omega
  have key : ∀ x : K, x ≠ 0 → intValuation2 v1 x = intValuation2 v2 x * intValuation2 v1 hNeZero50 := by
    intro x hx
    rcases le_or_gt 0 (intValuation2 v2 x) with hk | hk
    · have hy : x * hNeZero50⁻¹ ^ (intValuation2 v2 x).toNat ≠ 0 := mul_ne_zero hx (pow_ne_zero _ hπi)
      have h4 : ((intValuation2 v2 x).toNat : ℤ) = intValuation2 v2 x := Int.toNat_of_nonneg hk
      have := Z _ hy (by rw [int_valuation_mul v2 hx (pow_ne_zero _ hπi), int_valuation_pow v2 hπi, int_valuation_inv v2 hPiTwoNeZero, e2, h4]; ring)
      rw [int_valuation_mul v1 hx (pow_ne_zero _ hπi), int_valuation_pow v1 hπi, int_valuation_inv v1 hPiTwoNeZero, h4] at this
      linarith
    · have hy : x * hNeZero50 ^ (-intValuation2 v2 x).toNat ≠ 0 := mul_ne_zero hx (pow_ne_zero _ hPiTwoNeZero)
      have h4 : ((-intValuation2 v2 x).toNat : ℤ) = -intValuation2 v2 x := Int.toNat_of_nonneg (by omega)
      have := Z _ hy (by rw [int_valuation_mul v2 hx (pow_ne_zero _ hPiTwoNeZero), int_valuation_pow v2 hPiTwoNeZero, e2, h4]; ring)
      rw [int_valuation_mul v1 hx (pow_ne_zero _ hPiTwoNeZero), int_valuation_pow v1 hPiTwoNeZero, h4] at this
      linarith
  have hs1 : intValuation2 v1 hNeZero50 = 1 := by
    have := key pivotElem hPiOneNeZero
    rw [e1] at this
    nlinarith
  refine AddValuation.ext fun x => ?_
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [valuation_eq_coe_int_valuation v1 hx, valuation_eq_coe_int_valuation v2 hx, key x hx, hs1, mul_one]

theorem exists_homogeneous_jet_indicator (v1 v2 : AddValuation K (WithTop ℤ)) (pivotElem hNeZero50 : K) (h1 : v1 pivotElem = 1)
    (h2 : v2 hNeZero50 = 1) (hNonzero : v1 ≠ v2) : ∃ x : K, x ≠ 0 ∧ intValuation2 v1 x < 0 ∧ 0 < intValuation2 v2 x := by
  have A : ∃ a : K, 0 ≤ v2 a ∧ v1 a < 0 := by
    by_contra hc
    push Not at hc
    exact hNonzero (valuation_eq_of_ring_inclusion v1 v2 pivotElem hNeZero50 h1 h2 hc)
  have B : ∃ b : K, 0 ≤ v1 b ∧ v2 b < 0 := by
    by_contra hc
    push Not at hc
    exact hNonzero (valuation_eq_of_ring_inclusion v2 v1 hNeZero50 pivotElem h2 h1 hc).symm
  obtain ⟨a, haFirst, haSecond⟩ := A
  obtain ⟨b, hb1, hb2⟩ := B
  have ha0 : a ≠ 0 := by rintro rfl; simp at haSecond
  have hbNe4 : b ≠ 0 := by rintro rfl; simp at hb2
  rw [valuation_eq_coe_int_valuation v2 ha0] at haFirst
  rw [valuation_eq_coe_int_valuation v1 ha0] at haSecond
  rw [valuation_eq_coe_int_valuation v1 hbNe4] at hb1
  rw [valuation_eq_coe_int_valuation v2 hbNe4] at hb2
  norm_cast at haFirst haSecond hb1 hb2
  refine ⟨a / b, div_ne_zero ha0 hbNe4, ?_, ?_⟩ <;> rw [int_valuation_div _ ha0 hbNe4] <;> omega

theorem exists_approximation_negative_valuation {ι : Type} [DecidableEq ι] (nu : ι → AddValuation K (WithTop ℤ))
    (pi : ι → K) (hpi : ∀ j, nu j (pi j) = 1) (hinj : Function.Injective nu) (j : ι) :
    ∀ S : Finset ι, j ∉ S → ∃ x : K, x ≠ 0 ∧ intValuation2 (nu j) x < 0 ∧ ∀ i ∈ S, 0 < intValuation2 (nu i) x := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    obtain ⟨hp, e⟩ := uniformizer_ne_zero_and_int_value (nu j) (hpi j)
    refine ⟨(pi j)⁻¹, inv_ne_zero hp, ?_, by simp⟩
    rw [int_valuation_inv _ hp, e]
    norm_num
  | insert k S hSPow ih =>
    intro hj
    have hjk : j ≠ k := fun h => hj (h ▸ Finset.mem_insert_self _ _)
    obtain ⟨a, ha0, haj, haS⟩ := ih (fun h => hj (Finset.mem_insert_of_mem h))
    obtain ⟨b, hbNe4, hbj, hbk⟩ :=
      exists_homogeneous_jet_indicator (nu j) (nu k) (pi j) (pi k) (hpi j) (hpi k) (fun h => hjk (hinj h))
    set n : ℕ := (∑ i ∈ S, |intValuation2 (nu i) b|).toNat + 1 with hn
    have hnb : ∀ i ∈ S, -intValuation2 (nu i) b < n := by
      intro i hi
      have h1 : |intValuation2 (nu i) b| ≤ ∑ i ∈ S, |intValuation2 (nu i) b| :=
        Finset.single_le_sum (f := fun i => |intValuation2 (nu i) b|) (fun i _ => abs_nonneg _) hi
      have h2 : (∑ i ∈ S, |intValuation2 (nu i) b|) ≤ ((∑ i ∈ S, |intValuation2 (nu i) b|).toNat : ℤ) :=
        Int.self_le_toNat _
      have h3 := neg_abs_le (intValuation2 (nu i) b)
      rw [hn]
      push_cast
      linarith
    have hn1 : (1 : ℤ) ≤ n := by rw [hn]; push_cast; omega
    have han : a ^ n ≠ 0 := pow_ne_zero _ ha0
    by_cases hka : 0 ≤ intValuation2 (nu k) a
    · refine ⟨a ^ n * b, mul_ne_zero han hbNe4, ?_, ?_⟩
      · rw [int_valuation_mul _ han hbNe4, int_valuation_pow _ ha0]
        nlinarith
      · intro i hi
        rw [int_valuation_mul _ han hbNe4, int_valuation_pow _ ha0]
        rcases Finset.mem_insert.mp hi with rfl | hi
        · nlinarith
        · have := haS i hi
          have := hnb i hi
          nlinarith
    · push Not at hka
      have hValPowSuccNeg : ∀ i, intValuation2 (nu i) a < 0 → a ^ n + 1 ≠ 0 ∧ intValuation2 (nu i) (a ^ n + 1) = n * intValuation2 (nu i) a := by
        intro i hi
        have hlt : nu i (a ^ n) < nu i 1 := by
          rw [AddValuation.map_one, valuation_eq_coe_int_valuation _ han, int_valuation_pow _ ha0]
          exact_mod_cast (by nlinarith : (n : ℤ) * intValuation2 (nu i) a < 0)
        obtain ⟨h1, h2⟩ := int_valuation_add_of_lt (nu i) han hlt
        exact ⟨h1, by rw [h2, int_valuation_pow _ ha0]⟩
      have small : ∀ i ∈ S, intValuation2 (nu i) (a ^ n + 1) = 0 := by
        intro i hi
        have hlt : nu i 1 < nu i (a ^ n) := by
          rw [AddValuation.map_one, valuation_eq_coe_int_valuation _ han, int_valuation_pow _ ha0]
          have := haS i hi
          exact_mod_cast (by nlinarith : (0 : ℤ) < n * intValuation2 (nu i) a)
        obtain ⟨_, h2⟩ := int_valuation_add_of_lt (nu i) one_ne_zero hlt
        rw [add_comm, h2, int_valuation_one]
      obtain ⟨hdjAux, hdj⟩ := hValPowSuccNeg j haj
      have hdk := (hValPowSuccNeg k hka).2
      refine ⟨a ^ n * b / (a ^ n + 1), div_ne_zero (mul_ne_zero han hbNe4) hdjAux, ?_, ?_⟩
      · rw [int_valuation_div _ (mul_ne_zero han hbNe4) hdjAux, int_valuation_mul _ han hbNe4, int_valuation_pow _ ha0, hdj]
        linarith
      · intro i hi
        rw [int_valuation_div _ (mul_ne_zero han hbNe4) hdjAux, int_valuation_mul _ han hbNe4, int_valuation_pow _ ha0]
        rcases Finset.mem_insert.mp hi with rfl | hi
        · rw [hdk]; linarith
        · rw [small i hi]
          have := haS i hi
          have := hnb i hi
          nlinarith

end Bounds13

end CyclicIsogenyBounds.X.AdaptedValuationBounds

namespace CyclicIsogenyBounds.X.AdaptedValuationBounds

section Poly

open Polynomial

variable {ackermannBound2 K : Type} [Field ackermannBound2] [Field K] [Algebra ackermannBound2 K]

theorem aeval_nonneg_valuation (σ : K) (v : AddValuation K (WithTop ℤ))
    (h0 : ∀ c : ackermannBound2, c ≠ 0 → v (algebraMap ackermannBound2 K c) = 0) (hs : 0 ≤ v σ) (p : ackermannBound2[X]) :
    0 ≤ v (aeval σ p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact le_trans (le_min hp hq) (v.map_add _ _)
  | monomial n a =>
    rw [aeval_monomial, AddValuation.map_mul, AddValuation.map_pow]
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    · rw [h0 a ha, zero_add]; exact nsmul_nonneg hs n

theorem valuation_aeval_eq_zero_of_not_dvd (σ : K) (v : AddValuation K (WithTop ℤ))
    (h0 : ∀ c : ackermannBound2, c ≠ 0 → v (algebraMap ackermannBound2 K c) = 0) (hs : 0 ≤ v σ) {q f : ackermannBound2[X]}
    (hq : Irreducible q) (hqv : 0 < v (aeval σ q)) (hf : ¬ q ∣ f) : v (aeval σ f) = 0 := by
  obtain ⟨u, w, huw⟩ := (hq.coprime_iff_not_dvd).mpr hf
  have e := congrArg (aeval σ) huw
  rw [map_add, map_mul, map_mul, map_one] at e
  refine le_antisymm ?_ (aeval_nonneg_valuation σ v h0 hs f)
  by_contra hlt
  push Not at hlt
  have h1 : 0 < v (aeval σ u * aeval σ q) := by
    rw [v.map_mul]
    exact lt_of_lt_of_le hqv (le_add_of_nonneg_left (aeval_nonneg_valuation σ v h0 hs u))
  have h2 : 0 < v (aeval σ w * aeval σ f) := by
    rw [v.map_mul]
    exact lt_of_lt_of_le hlt (le_add_of_nonneg_left (aeval_nonneg_valuation σ v h0 hs w))
  have h3 := v.map_lt_add h1 h2
  rw [e, v.map_one] at h3
  exact lt_irrefl _ h3

theorem aeval_ne_zero_of_transcendental3 {σ : K} (hTrdeg2 : Transcendental ackermannBound2 σ) {p : ackermannBound2[X]} (hp : p ≠ 0) :
    aeval σ p ≠ 0 := fun h => hp (transcendental_iff.mp hTrdeg2 p h)

theorem int_valuation_aeval_pow_mul (σ : K) (hTrdeg2 : Transcendental ackermannBound2 σ) (v : AddValuation K (WithTop ℤ))
    (h0 : ∀ c : ackermannBound2, c ≠ 0 → v (algebraMap ackermannBound2 K c) = 0) (hs : 0 ≤ v σ) {q : ackermannBound2[X]}
    (hq : Irreducible q) (hqv : 0 < v (aeval σ q)) (n : ℕ) {f1 : ackermannBound2[X]} (hf1 : f1 ≠ 0)
    (hnd : ¬ q ∣ f1) : intValuation2 v (aeval σ (q ^ n * f1)) = n * intValuation2 v (aeval σ q) := by
  have hqPos2 := aeval_ne_zero_of_transcendental3 hTrdeg2 hq.ne_zero
  have hFNeZero := aeval_ne_zero_of_transcendental3 hTrdeg2 hf1
  rw [map_mul, map_pow, int_valuation_mul v (pow_ne_zero _ hqPos2) hFNeZero, int_valuation_pow v hqPos2]
  have h := valuation_aeval_eq_zero_of_not_dvd σ v h0 hs hq hqv hnd
  rw [valuation_eq_coe_int_valuation v hFNeZero] at h
  have h' : intValuation2 v (aeval σ f1) = 0 := by exact_mod_cast h
  rw [h', add_zero]

theorem int_valuation_pos (v : AddValuation K (WithTop ℤ)) {x : K} (hx : x ≠ 0) (h : 0 < v x) :
    0 < intValuation2 v x := by
  rw [valuation_eq_coe_int_valuation v hx] at h
  exact_mod_cast h

theorem nonneg_transfer_on_simple_extension (σ : K) (hTrdeg2 : Transcendental ackermannBound2 σ) (v1 v2 : AddValuation K (WithTop ℤ))
    (hV1Trivial : ∀ c : ackermannBound2, c ≠ 0 → v1 (algebraMap ackermannBound2 K c) = 0) (hs1 : 0 ≤ v1 σ)
    (hV2Trivial : ∀ c : ackermannBound2, c ≠ 0 → v2 (algebraMap ackermannBound2 K c) = 0) (hSqrtLe4 : 0 ≤ v2 σ) {q : ackermannBound2[X]}
    (hq : Irreducible q) (hqLower : 0 < v1 (aeval σ q)) (hV2Pos : 0 < v2 (aeval σ q)) {c : K}
    (hc : c ∈ IntermediateField.adjoin ackermannBound2 {σ}) (h : 0 ≤ v1 c) : 0 ≤ v2 c := by
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff (F := ackermannBound2) c).mp hc
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  obtain ⟨a, r1, hra, rfl⟩ := WfDvdMonoid.max_power_factor hr hq
  obtain ⟨b, s1, hqNotDvdS1, rfl⟩ := WfDvdMonoid.max_power_factor hs hq
  have hr1 : r1 ≠ 0 := by rintro rfl; exact hra (dvd_zero _)
  have hS1NeZero : s1 ≠ 0 := by rintro rfl; exact hqNotDvdS1 (dvd_zero _)
  have hR := aeval_ne_zero_of_transcendental3 hTrdeg2 hr
  have hS := aeval_ne_zero_of_transcendental3 hTrdeg2 hs
  have hqPos2 := aeval_ne_zero_of_transcendental3 hTrdeg2 hq.ne_zero
  have e1 := int_valuation_pos v1 hqPos2 hqLower
  have e2 := int_valuation_pos v2 hqPos2 hV2Pos
  rw [valuation_eq_coe_int_valuation v1 (div_ne_zero hR hS), int_valuation_div v1 hR hS,
    int_valuation_aeval_pow_mul σ hTrdeg2 v1 hV1Trivial hs1 hq hqLower a hr1 hra,
    int_valuation_aeval_pow_mul σ hTrdeg2 v1 hV1Trivial hs1 hq hqLower b hS1NeZero hqNotDvdS1] at h
  rw [valuation_eq_coe_int_valuation v2 (div_ne_zero hR hS), int_valuation_div v2 hR hS,
    int_valuation_aeval_pow_mul σ hTrdeg2 v2 hV2Trivial hSqrtLe4 hq hV2Pos a hr1 hra,
    int_valuation_aeval_pow_mul σ hTrdeg2 v2 hV2Trivial hSqrtLe4 hq hV2Pos b hS1NeZero hqNotDvdS1]
  have h' : (0 : ℤ) ≤ a * intValuation2 v1 (aeval σ q) - b * intValuation2 v1 (aeval σ q) := by exact_mod_cast h
  have hab : (b : ℤ) ≤ a := by
    by_contra hc
    push Not at hc
    nlinarith
  have : (0 : ℤ) ≤ a * intValuation2 v2 (aeval σ q) - b * intValuation2 v2 (aeval σ q) := by nlinarith
  exact_mod_cast this

end Poly

end CyclicIsogenyBounds.X.AdaptedValuationBounds

namespace CyclicIsogenyBounds.X.AdaptedValuationBounds

section Count

open Polynomial

variable {ackermannBound2 K : Type} [Field ackermannBound2] [Field K] [Algebra ackermannBound2 K]

theorem valuation_aeval_prod_eq_zero (σ : K) (v : AddValuation K (WithTop ℤ)) (s : Multiset ackermannBound2[X])
    (h : ∀ q ∈ s, v (aeval σ q) = 0) : v (aeval σ s.prod) = 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, map_mul, v.map_mul, h a (Multiset.mem_cons_self _ _),
      ih (fun q hq => h q (Multiset.mem_cons_of_mem hq)), add_zero]

theorem adapted_valuation_family_bound (σ : K) (hTrdeg2 : Transcendental ackermannBound2 σ)
    [FiniteDimensional (IntermediateField.adjoin ackermannBound2 {σ}) K]
    {ι : Type} [Fintype ι] [DecidableEq ι] (nu : ι → AddValuation K (WithTop ℤ)) (pi : ι → K)
    (hP : ∀ j, CyclicIsogenyBounds.G.IsAdaptedValuation (κ := ackermannBound2) σ (nu j) (pi j)) (hinj : Function.Injective nu)
    {q : ackermannBound2[X]} (hq : Irreducible q) (G : Finset ι) (hG : ∀ j ∈ G, 0 < nu j (aeval σ q)) :
    G.card ≤ Module.finrank (IntermediateField.adjoin ackermannBound2 {σ}) K := by
  classical
  set L := IntermediateField.adjoin ackermannBound2 {σ} with hL
  have hx : ∀ j, ∃ x : K, x ≠ 0 ∧ intValuation2 (nu j) x < 0 ∧
      ∀ i ∈ Finset.univ.erase j, 0 < intValuation2 (nu i) x :=
    fun j => exists_approximation_negative_valuation nu pi (fun j => (hP j).2.2) hinj j _ (Finset.notMem_erase j _)
  choose x hx0 hxj hxi using hx
  have li : LinearIndependent L (fun j : G => x j.1) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    by_contra hj
    set T := Finset.univ.filter (fun i : G => g i ≠ 0) with hT
    obtain ⟨minIndex, hMinMem2, hValMinLe⟩ := Finset.exists_min_image T (fun i => intValuation2 (nu j.1) (g i : K))
      ⟨j, by simp [hT, hj]⟩
    have hgMinNeZero : g minIndex ≠ 0 := (Finset.mem_filter.mp hMinMem2).2
    have hGMinNe : (g minIndex : K) ≠ 0 := by simpa using hgMinNeZero
    have hRatioNonneg : ∀ i : G, 0 ≤ nu minIndex.1 ((g i : K) / (g minIndex : K)) := by
      intro i
      by_cases hgi : g i = 0
      · simp [hgi]
      have hGNe2 : (g i : K) ≠ 0 := by simpa using hgi
      have hmi := hValMinLe i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgi⟩)
      have h1 : 0 ≤ nu j.1 ((g i : K) / (g minIndex : K)) := by
        rw [valuation_eq_coe_int_valuation _ (div_ne_zero hGNe2 hGMinNe), int_valuation_div _ hGNe2 hGMinNe]
        exact_mod_cast sub_nonneg.mpr hmi
      exact nonneg_transfer_on_simple_extension σ hTrdeg2 (nu j.1) (nu minIndex.1) (hP j.1).1 (hP j.1).2.1 (hP minIndex.1).1
        (hP minIndex.1).2.1 hq (hG j.1 j.2) (hG minIndex.1 minIndex.2) (L.div_mem (g i).2 (g minIndex).2) h1
    have hSumZero : ∑ i : G, (g i : K) * x i.1 = 0 := by
      simpa [Algebra.smul_def, IntermediateField.algebraMap_apply] using hg
    have hsum : ∑ i : G, ((g i : K) / (g minIndex : K)) * x i.1 = 0 := by
      calc ∑ i : G, ((g i : K) / (g minIndex : K)) * x i.1
          = (g minIndex : K)⁻¹ * ∑ i : G, (g i : K) * x i.1 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [div_eq_mul_inv]
            ring
        _ = 0 := by rw [hSumZero, mul_zero]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ minIndex), div_self hGMinNe, one_mul] at hsum
    have hneg : nu minIndex.1 (x minIndex.1) < 0 := by
      rw [valuation_eq_coe_int_valuation _ (hx0 minIndex.1)]
      exact_mod_cast hxj minIndex.1
    have hlt : nu minIndex.1 (x minIndex.1) <
        nu minIndex.1 (∑ i ∈ Finset.univ.erase minIndex, ((g i : K) / (g minIndex : K)) * x i.1) := by
      apply AddValuation.map_lt_sum _ ((AddValuation.ne_top_iff _).mpr (hx0 minIndex.1))
      intro i hi
      have hij : i.1 ≠ minIndex.1 := fun h => (Finset.ne_of_mem_erase hi) (Subtype.ext h)
      rw [AddValuation.map_mul]
      have hpos : 0 < nu minIndex.1 (x i.1) := by
        rw [valuation_eq_coe_int_valuation _ (hx0 i.1)]
        exact_mod_cast hxi i.1 minIndex.1 (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩)
      calc nu minIndex.1 (x minIndex.1) < 0 := hneg
        _ < nu minIndex.1 (x i.1) := hpos
        _ ≤ _ := le_add_of_nonneg_left (hRatioNonneg i)
    have e := AddValuation.map_add_eq_of_lt_left _ hlt
    rw [hsum, AddValuation.map_zero] at e
    exact (AddValuation.ne_top_iff _).mpr (hx0 minIndex.1) e.symm
  have := li.fintype_card_le_finrank
  simpa using this

theorem valuation_count_bound2 : CyclicIsogenyBounds.X.ValuationCountBound := by
  intro ackermannBound2 K _ _ _ _ σ hTrdeg2 hfin N ρ cardBound hN hDegLeBound hρ ι _ nu pi hinj hP hpos
  classical
  set T := (UniqueFactorizationMonoid.normalizedFactors N).toFinset with hT
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.prod_normalizedFactors hN
  have hex : ∀ j, ∃ q ∈ T, 0 < nu j (aeval σ q) := by
    intro j
    by_contra hc
    push Not at hc
    have hz : ∀ q ∈ UniqueFactorizationMonoid.normalizedFactors N, nu j (aeval σ q) = 0 :=
      fun q hq => le_antisymm (hc q (Multiset.mem_toFinset.mpr hq))
        (aeval_nonneg_valuation σ (nu j) (hP j).1 (hP j).2.1 q)
    have hConjVal := valuation_aeval_prod_eq_zero σ (nu j) _ hz
    obtain ⟨r, hr, hCEq⟩ := Polynomial.isUnit_iff.mp u.isUnit
    have hu0 : nu j (aeval σ (u : ackermannBound2[X])) = 0 := by
      rw [← hCEq, aeval_C]
      exact (hP j).1 r hr.ne_zero
    have h := hpos j
    rw [← hu, map_mul, AddValuation.map_mul, hConjVal, hu0, add_zero] at h
    exact lt_irrefl _ h
  choose f hfMem11 hStrictPos2 using hex
  have hcard := Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := T) (f := f)
    (fun j _ => hfMem11 j)
  have hFibreCard : ∀ q ∈ T, (Finset.univ.filter (fun j => f j = q)).card ≤ ρ := by
    intro q hq
    refine (adapted_valuation_family_bound σ hTrdeg2 nu pi hP hinj
      (UniqueFactorizationMonoid.irreducible_of_normalized_factor q (Multiset.mem_toFinset.mp hq))
      _ ?_).trans hρ
    intro j hj
    rw [← (Finset.mem_filter.mp hj).2]
    exact hStrictPos2 j
  have hTCardLe : T.card ≤ cardBound := by
    refine (Multiset.toFinset_card_le _).trans (le_trans ?_ hDegLeBound)
    have hNatDegEq : N.natDegree = (Multiset.map Polynomial.natDegree
        (UniqueFactorizationMonoid.normalizedFactors N)).sum := by
      rw [← Polynomial.natDegree_multiset_prod _
        (UniqueFactorizationMonoid.zero_notMem_normalizedFactors N)]
      exact Polynomial.natDegree_eq_of_degree_eq
        (Polynomial.degree_eq_degree_of_associated ⟨u, hu⟩).symm
    rw [hNatDegEq]
    have := Multiset.card_nsmul_le_sum
      (s := Multiset.map Polynomial.natDegree (UniqueFactorizationMonoid.normalizedFactors N))
      (a := 1) (by
        intro d hd
        obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hd
        exact (UniqueFactorizationMonoid.irreducible_of_normalized_factor q hq).natDegree_pos)
    simpa using this
  calc Fintype.card ι = (Finset.univ : Finset ι).card := Finset.card_univ.symm
    _ = _ := hcard
    _ ≤ T.card • ρ := Finset.sum_le_card_nsmul _ _ _ hFibreCard
    _ ≤ cardBound * ρ := by rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ hTCardLe

end Count

end CyclicIsogenyBounds.X.AdaptedValuationBounds

namespace CyclicIsogenyBounds.X

theorem valuation_count_bound : ValuationCountBound := AdaptedValuationBounds.valuation_count_bound2

end CyclicIsogenyBounds.X
