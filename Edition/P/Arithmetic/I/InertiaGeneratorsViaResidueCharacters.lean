/- Reading edition
Proves that inertia preserves valuations and constructs an injective residue character
from a uniformizer when the residue prime exceeds the Galois group order, yielding an
inertia generator.
-/

module
public import P.Arithmetic.L.LocalAndGlobalDeterminantHypotheses
public import P.Arithmetic.R.RationalValuationThresholdEquivalence

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.PolyNorms
open ArithmeticCore.UniformSelection.Core NumberField IsDedekindDomain WithZero

theorem exists_exp_of_ne_zero {x : ℤᵐ⁰} (hx : x ≠ 0) : ∃ a : ℤ, x = exp a := ⟨log x, (exp_log hx).symm⟩

theorem le_exp_neg_one_of_lt_one {x : ℤᵐ⁰} (h : x < 1) : x ≤ exp (-1) := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact zero_le'
  obtain ⟨a, rfl⟩ := exists_exp_of_ne_zero hx
  have ha : a < 0 := exp_lt_exp.1 (h : exp a < exp 0)
  exact exp_le_exp.2 (by omega)

theorem exp_neg_one_lt_one : (exp (-1 : ℤ) : ℤᵐ⁰) < 1 :=
  (exp_lt_exp.2 (by norm_num : (-1 : ℤ) < 0) : exp (-1 : ℤ) < exp 0)

theorem valuation_add_eq_of_lt {K : Type} [Field K] (v : Valuation K ℤᵐ⁰) {x y : K} (h : v y < v x) :
    v (x + y) = v x := by
  have h1 : v (x + y) ≤ v x := (v.map_add x y).trans (max_le le_rfl h.le)
  have h2 : v x ≤ max (v (x + y)) (v y) := by simpa using v.map_sub (x + y) y
  rcases le_max_iff.1 h2 with h3 | h3
  · exact le_antisymm h1 h3
  · exact absurd h3 (not_le.2 h)

theorem valuation_div_uniformizer_le_one2 {K : Type} [Field K] (v : Valuation K ℤᵐ⁰) {x p : K} (hp : v p = exp (-1))
    (hx : v x < 1) : v (x / p) ≤ 1 := by
  rcases eq_or_ne (v x) 0 with h0 | h0
  · rw [map_div₀, h0, zero_div]; exact zero_le'
  obtain ⟨a, ha⟩ := exists_exp_of_ne_zero h0
  have h1 : a < 0 := exp_lt_exp.1 (show exp a < exp 0 by rw [← ha]; exact hx)
  rw [map_div₀, ha, hp, ← exp_sub]
  exact (exp_le_exp.2 (by omega) : exp (a - -1) ≤ exp 0)

section
variable {L : Type} [Field L] [NumberField L] {w : pairConsistencyIndicator L}

private theorem inertia_valuation_le_one {g : L ≃ₐ[ℚ] L} (hg : ActsTriviallyOnResidueField2 w g) {y : L}
    (hy : w.valuation L y ≤ 1) : w.valuation L (g y) ≤ 1 := by
  have e : g y = (g y - y) + y := by ring
  rw [e]
  exact ((w.valuation L).map_add _ _).trans (max_le (hg y hy).le hy)

private theorem inertia_valuation_lt_one {g : L ≃ₐ[ℚ] L} (hg : ActsTriviallyOnResidueField2 w g) {y : L}
    (hy : w.valuation L y < 1) : w.valuation L (g y) < 1 := by
  have e : g y = (g y - y) + y := by ring
  rw [e]
  exact lt_of_le_of_lt ((w.valuation L).map_add _ _) (max_lt (hg y hy.le) hy)

theorem inertia_valuation_eq_one {g : L ≃ₐ[ℚ] L} (hg : ActsTriviallyOnResidueField2 w g) {y : L}
    (hy : w.valuation L y = 1) : w.valuation L (g y) = 1 := by
  have e : g y = y + (g y - y) := by ring
  rw [e, valuation_add_eq_of_lt _ (by rw [hy]; exact hg y hy.le), hy]

theorem is_inertia_one : ActsTriviallyOnResidueField2 w (1 : L ≃ₐ[ℚ] L) := by
  unfold ActsTriviallyOnResidueField2
  intro y _
  simp

theorem is_inertia_mul {g h : L ≃ₐ[ℚ] L} (hg : ActsTriviallyOnResidueField2 w g) (hh : ActsTriviallyOnResidueField2 w h) : ActsTriviallyOnResidueField2 w (g * h) := by
  unfold ActsTriviallyOnResidueField2
  intro y hy
  have e : (g * h) y - y = (g (h y) - h y) + (h y - y) := by rw [AlgEquiv.mul_apply]; ring
  rw [e]
  exact lt_of_le_of_lt ((w.valuation L).map_add _ _)
    (max_lt (hg (h y) (inertia_valuation_le_one hh hy)) (hh y hy))

theorem is_inertia_pow {g : L ≃ₐ[ℚ] L} (hg : ActsTriviallyOnResidueField2 w g) (n : ℕ) : ActsTriviallyOnResidueField2 w (g ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact is_inertia_one
  | succ n ih => rw [pow_succ]; exact is_inertia_mul ih hg

theorem is_inertia_inv {g : L ≃ₐ[ℚ] L} (hg : ActsTriviallyOnResidueField2 w g) : ActsTriviallyOnResidueField2 w g⁻¹ := by
  have h1 : g ^ (orderOf g - 1) * g = 1 := by
    rw [← pow_succ, Nat.sub_add_cancel (orderOf_pos g), pow_orderOf_eq_one]
  rw [← eq_inv_of_mul_eq_one_left h1]
  exact is_inertia_pow hg _

variable (w) in
def inertiaSubgroup : Subgroup (L ≃ₐ[ℚ] L) where
  carrier := {g | ActsTriviallyOnResidueField2 w g}
  one_mem' := is_inertia_one
  mul_mem' ha hb := is_inertia_mul ha hb
  inv_mem' ha := is_inertia_inv ha

theorem mem_inertia_subgroup_iff {g : L ≃ₐ[ℚ] L} : g ∈ inertiaSubgroup w ↔ ActsTriviallyOnResidueField2 w g := Iff.rfl

theorem inertia_valuation_uniformizer {g : L ≃ₐ[ℚ] L} (hg : ActsTriviallyOnResidueField2 w g) {π : L}
    (hπ : w.valuation L π = exp (-1)) : w.valuation L (g π) = exp (-1) := by
  have hPiNeZero : π ≠ 0 := by
    rintro rfl
    rw [map_zero] at hπ
    exact exp_ne_zero hπ.symm
  have key : ∀ f : L ≃ₐ[ℚ] L, ActsTriviallyOnResidueField2 w f → w.valuation L (f π) ≤ exp (-1) := fun f hf =>
    le_exp_neg_one_of_lt_one (inertia_valuation_lt_one hf (by rw [hπ]; exact exp_neg_one_lt_one))
  obtain ⟨a, ha⟩ := exists_exp_of_ne_zero ((Valuation.ne_zero_iff _).2 ((map_ne_zero g).2 hPiNeZero))
  obtain ⟨b, hb⟩ := exists_exp_of_ne_zero ((Valuation.ne_zero_iff _).2 ((map_ne_zero g⁻¹).2 hPiNeZero))
  have h1 : a ≤ -1 := exp_le_exp.1 (ha ▸ key g hg)
  have h2 : b ≤ -1 := exp_le_exp.1 (hb ▸ key g⁻¹ (is_inertia_inv hg))
  have hs : g (g⁻¹ π / π) = π / g π := by
    rw [map_div₀, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  have h3 := inertia_valuation_le_one hg (y := g⁻¹ π / π) (by
    rw [map_div₀, hb, hπ, ← exp_sub]
    exact (exp_le_exp.2 (by omega) : exp (b - -1) ≤ exp 0))
  rw [hs, map_div₀, hπ, ha, ← exp_sub] at h3
  have h4 : -1 - a ≤ 0 := exp_le_exp.1 (h3 : exp (-1 - a) ≤ exp 0)
  rw [ha, show a = -1 by omega]

theorem inertia_preserves_valuation {g : L ≃ₐ[ℚ] L} (hg : ActsTriviallyOnResidueField2 w g) (y : L) :
    w.valuation L (g y) = w.valuation L y := by
  obtain ⟨π, hπ⟩ := w.valuation_exists_uniformizer L
  have hPiNeZero : π ≠ 0 := by
    rintro rfl
    rw [map_zero] at hπ
    exact exp_ne_zero hπ.symm
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  have hPullback8 := inertia_valuation_uniformizer hg hπ
  obtain ⟨j, hj⟩ := exists_exp_of_ne_zero ((Valuation.ne_zero_iff _).2 hy)
  obtain ⟨c, hc⟩ := exists_exp_of_ne_zero ((Valuation.ne_zero_iff _).2 ((map_ne_zero g).2 hy))
  have hPowBound8 : (exp (-1 : ℤ) : ℤᵐ⁰) ^ j = exp (-j) := by
    have hNonzero : (exp (-1 : ℤ) : ℤᵐ⁰) ^ j ≠ 0 := zpow_ne_zero j exp_ne_zero
    rw [← exp_log hNonzero, log_zpow, log_exp, smul_eq_mul, mul_neg_one]
  have hu : w.valuation L (y * π ^ j) = 1 := by
    rw [map_mul, map_zpow₀, hj, hπ, hPowBound8, ← exp_add]
    exact (congrArg exp (by ring : j + -j = 0) : exp (j + -j) = exp 0)
  have hgu := inertia_valuation_eq_one hg hu
  rw [map_mul, map_zpow₀, map_mul, map_zpow₀, hc, hPullback8, hPowBound8, ← exp_add] at hgu
  have h5 : c + -j = 0 := exp_injective (hgu : exp (c + -j) = exp 0)
  rw [hc, hj, show c = j by omega]

variable (w) in
def valuationMaximalIdeal2 : Ideal (w.valuation L).integer where
  carrier := {a | w.valuation L a < 1}
  add_mem' {a b} ha hb := by
    show w.valuation L ((a + b : (w.valuation L).integer) : L) < 1
    rw [AddMemClass.coe_add]
    exact lt_of_le_of_lt ((w.valuation L).map_add _ _) (max_lt ha hb)
  zero_mem' := by
    show w.valuation L ((0 : (w.valuation L).integer) : L) < 1
    simp
  smul_mem' c a ha := by
    show w.valuation L ((c • a : (w.valuation L).integer) : L) < 1
    rw [smul_eq_mul, MulMemClass.coe_mul, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (((w.valuation L).mem_integer_iff _).1 c.2)) ha

theorem mem_valuation_maximal_ideal_iff {a : (w.valuation L).integer} : a ∈ valuationMaximalIdeal2 w ↔ w.valuation L a < 1 := Iff.rfl

instance valuationMaximalIdealIsPrime : (valuationMaximalIdeal2 w).IsPrime where
  ne_top' h := by
    have h1 : (1 : (w.valuation L).integer) ∈ valuationMaximalIdeal2 w := by rw [h]; exact Submodule.mem_top
    rw [mem_valuation_maximal_ideal_iff] at h1
    simp at h1
  mem_or_mem' {a b} hab := by
    rw [mem_valuation_maximal_ideal_iff, MulMemClass.coe_mul, map_mul] at hab
    rw [mem_valuation_maximal_ideal_iff, mem_valuation_maximal_ideal_iff]
    have ha := ((w.valuation L).mem_integer_iff _).1 a.2
    have hb := ((w.valuation L).mem_integer_iff _).1 b.2
    by_contra hc
    push_neg at hc
    rw [le_antisymm ha hc.1, le_antisymm hb hc.2, one_mul] at hab
    exact lt_irrefl _ hab

def inertiaRatio (π : L) (hπ : π ≠ 0) (g : inertiaSubgroup w) : (w.valuation L).integer :=
  ⟨(g : L ≃ₐ[ℚ] L) π / π, ((w.valuation L).mem_integer_iff _).2 (le_of_eq (by
    rw [map_div₀, inertia_preserves_valuation (mem_inertia_subgroup_iff.1 g.2),
      div_self ((Valuation.ne_zero_iff _).2 hπ)]))⟩

theorem coe_inertia_ratio (π : L) (hπ : π ≠ 0) (g : inertiaSubgroup w) :
    (inertiaRatio π hπ g : L) = (g : L ≃ₐ[ℚ] L) π / π := rfl

theorem valuation_inertia_ratio_eq_one2 (π : L) (hπ : π ≠ 0) (g : inertiaSubgroup w) :
    w.valuation L ((g : L ≃ₐ[ℚ] L) π / π) = 1 := by
  rw [map_div₀, inertia_preserves_valuation (mem_inertia_subgroup_iff.1 g.2), div_self ((Valuation.ne_zero_iff _).2 hπ)]

variable (w) in
def inertiaResidueCharacter2 (π : L) (hπ : π ≠ 0) : inertiaSubgroup w →* (w.valuation L).integer ⧸ valuationMaximalIdeal2 w where
  toFun g := Ideal.Quotient.mk _ (inertiaRatio π hπ g)
  map_one' := by
    rw [show inertiaRatio π hπ 1 = 1 from Subtype.ext (by simp [coe_inertia_ratio, hπ]), map_one]
  map_mul' g h := by
    rw [← map_mul, Ideal.Quotient.eq, mem_valuation_maximal_ideal_iff, AddSubgroupClass.coe_sub, MulMemClass.coe_mul,
      coe_inertia_ratio, coe_inertia_ratio, coe_inertia_ratio, Subgroup.coe_mul, AlgEquiv.mul_apply]
    have hg := mem_inertia_subgroup_iff.1 g.2
    have hh : (h : L ≃ₐ[ℚ] L) π = ((h : L ≃ₐ[ℚ] L) π / π) * π := (div_mul_cancel₀ _ hπ).symm
    have ha := valuation_inertia_ratio_eq_one2 π hπ h
    generalize (h : L ≃ₐ[ℚ] L) π / π = a at hh ha
    rw [hh, map_mul, show (g : L ≃ₐ[ℚ] L) a * (g : L ≃ₐ[ℚ] L) π / π - (g : L ≃ₐ[ℚ] L) π / π * a =
      ((g : L ≃ₐ[ℚ] L) π / π) * ((g : L ≃ₐ[ℚ] L) a - a) by ring, map_mul, valuation_inertia_ratio_eq_one2 π hπ g, one_mul]
    exact hg a ha.le

theorem valuation_ratio_sub_one_lt_one (π : L) (hπ : π ≠ 0) {g : inertiaSubgroup w}
    (hg : inertiaResidueCharacter2 w π hπ g = 1) : w.valuation L ((g : L ≃ₐ[ℚ] L) π / π - 1) < 1 := by
  change Ideal.Quotient.mk _ (inertiaRatio π hπ g) = 1 at hg
  rw [← map_one (Ideal.Quotient.mk (valuationMaximalIdeal2 w)), Ideal.Quotient.eq, mem_valuation_maximal_ideal_iff,
    AddSubgroupClass.coe_sub, coe_inertia_ratio, OneMemClass.coe_one] at hg
  exact hg

def cyclicAverage (h : L ≃ₐ[ℚ] L) (m : ℕ) (y : L) : L := (m : L)⁻¹ * ∑ j ∈ Finset.range m, (h ^ j) y

theorem cyclic_average_fixed {h : L ≃ₐ[ℚ] L} {m : ℕ} (hm : h ^ m = 1) (y : L) :
    h (cyclicAverage h m y) = cyclicAverage h m y := by
  unfold cyclicAverage
  rw [map_mul, map_inv₀, map_natCast, map_sum]
  congr 1
  have e1 := Finset.sum_range_succ (fun j => (h ^ j) y) m
  have e2 := Finset.sum_range_succ' (fun j => (h ^ j) y) m
  simp only [hm, pow_zero, AlgEquiv.one_apply] at e1 e2
  have e3 : ∀ j : ℕ, h ((h ^ j) y) = (h ^ (j + 1)) y := fun j => by rw [pow_succ', AlgEquiv.mul_apply]
  simp only [e3]
  linear_combination e1 - e2

theorem sub_cyclic_average_eq_sum {h : L ≃ₐ[ℚ] L} {m : ℕ} (hm : (m : L) ≠ 0) (y : L) :
    y - cyclicAverage h m y = (m : L)⁻¹ * ∑ j ∈ Finset.range m, (y - (h ^ j) y) := by
  unfold cyclicAverage
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub, ← mul_assoc,
    inv_mul_cancel₀ hm, one_mul]

theorem inertia_residue_character_injective {q : ℕ} (hw : Over w q) (hcard : Nat.card (L ≃ₐ[ℚ] L) < q) {π : L}
    (hπ : w.valuation L π = exp (-1)) (hPiNeZero : π ≠ 0) : Function.Injective (inertiaResidueCharacter2 w π hPiNeZero) := by
  rw [injective_iff_map_eq_one]
  intro h hχ
  have hPreserve2 : ActsTriviallyOnResidueField2 w (h : L ≃ₐ[ℚ] L) := mem_inertia_subgroup_iff.1 h.2
  have hm0 : 0 < orderOf (h : L ≃ₐ[ℚ] L) := orderOf_pos _
  have hRatioBound5 : orderOf (h : L ≃ₐ[ℚ] L) < q :=
    lt_of_le_of_lt (Nat.le_of_dvd Nat.card_pos (orderOf_dvd_natCard _)) hcard
  have hMapEq : w.valuation L ((orderOf (h : L ≃ₐ[ℚ] L) : L)⁻¹) = 1 := by
    rw [map_inv₀, ArithmeticCore.UniformSelection.Loc.valuation_nat_cast_eq_one_of_coprime2 hw
      (Nat.coprime_of_lt_prime hm0.ne' hRatioBound5 hw.1), inv_one]
  have hLogQLe : (orderOf (h : L ≃ₐ[ℚ] L) : L) ≠ 0 := Nat.cast_ne_zero.2 hm0.ne'
  have hPowBound8 : (h : L ≃ₐ[ℚ] L) ^ orderOf (h : L ≃ₐ[ℚ] L) = 1 := pow_orderOf_eq_one _
  have hApprox2 : ∀ y, w.valuation L y ≤ 1 →
      w.valuation L (y - cyclicAverage (h : L ≃ₐ[ℚ] L) (orderOf (h : L ≃ₐ[ℚ] L)) y) < 1 := by
    intro y hy
    rw [sub_cyclic_average_eq_sum hLogQLe, map_mul, hMapEq, one_mul]
    refine (w.valuation L).map_sum_lt one_ne_zero fun j _ => ?_
    rw [Valuation.map_sub_swap]
    exact is_inertia_pow hPreserve2 j y hy
  have hDivBound : ∀ j : ℕ, w.valuation L (((h : L ≃ₐ[ℚ] L) ^ j) π / π - 1) < 1 := by
    intro j
    have := valuation_ratio_sub_one_lt_one π hPiNeZero (g := h ^ j) (by rw [map_pow, hχ, one_pow])
    simpa using this
  set p := cyclicAverage (h : L ≃ₐ[ℚ] L) (orderOf (h : L ≃ₐ[ℚ] L)) π with hp
  have hValPiSubP : w.valuation L (π - p) ≤ exp (-1) * exp (-1) := by
    rw [hp, sub_cyclic_average_eq_sum hLogQLe, map_mul, hMapEq, one_mul]
    refine (w.valuation L).map_sum_le fun j _ => ?_
    have e : π - ((h : L ≃ₐ[ℚ] L) ^ j) π = π * -(((h : L ≃ₐ[ℚ] L) ^ j) π / π - 1) := by
      field_simp
      ring
    rw [e, map_mul, Valuation.map_neg, hπ]
    exact mul_le_mul' le_rfl (le_exp_neg_one_of_lt_one (hDivBound j))
  have hlt : w.valuation L (p - π) < w.valuation L π := by
    rw [Valuation.map_sub_swap, hπ]
    exact lt_of_le_of_lt hValPiSubP (show exp (-1) * exp (-1) < exp (-1) from
      (exp_lt_exp.2 (by norm_num) : exp (-1 + -1 : ℤ) < exp (-1)))
  have hvAux6 : w.valuation L p = exp (-1) := by
    have e : p = π + (p - π) := by ring
    rw [e, valuation_add_eq_of_lt _ hlt, hπ]
  have hp0 : p ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hvAux6
    exact exp_ne_zero hvAux6.symm
  have hFixP2 : (h : L ≃ₐ[ℚ] L) p = p := cyclic_average_fixed hPowBound8 π
  have hStep17 : ∀ n : ℕ, ∀ y, w.valuation L y ≤ 1 →
      w.valuation L ((h : L ≃ₐ[ℚ] L) y - y) ≤ exp (-(n : ℤ)) := by
    intro n
    induction n with
    | zero => intro y hy; simpa using (hPreserve2 y hy).le
    | succ n ih =>
      intro y hy
      set a := cyclicAverage (h : L ≃ₐ[ℚ] L) (orderOf (h : L ≃ₐ[ℚ] L)) y with ha
      have hFixA3 : (h : L ≃ₐ[ℚ] L) a = a := cyclic_average_fixed hPowBound8 y
      have hy1 := valuation_div_uniformizer_le_one2 (w.valuation L) hvAux6 (hApprox2 y hy)
      have e : p * ((y - a) / p) = y - a := by field_simp
      calc w.valuation L ((h : L ≃ₐ[ℚ] L) y - y)
          = w.valuation L (p * ((h : L ≃ₐ[ℚ] L) ((y - a) / p) - (y - a) / p)) := by
            congr 1
            conv_lhs => rw [show y = a + p * ((y - a) / p) by rw [e]; ring]
            rw [map_add, map_mul, hFixA3, hFixP2]
            ring
        _ = exp (-1) * w.valuation L ((h : L ≃ₐ[ℚ] L) ((y - a) / p) - (y - a) / p) := by
            rw [map_mul, hvAux6]
        _ ≤ exp (-1) * exp (-(n : ℤ)) := mul_le_mul' le_rfl (ih _ hy1)
        _ = exp (-((n + 1 : ℕ) : ℤ)) := by
            rw [← exp_add]
            congr 1
            push_cast
            ring
  have hFixIntegral : ∀ y, w.valuation L y ≤ 1 → (h : L ≃ₐ[ℚ] L) y = y := by
    intro y hy
    by_contra hNonzero
    obtain ⟨c, hc⟩ := exists_exp_of_ne_zero ((Valuation.ne_zero_iff _).2 (sub_ne_zero.2 hNonzero))
    have h1 := hStep17 ((-c).toNat + 1) y hy
    rw [hc] at h1
    have h2 := exp_le_exp.1 h1
    push_cast at h2
    omega
  have hfix : ∀ y, (h : L ≃ₐ[ℚ] L) y = y := by
    intro y
    by_cases hy : w.valuation L y ≤ 1
    · exact hFixIntegral y hy
    have hy0 : y ≠ 0 := by
      rintro rfl
      simp at hy
    obtain ⟨c, hc⟩ := exists_exp_of_ne_zero ((Valuation.ne_zero_iff _).2 hy0)
    have hc0 : 0 < c := by
      rw [hc] at hy
      push_neg at hy
      exact exp_lt_exp.1 (hy : exp 0 < exp c)
    have hinv : w.valuation L y⁻¹ ≤ 1 := by
      rw [map_inv₀, hc, inv_exp]
      exact (exp_le_exp.2 (by omega) : exp (-c) ≤ exp 0)
    have h1 := hFixIntegral y⁻¹ hinv
    rw [map_inv₀] at h1
    exact inv_injective h1
  exact Subtype.ext (AlgEquiv.ext fun y => by simpa using hfix y)

end

end ArithmeticCore.UniformSelection.PolyNorms

open ArithmeticCore.UniformSelection.Core ArithmeticCore.UniformSelection.PolyNorms WithZero in
theorem ArithmeticCore.UniformSelection.PolyNorms.frobenius_generator_exists : ArithmeticCore.UniformSelection.PolyNorms.InertiaGeneratorForLargePrimes := by
  unfold ArithmeticCore.UniformSelection.PolyNorms.InertiaGeneratorForLargePrimes
  intro L _ _ _ w q hw hcard
  obtain ⟨π, hπ⟩ := w.valuation_exists_uniformizer L
  have hPiNeZero : π ≠ 0 := by
    rintro rfl
    rw [map_zero] at hπ
    exact exp_ne_zero hπ.symm
  haveI : IsCyclic (inertiaSubgroup w) :=
    isCyclic_of_injective_ringHom (inertiaResidueCharacter2 w π hPiNeZero) (inertia_residue_character_injective hw hcard hπ hPiNeZero)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := inertiaSubgroup w)
  refine ⟨g, ?_⟩
  unfold IsInertiaGenerator
  refine ⟨mem_inertia_subgroup_iff.1 g.2, fun h hh => ?_⟩
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hg ⟨h, mem_inertia_subgroup_iff.2 hh⟩)
  exact Subgroup.mem_zpowers_iff.2 ⟨k, by simpa using congrArg Subtype.val hk⟩
