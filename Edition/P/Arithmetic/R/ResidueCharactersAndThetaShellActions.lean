/- Reading edition
Constructs residue field reduction and reduced additive characters, then combines ternary
theta shell calculations with Weil tensor action formulas and Cartan normalizer bounds.
-/

module
public import P.Arithmetic.T.ThetaLeadingCoefficientUnitCriteria
import P.Arithmetic.T.TensorActionIsMultiplicative
import P.Arithmetic.C.CartanNormalizerLineFiber
import P.Consequences.H.HeightAndPrimeBoundsFromRadicalAlternative

@[expose] public section

namespace ArithmeticCore.ExtendedVars.RationalPlaces

open ArithmeticResults Matrix
open scoped MatrixGroups

namespace ThetaShellNormalizerReduction

section AlgebraicIntegers3

variable {L : Subfield ℂ} (v : AbsoluteValue L ℝ) (hWitness : IsNonarchimedean v)

def valuationRing5 : Subring L where
  carrier := {a | v a ≤ 1}
  mul_mem' {a b} ha hb := by
    have ha' : v a ≤ 1 := ha
    have hb' : v b ≤ 1 := hb
    show v (a * b) ≤ 1
    rw [map_mul]
    nlinarith [v.nonneg a, v.nonneg b]
  one_mem' := by simp
  add_mem' {a b} ha hb := (hWitness a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

def valuationMaximalIdeal3 : Ideal (valuationRing5 v hWitness) where
  carrier := {a | v a < 1}
  add_mem' {a b} ha hb := (hWitness a b).trans_lt (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' c a ha := by
    have ha' : v (a : L) < 1 := ha
    show v ((c : L) * a) < 1
    rw [map_mul]
    calc v c * v a ≤ 1 * v a := mul_le_mul_of_nonneg_right c.2 (v.nonneg _)
      _ < 1 := by rwa [one_mul]

theorem open_unit_ideal_is_maximal : (valuationMaximalIdeal3 v hWitness).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h => ?_, fun I x hle hx hxI => ?_⟩
  · have h1 : v ((1 : valuationRing5 v hWitness) : L) < 1 := h
    simp at h1
  · have hx1 : v (x : L) = 1 := le_antisymm x.2 (not_lt.mp hx)
    have hx0 : (x : L) ≠ 0 := by
      intro h
      rw [h, map_zero] at hx1
      exact zero_ne_one hx1
    have hinv : (x : L)⁻¹ ∈ valuationRing5 v hWitness := by
      show v (x : L)⁻¹ ≤ 1
      rw [map_inv₀, hx1, inv_one]
    have h1 : (1 : valuationRing5 v hWitness) = ⟨(x : L)⁻¹, hinv⟩ * x :=
      Subtype.ext (by simp [hx0])
    rw [h1]
    exact I.mul_mem_left _ hxI

instance : (valuationMaximalIdeal3 v hWitness).IsMaximal := open_unit_ideal_is_maximal v hWitness

abbrev ResidueField3 : Type := valuationRing5 v hWitness ⧸ valuationMaximalIdeal3 v hWitness

noncomputable instance : Field (ResidueField3 v hWitness) := Ideal.Quotient.field _

noncomputable def complexValuationRing : Subring ℂ := (valuationRing5 v hWitness).map L.subtype

theorem mem_complex_valuation_ring_iff {z : ℂ} : z ∈ complexValuationRing v hWitness ↔ ∃ a : L, v a ≤ 1 ∧ (a : ℂ) = z := by
  simp only [complexValuationRing, Subring.mem_map]
  rfl

noncomputable def residueHom2 : complexValuationRing v hWitness →+* ResidueField3 v hWitness :=
  (Ideal.Quotient.mk (valuationMaximalIdeal3 v hWitness)).comp
    ((valuationRing5 v hWitness).equivMapOfInjective L.subtype Subtype.val_injective).symm.toRingHom

noncomputable def reduce (z : ℂ) : ResidueField3 v hWitness := by
  classical
  exact if h : z ∈ complexValuationRing v hWitness then residueHom2 v hWitness ⟨z, h⟩ else 0

theorem reduce_eq_residue_hom_of_mem {z : ℂ} (h : z ∈ complexValuationRing v hWitness) : reduce v hWitness z = residueHom2 v hWitness ⟨z, h⟩ := by
  simp [reduce, h]

theorem reduce_add3 {z w : ℂ} (hz : z ∈ complexValuationRing v hWitness) (hw : w ∈ complexValuationRing v hWitness) :
    reduce v hWitness (z + w) = reduce v hWitness z + reduce v hWitness w := by
  rw [reduce_eq_residue_hom_of_mem v hWitness (add_mem hz hw), reduce_eq_residue_hom_of_mem v hWitness hz, reduce_eq_residue_hom_of_mem v hWitness hw, ← map_add]
  rfl

theorem reduce_mul2 {z w : ℂ} (hz : z ∈ complexValuationRing v hWitness) (hw : w ∈ complexValuationRing v hWitness) :
    reduce v hWitness (z * w) = reduce v hWitness z * reduce v hWitness w := by
  rw [reduce_eq_residue_hom_of_mem v hWitness (mul_mem hz hw), reduce_eq_residue_hom_of_mem v hWitness hz, reduce_eq_residue_hom_of_mem v hWitness hw, ← map_mul]
  rfl

theorem reduce_one : reduce v hWitness 1 = 1 := by
  rw [reduce_eq_residue_hom_of_mem v hWitness (one_mem _), ← map_one (residueHom2 v hWitness)]
  rfl

theorem reduce_zero : reduce v hWitness 0 = 0 := by
  rw [reduce_eq_residue_hom_of_mem v hWitness (zero_mem _), ← map_zero (residueHom2 v hWitness)]
  rfl

theorem reduce_natCast2 (m : ℕ) : reduce v hWitness (m : ℂ) = m := by
  rw [reduce_eq_residue_hom_of_mem v hWitness (natCast_mem _ m), ← map_natCast (residueHom2 v hWitness) m]
  rfl

theorem reduce_sum {ι : Type*} (t : Finset ι) (f : ι → ℂ) (h : ∀ i ∈ t, f i ∈ complexValuationRing v hWitness) :
    reduce v hWitness (∑ i ∈ t, f i) = ∑ i ∈ t, reduce v hWitness (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [reduce_zero]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      reduce_add3 v hWitness (h a (Finset.mem_insert_self a t))
        (sum_mem fun i hi => h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

theorem reduce_coe_eq_quotient_mk {a : L} (ha : v a ≤ 1) :
    reduce v hWitness (a : ℂ) = Ideal.Quotient.mk (valuationMaximalIdeal3 v hWitness) ⟨a, ha⟩ := by
  have hm : (a : ℂ) ∈ complexValuationRing v hWitness := (mem_complex_valuation_ring_iff v hWitness).2 ⟨a, ha, rfl⟩
  rw [reduce_eq_residue_hom_of_mem v hWitness hm]
  have he : ((valuationRing5 v hWitness).equivMapOfInjective L.subtype Subtype.val_injective).symm ⟨(a : ℂ), hm⟩ =
      ⟨a, ha⟩ := by
    rw [RingEquiv.symm_apply_eq]
    rfl
  change Ideal.Quotient.mk _
    (((valuationRing5 v hWitness).equivMapOfInjective L.subtype Subtype.val_injective).symm ⟨(a : ℂ), hm⟩) = _
  rw [he]

theorem reduce_ne_zero_of_abs_eq_one {a : L} (ha : v a = 1) : reduce v hWitness (a : ℂ) ≠ 0 := by
  rw [reduce_coe_eq_quotient_mk v hWitness ha.le, Ne, Ideal.Quotient.eq_zero_iff_mem]
  intro h
  have h1 : v a < 1 := h
  rw [ha] at h1
  exact lt_irrefl _ h1

theorem exists_unit_lift_of_reduce_ne_zero {z : ℂ} (hz : z ∈ complexValuationRing v hWitness) (h : reduce v hWitness z ≠ 0) :
    ∃ a : L, (a : ℂ) = z ∧ v a = 1 := by
  obtain ⟨a, ha, rfl⟩ := (mem_complex_valuation_ring_iff v hWitness).1 hz
  refine ⟨a, rfl, le_antisymm ha (not_lt.mp fun hlt => h ?_)⟩
  rw [reduce_coe_eq_quotient_mk v hWitness ha, Ideal.Quotient.eq_zero_iff_mem]
  exact hlt

end AlgebraicIntegers3

section PeriodTransforms

variable {p : ℕ} [Fact p.Prime]

theorem scaled_add_char_add2 (s t : ZMod p) : scaledAddChar (s + t) = scaledAddChar s * scaledAddChar t := by
  simp only [scaledAddChar, mul_add, AddChar.map_add_eq_mul]

theorem scaled_add_char_zero2 : scaledAddChar (0 : ZMod p) = 1 := by
  simp [scaledAddChar]

theorem exists_unit_lift_scaled_phase {L : Subfield ℂ} (v : AbsoluteValue L ℝ)
    (hζ : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ L) (t : ZMod p) :
    ∃ a : L, (a : ℂ) = scaledAddChar t ∧ v a = 1 := by
  set ζ : L := ⟨_, hζ⟩ with hZetaDef2
  have hPowBound8 : ζ ^ p = 1 := by
    apply Subtype.ext
    simp only [hZetaDef2, SubmonoidClass.coe_pow, OneMemClass.coe_one]
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self, AddChar.map_zero_eq_one]
  have hv1 : v ζ = 1 := by
    have h : v ζ ^ p = 1 := by rw [← map_pow, hPowBound8, map_one]
    exact (pow_eq_one_iff_of_nonneg (v.nonneg _) (Fact.out : p.Prime).ne_zero).1 h
  refine ⟨ζ ^ ((48 : ZMod p)⁻¹ * t).val, ?_, by rw [map_pow, hv1, one_pow]⟩
  simp only [hZetaDef2, SubmonoidClass.coe_pow, scaledAddChar]
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]

theorem sum_scaled_add_char_eq_zero (hLarge2 : (48 : ZMod p) ≠ 0) : ∑ t : ZMod p, scaledAddChar t = 0 := by
  have hNonzero : (ZMod.stdAddChar (N := p)).mulShift (48 : ZMod p)⁻¹ ≠ 1 :=
    ZMod.isPrimitive_stdAddChar p (inv_ne_zero hLarge2)
  simpa [AddChar.mulShift_apply, scaledAddChar] using AddChar.sum_eq_zero_of_ne_one hNonzero

end PeriodTransforms

def thetaShell (n : ℕ) : Finset (Fin 3 → ℤ) :=
  (Fintype.piFinset fun _ => Finset.Icc (-6 : ℤ) 6).filter
    fun w => w 0 * w 0 + w 1 * w 1 + w 2 * w 2 = 2 * n ∧ (6 : ℤ) ∣ w 0 + w 1 + w 2

theorem theta_shell_card_bounds {n : ℕ} (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) :
    (thetaShell n).card ≤ 36 ∧ 0 < (thetaShell n).card := by
  rcases hn with rfl | rfl | rfl | rfl <;> decide +kernel

theorem mem_theta_shell_iff {n : ℕ} {w : Fin 3 → ℤ} : w ∈ thetaShell n ↔ (∀ i, -6 ≤ w i ∧ w i ≤ 6) ∧
    w 0 * w 0 + w 1 * w 1 + w 2 * w 2 = 2 * n ∧ (6 : ℤ) ∣ w 0 + w 1 + w 2 := by
  simp [thetaShell, Fintype.mem_piFinset]

theorem mem_theta_shell_of_dot_and_dvd_sum {n : ℕ} (hn : n ≤ 19) {w : Fin 3 → ℤ} (hw : w ⬝ᵥ w = 2 * n)
    (h6 : (6 : ℤ) ∣ ∑ i, w i) : w ∈ thetaShell n := by
  simp only [dotProduct, Fin.sum_univ_three] at hw h6
  have hn' : (n : ℤ) ≤ 19 := by exact_mod_cast hn
  refine mem_theta_shell_iff.2 ⟨fun i => ?_, hw, h6⟩
  fin_cases i <;> simp <;> constructor <;>
    nlinarith [mul_self_nonneg (w 0), mul_self_nonneg (w 1), mul_self_nonneg (w 2)]

theorem eq_of_zmod_eq_on_theta_shell {p : ℕ} (hp : 13 ≤ p) {n : ℕ} {w w' : Fin 3 → ℤ} (hw : w ∈ thetaShell n)
    (hw' : w' ∈ thetaShell n) (h : (fun i => (w i : ZMod p)) = fun i => (w' i : ZMod p)) : w = w' := by
  funext i
  have hi := congrFun h i
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hi
  have b := (mem_theta_shell_iff.1 hw).1 i
  have b' := (mem_theta_shell_iff.1 hw').1 i
  have hlt : |w' i - w i| < (p : ℤ) := by
    rw [abs_lt]
    constructor <;> omega
  have := Int.eq_zero_of_abs_lt_dvd hi hlt
  omega

theorem kernel_eq_one_or_neg_one_on_shell {n : ℕ} {κ : (Fin 3 → ℤ) → ℤ} (hκ : IsTernaryThetaKernel n κ) {w : Fin 3 → ℤ}
    (hw : w ∈ thetaShell n) : κ w = 1 ∨ κ w = -1 := by
  obtain ⟨-, hsq, h6⟩ := mem_theta_shell_iff.1 hw
  have h := hκ.1 w
  have hc : (6 : ℤ) ∣ ∑ i, w i ∧ w ⬝ᵥ w ≡ 2 * n [ZMOD 48] := by
    refine ⟨by simpa [Fin.sum_univ_three] using h6, ?_⟩
    simp only [dotProduct, Fin.sum_univ_three]
    rw [hsq]
  simp only [hc, and_self, ite_true] at h
  have h2 : (κ w - 1) * (κ w + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h2 with h1 | h1
  · left; linarith
  · right; linarith

theorem theta_coeff_eq_sum_vectors_of_norm {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : n ≤ 19) {κ : (Fin 3 → ℤ) → ℤ}
    (hκ : IsTernaryThetaKernel n κ) (x : Fin 3 → ZMod p) :
    thetaShellSum n κ x = ∑ w ∈ thetaShell n, if (fun i => (w i : ZMod p)) = x then (κ w : ℂ) else 0 := by
  classical
  unfold thetaShellSum
  have hBounds2 : ∀ w : Fin 3 → ℤ, (∑ᶠ (_ : w ⬝ᵥ w = 2 * n ∧ (fun i => (w i : ZMod p)) = x), (κ w : ℂ)) =
      if w ⬝ᵥ w = 2 * n ∧ (fun i => (w i : ZMod p)) = x then (κ w : ℂ) else 0 := fun w => finsum_eq_if
  simp_rw [hBounds2]
  rw [finsum_eq_sum_of_support_subset (s := thetaShell n)]
  · refine Finset.sum_congr rfl fun w hw => ?_
    have hsq : w ⬝ᵥ w = 2 * n := by
      simp only [dotProduct, Fin.sum_univ_three]
      exact (mem_theta_shell_iff.1 hw).2.1
    simp [hsq]
  · intro w hw
    rw [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hw
    obtain ⟨⟨hsq, -⟩, hWeightMul3⟩ := hw
    refine mem_theta_shell_of_dot_and_dvd_sum hn hsq ?_
    have h := hκ.1 w
    have hNonzero : κ w ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hWeightMul3)
    rw [h] at hNonzero
    by_contra h6
    exact hNonzero (ite_eq_right_iff.2 fun hc => absurd hc.1 h6)

section Cube

variable {p : ℕ} [Fact p.Prime] {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ}

theorem tensor_action_eq_sum_on_shell (hρ : IsWeilRepresentation ρ) {g : SL(2, ZMod p)} (hg : g 1 0 ≠ 0)
    (V : Finset (Fin 3 → ZMod p)) (ν : ZMod p) (φ : (Fin 3 → ZMod p) → ℂ) (hφ : ∀ y ∉ V, φ y = 0)
    (hV : ∀ y ∈ V, y ⬝ᵥ y = ν) (x : Fin 3 → ZMod p) :
    tensorAction ρ g φ x = ∑ y ∈ V, (ρ g 0 0 ^ 3 * scaledAddChar (g 1 1 * ν / g 1 0) * φ y) *
      scaledAddChar ((g 0 0 * (x ⬝ᵥ x) - 2 * (x ⬝ᵥ y)) / g 1 0) := by
  obtain ⟨C, hC⟩ := hρ.2.2.1 g hg
  have hCNonneg : ρ g 0 0 = C := by rw [hC]; simp [scaled_add_char_zero2]
  unfold tensorAction
  rw [← Finset.sum_subset (Finset.subset_univ V) fun y _ hy => by rw [hφ y hy, mul_zero]]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [hCNonneg]
  simp only [hC, Fin.prod_univ_three]
  have key : scaledAddChar ((g 0 0 * x 0 ^ 2 - 2 * x 0 * y 0 + g 1 1 * y 0 ^ 2) / g 1 0) *
      scaledAddChar ((g 0 0 * x 1 ^ 2 - 2 * x 1 * y 1 + g 1 1 * y 1 ^ 2) / g 1 0) *
      scaledAddChar ((g 0 0 * x 2 ^ 2 - 2 * x 2 * y 2 + g 1 1 * y 2 ^ 2) / g 1 0) =
      scaledAddChar (g 1 1 * ν / g 1 0) * scaledAddChar ((g 0 0 * (x ⬝ᵥ x) - 2 * (x ⬝ᵥ y)) / g 1 0) := by
    rw [← scaled_add_char_add2, ← scaled_add_char_add2, ← scaled_add_char_add2]
    congr 1
    rw [← hV y hy]
    simp only [dotProduct, Fin.sum_univ_three]
    ring
  linear_combination (C ^ 3 * φ y) * key

theorem tensor_action_eq_zero_of_upper_triangular (hρ : IsWeilRepresentation ρ) {g : SL(2, ZMod p)} (hg : g 1 0 = 0)
    (φ : (Fin 3 → ZMod p) → ℂ) (x : Fin 3 → ZMod p) (hx : φ (fun i => g 0 0 * x i) = 0) :
    tensorAction ρ g φ x = 0 := by
  classical
  obtain ⟨C, -, hC⟩ := hρ.2.2.2 g hg
  unfold tensorAction
  refine Finset.sum_eq_zero fun y _ => ?_
  by_cases hy : y = fun i => g 0 0 * x i
  · rw [hy, hx, mul_zero]
  · obtain ⟨i, hi⟩ : ∃ i, y i ≠ g 0 0 * x i := by
      by_contra h
      push Not at h
      exact hy (funext h)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hC]; exact ite_eq_right_iff.2 fun h => absurd h hi),
      zero_mul]

theorem tensor_action_one3 (φ : (Fin 3 → ZMod p) → ℂ) : tensorAction ρ 1 φ = φ := by
  classical
  funext x
  unfold tensorAction
  rw [map_one, Finset.sum_eq_single x (fun y _ hy => ?_) (by simp)]
  · simp [Matrix.one_apply_eq]
  · obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra h
      push Not at h
      exact hy (funext h).symm
    rw [Finset.prod_eq_zero (Finset.mem_univ i)
      (show (1 : Matrix (ZMod p) (ZMod p) ℂ) (x i) (y i) = 0 from Matrix.one_apply_ne hi), zero_mul]

theorem weil_entry_zero_zero_ne_zero (hρ : IsWeilRepresentation ρ) {g : SL(2, ZMod p)} (hg : g 1 0 ≠ 0) : ρ g 0 0 ≠ 0 := by
  obtain ⟨C, hC⟩ := hρ.2.2.1 g hg
  intro h0
  have hCNonneg : C = 0 := by rw [← h0, hC]; simp [scaled_add_char_zero2]
  have hz : ρ g = 0 := by
    ext x y
    rw [hC, hCNonneg, zero_mul, Matrix.zero_apply]
  have h1 := hρ.1 g
  rw [hz, zero_mul] at h1
  exact zero_ne_one h1

end Cube

section NormalizerCounting

variable {p : ℕ} [Fact p.Prime]

theorem nat_cast_ne_zero_of_pos_of_lt_modulus {m : ℕ} (h0 : 0 < m) (hm : m < p) : (m : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h => absurd (Nat.le_of_dvd h0 h) (by omega)

theorem exists_normalizer_lower_left_ne_zero (hp : 5 ≤ p) {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (hStepError : J.trace = 0)
    (hAux2 : J 1 0 ≠ 0) : ∃ g ∈ cartanNormalizer J, g 1 0 ≠ 0 := by
  classical
  have hEleven : J 1 1 = -J 0 0 := by
    rw [Matrix.trace_fin_two] at hStepError
    linear_combination hStepError
  set d : ZMod p := -J 0 0 ^ 2 - J 0 1 * J 1 0 with hd
  have h2 : (2 : ZMod p) ≠ 0 := by exact_mod_cast nat_cast_ne_zero_of_pos_of_lt_modulus (p := p) (m := 2) (by omega) (by omega)
  have h3 : (3 : ZMod p) ≠ 0 := by exact_mod_cast nat_cast_ne_zero_of_pos_of_lt_modulus (p := p) (m := 3) (by omega) (by omega)
  obtain ⟨a, ha, hN⟩ : ∃ a : ZMod p, a ≠ 0 ∧ a ^ 2 + d ≠ 0 := by
    by_cases h1 : (1 : ZMod p) + d = 0
    · refine ⟨2, h2, fun h => h3 ?_⟩
      linear_combination h - h1
    · exact ⟨1, one_ne_zero, by simpa using h1⟩
  set N := a ^ 2 + d
  let M : Matrix (Fin 2) (Fin 2) (ZMod p) :=
    !![N⁻¹ * (a ^ 2 - d + 2 * a * J 0 0), N⁻¹ * (2 * a * J 0 1);
      N⁻¹ * (2 * a * J 1 0), N⁻¹ * (a ^ 2 - d - 2 * a * J 0 0)]
  have hM : M.det = 1 := by
    rw [Matrix.det_fin_two_of]
    field_simp
    rw [hd]
    ring
  refine ⟨⟨M, hM⟩, ?_, ?_⟩
  · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inl ?_⟩
    show M * J = J * M
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, Matrix.mul_apply, Fin.sum_univ_two, hEleven] <;> ring
  · show N⁻¹ * (2 * a * J 1 0) ≠ 0
    exact mul_ne_zero (inv_ne_zero hN) (mul_ne_zero (mul_ne_zero h2 ha) hAux2)

theorem card_upper_triangular_normalizer_le_four (hp : p ≠ 2) {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (hStepError : J.trace = 0)
    (hDetAux4 : J.det ≠ 0) (hAux2 : J 1 0 ≠ 0) {R : Finset SL(2, ZMod p)} (hR : R ⊆ cartanNormalizer J) :
    (R.filter fun g => g 1 0 = 0).card ≤ 4 := by
  classical
  refine le_trans (Finset.card_le_card ?_)
    (cartan_normalizer_line_fiber_bound p hp J hStepError hDetAux4 hAux2 0 0 1 (by simp))
  intro g hg
  rw [Finset.mem_filter] at hg ⊢
  exact ⟨hR hg.1, by simp [hg.2]⟩

end NormalizerCounting

section Character

variable {L : Subfield ℂ} (v : AbsoluteValue L ℝ) (hWitness : IsNonarchimedean v) {p : ℕ} [Fact p.Prime]

theorem scaled_add_char_mem_complex_valuation_ring (hζ : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ L) (t : ZMod p) :
    scaledAddChar t ∈ complexValuationRing v hWitness := by
  obtain ⟨a, ha, h1⟩ := exists_unit_lift_scaled_phase v hζ t
  exact (mem_complex_valuation_ring_iff v hWitness).2 ⟨a, h1.le, ha⟩

noncomputable def reducedScaledAddChar (hζ : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ L) :
    AddChar (ZMod p) (ResidueField3 v hWitness) where
  toFun t := reduce v hWitness (scaledAddChar t)
  map_zero_eq_one' := by rw [scaled_add_char_zero2, reduce_one]
  map_add_eq_mul' a b := by
    rw [scaled_add_char_add2, reduce_mul2 v hWitness (scaled_add_char_mem_complex_valuation_ring v hWitness hζ a) (scaled_add_char_mem_complex_valuation_ring v hWitness hζ b)]

theorem residue_char_apply (hζ : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ L) (t : ZMod p) :
    reducedScaledAddChar v hWitness hζ t = reduce v hWitness (scaledAddChar t) := rfl

end Character

end ThetaShellNormalizerReduction

open ThetaShellNormalizerReduction in
theorem theta_shell_reduction_of_inputs : ThetaShellNormalizerReduction := by
  intro hFinalInput2 hLocalCover3 p n s k _ κ ρ J R h L v hFamilyInput4 hθ hκ hρ hStepError hDetAux4 hAux2 hR hWitness hζ hvAux6
  classical
  have hp : 100 ≤ p := by
    have h1 := ArithmeticResults.ConsequencesOfRadicalAlternative.two_pow_two_hundred_le_of_huge hFamilyInput4
    have h2 : (100 : ℝ) ≤ 2 ^ 200 := by norm_num
    exact_mod_cast h2.trans h1
  have hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19 := hθ.1
  have hnLeNineteen : n ≤ 19 := by omega
  have hLarge2 : (48 : ZMod p) ≠ 0 := by
    exact_mod_cast nat_cast_ne_zero_of_pos_of_lt_modulus (p := p) (m := 48) (by omega) (by omega)
  have hE : ∀ g x y, ρ g x y ∈ complexValuationRing v hWitness := fun g x y => by
    obtain ⟨a, ha, hle, -⟩ := hLocalCover3 p ρ L v (by omega) hρ hWitness hζ hvAux6 g x y
    exact (mem_complex_valuation_ring_iff v hWitness).2 ⟨a, hle, ha⟩
  have hCharAux3 : ∀ t : ZMod p, scaledAddChar t ∈ complexValuationRing v hWitness := scaled_add_char_mem_complex_valuation_ring v hWitness hζ
  have hIneq2 : ∀ g (φ : (Fin 3 → ZMod p) → ℂ), (∀ y, φ y ∈ complexValuationRing v hWitness) →
      ∀ x, tensorAction ρ g φ x ∈ complexValuationRing v hWitness :=
    fun g φ hφ x => sum_mem fun y _ => mul_mem (prod_mem fun i _ => hE g _ _) (hφ y)
  set e : (Fin 3 → ZMod p) → ℂ := thetaShellSum (p := p) n κ with he
  set V : Finset (Fin 3 → ZMod p) := (thetaShell n).image fun w i => (w i : ZMod p)
  have heMem3 : ∀ x, e x ∈ complexValuationRing v hWitness := fun x => by
    rw [he, theta_coeff_eq_sum_vectors_of_norm hnLeNineteen hκ x]
    exact sum_mem fun w _ => by split_ifs; exacts [intCast_mem _ _, zero_mem _]
  have heOffV : ∀ x ∉ V, e x = 0 := fun x hx => by
    rw [he, theta_coeff_eq_sum_vectors_of_norm hnLeNineteen hκ x]
    exact Finset.sum_eq_zero fun w hw =>
      ite_eq_right_iff.2 fun hwx => absurd (Finset.mem_image.2 ⟨w, hw, hwx⟩) hx
  have heOnV : ∀ x ∈ V, ∃ a : L, (a : ℂ) = e x ∧ v a = 1 := fun x hx => by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hx
    rw [he, theta_coeff_eq_sum_vectors_of_norm hnLeNineteen hκ, Finset.sum_eq_single w]
    · refine ⟨(κ w : L), by simp, ?_⟩
      rcases kernel_eq_one_or_neg_one_on_shell hκ hw with h1 | h1 <;> simp [h1]
    · intro w' hw' hNonzero
      exact ite_eq_right_iff.2 fun hc => absurd (eq_of_zmod_eq_on_theta_shell (by omega) hw' hw hc) hNonzero
    · intro hw'
      exact absurd hw hw'
  have hVBound8 : V.card ≤ 36 := Finset.card_image_le.trans (theta_shell_card_bounds hn).1
  have hVNontrivial : V.Nonempty := (Finset.card_pos.1 (theta_shell_card_bounds hn).2).image _
  set ν : ZMod p := 2 * n
  have hVNorm : ∀ y ∈ V, y ⬝ᵥ y = ν := fun y hy => by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hy
    have h1 := congrArg (Int.cast : ℤ → ZMod p) (mem_theta_shell_iff.1 hw).2.1
    push_cast at h1
    simp only [dotProduct, Fin.sum_univ_three]
    exact h1
  have hν : ν ≠ 0 := by
    have h1 := nat_cast_ne_zero_of_pos_of_lt_modulus (p := p) (m := 2 * n) (by omega) (by omega)
    push_cast at h1
    exact h1
  set ψ := reducedScaledAddChar v hWitness hζ with hPsiEq
  have hψ : ψ ≠ 1 := by
    intro h1
    have imported_bound_spec : ∀ t, reduce v hWitness (scaledAddChar t) = 1 := fun t => by
      rw [← residue_char_apply v hWitness hζ, ← hPsiEq, h1, AddChar.one_apply]
    have hsum := congrArg (reduce v hWitness) (sum_scaled_add_char_eq_zero hLarge2)
    rw [reduce_sum v hWitness _ _ fun t _ => hCharAux3 t, reduce_zero] at hsum
    simp only [imported_bound_spec, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one] at hsum
    have hp0 := reduce_ne_zero_of_abs_eq_one v hWitness (hvAux6 (p : L) (by simp))
    rw [show (((p : L)) : ℂ) = (p : ℂ) by simp, reduce_natCast2] at hp0
    exact hp0 hsum
  set s' := R.filter fun g => g 1 0 ≠ 0 with hsDef
  set Z := ((R.filter fun g => g 1 0 = 0) ×ˢ V).image fun q => (q.1 0 0)⁻¹ • q.2
  have hDataZ : Z.card ≤ 200 := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product]
    have h4 := card_upper_triangular_normalizer_le_four (by omega) hStepError hDetAux4 hAux2 hR.1
    nlinarith
  have hSPrimeNonempty : s'.Nonempty := by
    obtain ⟨g, hg, hg10⟩ := exists_normalizer_lower_left_ne_zero (by omega) hStepError hAux2
    rcases hR.2.1 g hg with hgAux | hgAux
    · exact ⟨g, Finset.mem_filter.2 ⟨hgAux, hg10⟩⟩
    · refine ⟨-g, Finset.mem_filter.2 ⟨hgAux, ?_⟩⟩
      simpa [Matrix.SpecialLinearGroup.coe_neg] using hg10
  have hSPrimeProps : ∀ g ∈ s', g 1 0 ≠ 0 ∧ -g ∉ s' := fun g hg => by
    rw [Finset.mem_filter] at hg
    exact ⟨hg.2, fun hng => hR.2.2 g hg.1 (Finset.mem_filter.1 hng).1⟩
  set c : SL(2, ZMod p) → (Fin 3 → ZMod p) → ResidueField3 v hWitness :=
    fun g y => reduce v hWitness (ρ g 0 0 ^ 3 * scaledAddChar (g 1 1 * ν / g 1 0) * e y)
  have hc : ∀ g ∈ s', ∀ y ∈ V, c g y ≠ 0 := fun g hg y hy => by
    have hg10 := (Finset.mem_filter.1 hg).2
    obtain ⟨a₁, ha₁, hv₁⟩ : ∃ a : L, (a : ℂ) = ρ g 0 0 ∧ v a = 1 := by
      obtain ⟨a, ha, -, h1⟩ := hLocalCover3 p ρ L v (by omega) hρ hWitness hζ hvAux6 g 0 0
      exact ⟨a, ha, h1 (weil_entry_zero_zero_ne_zero hρ hg10)⟩
    obtain ⟨a₂, ha₂, hv₂⟩ := exists_unit_lift_scaled_phase v hζ (g 1 1 * ν / g 1 0)
    obtain ⟨a₃, ha₃, hgThreeValLe⟩ := heOnV y hy
    have hmul : ((a₁ ^ 3 * a₂ * a₃ : L) : ℂ) = ρ g 0 0 ^ 3 * scaledAddChar (g 1 1 * ν / g 1 0) * e y := by
      simp [ha₁, ha₂, ha₃]
    have hvm : v (a₁ ^ 3 * a₂ * a₃) = 1 := by
      rw [map_mul, map_mul, map_pow, hv₁, hv₂, hgThreeValLe]
      norm_num
    have := reduce_ne_zero_of_abs_eq_one v hWitness hvm
    rwa [hmul] at this
  obtain ⟨x, hXBound4, hx⟩ := hFinalInput2 p (ResidueField3 v hWitness) ψ J s' V Z ν c hψ hFamilyInput4 hStepError hDetAux4 hAux2
    ((Finset.filter_subset _ _).trans hR.1) hSPrimeNonempty hSPrimeProps hVNontrivial hVBound8 hν hVNorm hDataZ hc
  set u := sumOverRepresentatives ρ R e with huEq
  have huMem4 : ∀ y, u y ∈ complexValuationRing v hWitness := fun y => by
    rw [huEq, sumOverRepresentatives, Finset.sum_apply]
    exact sum_mem fun g _ => hIneq2 g e heMem3 y
  have huSpec : reduce v hWitness (u x) ≠ 0 := by
    have hsplit : u x = ∑ g ∈ s', tensorAction ρ g e x := by
      rw [huEq, sumOverRepresentatives, Finset.sum_apply, hsDef, Finset.sum_filter_of_ne]
      intro g hg hNonzero hg10
      apply hNonzero
      refine tensor_action_eq_zero_of_upper_triangular hρ hg10 e x (heOffV _ fun hmem => hXBound4 ?_)
      have hgDet2 : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
        have h1 := g.2
        rwa [Matrix.det_fin_two] at h1
      have hZeroAux : g 0 0 ≠ 0 := by
        intro h0
        rw [h0, hg10] at hgDet2
        simp at hgDet2
      refine Finset.mem_image.2 ⟨(g, fun i => g 0 0 * x i),
        Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨hg, hg10⟩, hmem⟩, ?_⟩
      funext i
      simp [← mul_assoc, inv_mul_cancel₀ hZeroAux]
    have hA : ∀ g y, ρ g 0 0 ^ 3 * scaledAddChar (g 1 1 * ν / g 1 0) * e y ∈ complexValuationRing v hWitness :=
      fun g y => mul_mem (mul_mem (pow_mem (hE g 0 0) 3) (hCharAux3 _)) (heMem3 y)
    rw [hsplit, Finset.sum_congr rfl fun g hg =>
      tensor_action_eq_sum_on_shell hρ (Finset.mem_filter.1 hg).2 V ν e heOffV hVNorm x,
      reduce_sum v hWitness _ _ fun g _ => sum_mem fun y _ => mul_mem (hA g y) (hCharAux3 _)]
    convert hx using 1
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [reduce_sum v hWitness _ _ fun y _ => mul_mem (hA g y) (hCharAux3 _)]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [reduce_mul2 v hWitness (hA g y) (hCharAux3 _)]
    rfl
  have hActionMem4 : ∀ y, tensorAction ρ h u y ∈ complexValuationRing v hWitness := hIneq2 h u huMem4
  refine ⟨fun y => ?_, ?_⟩
  · obtain ⟨a, ha, h1⟩ := (mem_complex_valuation_ring_iff v hWitness).1 (hActionMem4 y)
    exact ⟨a, h1, ha⟩
  · by_contra hno
    push Not at hno
    have hZeroTerm : ∀ y, reduce v hWitness (tensorAction ρ h u y) = 0 := fun y => by
      by_contra hy
      obtain ⟨a, ha, h1⟩ := exists_unit_lift_of_reduce_ne_zero v hWitness (hActionMem4 y) hy
      exact hno y a ha h1
    have hInvSmul : u x = tensorAction ρ h⁻¹ (tensorAction ρ h u) x := by
      rw [← tensorAction_mul, inv_mul_cancel, tensor_action_one3]
    apply huSpec
    rw [hInvSmul]
    show reduce v hWitness (∑ y, (∏ i, ρ h⁻¹ (x i) (y i)) * tensorAction ρ h u y) = 0
    rw [reduce_sum v hWitness _ _ fun y _ => mul_mem (prod_mem fun i _ => hE _ _ _) (hActionMem4 y)]
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [reduce_mul2 v hWitness (prod_mem fun i _ => hE _ _ _) (hActionMem4 y), hZeroTerm y, mul_zero]

end ArithmeticCore.ExtendedVars.RationalPlaces
