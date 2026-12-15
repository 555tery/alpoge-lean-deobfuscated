/- Reading edition
Bounds the valuation of the Cartier image of a differential and proves that the local
residue of the Cartier image, raised to the p-th power, equals the original residue.
-/

module
public import P.AdditionalResults.C.CartierOperatorKernelExactForms
public import P.AdditionalResults.R.ResidueChangeOfVariableRules

@[expose] public section

noncomputable section

open coordinateData.V IntermediateField
open scoped WithZero

namespace FunctionFields

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [hasGraphSizeBound k F]

variable (p : ℕ) [Fact p.Prime] [CharP F p] {x : F}

private theorem eq_sum_pBasisCoordinates (hx : IsSeparatingElement k x) (h : F) :
    h = ∑ i : Fin p, pBasisCoordinates p x h i ^ p * x ^ (i : ℕ) := by
  have hu := existsUnique_pBasis_expansion p hx h
  rw [pBasisCoordinates, dite_eq_left hu]
  exact hu.exists.choose_spec

private theorem char_mul_add_eq_neg_one_iff {m : ℤ} {i : ℕ} (hi : i < p) :
    (p : ℤ) * m + i = -1 ↔ m = -1 ∧ i = p - 1 := by
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hp' : (1 : ℤ) ≤ p := by exact_mod_cast hp
  have hi' : (i : ℤ) < p := by exact_mod_cast hi
  have hiNonneg : (0 : ℤ) ≤ i := by positivity
  constructor
  · intro h
    have hm : m = -1 := by
      rcases lt_trichotomy m (-1) with hm | hm | hm
      · have : (p : ℤ) * m ≤ p * (-2) := mul_le_mul_of_nonneg_left (by omega) (by positivity)
        linarith
      · exact hm
      · have : (p : ℤ) * 0 ≤ p * m := mul_le_mul_of_nonneg_left (by omega) (by positivity)
        linarith
    subst hm
    exact ⟨rfl, by omega⟩
  · rintro ⟨rfl, rfl⟩
    push_cast [Nat.cast_sub hp]
    ring

omit [IsAlgClosed k] [hasGraphSizeBound k F] [CharP F p] in
private theorem valuation_le_of_coord_ne_zero (P : Place2 k F) {u : F} (hu : P.ord2 u = 1) (c : Fin p → F) {g : F}
    (hg : g = ∑ i : Fin p, c i ^ p * u ^ (i : ℕ)) (j : Fin p) (hj : c j ≠ 0) :
    P.ord2 g ≤ p * P.ord2 (c j) + (j : ℕ) := by
  have u0 : u ≠ 0 := by
    rintro rfl
    simp [Place2.ord2] at hu
  set a : Fin p → F := fun i => c i ^ p * u ^ (i : ℕ) with ha
  have hOrderFormula : ∀ i, c i ≠ 0 → P.ord2 (a i) = p * P.ord2 (c i) + (i : ℕ) := fun i hi => by
    rw [ha, P.order_mul3 (pow_ne_zero _ hi) (pow_ne_zero _ u0), ← zpow_natCast (c i),
      ← zpow_natCast u, P.order_zpow2, P.order_zpow2, hu, mul_one]
  have haNeZero : ∀ i, c i ≠ 0 → a i ≠ 0 := fun i hi =>
    mul_ne_zero (pow_ne_zero _ hi) (pow_ne_zero _ u0)
  have : Nonempty (Fin p) := ⟨j⟩
  obtain ⟨i₀, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun i => P.1 (a i))
    Finset.univ_nonempty
  have hj0 : P.1 (a j) ≠ 0 := (map_ne_zero _).2 (haNeZero j hj)
  have hi₀ : a i₀ ≠ 0 := by
    intro e
    have := hmax j (Finset.mem_univ _)
    rw [e, map_zero] at this
    exact hj0 (le_antisymm this zero_le)
  have hc₀ : c i₀ ≠ 0 := by
    intro e
    exact hi₀ (by simp [ha, e, (Fact.out : p.Prime).ne_zero])
  have hlt : ∀ i ∈ Finset.univ.erase i₀, P.1 (a i) < P.1 (a i₀) := by
    intro i hi
    have hiNeBase : i ≠ i₀ := Finset.ne_of_mem_erase hi
    by_cases hci : c i = 0
    · rw [show a i = 0 by simp [ha, hci, (Fact.out : p.Prime).ne_zero], map_zero]
      exact zero_lt_iff.2 ((map_ne_zero _).2 hi₀)
    refine lt_of_le_of_ne (hmax i (Finset.mem_univ _)) fun e => hiNeBase ?_
    have e' : P.ord2 (a i) = P.ord2 (a i₀) := by rw [Place2.ord2, Place2.ord2, e]
    rw [hOrderFormula i hci, hOrderFormula i₀ hc₀] at e'
    have hi' : ((i : ℕ) : ℤ) < p := by exact_mod_cast i.2
    have hi₀' : ((i₀ : ℕ) : ℤ) < p := by exact_mod_cast i₀.2
    have key : ((i : ℕ) : ℤ) - (i₀ : ℕ) = p * (P.ord2 (c i₀) - P.ord2 (c i)) := by linarith
    have hp0 : (0 : ℤ) ≤ p := by positivity
    rcases lt_trichotomy (P.ord2 (c i₀) - P.ord2 (c i)) 0 with hm | hm | hm
    · have : (p : ℤ) * (P.ord2 (c i₀) - P.ord2 (c i)) ≤ p * (-1) :=
        mul_le_mul_of_nonneg_left (by omega) hp0
      have : (0 : ℤ) ≤ (i : ℕ) := by positivity
      linarith
    · rw [hm, mul_zero, sub_eq_zero] at key
      exact Fin.ext (by exact_mod_cast key)
    · have : (p : ℤ) * 1 ≤ p * (P.ord2 (c i₀) - P.ord2 (c i)) :=
        mul_le_mul_of_nonneg_left (by omega) hp0
      have : (0 : ℤ) ≤ (i₀ : ℕ) := by positivity
      linarith
  have hg' : P.1 g = P.1 (a i₀) := by
    rw [hg, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    exact P.1.map_add_eq_of_lt_left (P.1.map_sum_lt ((map_ne_zero _).2 hi₀) hlt)
  have hle : P.1 (a j) ≤ P.1 (a i₀) := hmax j (Finset.mem_univ _)
  have hg0 : g ≠ 0 := by
    intro e
    rw [e, map_zero] at hg'
    exact (map_ne_zero _).2 hi₀ hg'.symm
  rw [P.v_eq_sum_V (haNeZero j hj), P.v_eq_sum_V hi₀, WithZero.exp_le_exp, neg_le_neg_iff] at hle
  have : P.ord2 g = P.ord2 (a i₀) := by rw [Place2.ord2, Place2.ord2, hg']
  rw [this, ← hOrderFormula j hj]
  exact hle

private theorem valuation_le_of_cartier_ne_zero (P : Place2 k F) {g : F} (hc : cartierOperator p P.u g ≠ 0) :
    P.ord2 g ≤ p * P.ord2 (cartierOperator p P.u g) + (p - 1 : ℕ) :=
  valuation_le_of_coord_ne_zero p P P.uniformizer_spec.2.1 _ (eq_sum_pBasisCoordinates p (uniformizer_isSeparating P) g)
    ⟨p - 1, Nat.sub_lt (Fact.out : p.Prime).pos one_pos⟩ hc

theorem valuation_cartier_lower_bound (hx : IsSeparatingElement k x) (P : Place2 k F) {h : F} (hh : h ≠ 0)
    (hc : cartierOperator p x h ≠ 0) :
    (P.ord2 h + differentialOrder k x P) / (p : ℤ) ≤ P.ord2 (cartierOperator p x h) + differentialOrder k x P := by
  have hu := uniformizer_isSeparating (k := k) P
  have hd : derivativeWrt k P.u x ≠ 0 := (isSeparating_iff_derivative_ne_zero hu).1 hx
  have hProductAux := cartier_mul_derivative_change p hu hx h
  have hc' : cartierOperator p P.u (h * derivativeWrt k P.u x) ≠ 0 := by
    rw [hProductAux]
    exact mul_ne_zero hc hd
  have key := valuation_le_of_cartier_ne_zero p P hc'
  rw [hProductAux, P.order_mul3 hc hd, P.order_mul3 hh hd] at key
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp
  push_cast [Nat.cast_sub hp] at key
  rw [differentialOrder, ← Int.lt_add_one_iff, Int.ediv_lt_iff_lt_mul hp0]
  nlinarith

private theorem residue_sum3 (P : Place2 k F) {ι : Type} (s : Finset ι) (f : ι → F) :
    residueMap8 k P.u P (∑ i ∈ s, f i) = ∑ i ∈ s, residueMap8 k P.u P (f i) := by
  classical
  have hu := uniformizer_isSeparating (k := k) P
  refine Finset.induction_on s (by simpa using residue_algebraMap_mul hu P 0 0) ?_
  intro a s ha ih
  rw [Finset.sum_insert ha, residue_add6 hu P, ih, Finset.sum_insert ha]

private theorem residue_principal_part_sum (P : Place2 k F) (s : Finset ℕ) (a : ℕ → k) (e : ℕ → ℤ) {r : F}
    (hr : P.1 r ≤ 1) :
    residueMap8 k P.u P (∑ j ∈ s, algebraMap k F (a j) * P.u ^ e j + r) =
      ∑ j ∈ s, a j * if e j = -1 then 1 else 0 := by
  have hu := uniformizer_isSeparating (k := k) P
  rw [residue_add6 hu P, residue_sum3 P,
    residue_eq_zero_of_valuation_le_one hu P (by rwa [derivative_self hu, mul_one]), add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [residue_algebraMap_mul hu P, residue_uniformizer_zpow]

private theorem exists_uniformizer_expansion3 (P : Place2 k F) {f : F} (hf : P.1 f ≤ 1) (n : ℕ) :
    ∃ (a : ℕ → k) (r : F), P.1 r ≤ 1 ∧
      f = ∑ j ∈ Finset.range n, algebraMap k F (a j) * P.u ^ j + P.u ^ n * r := by
  induction n with
  | zero => exact ⟨0, f, hf, by simp⟩
  | succ n ih =>
    obtain ⟨a, r, hr, hfr⟩ := ih
    obtain ⟨b, g, hg, hExpansionSpec⟩ := exists_residue_add_uniformizer_mul P hr
    refine ⟨fun j => if j < n then a j else b, g, hg, ?_⟩
    have hs : ∑ j ∈ Finset.range n, algebraMap k F (if j < n then a j else b) * P.u ^ j =
        ∑ j ∈ Finset.range n, algebraMap k F (a j) * P.u ^ j :=
      Finset.sum_congr rfl fun j hj => by rw [ite_eq_left (Finset.mem_range.1 hj)]
    show f = ∑ j ∈ Finset.range (n + 1), algebraMap k F (if j < n then a j else b) * P.u ^ j +
      P.u ^ (n + 1) * g
    rw [Finset.sum_range_succ, ite_eq_right (lt_irrefl n), hs, hfr, hExpansionSpec]
    ring

private theorem exists_principal_part (P : Place2 k F) (c : F) :
    ∃ (N : ℕ) (a : ℕ → k) (r : F), P.1 r ≤ 1 ∧
      c = ∑ j ∈ Finset.range N, algebraMap k F (a j) * P.u ^ ((j : ℤ) - N) + r := by
  have u0 := P.uniformizer_spec.2.2
  have hf : P.1 (c * P.u ^ (-P.ord2 c).toNat) ≤ 1 := by
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    rw [← P.order_nonneg_iff_valuation_le_one2, P.order_mul3 hc (pow_ne_zero _ u0), ← zpow_natCast, P.order_zpow2,
      P.uniformizer_spec.2.1]
    omega
  obtain ⟨a, r, hr, he⟩ := exists_uniformizer_expansion3 P hf (-P.ord2 c).toNat
  refine ⟨(-P.ord2 c).toNat, a, r, hr, ?_⟩
  apply mul_right_cancel₀ (pow_ne_zero (-P.ord2 c).toNat u0)
  rw [he, add_mul, Finset.sum_mul, mul_comm r]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc, ← zpow_natCast P.u (-P.ord2 c).toNat, ← zpow_add₀ u0, sub_add_cancel,
    zpow_natCast]

private theorem residue_pow_mul_uniformizer_pow (P : Place2 k F) (c : F) {i : ℕ} (hi : i < p) :
    residueMap8 k P.u P (c ^ p * P.u ^ i) = if i = p - 1 then residueMap8 k P.u P c ^ p else 0 := by
  have : CharP k p := ((algebraMap k F).charP_iff_charP p).2 inferInstance
  obtain ⟨N, a, r, hr, rfl⟩ := exists_principal_part P c
  have u0 := P.uniformizer_spec.2.2
  have hu1 : P.1 P.u ≤ 1 := (P.order_nonneg_iff_valuation_le_one2 _).1 (by rw [P.uniformizer_spec.2.1]; norm_num)
  have hr' : P.1 (r ^ p * P.u ^ i) ≤ 1 := by
    rw [map_mul, map_pow, map_pow]
    exact mul_le_one' (pow_le_one' hr _) (pow_le_one' hu1 _)
  have hExpansionPowMul : (∑ j ∈ Finset.range N, algebraMap k F (a j) * P.u ^ ((j : ℤ) - N) + r) ^ p *
      P.u ^ i = ∑ j ∈ Finset.range N, algebraMap k F (a j ^ p) *
        P.u ^ ((p : ℤ) * ((j : ℤ) - N) + (i : ℤ)) + r ^ p * P.u ^ i := by
    rw [add_pow_char, sum_pow_char, add_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow, ← map_pow, mul_comm (p : ℤ), zpow_add₀ u0, zpow_mul, mul_assoc]
    simp only [zpow_natCast]
  rw [hExpansionPowMul, residue_principal_part_sum P _ _ (fun j => (p : ℤ) * ((j : ℤ) - N) + (i : ℤ)) hr',
    residue_principal_part_sum P _ _ (fun j => (j : ℤ) - N) hr]
  split_ifs with hip
  · subst hip
    rw [sum_pow_char]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hiff := char_mul_add_eq_neg_one_iff p (m := (j : ℤ) - N) hi
    simp only [and_true] at hiff
    rw [mul_pow]
    by_cases hj : (j : ℤ) - N = -1
    · rw [ite_eq_left (hiff.2 hj), ite_eq_left hj, one_pow]
    · rw [ite_eq_right (mt hiff.1 hj), ite_eq_right hj, zero_pow (Fact.out : p.Prime).ne_zero]
  · refine Finset.sum_eq_zero fun j _ => ?_
    rw [ite_eq_right fun h => hip ((char_mul_add_eq_neg_one_iff p hi).1 h).2, mul_zero]

private theorem residue_cartier_pow_uniformizer (P : Place2 k F) (g : F) :
    residueMap8 k P.u P (cartierOperator p P.u g) ^ p = residueMap8 k P.u P g := by
  have hu := uniformizer_isSeparating (k := k) P
  have e := eq_sum_pBasisCoordinates p hu g
  conv_rhs => rw [e]
  rw [residue_sum3 P,
    Finset.sum_eq_single ⟨p - 1, Nat.sub_lt (Fact.out : p.Prime).pos one_pos⟩]
  · rw [residue_pow_mul_uniformizer_pow p P _ (Fin.is_lt _), ite_eq_left rfl]
    rfl
  · intro i _ hi
    rw [residue_pow_mul_uniformizer_pow p P _ i.2, ite_eq_right fun h => hi (Fin.ext h)]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem residue_cartier_pow (hx : IsSeparatingElement k x) (P : Place2 k F) (h : F) :
    residueMap8 k x P (cartierOperator p x h) ^ p = residueMap8 k x P h := by
  have hu := uniformizer_isSeparating (k := k) P
  have hLocalMapEq : ∀ y, residueMap8 k P.u P y = localResidue P y := fun y => by
    rw [residueMap8, derivative_self hu, mul_one]
  have := residue_cartier_pow_uniformizer p P (h * derivativeWrt k P.u x)
  rw [cartier_mul_derivative_change p hu hx h, hLocalMapEq, hLocalMapEq] at this
  exact this

end FunctionFields
