/- Reading edition
Defines the Cartier operator in characteristic p through unique p-th power expansions in a
separating element, proves it kills exact differentials, transforms correctly under change
of variable, and has kernel exactly the exact forms.
-/

module
public import P.AdditionalResults.C.CartierOperatorProperties

@[expose] public section

noncomputable section

open coordinateData.V IntermediateField
open scoped WithZero

namespace FunctionFields

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [hasGraphSizeBound k F]

variable (p : ℕ) [Fact p.Prime] [CharP F p] {x : F}

omit [IsAlgClosed k] [hasGraphSizeBound k F] [Fact p.Prime] in
private theorem derivation_pow_char_eq_zero3 (D : Derivation k F F) (c : F) : D (c ^ p) = 0 := by
  rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]

omit [IsAlgClosed k] [hasGraphSizeBound k F] [Algebra k F] in
private theorem natCast_pow_char (n : ℕ) : (n : F) ^ p = n := by
  have h := map_natCast (frobenius F p) n
  rwa [frobenius_def] at h

omit [Fact p.Prime] in
private theorem derivative_pow_mul_pow (hx : IsSeparatingElement k x) (c : F) (n : ℕ) :
    derivativeWrt k x (c ^ p * x ^ n) = c ^ p * ((n : F) * x ^ (n - 1)) := by
  rw [Derivation.leibniz, derivation_pow_char_eq_zero3 p (derivativeWrt k x) c, Derivation.leibniz_pow,
    derivative_self hx]
  simp [smul_eq_mul, nsmul_eq_mul]

private theorem cartier_eq_coord_pred (hx : IsSeparatingElement k x) {h : F} (c : Fin p → F)
    (hc : h = ∑ i : Fin p, c i ^ p * x ^ (i : ℕ)) :
    cartierOperator p x h = c ⟨p - 1, Nat.sub_lt (Fact.out : p.Prime).pos one_pos⟩ := by
  have hu := existsUnique_pBasis_expansion p hx h
  unfold cartierOperator pBasisCoordinates
  simp only [hu, ↓reduceDIte]
  rw [hu.unique hu.exists.choose_spec hc]

private theorem cartier_zero (hx : IsSeparatingElement k x) : cartierOperator p x 0 = 0 := by
  have h := cartier_add p hx 0 0
  rw [add_zero] at h
  exact (left_eq_add.mp h)

private theorem cartier_sum (hx : IsSeparatingElement k x) {ι : Type} (s : Finset ι) (f : ι → F) :
    cartierOperator p x (∑ i ∈ s, f i) = ∑ i ∈ s, cartierOperator p x (f i) :=
  map_sum (AddMonoidHom.mk' (cartierOperator p x) (cartier_add p hx)) f s

private theorem cartier_natCast_mul (hx : IsSeparatingElement k x) (n : ℕ) (h : F) :
    cartierOperator p x (n * h) = n * cartierOperator p x h := by
  conv_lhs => rw [← natCast_pow_char p n]
  exact cartier_pow_mul p hx _ h

private theorem cartier_pow_eq_zero_of_lt (hx : IsSeparatingElement k x) {m : ℕ} (hm : m < p - 1) :
    cartierOperator p x (x ^ m) = 0 := by
  have hmp : m < p := by omega
  rw [cartier_eq_coord_pred p hx (fun i => if (i : ℕ) = m then 1 else 0)]
  · simp only [ite_eq_right_iff, one_ne_zero, imp_false]
    omega
  · rw [Finset.sum_eq_single ⟨m, hmp⟩]
    · simp
    · intro b _ hb
      have : (b : ℕ) ≠ m := fun h => hb (Fin.ext h)
      simp [this, (Fact.out : p.Prime).ne_zero]
    · simp

theorem cartier_derivative_eq_zero (hx : IsSeparatingElement k x) (u : F) : cartierOperator p x (derivativeWrt k x u) = 0 := by
  obtain ⟨c, hc, -⟩ := existsUnique_pBasis_expansion p hx u
  rw [hc, map_sum, cartier_sum p hx]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [derivative_pow_mul_pow p hx, cartier_pow_mul p hx, cartier_natCast_mul p hx]
  rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | hpos
  · simp [h0]
  · rw [cartier_pow_eq_zero_of_lt p hx (by omega), mul_zero, mul_zero]

private theorem cartier_pow_mul_derivative_eq_zero (hx : IsSeparatingElement k x) (u : F) {i : ℕ} (hi : i < p - 1) :
    cartierOperator p x (u ^ i * derivativeWrt k x u) = 0 := by
  have hNonzero : ((i + 1 : ℕ) : F) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff F p]
    exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos i) (by omega)
  have key : ((i + 1 : ℕ) : F) * (u ^ i * derivativeWrt k x u) = derivativeWrt k x (u ^ (i + 1)) := by
    rw [Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, Nat.add_sub_cancel]
  have := congrArg (cartierOperator p x) key
  rw [cartier_natCast_mul p hx, cartier_derivative_eq_zero p hx] at this
  exact (mul_eq_zero.mp this).resolve_left hNonzero

variable (k) in
private def cartierLogMap (x f : F) : F := cartierOperator p x (f ^ (p - 1) * derivativeWrt k x f)

private theorem cartierLogMap_mul (hx : IsSeparatingElement k x) (f g : F) :
    cartierLogMap k p x (f * g) = f * cartierLogMap k p x g + g * cartierLogMap k p x f := by
  obtain ⟨q, hq⟩ : ∃ q, p = q + 1 :=
    ⟨p - 1, (Nat.sub_add_cancel (Fact.out : p.Prime).pos).symm⟩
  have e : (f * g) ^ (p - 1) * derivativeWrt k x (f * g) =
      f ^ p * (g ^ (p - 1) * derivativeWrt k x g) + g ^ p * (f ^ (p - 1) * derivativeWrt k x f) := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hq, Nat.add_sub_cancel]
    ring
  simp only [cartierLogMap]
  rw [e, cartier_add p hx, cartier_pow_mul p hx, cartier_pow_mul p hx]

private theorem cartierLogMap_one_add (hx : IsSeparatingElement k x) (u : F) :
    cartierLogMap k p x (1 + u) = cartierLogMap k p x u := by
  simp only [cartierLogMap]
  rw [map_add, Derivation.map_one_eq_zero, zero_add, add_comm, add_pow, Finset.sum_mul,
    cartier_sum p hx, Finset.sum_eq_single (p - 1)]
  · simp
  · intro b hb hNonzero
    have hb' : b < p - 1 := by
      rw [Finset.mem_range] at hb
      omega
    have e : u ^ b * 1 ^ (p - 1 - b) * ((p - 1).choose b : F) * derivativeWrt k x u =
        ((p - 1).choose b : F) * (u ^ b * derivativeWrt k x u) := by ring
    rw [e, cartier_natCast_mul p hx, cartier_pow_mul_derivative_eq_zero p hx u hb', mul_zero]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h

private theorem cartierLogMap_add (hx : IsSeparatingElement k x) (f g : F) :
    cartierLogMap k p x (f + g) = cartierLogMap k p x f + cartierLogMap k p x g := by
  by_cases hf : f = 0
  · subst hf
    simp [cartierLogMap, cartier_zero p hx]
  · have e : f + g = f * (1 + g / f) := by field_simp
    have e2 : g = f * (g / f) := by field_simp
    rw [e, cartierLogMap_mul p hx, cartierLogMap_one_add            p hx]
    conv_rhs => rw [e2, cartierLogMap_mul p hx]
    ring

private def cartierDerivation (hx : IsSeparatingElement k x) : Derivation k F F :=
  Derivation.mk'
    { toFun := cartierLogMap k p x
      map_add' := cartierLogMap_add p hx
      map_smul' := fun c f => by
        simp only [RingHom.id_apply, Algebra.smul_def]
        rw [cartierLogMap_mul p hx]
        simp [cartierLogMap, Derivation.map_algebraMap, cartier_zero p hx] }
    fun f g => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
      exact cartierLogMap_mul p hx f g

private theorem cartier_pow_pred_mul_derivative (hx : IsSeparatingElement k x) (t : F) :
    cartierOperator p x (t ^ (p - 1) * derivativeWrt k x t) = derivativeWrt k x t := by
  have h := congrArg (fun d : Derivation k F F => d t)
    (derivation_eq_smul_derivative hx (cartierDerivation p hx))
  have h1 : cartierDerivation p hx x = 1 := by
    change cartierOperator p x (x ^ (p - 1) * derivativeWrt k x x) = 1
    rw [derivative_self hx, mul_one, cartier_pow_pred_eq_one p hx]
  simp only [h1, one_smul] at h
  exact h

theorem cartier_mul_derivative_change {t : F} (hx : IsSeparatingElement k x) (ht : IsSeparatingElement k t) (h : F) :
    cartierOperator p x (h * derivativeWrt k x t) = cartierOperator p t h * derivativeWrt k x t := by
  obtain ⟨c, hc, -⟩ := existsUnique_pBasis_expansion p ht h
  rw [cartier_eq_coord_pred p ht c hc, hc, Finset.sum_mul, cartier_sum p hx,
    Finset.sum_eq_single ⟨p - 1, Nat.sub_lt (Fact.out : p.Prime).pos one_pos⟩]
  · rw [mul_assoc, cartier_pow_mul p hx, cartier_pow_pred_mul_derivative p hx]
  · intro i _ hi
    have hi' : (i : ℕ) < p - 1 := by
      have h1 := i.2
      have h2 : (i : ℕ) ≠ p - 1 := fun e => hi (Fin.ext e)
      omega
    rw [mul_assoc, cartier_pow_mul p hx, cartier_pow_mul_derivative_eq_zero p hx t hi', mul_zero]
  · simp

theorem cartier_eq_zero_iff_exact (hx : IsSeparatingElement k x) (h : F) :
    cartierOperator p x h = 0 ↔ ∃ u : F, h = derivativeWrt k x u := by
  refine ⟨fun h0 => ?_, fun ⟨u, hu⟩ => hu ▸ cartier_derivative_eq_zero p hx u⟩
  have hlt : p - 1 < p := Nat.sub_lt (Fact.out : p.Prime).pos one_pos
  obtain ⟨c, hc, -⟩ := existsUnique_pBasis_expansion p hx h
  have hc0 : c ⟨p - 1, hlt⟩ = 0 := by rw [← cartier_eq_coord_pred p hx c hc]; exact h0
  refine ⟨∑ i : Fin p, (c i * (((i : ℕ) + 1 : ℕ) : F)⁻¹) ^ p * x ^ ((i : ℕ) + 1), ?_⟩
  rw [hc, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [derivative_pow_mul_pow p hx, Nat.add_sub_cancel, mul_pow, inv_pow, natCast_pow_char p]
  by_cases hi : (i : ℕ) = p - 1
  · have : i = ⟨p - 1, hlt⟩ := Fin.ext hi
    rw [this, hc0]
    simp [(Fact.out : p.Prime).ne_zero]
  · have hNonzero : (((i : ℕ) + 1 : ℕ) : F) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff F p]
      exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) (by have := i.2; omega)
    field_simp

end FunctionFields
