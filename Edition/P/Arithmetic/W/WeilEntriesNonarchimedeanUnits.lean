/- Reading edition
Proves Weil representation entries are nonarchimedean integral and nonzero entries are
units, using that their squared norms are 1 or 1/p and cyclotomic integers are
conjugation-stable.
-/

module
public import P.Arithmetic.T.ThetaLeadingCoefficientUnitCriteria

@[expose] public section

namespace ArithmeticCore.ExtendedVars.RationalPlaces

open ArithmeticResults Matrix ComplexConjugate
open scoped MatrixGroups

namespace WeilEntriesUnitsAwayFromPrime

variable {L : Subfield ℂ} {v : AbsoluteValue L ℝ}

def integralSubring (hWitness : IsNonarchimedean v) : Subring ℂ where
  carrier := {z | ∃ a : L, (a : ℂ) = z ∧ v a ≤ 1}
  mul_mem' := by
    rintro _ _ ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
    exact ⟨a * b, by simp, by rw [map_mul]; nlinarith [v.nonneg a, v.nonneg b]⟩
  one_mem' := ⟨1, by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
    exact ⟨a + b, by simp, (hWitness a b).trans (max_le ha hb)⟩
  zero_mem' := ⟨0, by simp, by simp⟩
  neg_mem' := by
    rintro _ ⟨a, rfl, ha⟩
    exact ⟨-a, by simp, by rwa [map_neg_eq_map]⟩

variable {p : ℕ} [Fact p.Prime]

theorem stdAddChar_pow_p : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1 := by
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self, AddChar.map_zero_eq_one]

theorem stdAddChar_mul_conj (t : ZMod p) :
    (ZMod.stdAddChar t : ℂ) * conj (ZMod.stdAddChar t : ℂ) = 1 := by
  rw [Complex.mul_conj', AddChar.norm_apply]; simp

theorem conj_mem_cyclotomicIntegers {z : ℂ} (hz : z ∈ cyclotomicIntegers p) : conj z ∈ cyclotomicIntegers p := by
  have hζ : conj (ZMod.stdAddChar (1 : ZMod p) : ℂ) = (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ (p - 1) := by
    have h : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ (p - 1) * ZMod.stdAddChar (1 : ZMod p) = 1 := by
      rw [← pow_succ, Nat.sub_add_cancel (Fact.out : p.Prime).one_le, stdAddChar_pow_p]
    calc conj (ZMod.stdAddChar (1 : ZMod p) : ℂ)
        = ((ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ (p - 1) * ZMod.stdAddChar (1 : ZMod p)) *
            conj (ZMod.stdAddChar (1 : ZMod p) : ℂ) := by rw [h, one_mul]
      _ = _ := by rw [mul_assoc, stdAddChar_mul_conj, mul_one]
  have hle : cyclotomicIntegers p ≤ (cyclotomicIntegers p).comap (starRingEnd ℂ) := by
    unfold cyclotomicIntegers
    rw [Subring.closure_le, Set.singleton_subset_iff, SetLike.mem_coe,
      Subring.mem_comap, hζ]
    exact pow_mem (Subring.subset_closure (Set.mem_singleton _)) _
  exact hle hz

theorem weil_entry_norm_sq_cases {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ} (hρ : IsWeilRepresentation ρ)
    (g : SL(2, ZMod p)) (x y : ZMod p) (hz : ρ g x y ≠ 0) :
    ρ g x y * conj (ρ g x y) = (p : ℂ)⁻¹ ∨ ρ g x y * conj (ρ g x y) = 1 := by
  have hU : ∑ y, ρ g x y * conj (ρ g x y) = 1 := by
    have := congrFun (congrFun (hρ.1 g) x) x
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using this
  by_cases hg : g 1 0 = 0
  · obtain ⟨c, -, hc⟩ := hρ.2.2.2 g hg
    right
    simp only [hc] at hU hz ⊢
    split_ifs at hz ⊢ with hy
    · simpa [hy, mul_mul_mul_comm, scaledAddChar, stdAddChar_mul_conj] using hU
    · exact absurd rfl hz
  · obtain ⟨c, hc⟩ := hρ.2.2.1 g hg
    left
    simp only [hc, map_mul, mul_mul_mul_comm, scaledAddChar, stdAddChar_mul_conj, mul_one, Finset.sum_const,
      Finset.card_univ, ZMod.card, nsmul_eq_mul] at hU ⊢
    exact eq_inv_of_mul_eq_one_right hU

end WeilEntriesUnitsAwayFromPrime

open WeilEntriesUnitsAwayFromPrime in
theorem weil_entries_integral_units : WeilEntriesUnitsAwayFromPrime := by
  intro p _ ρ L v _ hρ hWitness hζ hvAux6 g x y
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hpL : v (p : L) = 1 := hvAux6 _ (by simp)
  have hZetaAux11 : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ integralSubring hWitness := by
    set zeta2 : L := ⟨_, hζ⟩ with hLAux9
    refine ⟨zeta2, rfl, ?_⟩
    have h : zeta2 ^ p = 1 := Subtype.ext (by simpa [hLAux9] using stdAddChar_pow_p)
    have := congrArg v h
    rw [map_pow, v.map_one] at this
    exact ((pow_eq_one_iff_of_nonneg (v.nonneg _) (Fact.out : p.Prime).ne_zero).mp this).le
  have hint : cyclotomicIntegers p ≤ integralSubring hWitness := by
    unfold cyclotomicIntegers
    exact Subring.closure_le.mpr (Set.singleton_subset_iff.mpr hZetaAux11)
  have entry : ∀ z : ℂ, (p : ℂ) ^ 2 * z ∈ cyclotomicIntegers p → ∃ a : L, (a : ℂ) = z ∧ v a ≤ 1 := by
    intro z hz
    obtain ⟨a, ha, hva⟩ := hint hz
    refine ⟨a / (p : L) ^ 2, ?_, ?_⟩
    · push_cast [ha]
      field_simp
    · rw [map_div₀, map_pow, hpL]
      simpa using hva
  obtain ⟨a, ha, hva⟩ := entry _ (hρ.2.1 g x y)
  refine ⟨a, ha, hva, fun hz => ?_⟩
  obtain ⟨b, hb, hvb⟩ := entry (conj (ρ g x y)) (by
    simpa using conj_mem_cyclotomicIntegers (hρ.2.1 g x y))
  have hab : v (a * b) = 1 := by
    rcases weil_entry_norm_sq_cases hρ g x y hz with h | h
    · have : a * b = (p : L)⁻¹ := Subtype.ext (by push_cast [ha, hb]; exact h)
      rw [this, map_inv₀, hpL, inv_one]
    · have : a * b = 1 := Subtype.ext (by push_cast [ha, hb]; exact h)
      rw [this, map_one]
  rw [map_mul] at hab
  nlinarith [v.nonneg a, v.nonneg b]

end ArithmeticCore.ExtendedVars.RationalPlaces
