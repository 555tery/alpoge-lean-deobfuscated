/- Reading edition
Defines a quantifier for sequences whose graphs eventually lie in a filter set and proves
countable conjunction, prime selection, and growth bounds.
-/

module

public import P.Auxiliary.P.PrimeWindowFilterAndProductPacking
public import P.Auxiliary.H.HeightModelAndLocalPointAxioms

@[expose] public section

open Filter Topology

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm
namespace GrowthScale
variable {R : GrowthScale} {Q Q' : (ℕ → ℕ) → Prop}

def ForGenericSequence (R : GrowthScale) (Q : (ℕ → ℕ) → Prop) : Prop :=
  ∃ A ∈ R.primeDensityFilter, ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), (i, P i) ∈ A) → Q P

namespace ForGenericSequence

theorem mono (h : R.ForGenericSequence Q) (imp : ∀ P, Q P → Q' P) : R.ForGenericSequence Q' :=
  h.imp fun _ hA => ⟨hA.1, fun P hP => imp P (hA.2 P hP)⟩

theorem and2 (h : R.ForGenericSequence Q) (h' : R.ForGenericSequence Q') : R.ForGenericSequence fun P => Q P ∧ Q' P := by
  obtain ⟨A, hA, h⟩ := h
  obtain ⟨A', hA', h'⟩ := h'
  exact ⟨A ∩ A', inter_mem hA hA', fun P hP => ⟨h P (hP.mono fun _ => And.left), h' P (hP.mono fun _ => And.right)⟩⟩

theorem of_forall2 (h : ∀ P, Q P) : R.ForGenericSequence Q := ⟨Set.univ, univ_mem, fun P _ => h P⟩

theorem imp_of_const {p : Prop} (h : p → R.ForGenericSequence Q) : R.ForGenericSequence fun P => p → Q P := by
  by_cases hp : p
  · exact (h hp).mono fun _ hQ _ => hQ
  · exact of_forall2 fun _ hp' => absurd hp' hp

theorem all {ι : Type*} [Countable ι] {Q : ι → (ℕ → ℕ) → Prop} (h : ∀ t, R.ForGenericSequence (Q t)) :
    R.ForGenericSequence fun P => ∀ t, Q t P := by
  rcases isEmpty_or_nonempty ι with _ | _
  · exact of_forall2 fun _ => isEmptyElim
  obtain ⟨item, hItemSurjective⟩ := exists_surjective_nat ι
  choose A hA hQ using h
  obtain ⟨𝒢, -, primeDensityFilter, sub⟩ := R.exists_diagonal_goodPrimes (fun m => A (item m)) fun m => hA _
  refine ⟨_, primeDensityFilter, fun P hP t => ?_⟩
  obtain ⟨m, rfl⟩ := hItemSurjective t
  refine hQ _ P ?_
  filter_upwards [hP, sub m] with i hi hm using hm _ hi

theorem forall_mem_countable {ι : Type*} {s : Set ι} (hs : s.Countable) {Q : ι → (ℕ → ℕ) → Prop} (h : ∀ t ∈ s,
    R.ForGenericSequence (Q t)) :
    R.ForGenericSequence fun P => ∀ t ∈ s, Q t P :=
  have := hs.to_subtype
  (all fun t : s => h t t.2).mono fun _ hP t ht => hP ⟨t, ht⟩

theorem exists_finset_witness (h : R.ForGenericSequence Q) : ∃ 𝒢 : ℕ → Finset ℕ, (∀ i, 𝒢 i ⊆ R.joinShiftedUnit i) ∧
    {p : ℕ × ℕ | p.2 ∈ 𝒢 p.1} ∈ R.primeDensityFilter ∧ ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ 𝒢 i) → Q P := by
  obtain ⟨A, hA, hQ⟩ := h
  obtain ⟨𝒢, joinShiftedUnit, primeDensityFilter, sub⟩ := R.exists_diagonal_goodPrimes (fun _ => A) fun _ => hA
  refine ⟨𝒢, joinShiftedUnit, primeDensityFilter, fun P hP => hQ P ?_⟩
  filter_upwards [hP, sub 0] with i hi hm using hm _ hi
end ForGenericSequence

theorem exists_prime_sequence_of_eventually {q : ℕ × Nat.Primes → Prop} (h : ∀ᶠ p in R.indexedPrimeFilter,
    q p) : R.ForGenericSequence fun P =>
    ∃ ℓ : ℕ → Nat.Primes, ∀ᶠ i in (R.U : Filter ℕ), P i = ℓ i ∧ q (i, ℓ i) := by
  refine ⟨_, (R.eventually_primesFilter_iff.1 h).and R.eventually_mem_primeWindow, fun P hP => ?_⟩
  have pick : ∀ i, ∃ ℓ : Nat.Primes, (P i).Prime → P i = ℓ := fun i =>
    if hp : (P i).Prime then ⟨⟨P i, hp⟩, fun _ => rfl⟩ else ⟨⟨2, Nat.prime_two⟩, fun h => absurd h hp⟩
  choose ℓ hℓ using pick
  refine ⟨ℓ, ?_⟩
  filter_upwards [hP, tendsto_scale_atTop.eventually_ge_atTop 1] with i hi hIndexJ
  have prime : (P i).Prime := (R.mem_coefficient_window_iff hi.2 hIndexJ).1
  exact ⟨hℓ i prime, (Subtype.ext (hℓ i prime) : ⟨P i, prime⟩ = ℓ i) ▸ hi.1 prime⟩

theorem eventually_mem_prime_range : R.ForGenericSequence fun P => ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.joinShiftedUnit i :=
    ⟨_, R.eventually_mem_primeWindow, fun _ h => h⟩

theorem withinBounds_of_mem_prime_range {P : ℕ → ℕ} (h : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.joinShiftedUnit i) :
    (Place2.fin P).withinBounds R := by
  have hIndexJ := tendsto_scale_atTop (R := R).eventually_ge_atTop 1
  refine ⟨?_, ⟨11, ?_⟩, fun _ e => by cases e⟩
  · filter_upwards [h, hIndexJ] with i hi hIndexJ using (R.mem_coefficient_window_iff hi hIndexJ).1.two_le
  · filter_upwards [h, hIndexJ] with i hi hIndexJ
    have e : R.J i + 1 ≤ Real.exp (R.J i) := Real.add_one_le_exp _
    simp only [Place2.u, constantLift, Int.cast_natCast, Nat.abs_cast]
    calc (P i : ℝ) ≤ 2 * R.J i ^ 10 := (R.mem_coefficient_window_iff hi hIndexJ).2.2.1
      _ ≤ Real.exp (R.J i) * Real.exp (R.J i) ^ 10 := by gcongr <;> linarith
      _ = Real.exp (11 * R.J i) := by
        rw [← pow_succ', ← Real.exp_nat_mul]
        norm_num

theorem generic_finite_withinBounds : R.ForGenericSequence fun P => (Place2.fin P).withinBounds R :=
    eventually_mem_prime_range.mono fun _ => withinBounds_of_mem_prime_range

end GrowthScale
end AuxiliaryTheory.EffectiveMixedShimuraModelForm
