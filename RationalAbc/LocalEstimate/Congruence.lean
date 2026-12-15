import RationalAbc.LocalEstimate.TranslationWeights

/-!
# Congruence of the centers of translation

In characteristic p, the first n Witt components of p ^ n vanish. Thus
congruence modulo p ^ (dep l) suffices in each slot l of T. Adding more
slots to T can only raise monomial weights after translation.
-/

open MvPolynomial
open RationalAbcReading.Auxiliary RationalAbcReading.Certificates
open RationalAbcReading.WeightedCount.Support RationalAbcReading.WeightedPoint

noncomputable section

namespace RationalAbcReading.LocalEstimate

section Truncation
variable {p : ℕ} [Fact p.Prime] {ι : Type} {S : Type} [CommRing S]

-- Project 11 · P.M44118 · lines 63–73
theorem truncate_integerWittPoint_eq [CharP S p] {z z' : ι → ℤ} {l : ι} {n : ℕ} (h : z l ≡ z' l [ZMOD (p : ℤ) ^ n]) :
    WittVector.truncate n (integerWittPoint p S z l) = WittVector.truncate n (integerWittPoint p S z' l) := by
  have hp : WittVector.truncate n ((p : WittVector p S) ^ n) = WittVector.truncate n 0 := by
    refine truncate_eq_iff_lt.2 fun j hj => ?_
    rw [WittVector.coeff_p_pow_eq_zero p S hj.ne, WittVector.zero_coeff]
  obtain ⟨c, hc⟩ := h.dvd
  have e : integerWittPoint p S z' l = integerWittPoint p S z l + (p : WittVector p S) ^ n * (c : WittVector p S) := by
    rw [integerWittPoint, integerWittPoint, eq_add_of_sub_eq' hc]
    push_cast
    rfl
  rw [e, map_add, map_mul, hp, map_zero, zero_mul, add_zero]

end Truncation

-- Project 11 · P.M87160 · lines 11–15
def CongruentPointMono : Prop :=
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (y y' : ι → ℤ)
    (T T' : Finset ι) (θ : ℝ), (∀ l ∈ T, y l ≡ y' l [ZMOD (p : ℤ) ^ dep l]) → T ⊆ T' →
  translatedWeightAbove dep (PrimeFieldClosure p) (integerWittPoint p (PrimeFieldClosure p) y) (indicatorWeight T) θ ≤
    translatedWeightAbove dep (PrimeFieldClosure p) (integerWittPoint p (PrimeFieldClosure p) y') (indicatorWeight T') θ

-- Project 11 · P.M81580 · lines 13–33
section Index
variable {ι : Type} [DecidableEq ι] {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K]

private theorem indicatorWeight_mono {T T' : Finset ι} (h : T ⊆ T') (l : ι) : indicatorWeight T l ≤ indicatorWeight T' l := by
  unfold indicatorWeight
  split_ifs with h1 h2
  exacts [le_rfl, (h2 (h h1)).elim, zero_le_one, le_rfl]

omit [DecidableEq ι] in
private theorem translatedWeightAbove_mono {dep : ι → ℕ} {y : WittFamily p ι K} {ω ω' : ι → ℝ}
    (h : ∀ l, ω l ≤ ω' l) {θ : ℝ} : translatedWeightAbove dep K y ω θ ≤ translatedWeightAbove dep K y ω' θ :=
  fun _ hQ => mem_weightAbove_iff.2 fun a ha => (mem_weightAbove_iff.1 hQ a ha).trans_le (Membership.indexWeight_mono h a)

end Index

theorem congruent_point_mono : CongruentPointMono := by
  intro ι _ _ p _ dep y y' T T' θ h hT
  rw [translatedWeightAbove_eq fun l hl => truncate_integerWittPoint_eq (h l ?_)]
  · exact translatedWeightAbove_mono (indicatorWeight_mono hT)
  · by_contra h'
    exact hl (by simp [indicatorWeight, h'])

end RationalAbcReading.LocalEstimate
