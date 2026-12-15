/- Reading edition
Combines residue estimates, ideal span representations, divisibility by the integer norm
and logarithmic house bounds to establish the reduction step.
-/

module
public import P.Arithmetic.L.LatticeConvolutionArithmeticReduction

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.Constants2.LatticeConvolution
open ArithmeticCore.V.QuotientClosure NumberField Module StatementData
open ArithmeticCore.HeightElimination (logHouse onePlusLogAbsDiscriminant)

namespace IdealRepresentationFromResidues

theorem logHouse_sum_le2 (additionLawsExistIff : HouseBoundsStatement) {F ι : Type} [Field F] [NumberField F] (s : Finset ι) (y : ι → 𝓞 F)
    {B : ℝ} (hB : 0 ≤ B) (hy : ∀ i ∈ s, logHouse (y i) ≤ B) : logHouse (∑ i ∈ s, y i) ≤ B + s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 := ((additionLawsExistIff F).2 0 0).2.2.2.2.2.2.2.2.2 0
    simp only [Int.cast_zero] at h0
    simp [h0, integerLogHeight, hB]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have hAddRelation := ((additionLawsExistIff F).2 (y a) (∑ i ∈ s, y i)).2.1
    have hya := hy a (Finset.mem_insert_self a s)
    have hs := ih fun i hi => hy i (Finset.mem_insert_of_mem hi)
    have hcard : (0 : ℝ) ≤ s.card := Nat.cast_nonneg _
    have hmax : max (logHouse (y a)) (logHouse (∑ i ∈ s, y i)) ≤ B + s.card := max_le_iff.2 ⟨by linarith, hs⟩
    push_cast
    linarith

theorem exists_combination_of_mem_span_insert {R φ : Type} [CommRing R] [Fintype φ] {L₀ x : R} {L : φ → R}
    (hx : x ∈ Ideal.span (insert L₀ (Set.range L))) : ∃ (a : φ → R) (b : R), x = ∑ f, a f * L f + b * L₀ := by
  obtain ⟨b, z, hz, rfl⟩ := Ideal.mem_span_insert.1 hx
  obtain ⟨a, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hz
  exact ⟨a, b, add_comm _ _⟩

theorem dvd_int_norm {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : x ∣ ((Algebra.norm ℤ x : ℤ) : 𝓞 F) := by
  have h := Algebra.dvd_algebraMap_intNorm_self ℤ (𝓞 F) x
  rwa [Algebra.intNorm_eq_norm, algebraMap_int_eq, eq_intCast] at h

end IdealRepresentationFromResidues

open IdealRepresentationFromResidues in
theorem reduction_of_residue_bounds : IdealRepresentationFromResidues := by
  intro additionLawsExistIff residue d φ _
  obtain ⟨C, hC⟩ := residue d
  refine ⟨2 * (d : ℝ) + max C 0 + Fintype.card φ + 3, ?_⟩
  intro F _ _ hd L₀ L x H hLogEstimate hDProp hDep3 hDepK hxH hx
  have hD1 : 1 ≤ onePlusLogAbsDiscriminant F := (additionLawsExistIff F).1
  have hH : 1 ≤ H := hD1.trans hDProp
  obtain ⟨a, b, hab⟩ := exists_combination_of_mem_span_insert hx
  have hm : Algebra.norm ℤ L₀ ≠ 0 := Algebra.norm_ne_zero_iff.2 hLogEstimate
  obtain ⟨c, hc⟩ := dvd_int_norm L₀
  choose r hr using fun f => hC F hd (a f) (Algebra.norm ℤ L₀) hm
  choose h hh using fun f => (hr f).1
  have ha : ∀ f, a f = r f + L₀ * c * h f := fun f => by
    rw [← hc, ← hh f]
    ring
  have hsum : ∑ f, L₀ * c * h f * L f = c * (∑ f, h f * L f) * L₀ := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun f _ => by ring
  have heq : x = ∑ f, r f * L f + (b + c * ∑ f, h f * L f) * L₀ := by
    rw [hab]
    simp only [ha, add_mul, Finset.sum_add_distrib]
    rw [hsum]
    ring
  have hdNonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hCNonneg : 0 ≤ max C 0 := le_max_right _ _
  have hcard : (0 : ℝ) ≤ Fintype.card φ := Nat.cast_nonneg _
  have hLogHeight2 : integerLogHeight (Algebra.norm ℤ L₀) ≤ d * H := by
    have := ((additionLawsExistIff F).2 L₀ 0).2.2.2.2.2.2.1
    rw [hd] at this
    exact this.trans (mul_le_mul_of_nonneg_left hDep3 hdNonneg)
  have hCD : C * onePlusLogAbsDiscriminant F ≤ max C 0 * H :=
    (mul_le_mul_of_nonneg_right (le_max_left C 0) (by linarith)).trans (mul_le_mul_of_nonneg_left hDProp hCNonneg)
  have hr' : ∀ f, logHouse (r f) ≤ (d + max C 0) * H := fun f => by
    have := (hr f).2
    nlinarith
  have hK : (d + max C 0) * H ≤ (2 * (d : ℝ) + max C 0 + Fintype.card φ + 3) * H := by
    nlinarith
  refine ⟨r, b + c * ∑ f, h f * L f, heq, fun f => (hr' f).trans hK, ?_⟩
  set μ := b + c * ∑ f, h f * L f
  have hμ : μ * L₀ = x + -∑ f, r f * L f := by
    rw [heq]
    ring
  have hPointwise : ∀ f ∈ Finset.univ, logHouse (r f * L f) ≤ (d + max C 0 + 1) * H := fun f _ => by
    have := ((additionLawsExistIff F).2 (r f) (L f)).1
    have := hr' f
    have := hDepK f
    nlinarith
  have hS := logHouse_sum_le2 additionLawsExistIff Finset.univ (fun f => r f * L f) (by nlinarith) hPointwise
  rw [Finset.card_univ] at hS
  have hneg := ((additionLawsExistIff F).2 (∑ f, r f * L f) 0).2.2.1
  have hAddRelation := ((additionLawsExistIff F).2 x (-∑ f, r f * L f)).2.1
  have hDivEq2 := ((additionLawsExistIff F).2 μ L₀).2.2.2.2.1 hLogEstimate
  have hLZeroAux := ((additionLawsExistIff F).2 L₀ 0).2.2.2.1
  rw [hd] at hDivEq2
  rw [hμ] at hDivEq2
  have hmax : max (logHouse x) (logHouse (-∑ f, r f * L f)) ≤ (d + max C 0 + 1) * H + Fintype.card φ :=
    max_le_iff.2 ⟨by nlinarith, by linarith⟩
  have hDegreeBound : ((d : ℝ) - 1) * logHouse L₀ ≤ d * H := by nlinarith
  nlinarith

end ArithmeticCore.ExtendedVars.Constants2.LatticeConvolution
