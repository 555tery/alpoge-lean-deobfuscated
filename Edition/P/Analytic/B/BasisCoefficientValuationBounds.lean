/- Reading edition
Proves arithmetic and monotonicity facts for integer valuation thresholds, then shows
basis coordinates of elements in the extension of pⁿ have v-adic valuation at most the
threshold n minus a fixed constant.
-/

import Mathlib
import P.Analytic.L.LocalTensorNormSubgroups

namespace Deduction2

namespace RayNormReciprocity

namespace NormIndex

namespace CyclicFiltration

namespace PrimePowerIntegrality

open NumberField IsDedekindDomain

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]

private lemma valuationThreshold_mul2 (a b : ℤ) : valuationThreshold a * valuationThreshold b = valuationThreshold (a + b) := by
  unfold valuationThreshold
  rw [← WithZero.coe_mul, ← ofAdd_add, neg_add]

private lemma valuationThreshold_antitone3 {a b : ℤ} (h : b ≤ a) : valuationThreshold a ≤ valuationThreshold b := by
  unfold valuationThreshold
  exact WithZero.coe_le_coe.mpr (Multiplicative.ofAdd_le.mpr (neg_le_neg h))

private lemma exists_le_valuationThreshold2 (x : WithZero (Multiplicative ℤ)) :
    ∃ e : ℕ, x ≤ valuationThreshold (-(e : ℤ)) := by
  induction x using WithZero.recZeroCoe with
  | zero => exact ⟨0, zero_le⟩
  | coe g =>
    refine ⟨(Multiplicative.toAdd g).toNat, ?_⟩
    unfold valuationThreshold
    rw [neg_neg]
    refine WithZero.coe_le_coe.mpr ?_
    rw [← Multiplicative.toAdd_le, toAdd_ofAdd]
    exact Int.self_le_toNat _

private lemma exists_uniform_valuationThreshold_bound2 {J : Type} [Fintype J]
    (f : J → WithZero (Multiplicative ℤ)) : ∃ e : ℕ, ∀ j, f j ≤ valuationThreshold (-(e : ℤ)) := by
  choose g hg using fun j => exists_le_valuationThreshold2 (f j)
  refine ⟨∑ j, g j, fun j => (hg j).trans (valuationThreshold_antitone3 ?_)⟩
  have h := Finset.single_le_sum (f := g) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  exact neg_le_neg (by exact_mod_cast h)

private lemma basis_coeff_valuation_bounded {ι : Type} [Fintype ι] (b : Module.Basis ι K M)
    (v : HeightOneSpectrum (𝓞 K)) :
    ∃ e : ℕ, ∀ (y : 𝓞 M) (i : ι), v.valuation K (b.repr (y : M) i) ≤ valuationThreshold (-(e : ℤ)) := by
  obtain ⟨e, he⟩ := exists_uniform_valuationThreshold_bound2
    (fun p : Module.Free.ChooseBasisIndex ℤ (𝓞 M) × ι =>
      v.valuation K (b.repr ((RingOfIntegers.basis M p.1 : 𝓞 M) : M) p.2))
  refine ⟨e, fun y i => ?_⟩
  have hy : (y : M) = ∑ l, (RingOfIntegers.basis M).repr y l •
      ((RingOfIntegers.basis M l : 𝓞 M) : M) := by
    conv_lhs => rw [← (RingOfIntegers.basis M).sum_repr y]
    push_cast
    rfl
  rw [hy, map_sum, Finsupp.finsetSum_apply]
  refine Valuation.map_sum_le _ (fun l _ => ?_)
  rw [map_zsmul, Finsupp.smul_apply, zsmul_eq_mul, Valuation.map_mul]
  have hc : v.valuation K (((RingOfIntegers.basis M).repr y l : ℤ) : K) ≤ 1 := by
    have h := v.valuation_le_one (K := K) (((RingOfIntegers.basis M).repr y l : ℤ) : 𝓞 K)
    exact_mod_cast h
  calc _ ≤ 1 * valuationThreshold (-(e : ℤ)) := mul_le_mul' hc (he (l, i))
    _ = _ := one_mul _

theorem basis_coeff_valuation_of_mem_map_pow {ι : Type} [Fintype ι] (b : Module.Basis ι K M)
    (v : HeightOneSpectrum (𝓞 K)) :
    ∃ e : ℕ, ∀ (n : ℕ) (w : 𝓞 M), w ∈ Ideal.map (algebraMap (𝓞 K) (𝓞 M)) (v.asIdeal ^ n) →
      ∀ i, v.valuation K (b.repr (w : M) i) ≤ valuationThreshold ((n : ℤ) - e) := by
  obtain ⟨e, he⟩ := basis_coeff_valuation_bounded b v
  refine ⟨e, fun n w hw i => ?_⟩
  have hw' : w ∈ (v.asIdeal ^ n) • (⊤ : Submodule (𝓞 K) (𝓞 M)) := by
    rw [Ideal.smul_top_eq_map]
    exact hw
  refine Submodule.smul_induction_on
    (p := fun x : 𝓞 M => v.valuation K (b.repr (x : M) i) ≤ valuationThreshold ((n : ℤ) - e)) hw' ?_ ?_
  · intro r hr x _
    have hcoe : ((r • x : 𝓞 M) : M) = (algebraMap (𝓞 K) K r) • (x : M) := by
      rw [Algebra.smul_def, Algebra.smul_def]
      rfl
    show v.valuation K (b.repr ((r • x : 𝓞 M) : M) i) ≤ valuationThreshold ((n : ℤ) - e)
    rw [hcoe, map_smul, Finsupp.smul_apply, smul_eq_mul, Valuation.map_mul,
      v.valuation_of_algebraMap]
    have hr' : v.intValuation r ≤ valuationThreshold (n : ℤ) :=
      (v.intValuation_le_pow_iff_mem r n).mpr hr
    calc _ ≤ valuationThreshold (n : ℤ) * valuationThreshold (-(e : ℤ)) := mul_le_mul' hr' (he x i)
      _ = _ := by rw [valuationThreshold_mul2, sub_eq_add_neg]
  · intro x y hx hy
    show v.valuation K (b.repr ((x + y : 𝓞 M) : M) i) ≤ valuationThreshold ((n : ℤ) - e)
    push_cast
    rw [map_add, Finsupp.add_apply]
    exact Valuation.map_add_le _ hx hy

end PrimePowerIntegrality

end CyclicFiltration

end NormIndex

end RayNormReciprocity

end Deduction2
