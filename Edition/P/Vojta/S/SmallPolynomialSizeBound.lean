/- Reading edition
Bounds coefficient magnitudes from logarithmic heights, support size from total degree,
and coefficient ℓ¹ norms, then combines these estimates to bound small polynomials by a
power of a doubly exponential size.
-/

module
public import P.Vojta.R.RationalExtensionEliminationStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly.SubstMap
open MvPolynomial
open ArithmeticCore.UniformSelection.PolyNorms (coeffNatAbsSum5)
open Fintype (card)

namespace EliminationCoeffNormBound

theorem natAbs_le_ceil_exp_of_height {c : ℤ} {m : ℕ} {J : ℝ} (hm : 0 < m) (h : (m : ℝ) * ArithmeticCore.integerLogHeight c ≤ J) :
    c.natAbs ≤ ⌈Real.exp (J / m)⌉₊ := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hLogLe : Real.log (max 1 |(c : ℝ)|) ≤ J / m := by
    rw [le_div_iff₀ hm', mul_comm]; exact h
  have hpos : (0 : ℝ) < max 1 |(c : ℝ)| := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hExpBound32 : max 1 |(c : ℝ)| ≤ Real.exp (J / m) := (Real.log_le_iff_le_exp hpos).1 hLogLe
  have habs : ((c.natAbs : ℕ) : ℝ) ≤ Real.exp (J / m) := by
    rw [Nat.cast_natAbs, Int.cast_abs]; exact (le_max_right _ _).trans hExpBound32
  exact_mod_cast habs.trans (Nat.le_ceil _)

theorem card_support_le_of_totalDegree_le {ι : Type} [Fintype ι] (H : MvPolynomial ι ℤ) {D : ℕ} (hD : H.totalDegree ≤ D) :
    H.support.card ≤ (D + 1) ^ card ι := by
  classical
  have hle : ∀ s ∈ H.support, ∀ i, s i < D + 1 := fun s hs i =>
    Nat.lt_succ_of_le ((monomial_le_degreeOf i hs).trans ((degreeOf_le_totalDegree H i).trans hD))
  calc H.support.card ≤ (Finset.univ : Finset (ι → Fin (D + 1))).card := by
        refine Finset.card_le_card_of_injOn (fun s i => Fin.ofNat (D + 1) (s i))
          (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_
        intro s hs t ht hst
        ext i
        have := congrArg (fun f : ι → Fin (D + 1) => (f i : ℕ)) hst
        simpa [Fin.val_ofNat, Nat.mod_eq_of_lt (hle s hs i), Nat.mod_eq_of_lt (hle t ht i)] using this
    _ = (D + 1) ^ card ι := by simp

theorem coeff_l1_norm_le_card_mul {ι : Type} (H : MvPolynomial ι ℤ) {E : ℕ} (hE : ∀ s, (H.coeff s).natAbs ≤ E) :
    coeffNatAbsSum5 H ≤ H.support.card * E := by
  unfold coeffNatAbsSum5
  simpa [smul_eq_mul] using Finset.sum_le_card_nsmul H.support _ E (fun s _ => hE s)

theorem size_add_two (ℓ : ℕ) : size (ℓ + 2) = size ℓ ^ 4 := by
  unfold size
  rw [← pow_mul, pow_add]
  norm_num

theorem two_le_size_and_self_le_size (ℓ : ℕ) : 2 ≤ size ℓ ∧ ℓ ≤ size ℓ := by
  have h1 : ℓ < 2 ^ ℓ := Nat.lt_two_pow_self
  have h2 : 2 ^ ℓ < 2 ^ 2 ^ ℓ := Nat.lt_two_pow_self
  unfold size
  refine ⟨?_, by omega⟩
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ 2 ^ ℓ := Nat.pow_le_pow_right (by norm_num) (Nat.one_le_two_pow)

end EliminationCoeffNormBound

open EliminationCoeffNormBound in
theorem small_polynomial_norm_bound : EliminationCoeffNormBound := by
  intro ι _ a ℓ m X J H hι ha hm hX hH
  obtain ⟨hSizeSpec, hSizeBound⟩ := two_le_size_and_self_le_size ℓ
  set D := size ℓ
  set Y := max X ⌈Real.exp (J / m)⌉₊
  have hTwoLeY : 2 ≤ Y := hX.trans (le_max_left _ _)
  have hcoeff : ∀ s, (H.coeff s).natAbs ≤ Y := fun s =>
    (natAbs_le_ceil_exp_of_height hm (hH.2 s)).trans (le_max_right _ _)
  have hHeightBound : coeffNatAbsSum5 H ≤ (D + 1) ^ card ι * Y :=
    (coeff_l1_norm_le_card_mul H hcoeff).trans (Nat.mul_le_mul_right _ (card_support_le_of_totalDegree_le H hH.1))
  have hk : card ι ≤ D := by omega
  have hDLePow : D ≤ Y ^ D := (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hTwoLeY D)
  have hD1 : D + 1 ≤ D ^ 2 := by nlinarith
  have hExpBound32 : 3 * D ^ 2 + 1 ≤ D ^ 4 := by nlinarith
  calc D ^ D * coeffNatAbsSum5 H ≤ D ^ D * ((D + 1) ^ card ι * Y) := Nat.mul_le_mul_left _ hHeightBound
    _ ≤ D ^ D * ((D ^ 2) ^ D * Y) := by
        refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ?_)
        exact (Nat.pow_le_pow_left hD1 _).trans (Nat.pow_le_pow_right (by positivity) hk)
    _ = D ^ (3 * D) * Y := by ring
    _ ≤ (Y ^ D) ^ (3 * D) * Y := by gcongr
    _ = Y ^ (3 * D ^ 2 + 1) := by ring
    _ ≤ Y ^ D ^ 4 := Nat.pow_le_pow_right (by omega) hExpBound32
    _ = Y ^ size (ℓ + 2) := by rw [size_add_two]

end ArithmeticCore.V.AtlasAssembly.SubstMap
