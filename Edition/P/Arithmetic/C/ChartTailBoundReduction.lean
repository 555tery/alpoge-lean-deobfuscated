/- Reading edition
Combines bounded products of Witt units, triangular matrix inversion, and a fifth power
estimate to derive the chart tail bound under auxiliary hypotheses.
-/

import P.Arithmetic.F.FixedDegreeStageInterpolationFramework
import P.Arithmetic.W.WittSpanBoundCalculus

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.V.PeriodRepresentation (evalSpace WittWeightBound weightedSpanLawsStatement)
open ArithmeticCore.FixedDegree2.WittSpanCalculus

namespace ChartTailBoundReduction

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {m : ℕ} {η S : Type} [CommRing S] [Algebra K S]

theorem is_bounded_unit_prod {ι : Type} [Fintype ι] (hL : weightedSpanLawsStatement) (w : η → WittVector p S) {c : ℕ}
    {f : ι → WittVector p S} (h : ∀ i, isBoundedUnit p m K w c (f i)) :
    isBoundedUnit p m K w (Fintype.card ι * c) (∏ i, f i) := by
  choose hf f' hff' hf' using h
  have e : (Finset.univ : Finset ι).card = Fintype.card ι := Finset.card_univ
  refine ⟨?_, ∏ i, f' i, ?_, ?_⟩
  · rw [← e]
    exact witt_span_bound_prod_card hL w Finset.univ fun i _ => hf i
  · rw [← Finset.prod_mul_distrib]
    simp [hff']
  · rw [← e]
    exact witt_span_bound_prod_card hL w Finset.univ fun i _ => hf' i

theorem exists_bounded_triangular_inverse {N : ℕ} (hL : weightedSpanLawsStatement) (w : η → WittVector p S) {c : ℕ}
    (a : Matrix (Fin N) (Fin N) (WittVector p S)) (ht : a.BlockTriangular id)
    (h : ∀ i k, WittWeightBound p K (m + 1) w c (a i k)) (hd : ∀ i, isBoundedUnit p m K w c (a i i)) :
    ∃ M : Matrix (Fin N) (Fin N) (WittVector p S), a * M = 1 ∧ M.BlockTriangular id ∧
      ∀ i k, WittWeightBound p K (m + 1) w (N * c + N * c : ℕ) (M i k) := by
  have hDetAux4 : isBoundedUnit p m K w (N * c) a.det := by
    rw [Matrix.det_of_isUpperTriangular (M := a) ht]
    have hp := is_bounded_unit_prod hL w hd
    rwa [Fintype.card_fin] at hp
  obtain ⟨M, haM, -, hM⟩ := exists_bounded_inverse_of_bounded_unit_det hL w a h hDetAux4
  have : Invertible a := invertibleOfRightInverse a M haM
  refine ⟨M, haM, ?_, fun i k => ?_⟩
  · rw [← Matrix.inv_eq_right_inv haM]
    exact Matrix.blockTriangular_inv_of_blockTriangular ht
  · have hk := hM i k
    rwa [Fintype.card_fin] at hk

theorem arith_bound_pow_five {s r g θ' k : ℕ} (hg : s + r ≤ g) (hk : θ' + 1 ≤ k) :
    ((s + r) * (g + g * g) + (s + r) * (g + g * g)) * (θ' + 1) ≤ (g + k + 2) ^ 5 := by
  have h1 : s + r ≤ g + k + 2 := by omega
  have h2 : g + g * g ≤ (g + k + 2) * (g + k + 2) := by nlinarith
  have h3 : θ' + 1 ≤ g + k + 2 := by omega
  have h4 : 2 ≤ g + k + 2 := by omega
  calc ((s + r) * (g + g * g) + (s + r) * (g + g * g)) * (θ' + 1) = 2 * (s + r) * (g + g * g) * (θ' + 1) := by ring
    _ ≤ (g + k + 2) * (g + k + 2) * ((g + k + 2) * (g + k + 2)) * (g + k + 2) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h4 h1) h2) h3
    _ = (g + k + 2) ^ 5 := by ring

end ChartTailBoundReduction

open ChartTailBoundReduction in
theorem chart_tail_bound_reduction : ChartTailBoundReduction := by
  intro hL lin toPoint2 p _ m D W T θ B e t g Γ θ' k K S η _ _ _ _ s r φ P ρ Q z w 𝔅 j f hC hΓ hk _ hB I hI hdeg
  obtain ⟨-, -, -, -, hσ, -⟩ := hC.shapeSpec
  obtain ⟨-, huv, hU⟩ := hC.units
  obtain ⟨-, -, hE⟩ := hC.elements
  obtain ⟨-, hMemAll⟩ := hC.admissibleScale_weightTarget
  obtain ⟨-, -, hfEq⟩ := hMemAll f
  obtain ⟨-, hZeroTerm, hfr, -⟩ := hfEq j
  obtain ⟨⟨-, u', huu', -⟩, ⟨hWitness, v', hvv', hv'⟩⟩ := huv (P.shape f).real
  have hvPrimeSpec : isBoundedUnit p m K w g v' := ⟨hv', _, by rw [mul_comm]; exact hvv', hWitness⟩
  have hu : z.u (P.shape f).real * Ring.inverse (z.u (P.shape f).real) = 1 :=
    Ring.mul_inverse_cancel _ (IsUnit.of_mul_eq_one _ huu')
  obtain ⟨a, ha⟩ : ∃ a : Matrix (Fin (s + r)) (Fin (s + r)) (WittVector p S),
      ∀ i k, a i k = z.b j f (i, k) * v' ^ P.σ j k := ⟨fun i k => _, fun _ _ => rfl⟩
  have hb : ∀ q, WittWeightBound p K (m + 1) w g (z.b j f q) := fun q => hE (some j) f (Sum.inr (some q))
  have hSpan : ∀ i k, WittWeightBound p K (m + 1) w (g + g * g : ℕ) (a i k) := fun i k => by
    rw [ha]
    exact weighted_span_bound_mono6 hL w (by exact_mod_cast Nat.add_le_add_left (Nat.mul_le_mul_right g ((hσ j).2 k)) g)
      (weighted_span_bound_mul3 hL w (hb (i, k)) (weighted_span_bound_pow3 hL w hv' (P.σ j k)))
  have hdiag : ∀ i, isBoundedUnit p m K w (g + g * g) (a i i) := fun i => by
    rw [ha]
    exact isBoundedUnit_mono hL w (Nat.add_le_add_left (Nat.mul_le_mul_right g ((hσ j).2 i)) g)
      (isBoundedUnit_mul hL w ((hU j).2 f i) (isBoundedUnit_pow hL w hvPrimeSpec (P.σ j i)))
  have hTriangle : a.BlockTriangular id := fun i k hki => by
    rw [ha, hZeroTerm (i, k) hki, zero_mul]
  obtain ⟨M, haM, htBound, hM⟩ := exists_bounded_triangular_inverse hL w a hTriangle hSpan hdiag
  have hEvalCompat5 : ∀ n : ℕ, z.v (P.shape f).real ^ n * v' ^ n = 1 := fun n => by rw [← mul_pow, hvv', one_pow]
  have hcol : P.auxiliary z j = P.chart2 z j f * a := by
    refine Matrix.ext fun l k => ?_
    simp only [Wiring.auxiliary, Wiring.chart2, Matrix.mul_apply, ha]
    calc z.x l * P.eventual_base_mem z j l k = z.x l * Ring.inverse (z.u (P.shape f).real) * v' ^ P.σ j k *
          (z.u (P.shape f).real * z.v (P.shape f).real ^ P.σ j k * P.eventual_base_mem z j l k) := by
          linear_combination (-(z.x l * P.eventual_base_mem z j l k * (z.v (P.shape f).real ^ P.σ j k * v' ^ P.σ j k))) * hu -
            z.x l * P.eventual_base_mem z j l k * hEvalCompat5 (P.σ j k)
      _ = _ := by
          rw [hfr l k, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          linear_combination (z.x l * v' ^ P.σ j k * z.b j f (i, k) * z.y j f (some l, i)) * hu
  have hRecover : P.chart2 z j f = P.auxiliary z j * M := by rw [hcol, Matrix.mul_assoc, haM, Matrix.mul_one]
  have hA : (Finset.univ.filter fun i : Fin (s + r) => (i : ℕ) < j)ᶜ =
      Finset.univ.filter fun i : Fin (s + r) => (j : ℕ) ≤ i := by
    ext i
    simp [not_lt]
  have key := toPoint2 hL lin p m Γ (θ' + 1) ((s + r) * (g + g * g) + (s + r) * (g + g * g))
    ((s + r - j) * T * p ^ m - P.y j * p ^ m) K S _ _ η Q z.x (P.auxiliary z j) M
    (Finset.univ.filter fun i : Fin (s + r) => (i : ℕ) < j) w 𝔅 hΓ hM
    (fun i k hi hk => htBound (show k < i by simp at hi hk; exact Fin.lt_def.2 (by omega)))
    (fun I hI hd => hB I hI (by rw [hA] at hd; exact Nat.lt_sub_iff_add_lt.1 hd))
    I hI (by rw [hA]; exact Nat.lt_sub_iff_add_lt.2 hdeg)
  rw [hRecover]
  have hsize := hC.size
  have hpos : 0 < (g + 1) ^ 3 := by positivity
  refine mul_le_mul' le_rfl (eval_space_monotone hL w ?_) key
  exact_mod_cast arith_bound_pow_five (s := s) (r := r) (by omega) (by omega)

end ArithmeticCore.FixedDegree2
