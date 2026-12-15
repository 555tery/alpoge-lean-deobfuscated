/- Reading edition
Uses half periods to establish separability of shifted Weierstrass cubics under an
injectivity hypothesis, and proves coordinate vanishing for stabilizers of suitable prime
ideals.
-/

import Mathlib
import P.AdditionalResults.M.MultiplicityEstimateReduction

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.PeriodMethod.MultiplicityGeometry

open CyclicIsogenyBounds.PeriodMethod CyclicIsogenyBounds.PeriodMethod.Z

noncomputable section

theorem uniformization_x_coordinate {l : ℂ} (Λ : PeriodData l) (z : Fin 4 → ℂ) (i : Fin 4) :
    Λ.energy z (Fin.castAdd 4 i) = Λ.shiftedWeierstrassX3 i (z i) := by
  rw [PeriodData.energy, Fin.addCases_left]

theorem uniformization_y_coordinate {l : ℂ} (Λ : PeriodData l) (z : Fin 4 → ℂ) (i : Fin 4) :
    Λ.energy z (Fin.natAdd 4 i) = Λ.weierstrassY3 i (z i) := by
  rw [PeriodData.energy, Fin.addCases_right]

theorem shifted_cubic_eval_weierstrass (L : PeriodPair) (c w : ℂ) (hw : w ∉ L.lattice) :
    (ad_cube_zero_real_cast L c).eval (PeriodPair.weierstrassP L w - c / 3) =
      (PeriodPair.derivWeierstrassP L w / 2) ^ 2 := by
  simp only [ad_cube_zero_real_cast, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_mul]
  rw [div_pow, PeriodPair.derivWeierstrassP_sq L w hw]
  ring

theorem shifted_cubic_monic (L : PeriodPair) (c : ℂ) : (ad_cube_zero_real_cast L c).Monic := by
  unfold ad_cube_zero_real_cast
  monicity!

theorem shifted_cubic_degree_le_three (L : PeriodPair) (c : ℂ) : (ad_cube_zero_real_cast L c).natDegree ≤ 3 := by
  unfold ad_cube_zero_real_cast
  compute_degree

theorem separable_of_three_distinct_roots (P : Polynomial ℂ) (hm : P.Monic) (hd : P.natDegree ≤ 3) (r1 r2 hPowLe45 : ℂ)
    (h1 : P.eval r1 = 0) (h2 : P.eval r2 = 0) (h3 : P.eval hPowLe45 = 0) (h12 : r1 ≠ r2)
    (h13 : r1 ≠ hPowLe45) (h23 : r2 ≠ hPowLe45) : P.Separable := by
  have hPNeZero : P ≠ 0 := hm.ne_zero
  have hnd : (r1 ::ₘ r2 ::ₘ {hPowLe45} : Multiset ℂ).Nodup := by simp [h12, h13, h23]
  have hle : (r1 ::ₘ r2 ::ₘ {hPowLe45} : Multiset ℂ) ≤ P.roots := by
    rw [Multiset.le_iff_subset hnd]
    intro x hx
    simp only [Multiset.mem_cons, Multiset.mem_singleton] at hx
    rw [Polynomial.mem_roots hPNeZero]
    rcases hx with rfl | rfl | rfl <;> assumption
  have heq : (r1 ::ₘ r2 ::ₘ {hPowLe45} : Multiset ℂ) = P.roots :=
    Multiset.eq_of_le_of_card_le hle (by simpa using (P.card_roots').trans hd)
  rw [← Polynomial.nodup_roots_iff_of_splits hPNeZero (IsAlgClosed.splits P), ← heq]
  exact hnd

def cellsFromWires (L : PeriodPair) (a b : ℚ) : ℂ := (a : ℂ) * L.ω₁ + (b : ℂ) * L.ω₂

theorem mem_lattice_iff2 (L : PeriodPair) (a b : ℚ) :
    cellsFromWires L a b ∈ L.lattice ↔ a.den = 1 ∧ b.den = 1 :=
  PeriodPair.mul_ω₁_add_mul_ω₂_mem_lattice

theorem sub7 (L : PeriodPair) (a b a' b' : ℚ) :
    cellsFromWires L a b - cellsFromWires L a' b' = cellsFromWires L (a - a') (b - b') := by
  simp only [cellsFromWires]
  push_cast
  ring

theorem deriv_weierstrass_zero_half_period (L : PeriodPair) (a b : ℚ) (ha : (2 * a).den = 1) (hb : (2 * b).den = 1) :
    PeriodPair.derivWeierstrassP L (cellsFromWires L a b) = 0 := by
  have h2 : cellsFromWires L (2 * a) (2 * b) ∈ L.lattice := (mem_lattice_iff2 L _ _).2 ⟨ha, hb⟩
  have hneg := PeriodPair.derivWeierstrassP_neg L (cellsFromWires L a b)
  have hsub := PeriodPair.derivWeierstrassP_sub_coe L (cellsFromWires L a b) ⟨_, h2⟩
  have e : cellsFromWires L a b - cellsFromWires L (2 * a) (2 * b) = -cellsFromWires L a b := by
    simp only [cellsFromWires]
    push_cast
    ring
  simp only at hsub
  rw [e, hneg] at hsub
  have : (2 : ℂ) * PeriodPair.derivWeierstrassP L (cellsFromWires L a b) = 0 := by
    linear_combination -hsub
  simpa using this

theorem shifted_cubic_separable (hinj : WeierstrassPairInjectiveModLattice) (L : PeriodPair) (c : ℂ) : (ad_cube_zero_real_cast L c).Separable := by
  have hr : ∀ a b : ℚ, (2 * a).den = 1 → (2 * b).den = 1 → ¬ (a.den = 1 ∧ b.den = 1) →
      (ad_cube_zero_real_cast L c).eval (PeriodPair.weierstrassP L (cellsFromWires L a b) - c / 3) = 0 := by
    intro a b ha hb hn
    rw [shifted_cubic_eval_weierstrass L c _ (fun h => hn ((mem_lattice_iff2 L a b).1 h)), deriv_weierstrass_zero_half_period L a b ha hb]
    simp
  have hd : ∀ a b a' b' : ℚ, (2 * a).den = 1 → (2 * b).den = 1 → ¬ (a.den = 1 ∧ b.den = 1) →
      (2 * a').den = 1 → (2 * b').den = 1 → ¬ (a'.den = 1 ∧ b'.den = 1) →
      ¬ ((a - a').den = 1 ∧ (b - b').den = 1) →
      PeriodPair.weierstrassP L (cellsFromWires L a b) - c / 3 ≠
        PeriodPair.weierstrassP L (cellsFromWires L a' b') - c / 3 := by
    intro a b a' b' ha hb hn ha' hb' hn' hd heq
    have h := hinj L (cellsFromWires L a b) (cellsFromWires L a' b') (fun h => hn ((mem_lattice_iff2 L a b).1 h))
      (fun h => hn' ((mem_lattice_iff2 L a' b').1 h)) (by linear_combination heq)
      (by rw [deriv_weierstrass_zero_half_period L a b ha hb, deriv_weierstrass_zero_half_period L a' b' ha' hb'])
    rw [sub7, mem_lattice_iff2] at h
    exact hd h
  exact separable_of_three_distinct_roots _ (shifted_cubic_monic L c) (shifted_cubic_degree_le_three L c) _ _ _
    (hr (1 / 2) 0 (by norm_num) (by norm_num) (by norm_num))
    (hr 0 (1 / 2) (by norm_num) (by norm_num) (by norm_num))
    (hr (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num))
    (hd _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (hd _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (hd _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))

theorem directional_deriv_x {l : ℂ} (Λ : PeriodData l) (v : Fin 4 → ℂ) (i : Fin 4) :
    Λ.coordWeight v (periodVariable i) = v i • (2 * conicParam i) := by
  simp only [PeriodData.coordWeight, PeriodData.hWittSpec, Fin.sum_univ_four, Derivation.add_apply, Derivation.smul_apply, periodVariable,
    MvPolynomial.pderiv_X]
  fin_cases i <;> simp [Fin.ext_iff]

theorem directional_deriv_y {l : ℂ} (Λ : PeriodData l) (v : Fin 4 → ℂ) (i : Fin 4) :
    Λ.coordWeight v (conicParam i) = v i • Polynomial.aeval (periodVariable i) (Polynomial.derivative (Λ.toPoint2 i)) := by
  simp only [PeriodData.coordWeight, PeriodData.hWittSpec, Fin.sum_univ_four, Derivation.add_apply, Derivation.smul_apply, conicParam,
    MvPolynomial.pderiv_X]
  fin_cases i <;> simp [Fin.ext_iff]

end

end CyclicIsogenyBounds.PeriodMethod.MultiplicityGeometry

namespace CyclicIsogenyBounds.PeriodMethod

open CyclicIsogenyBounds.PeriodMethod.MultiplicityGeometry CyclicIsogenyBounds.PeriodMethod.Z

theorem curve_ideal_vanishes_on_uniformization : CyclicIsogenyBounds.PeriodMethod.Z.AlgebraicFunctionArith := by
  intro l Λ z hz b hb
  have hle : curveIdeal Λ ≤ RingHom.ker (MvPolynomial.aeval (Λ.energy z)).toRingHom := by
    rw [curveIdeal, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    have hzi : z i ∉ (Λ.matrixBlock i).lattice := hz i
    simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      map_sub, map_pow, ← Polynomial.aeval_algHom_apply]
    simp only [periodVariable, conicParam, MvPolynomial.aeval_X, uniformization_x_coordinate, uniformization_y_coordinate, Polynomial.coe_aeval_eq_eval,
      PeriodData.toPoint2, PeriodData.shiftedWeierstrassX3, PeriodData.weierstrassY3]
    rw [shifted_cubic_eval_weierstrass _ _ _ hzi]
    ring
  exact hle hb

theorem coordinate_cubics_separable : CyclicIsogenyBounds.PeriodMethod.Z.CoordinateCubicSeparability := by
  intro hinj l Λ i
  exact shifted_cubic_separable hinj _ _

theorem stabilizer_coord_zero_of_fixed_x : CyclicIsogenyBounds.PeriodMethod.Z.StabilizerVanishesOnFixedCoordinate := by
  intro hinj l Λ p hp hPHyp i c hxc v hv
  by_contra hViZero
  have := hp
  let π := Ideal.Quotient.mkₐ ℂ p
  have hπ : ∀ b, b ∈ p ↔ π b = 0 := fun b => (Ideal.Quotient.eq_zero_iff_mem).symm
  have hAlgMapInj : Function.Injective (algebraMap ℂ (ArithmeticCompatibleForms ⧸ p)) := (algebraMap ℂ (ArithmeticCompatibleForms ⧸ p)).injective
  have hx : π (periodVariable i) = algebraMap ℂ _ c := by
    have := (hπ _).1 hxc
    rw [map_sub, sub_eq_zero] at this
    rw [this]
    simp [π]
  have hdx : Λ.coordWeight v (periodVariable i) ∈ p := by
    have := hv _ hxc
    simpa using this
  have hy : conicParam i ∈ p := by
    rw [directional_deriv_x] at hdx
    rw [hπ] at hdx ⊢
    rw [map_smul, map_mul, Algebra.smul_def, map_ofNat] at hdx
    have h2 : (2 : ArithmeticCompatibleForms ⧸ p) = algebraMap ℂ _ 2 := (map_ofNat _ 2).symm
    rw [h2, ← mul_assoc, ← map_mul] at hdx
    rcases mul_eq_zero.1 hdx with h | h
    · exact absurd (hAlgMapInj (h.trans (map_zero _).symm)) (mul_ne_zero hViZero two_ne_zero)
    · exact h
  have hEvalProj : ∀ P : Polynomial ℂ, π (Polynomial.aeval (periodVariable i) P) = algebraMap ℂ _ (P.eval c) := by
    intro P
    rw [← Polynomial.aeval_algHom_apply, hx, Polynomial.aeval_algebraMap_apply,
      Polynomial.coe_aeval_eq_eval]
  have hf : (Λ.toPoint2 i).eval c = 0 := by
    have hc : conicParam i ^ 2 - Polynomial.aeval (periodVariable i) (Λ.toPoint2 i) ∈ p := hPHyp (Ideal.subset_span ⟨i, rfl⟩)
    rw [hπ, map_sub, map_pow, (hπ _).1 hy, hEvalProj] at hc
    apply hAlgMapInj
    simpa using hc
  have hf' : (Polynomial.derivative (Λ.toPoint2 i)).eval c = 0 := by
    have hd := hv _ hy
    rw [directional_deriv_y, hπ, map_smul, hEvalProj, Algebra.smul_def, ← map_mul] at hd
    have := hAlgMapInj (hd.trans (map_zero _).symm)
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hViZero
    · exact h
  have hs := (coordinate_cubics_separable hinj l Λ i).aeval_derivative_ne_zero (x := c)
    (by rw [Polynomial.coe_aeval_eq_eval]; exact hf)
  rw [Polynomial.coe_aeval_eq_eval] at hs
  exact hs hf'

end CyclicIsogenyBounds.PeriodMethod
