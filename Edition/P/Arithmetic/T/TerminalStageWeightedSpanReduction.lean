/- Reading edition
Shows that stage factors inherit weighted span bounds from the representative entries and
combines the assumed reductions to obtain the terminal stage bound.
-/

import P.Arithmetic.F.FixedDegreeStageInterpolationFramework

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.UniformSelection.SplitGadget (JetCoeffIndex evalWittPolynomial)
open ArithmeticCore.V.PeriodRepresentation (evalSpace WittWeightBound)

namespace TerminalStageBoundReduction

theorem weighted_span_bound_mono3 (additionLawsExistIff : PeriodRepresentation.weightedSpanLawsStatement) {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ}
    {η S : Type} [CommRing S] [Algebra K S] {w : η → WittVector p S} {c c' : ℝ} (h : c ≤ c')
    {a : WittVector p S} (ha : WittWeightBound p K n w c a) : WittWeightBound p K n w c' a := fun j hj =>
  (additionLawsExistIff p K n η S w).1 (by gcongr) (ha j hj)

theorem stage_factor_weighted_span_bound (additionLawsExistIff : PeriodRepresentation.weightedSpanLawsStatement) {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ}
    {η S : Type} [CommRing S] [Algebra K S] {w : η → WittVector p S} {s r : ℕ} {φ : Type} (P : Wiring s r φ)
    (z : SystemData2 s r φ (WittVector p S)) (g j : ℕ) (hν : ∀ l a, WittWeightBound p K n w g (z.ν l a)) (l : Fin s ⊕ Fin r)
    (a : Fin (s + r)) : WittWeightBound p K n w g (P.eventual_base_mem z j l a) := by
  have hint := (additionLawsExistIff p K n η S w).2.2.2.2.1
  have h0 : WittWeightBound p K n w g (0 : WittVector p S) :=
    weighted_span_bound_mono3 additionLawsExistIff (Nat.cast_nonneg g) (by simpa using hint 0)
  have h1 : WittWeightBound p K n w g (1 : WittVector p S) :=
    weighted_span_bound_mono3 additionLawsExistIff (Nat.cast_nonneg g) (by simpa using hint 1)
  unfold Wiring.eventual_base_mem
  split_ifs
  · exact hν _ _
  · exact h1
  · exact h0

end TerminalStageBoundReduction

theorem terminal_stage_bound_reduction : TerminalStageBoundReduction := by
  intro additionLawsExistIff normal val_le_of_le weight hWeightTransfer p _ m D W T θ B e t g Γ θ' k K S η _ _ _ _ s r φ P ρ Q z w 𝔅 I hC hΓ hk
    hSetAux hI hN
  have hsize := hC.size
  have hT := hC.degree_lt
  have hg3 : g * g ≤ (g + 1) ^ 3 := by nlinarith [Nat.zero_le g]
  have hg1 : g + 1 ≤ (g + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  have hgk : g ≤ k := by omega
  have hle : ((g : ℕ) : ℝ) ≤ ((2 * g : ℕ) : ℝ) := by exact_mod_cast (by omega : g ≤ 2 * g)
  set A : Finset (Fin (s + r)) := Finset.univ.filter (fun a => (a : ℕ) < s) with hA
  have key := normal p m Γ θ' θ k (2 * g) K S (Fin s) (Fin r) (Fin (s + r)) η ρ Q z.x (P.auxiliary z s) A w 𝔅 I hΓ
    ?_ ?_ ?_ ?_ ?_ ?_ hSetAux hI ?_
  · have hrel : positiveFilteredSpan p K (m + 1) k (fun i : Fin r × Option A => i.2.elim (evalWittPolynomial p K z.x (ρ i.1))
          fun a => ∑ l, evalWittPolynomial p K z.x (pderiv l (ρ i.1)) * P.auxiliary z s l a) ≤ differenceEquationSpan p m k ρ z := by
      have h := hWeightTransfer p K S (Fin r × Option (Fin s)) (Fin r × Option A) (m + 1) k k
        (differenceChartEquations (fun i => (ρ i).map (WittVector.map (algebraMap K S))) z)
        (fun i => (i.1, i.2.map fun a : A => ⟨a.1, (Finset.mem_filter.1 a.2).2⟩)) le_rfl
      unfold differenceEquationSpan
      convert h using 2
      funext ⟨i, a⟩
      rcases a with _ | ⟨a, ha⟩
      · simp [differenceChartEquations, evalWittPolynomial, eval_map]
      · have ha' : (a : ℕ) < s := (Finset.mem_filter.1 ha).2
        simp only [Option.elim, Function.comp_apply, differenceChartEquations, Wiring.auxiliary, Wiring.eventual_base_mem,
          ha', and_self, ↓reduceDIte, pderiv_map, eval_map]
        rfl
    exact (mul_le_mul' (sup_le_sup_left hrel _) le_rfl) key
  · simp; omega
  · intro i; exact (hC.equations i).trans hgk
  · refine weight p m K (Fin s ⊕ Fin r) Q k fun b hb => ?_
    have hsr : (s + r) * (D + 1) ≤ k :=
      (Nat.mul_le_mul (by omega : s + r ≤ g) (by omega : D + 1 ≤ g)).trans (by omega)
    calc ∑ l, slotDegree p b l ≤ ∑ _l : Fin s ⊕ Fin r, (D + 1) * p ^ m :=
          Finset.sum_le_sum fun l _ => hC.modelData4.2.1 b hb l
      _ = (s + r) * (D + 1) * p ^ m := by simp [mul_assoc]
      _ ≤ k * p ^ m := Nat.mul_le_mul_right _ hsr
  · exact val_le_of_le p m K (Fin s) (Fin r) ρ θ θ g k Q le_rfl hgk hC.thetaCompat
  · intro l
    have hx : WittWeightBound p K (m + 1) w g (z.x l) := (hC.elements.1 l).1
    refine ⟨TerminalStageBoundReduction.weighted_span_bound_mono3 additionLawsExistIff hle hx, fun a => ?_⟩
    have h := (additionLawsExistIff p K (m + 1) η S w).2.2.2.2.2.2.1 g g _ _ hx
      (TerminalStageBoundReduction.stage_factor_weighted_span_bound additionLawsExistIff P z g s (fun l a => (hC.elements.1 l).2 a) l a)
    show WittWeightBound p K (m + 1) w ((2 * g : ℕ) : ℝ) (z.x l * P.eventual_base_mem z s l a)
    rw [two_mul]
    exact h
  · obtain ⟨h1, a', ha', h2⟩ := hC.terminalReduction
    exact ⟨TerminalStageBoundReduction.weighted_span_bound_mono3 additionLawsExistIff hle h1, a', ha', TerminalStageBoundReduction.weighted_span_bound_mono3 additionLawsExistIff hle h2⟩
  · have hc : Aᶜ = Finset.univ.filter (fun i : Fin (s + r) => s ≤ (i : ℕ)) := by
      ext i
      simp [hA]
    rw [hc]
    have h1 := Nat.mul_le_mul_right (p ^ m) hC.shapeSpec.2.2.1
    rw [add_mul, add_mul] at h1
    omega

end ArithmeticCore.FixedDegree2
