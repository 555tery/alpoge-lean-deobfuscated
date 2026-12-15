/- Reading edition
Derives the tame-class dichotomy from four auxiliary assumptions. For any class predicate
admitting an effective dichotomy, it then constructs tests for global and eventual
nonnegativity.
-/

import P.Roth.C.ClassFormDecompositionProof
import P.Roth.P.PrimitiveRecursiveListRecurrences

namespace ArithmeticCore.Roth2.Positivity2

open ArithmeticCore.Roth2.Subspace2 Polynomial

theorem tame_dichotomy_assembly_holds : TameDichotomyAssembly := by
  rintro hCount4 ⟨baseError, hNBound3, hThreshold4⟩ ⟨eventuallyDivisible, W, hNPos3, hW, hSignAux2⟩ ⟨N', hN', hCubeStep2⟩
  have hN : Computable₂ fun k H => max (baseError k H) (eventuallyDivisible k H) := Primrec.nat_max.to_comp.comp₂ hNBound3 hNPos3
  refine ⟨fun k H => max (baseError k H) (eventuallyDivisible k H),
    fun k H => max (max (baseError k H) (eventuallyDivisible k H) + W k H) (N' (max (baseError k H) (eventuallyDivisible k H), k, H)), hN, ?_, ?_⟩
  · have hComputable7 : Computable₂ fun k H => N' (max (baseError k H) (eventuallyDivisible k H), k, H) :=
      hN'.comp (Computable.pair hN (Computable.pair Computable.fst Computable.snd))
    exact Primrec.nat_max.to_comp.comp₂ (Primrec.nat_add.to_comp.comp₂ hN hW) hComputable7
  intro k H a u hu r hr s β Q hf hs hT
  by_cases hSt : IsStableClass2 β Q
  · exact Or.inl fun m hm => hThreshold4 k H a u hu r hr s β Q hf hSt m (le_trans (le_max_left _ _) hm)
  by_cases hLocal : IsOscillatingClass2 β Q
  · refine Or.inr ⟨?_, fun M => ?_⟩
    · obtain ⟨m, hm1, hHalfBound, hCubeLe⟩ :=
        hSignAux2 k H a u hu r hr s β Q hf hLocal (max (baseError k H) (eventuallyDivisible k H)) (le_max_right _ _)
      exact ⟨m, hm1, le_trans hHalfBound.le (le_max_left _ _), hCubeLe⟩
    · obtain ⟨m, hm1, -, hCubeLe⟩ := hSignAux2 k H a u hu r hr s β Q hf hLocal (max M (eventuallyDivisible k H))
        (le_max_right _ _)
      exact ⟨m, le_trans (le_max_left _ _) hm1, hCubeLe⟩
  obtain ⟨h6, h7⟩ := hCount4 k H a u hu r hr s β Q hf hs hSt hLocal
  have hD : dominantMultiplicitySum β Q = 6 ∧ ¬IsCriticalClass2 7 β Q := by
    rcases hT with h | h | h | h | h
    · exact absurd h hSt
    · exact absurd h hLocal
    · omega
    · exact absurd h h7
    · exact h
  refine Or.inr ⟨?_, fun M => ?_⟩
  · obtain ⟨m, hm1, hHalfBound, hCubeLe⟩ :=
      hCubeStep2 (max (baseError k H) (eventuallyDivisible k H)) k H a u hu r hr s β Q hf hD.1 hD.2 hSt
    exact ⟨m, hm1, le_trans hHalfBound (le_max_right _ _), hCubeLe⟩
  · obtain ⟨m, hm1, -, hCubeLe⟩ := hCubeStep2 M k H a u hu r hr s β Q hf hD.1 hD.2 hSt
    exact ⟨m, hm1, hCubeLe⟩

theorem list_recurrence_sign_dichotomy {P : (s : ℕ) → (Fin s → ℂ) → (Fin s → ℂ[X]) → Prop}
    {N N' : ℕ → ℕ → ℕ} (hD : ClassDichotomyWith2 P N N') {a init : List ℤ} (hl : ValidRecurrenceListInput a init)
    (hP : AllNonemptyClassesSatisfy P a.length (forwardListRecurrenceTerm a init)) {r : ℕ}
    (hr : r < skolemResiduePeriod a.length) :
    (∀ q, N a.length (recurrenceInputMaxAbs a init) ≤ q →
        0 ≤ forwardListRecurrenceTerm a init (skolemResiduePeriod a.length * q + r)) ∨
      ((∃ q, N a.length (recurrenceInputMaxAbs a init) ≤ q ∧ q ≤ N' a.length (recurrenceInputMaxAbs a init) ∧
          forwardListRecurrenceTerm a init (skolemResiduePeriod a.length * q + r) < 0) ∧
        ∀ M, ∃ q, M ≤ q ∧ forwardListRecurrenceTerm a init (skolemResiduePeriod a.length * q + r) < 0) := by
  have hu := list_recurrence_and_height_bounds a init hl
  obtain ⟨s, β, Q, hf, -⟩ := class_form_decomposition_exists _ _ _ _ hu r hr
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · refine Or.inl fun q _ => ?_
    have h0 : (forwardListRecurrenceTerm a init (skolemResiduePeriod a.length * q + r) : ℂ) = 0 := by
      rw [hf.2.2.2 q]
      simp [exponentialPolynomialValue]
    have hAtZero : forwardListRecurrenceTerm a init (skolemResiduePeriod a.length * q + r) = 0 := by exact_mod_cast h0
    omega
  · exact hD _ _ _ _ hu r hr s β Q hf hs (hP r hr s β Q hf hs)

theorem dichotomy_implies_decision_holds : DichotomyImpliesDecision := by
  intro P ⟨N, N', hN, hN', hD⟩
  have hk : Computable fun p : List ℤ × List ℤ => p.1.length :=
    Computable.list_length.comp Computable.fst
  have hH : Computable fun p : List ℤ × List ℤ => recurrenceInputMaxAbs p.1 p.2 :=
    primrec_height_of.to_comp
  have hL : Computable fun p : List ℤ × List ℤ => skolemResiduePeriod p.1.length :=
    (computable_skolem_period_and_bounds (fun _ _ _ => 0) (fun _ _ => 0) (Computable.const 0)
      (Computable.const 0)).1.comp hk
  have hContN : Computable fun p : List ℤ × List ℤ => N p.1.length (recurrenceInputMaxAbs p.1 p.2) :=
    hN.comp hk hH
  have hNPrimeAux3 : Computable fun p : List ℤ × List ℤ => N' p.1.length (recurrenceInputMaxAbs p.1 p.2) + 1 :=
    Primrec.nat_add.to_comp.comp (hN'.comp hk hH) (Computable.const 1)
  have hCheckComputable : Computable₂ fun (p : List ℤ × List ℤ) (b : ℕ × ℕ) => checkNonnegativeInterval p b.1 b.2 :=
    primrec_check_nonnegative_interval.to_comp
  have hlo : Computable fun p : List ℤ × List ℤ =>
      skolemResiduePeriod p.1.length * N p.1.length (recurrenceInputMaxAbs p.1 p.2) :=
    Primrec.nat_mul.to_comp.comp hL hContN
  have hhi : Computable fun p : List ℤ × List ℤ =>
      skolemResiduePeriod p.1.length * (N' p.1.length (recurrenceInputMaxAbs p.1 p.2) + 1) :=
    Primrec.nat_mul.to_comp.comp hL hNPrimeAux3
  have hmax : Computable fun p : List ℤ × List ℤ => skolemResiduePeriod p.1.length *
      max (N p.1.length (recurrenceInputMaxAbs p.1 p.2)) (N' p.1.length (recurrenceInputMaxAbs p.1 p.2) + 1) :=
    Primrec.nat_mul.to_comp.comp hL (Primrec.nat_max.to_comp.comp hContN hNPrimeAux3)
  constructor
  · refine ⟨_, hCheckComputable.comp Computable.id ((Computable.const 0).pair hmax), ?_⟩
    intro a init hl hP
    dsimp only [id]
    rw [check_nonnegative_interval_iff]
    refine ⟨fun h m => ?_, fun h m _ _ => h m⟩
    have hClosed4 := fun r (hr : r < skolemResiduePeriod a.length) =>
      list_recurrence_sign_dichotomy hD hl hP hr
    set L := skolemResiduePeriod a.length
    set K := N a.length (recurrenceInputMaxAbs a init)
    set K' := N' a.length (recurrenceInputMaxAbs a init)
    have hLBound : 0 < L := Nat.factorial_pos _
    have hm : L * (m / L) + m % L = m := Nat.div_add_mod m L
    have hr : m % L < L := Nat.mod_lt m hLBound
    have hT1 : L * K ≤ L * max K (K' + 1) := Nat.mul_le_mul_left L (le_max_left _ _)
    have hUpperBound : L * (K' + 1) ≤ L * max K (K' + 1) := Nat.mul_le_mul_left L (le_max_right _ _)
    refine le_of_not_gt fun hneg => ?_
    rcases hClosed4 _ hr with h1 | ⟨⟨q, -, hq, hq'⟩, -⟩
    · by_cases hq : K ≤ m / L
      · have := h1 (m / L) hq
        rw [hm] at this
        exact absurd hneg (not_lt.2 this)
      · have hlt : m / L + 1 ≤ K := by omega
        have h3 : L * (m / L + 1) ≤ L * K := Nat.mul_le_mul_left L hlt
        rw [mul_add_one] at h3
        exact absurd hneg (not_lt.2 (h m (Nat.zero_le _) (by omega)))
    · have h3 : L * (q + 1) ≤ L * (K' + 1) := Nat.mul_le_mul_left L (by omega)
      rw [mul_add_one] at h3
      exact absurd hq' (not_lt.2 (h _ (Nat.zero_le _) (by omega)))
  · refine ⟨_, hCheckComputable.comp Computable.id (hlo.pair hhi), ?_⟩
    intro a init hl hP
    dsimp only [id]
    rw [check_nonnegative_interval_iff, Filter.eventually_atTop]
    have hClosed4 := fun r (hr : r < skolemResiduePeriod a.length) =>
      list_recurrence_sign_dichotomy hD hl hP hr
    set L := skolemResiduePeriod a.length
    set K := N a.length (recurrenceInputMaxAbs a init)
    set K' := N' a.length (recurrenceInputMaxAbs a init)
    have hLBound : 0 < L := Nat.factorial_pos _
    constructor
    · intro h
      refine ⟨L * K, fun m hmAux2 => ?_⟩
      have hm : L * (m / L) + m % L = m := Nat.div_add_mod m L
      have hr : m % L < L := Nat.mod_lt m hLBound
      have hq : K ≤ m / L := (Nat.le_div_iff_mul_le hLBound).2 (by rw [Nat.mul_comm]; exact hmAux2)
      rcases hClosed4 _ hr with h1 | ⟨⟨q, hQAux3, hq, hq'⟩, -⟩
      · have := h1 (m / L) hq
        rwa [hm] at this
      · have h3 : L * (q + 1) ≤ L * (K' + 1) := Nat.mul_le_mul_left L (by omega)
        have h4 : L * K ≤ L * q := Nat.mul_le_mul_left L hQAux3
        rw [mul_add_one] at h3
        exact absurd hq' (not_lt.2 (h _ (by omega) (by omega)))
    · rintro ⟨M0, hMBound⟩ m hm1 _
      have hm : L * (m / L) + m % L = m := Nat.div_add_mod m L
      have hr : m % L < L := Nat.mod_lt m hLBound
      have hq : K ≤ m / L := (Nat.le_div_iff_mul_le hLBound).2 (by rw [Nat.mul_comm]; exact hm1)
      rcases hClosed4 _ hr with h1 | ⟨-, h2⟩
      · have := h1 (m / L) hq
        rwa [hm] at this
      · obtain ⟨q, hqLower, hTwoLe7⟩ := h2 M0
        have h4 : q ≤ L * q := Nat.le_mul_of_pos_left q hLBound
        exact absurd hTwoLe7 (not_lt.2 (hMBound _ (by omega)))

end ArithmeticCore.Roth2.Positivity2
