/- Reading edition
Uses filtrations to identify the leading exponent and second slot degree after chart
substitution, bound logarithmic weight and establish the chart order condition for e = 1.
-/

import P.AuxiliaryPolynomials.W.WittPolynomialCertificateChainPart2

open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials

namespace ArithmeticCore.AuxiliaryPolynomials

variable {p : ℕ} {K : Type} [Field K] {m : ℕ}

private theorem weight_int_mul_nat {σ : Type} (s : ℤ) (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => s * (w v : ℤ)) a = s * Finsupp.weight w a := by
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_left_comm]

private theorem weight_lead_indicator_eq (b : WittMultiIndex (constantDepth 2 (m + 1))) :
    Finsupp.weight (fun v : CoordIndex (constantDepth 2 (m + 1)) => if v.1 = (0, 0) then 1 else 0) b =
      b ⟨(0, 0), Nat.succ_pos m⟩ := by
  rw [Finsupp.weight_apply, Finsupp.sum, Finset.sum_eq_single ⟨(0, 0), Nat.succ_pos m⟩]
  · simp
  · intro v _ hNe
    rw [ite_eq_right_iff.2 fun h => absurd (Subtype.ext h) hNe]
    simp
  · intro h
    simp [Finsupp.notMem_support_iff.1 h]

private theorem eval_monomial_support_weight_le2 {u ω : CoordIndex (constantDepth 2 (m + 1)) → ℤ}
    {z : CoordinateFamily p (Fin 2) (CoordPolynomial K (constantDepth 2 (m + 1)))}
    (hz : ∀ v : CoordIndex (constantDepth 2 (m + 1)), (z v.1.1).coeff v.1.2 ∈ (WittAuxiliary.weightFiltration2 K u).F (ω v))
    (a : WittMultiIndex (constantDepth 2 (m + 1))) :
    ∀ b ∈ (ev K _ z (monomial a 1)).support, Finsupp.weight u b ≤ Finsupp.weight ω a := by
  refine WittAuxiliary.mem_weightFiltration_iff.1 (WittAuxiliary.Filtration2.aeval_mem_of_homogeneous _ (fun r => ?_) ω _ _ _ (fun v _ => hz v) fun b hb => ?_)
  · rw [algebraMap_eq]; exact WittAuxiliary.C_mem_weightFiltration u r
  · rw [Finset.mem_singleton.1 (support_monomial_subset hb)]

private theorem wittVar_zero_coeff_zero :
    (wittVariables p (constantDepth 2 (m + 1)) K 0).coeff 0 = (X ⟨(0, 0), Nat.succ_pos m⟩ : CoordPolynomial K (constantDepth 2 (m + 1))) := by
  simp [wittVariables]

private theorem oneUnit_zero_coeff_mem_filtration {u : CoordIndex (constantDepth 2 (m + 1)) → ℤ} {c : ℕ → ℤ} (h₀ : 0 ≤ c 0)
    (h : ∀ j (hj : j < m + 1), 0 < j → u ⟨(0, j), hj⟩ ≤ c j) (j : ℕ) :
    (WittAuxiliary.oneUnitWitt p (wittVariables p (constantDepth 2 (m + 1)) K 0).coeff).coeff j ∈ (WittAuxiliary.weightFiltration2 K u).F (c j) := by
  simp only [WittAuxiliary.oneUnitWitt, wittVariables, WittVector.coeff_mk]
  split_ifs with h₁ h₂
  · subst h₁; exact WittAuxiliary.weightFiltration_monotone u h₀ (WittAuxiliary.weightFiltration2 K u).one
  · exact WittAuxiliary.weightFiltration_monotone u (h j h₂ (Nat.pos_of_ne_zero h₁)) (WittAuxiliary.X_mem_weightFiltration u _)
  · exact zero_mem _

private theorem coeff_mem_filtration {u : CoordIndex (constantDepth 2 (m + 1)) → ℤ} {c : ℕ → ℤ}
    (h : ∀ j (hj : j < m + 1), u ⟨(1, j), hj⟩ ≤ c j) (j : ℕ) :
    (wittVariables p (constantDepth 2 (m + 1)) K 1).coeff j ∈ (WittAuxiliary.weightFiltration2 K u).F (c j) := by
  simp only [wittVariables, WittVector.coeff_mk]
  split_ifs with h₁
  · exact WittAuxiliary.weightFiltration_monotone u (h j h₁) (WittAuxiliary.X_mem_weightFiltration u _)
  · exact zero_mem _

private theorem weight_le_of_mem_support3 [Fact p.Prime] (e : ℕ) {u ω : CoordIndex (constantDepth 2 (m + 1)) → ℤ}
    (h₀ : ∀ j (hj : j < m + 1),
      (WittVector.teichmuller p (X ⟨(0, 0), Nat.succ_pos m⟩ : CoordPolynomial K (constantDepth 2 (m + 1))) *
        WittAuxiliary.oneUnitWitt p (wittVariables p (constantDepth 2 (m + 1)) K 0).coeff ^ e).coeff j ∈
        (WittAuxiliary.weightFiltration2 K u).F (ω ⟨(0, j), hj⟩))
    (h₁ : ∀ j (hj : j < m + 1),
      (wittVariables p (constantDepth 2 (m + 1)) K 1).coeff j ∈ (WittAuxiliary.weightFiltration2 K u).F (ω ⟨(1, j), hj⟩))
    (a : WittMultiIndex (constantDepth 2 (m + 1))) :
    ∀ b ∈ (chart2 p K m e (monomial a 1)).support, Finsupp.weight u b ≤ Finsupp.weight ω a := by
  rw [chart2, wittVar_zero_coeff_zero]
  refine eval_monomial_support_weight_le2 (fun v => ?_) a
  obtain ⟨⟨l, j⟩, hj⟩ := v
  fin_cases l
  · exact h₀ j hj
  · exact h₁ j hj

private theorem support_coeff_zero_bound [Fact p.Prime] [CharP K p] (s : ℤ) (e : ℕ)
    (a : WittMultiIndex (constantDepth 2 (m + 1))) :
    ∀ b ∈ (chart2 p K m e (monomial a 1)).support,
      s * b ⟨(0, 0), Nat.succ_pos m⟩ ≤ s * slotDegree p a 0 := by
  intro b hb
  let u : CoordIndex (constantDepth 2 (m + 1)) → ℤ := fun v => s * ((if v.1 = (0, 0) then 1 else 0 : ℕ) : ℤ)
  have hW : WittAuxiliary.HasWittDegreeBound (WittAuxiliary.weightFiltration2 K u) 0 m (WittAuxiliary.oneUnitWitt p (wittVariables p (constantDepth 2 (m + 1)) K 0).coeff) :=
    fun j _ =>
      oneUnit_zero_coeff_mem_filtration (m := m) (c := fun j => 0 * (p : ℤ) ^ j) (by simp)
        (fun j hj hPos => by simp [u, hPos.ne']) j
  have hz := (WittAuxiliary.HasWittDegreeBound.teichmuller2 (m := m) (p := p)
    (WittAuxiliary.X_mem_weightFiltration (R := K) u ⟨(0, 0), Nat.succ_pos m⟩)).mul
    (hW.pow e)
  have := weight_le_of_mem_support3 (u := u)
    (ω := fun v => s * ((if v.1.1 = 0 then p ^ v.1.2 else 0 : ℕ) : ℤ)) e
    (fun j hj => by simpa [u] using hz j (Nat.lt_succ_iff.mp hj))
    (fun j hj => by
      simpa [u] using
        coeff_mem_filtration (m := m) (u := u) (c := fun _ => 0) (fun j hj => by simp [u]) j)
    a b hb
  rwa [weight_int_mul_nat, weight_int_mul_nat, weight_lead_indicator_eq] at this

private theorem scaled_second_slot_degree_le2 [Fact p.Prime] [CharP K p] (s : ℤ) (e : ℕ)
    (a : WittMultiIndex (constantDepth 2 (m + 1))) :
    ∀ b ∈ (chart2 p K m e (monomial a 1)).support, s * slotDegree p b 1 ≤ s * slotDegree p a 1 := by
  intro b hb
  let u : CoordIndex (constantDepth 2 (m + 1)) → ℤ := fun v => s * ((if v.1.1 = 1 then p ^ v.1.2 else 0 : ℕ) : ℤ)
  have hW : WittAuxiliary.HasWittDegreeBound (WittAuxiliary.weightFiltration2 K u) 0 m (WittAuxiliary.oneUnitWitt p (wittVariables p (constantDepth 2 (m + 1)) K 0).coeff) :=
    fun j _ =>
      oneUnit_zero_coeff_mem_filtration (m := m) (c := fun j => 0 * (p : ℤ) ^ j) (by simp)
        (fun j hj _ => by simp [u]) j
  have hz := (WittAuxiliary.HasWittDegreeBound.teichmuller2 (m := m) (p := p)
    (WittAuxiliary.X_mem_weightFiltration (R := K) u ⟨(0, 0), Nat.succ_pos m⟩)).mul
    (hW.pow e)
  have := weight_le_of_mem_support3 (u := u) (ω := u) e
    (fun j hj => by simpa [u] using hz j (Nat.lt_succ_iff.mp hj))
    (fun j hj => by
      simpa [u] using coeff_mem_filtration (m := m) (u := u) (c := fun j => s * (p : ℤ) ^ j)
        (fun j hj => by simp [u]) j) a b hb
  rwa [weight_int_mul_nat, weight_int_mul_nat] at this

private theorem chart_one_first_slot_degree_le_twice2 [Fact p.Prime] [CharP K p] (a : WittMultiIndex (constantDepth 2 (m + 1))) :
    ∀ b ∈ (chart2 p K m 1 (monomial a 1)).support, slotDegree p b 0 ≤ 2 * slotDegree p a 0 := by
  intro b hb
  let u : CoordIndex (constantDepth 2 (m + 1)) → ℤ := fun v => 1 * ((if v.1.1 = 0 then p ^ v.1.2 else 0 : ℕ) : ℤ)
  have hW : WittAuxiliary.HasWittDegreeBound (WittAuxiliary.weightFiltration2 K u) 1 m (WittAuxiliary.oneUnitWitt p (wittVariables p (constantDepth 2 (m + 1)) K 0).coeff) :=
    fun j _ =>
      oneUnit_zero_coeff_mem_filtration (m := m) (c := fun j => 1 * (p : ℤ) ^ j) (by simp)
        (fun j hj _ => by simp [u]) j
  have hz := (WittAuxiliary.HasWittDegreeBound.teichmuller2 (m := m) (p := p)
    (WittAuxiliary.X_mem_weightFiltration (R := K) u ⟨(0, 0), Nat.succ_pos m⟩)).mul
    (hW.pow 1)
  have := weight_le_of_mem_support3 (u := u)
    (ω := fun v => 2 * ((if v.1.1 = 0 then p ^ v.1.2 else 0 : ℕ) : ℤ)) 1
    (fun j hj => by
      convert hz j (Nat.lt_succ_iff.mp hj) using 2
      simp [u])
    (fun j hj => by
      simpa [u] using
        coeff_mem_filtration (m := m) (u := u) (c := fun _ => 0) (fun j hj => by simp [u]) j)
    a b hb
  rw [weight_int_mul_nat, weight_int_mul_nat, one_mul] at this
  unfold slotDegree
  exact_mod_cast this

private theorem chart_support_log_weight_le [Fact p.Prime] [CharP K p] (e : ℕ) (a : WittMultiIndex (constantDepth 2 (m + 1))) :
    ∀ b ∈ (chart2 p K m e (monomial a 1)).support, levelWeightedDegree p m b ≤ levelWeightedDegree p m a := by
  intro b hb
  let u : CoordIndex (constantDepth 2 (m + 1)) → ℤ := fun v => ((v.1.2 * p ^ v.1.2 : ℕ) : ℤ)
  have hm := WittAuxiliary.weightFiltration_monotone (R := K) u
  have hW : WittAuxiliary.WittFilteredShifted (WittAuxiliary.weightFiltration2 K u) 0 m (WittAuxiliary.oneUnitWitt p (wittVariables p (constantDepth 2 (m + 1)) K 0).coeff) :=
    fun j _ =>
      oneUnit_zero_coeff_mem_filtration (m := m) (c := fun j => (0 + j) * (p : ℤ) ^ j) (by simp)
        (fun j hj _ => by simp [u]) j
  have hT : WittAuxiliary.WittFilteredShifted (WittAuxiliary.weightFiltration2 K u) 0 m
      (WittVector.teichmuller p (X ⟨(0, 0), Nat.succ_pos m⟩ : CoordPolynomial K (constantDepth 2 (m + 1)))) :=
    WittAuxiliary.HasWittDegreeBound.toR hm
      (WittAuxiliary.HasWittDegreeBound.teichmuller2 (by simpa [u] using WittAuxiliary.X_mem_weightFiltration (R := K) u ⟨(0, 0), Nat.succ_pos m⟩))
  have hz := WittAuxiliary.WittFilteredShifted.mul hm hT (WittAuxiliary.WittFilteredShifted.pow hm hW e)
  have := weight_le_of_mem_support3 (u := u) (ω := u) e
    (fun j hj => by simpa [u] using hz j (Nat.lt_succ_iff.mp hj))
    (fun j hj => coeff_mem_filtration (m := m) (u := u) (c := fun j => ((j * p ^ j : ℕ) : ℤ))
      (fun j hj => le_rfl) j) a b hb
  rw [WittAuxiliary.weight_nat_cast, WittAuxiliary.weight_nat_cast] at this
  exact_mod_cast this

theorem substitutionSupport : ChartSubstitutionWeightBounds := by
  intro p _ K _ _ m e a
  refine ⟨fun b hb => ⟨?_, ?_, chart_support_log_weight_le e a b hb⟩, fun b hb => ?_⟩
  · have h₁ := support_coeff_zero_bound 1 e a b hb
    have h₂ := support_coeff_zero_bound (-1) e a b hb
    omega
  · have h₁ := scaled_second_slot_degree_le2 1 e a b hb
    have h₂ := scaled_second_slot_degree_le2 (-1) e a b hb
    omega
  · have h₁ := support_coeff_zero_bound 1 1 a b hb
    have h₂ := support_coeff_zero_bound (-1) 1 a b hb
    have h₃ := chart_one_first_slot_degree_le_twice2 a b hb
    omega

end ArithmeticCore.AuxiliaryPolynomials
