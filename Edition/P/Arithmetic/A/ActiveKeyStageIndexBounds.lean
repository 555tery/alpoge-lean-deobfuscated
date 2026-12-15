/- Reading edition
Bounds total Witt slot degree using the weighted index and combines threshold estimates
with stage membership criteria to establish the active key reduction.
-/

import P.Arithmetic.F.FixedDegreeStageInterpolationFramework

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.V.PeriodRepresentation (evalSpace WittWeightBound)

namespace ActiveKeyBoundReduction

theorem weighted_sum_eq_indexWeight {p : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (b : WittMultiIndex dep) :
    ∑ l, slotDegree p b l = Finsupp.weight (fun v : CoordIndex dep => p ^ v.1.2) b := by
  simp only [slotDegree, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum]
  simp

theorem sub_mul_slot_degree_sum_le_index {p m Γ : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] (I : WittMultiIndex fun _ : κ => m + 1) :
    (Γ - 2 * m) * ∑ l, slotDegree p I l ≤ index p m Γ I := by
  rw [weighted_sum_eq_indexWeight]
  simp only [index, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  have hvLt : v.1.2 < m + 1 := v.2
  calc (Γ - 2 * m) * (I v * p ^ v.1.2) = I v * (p ^ v.1.2 * (Γ - 2 * m)) := by ring
    _ ≤ I v * (p ^ v.1.2 * (Γ - 2 * v.1.2)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))


theorem isStageIndex_of_slot_sum_le {s r : ℕ} {φ : Type} (P : Wiring s r φ) {p m W T θ g : ℕ} (hnum : P.CutParameters W T θ g)
    (I : WittMultiIndex fun _ : Fin (s + r) => m + 1) (hN : ∑ k, slotDegree p I k ≤ ((s + r - 1) * T + 3) * p ^ m) :
    P.IsStageIndex p m T P.j₁ I := by
  obtain ⟨hj1, hjs, -, -, -, -, a, ha, hG⟩ := hnum
  unfold Wiring.IsStageIndex
  by_cases h1 : ∃ k, T * p ^ m ≤ slotDegree p I k
  · exact Or.inl h1
  by_cases h2 : ∑ k : Fin (s + r) with P.j₁ ≤ k.val, slotDegree p I k + P.y P.j₁ * p ^ m < (s + r - P.j₁) * T * p ^ m
  · exact Or.inr (Or.inl h2)
  refine Or.inr (Or.inr ?_)
  push Not at h1 h2
  set q := p ^ m with hq
  set L := Finset.univ.filter fun k : Fin (s + r) => k.val < P.j₁ with hL
  set U := Finset.univ.filter fun k : Fin (s + r) => P.j₁ ≤ k.val with hU
  have hLc : L.card = P.j₁ := by rw [hL, Fin.card_filter_val_lt]; omega
  have hUEq : U = Finset.univ.filter fun k : Fin (s + r) => ¬ k.val < P.j₁ := by
    rw [hU]; simp only [not_lt]
  have hUc : U.card = s + r - P.j₁ := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (s + r))))
      (fun k : Fin (s + r) => k.val < P.j₁)
    rw [← hL, ← hUEq, hLc, Finset.card_univ, Fintype.card_fin] at this
    omega
  have hsplit : ∑ k ∈ L, slotDegree p I k + ∑ k ∈ U, slotDegree p I k = ∑ k, slotDegree p I k := by
    rw [hUEq, hL]; exact Finset.sum_filter_add_sum_filter_not _ _ _
  set X : ℤ := ∑ k ∈ L, ((T * q : ℕ) - (slotDegree p I k : ℤ)) with hDef8
  have hX : X = (P.j₁ : ℤ) * T * q - ∑ k ∈ L, (slotDegree p I k : ℤ) := by
    rw [hDef8, Finset.sum_sub_distrib, Finset.sum_const, hLc]; push_cast; ring
  have hLowerX : ((T : ℤ) - 3 - P.y P.j₁) * q ≤ X := by
    have e1 : ((∑ k ∈ L, slotDegree p I k : ℕ) : ℤ) + ((∑ k ∈ U, slotDegree p I k : ℕ) : ℤ) = ((∑ k, slotDegree p I k : ℕ) : ℤ) := by
      exact_mod_cast hsplit
    have e2 : ((s + r - P.j₁) * T * q : ℕ) ≤ ((∑ k ∈ U, slotDegree p I k + P.y P.j₁ * q : ℕ) : ℤ) := by
      exact_mod_cast h2
    have hSlotSumLe : ((∑ k, slotDegree p I k : ℕ) : ℤ) ≤ (((s + r - 1) * T + 3) * q : ℕ) := by exact_mod_cast hN
    have c1 : ((s + r - P.j₁ : ℕ) : ℤ) = (s : ℤ) + r - P.j₁ := by push_cast [show P.j₁ ≤ s + r by omega]; ring
    have c2 : ((s + r - 1 : ℕ) : ℤ) = (s : ℤ) + r - 1 := by push_cast [show 1 ≤ s + r by omega]; ring
    push_cast [c1, c2] at e1 e2 hSlotSumLe
    rw [hX]
    linarith
  have hsum : ∑ k, ((P.σ P.j₁ k : ℤ) * slotDegree p I k) =
      (T * q : ℤ) * ∑ k, (P.σ P.j₁ k : ℤ) - ∑ k, (P.σ P.j₁ k : ℤ) * ((T * q : ℕ) - (slotDegree p I k : ℤ)) := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]; push_cast; ring_nf
  have hWeightedLe : (a : ℤ) * X ≤ ∑ k, (P.σ P.j₁ k : ℤ) * ((T * q : ℕ) - (slotDegree p I k : ℤ)) := by
    have hnn : ∀ k, (0 : ℤ) ≤ (P.σ P.j₁ k : ℤ) * ((T * q : ℕ) - (slotDegree p I k : ℤ)) := fun k => by
      have := h1 k; push_cast; nlinarith
    calc (a : ℤ) * X = ∑ k ∈ L, (a : ℤ) * ((T * q : ℕ) - (slotDegree p I k : ℤ)) := by rw [hDef8, Finset.mul_sum]
      _ ≤ ∑ k ∈ L, (P.σ P.j₁ k : ℤ) * ((T * q : ℕ) - (slotDegree p I k : ℤ)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk' : k.val < P.j₁ := (Finset.mem_filter.1 hk).2
        have := h1 k
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast ha k hk') (by push_cast; linarith)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => hnn k
  have ha0 : (0 : ℤ) ≤ a := by positivity
  have hqNonneg : (0 : ℤ) ≤ q := by positivity
  have h3 : (a : ℤ) * (((T : ℤ) - 3 - P.y P.j₁) * q) ≤ a * X := mul_le_mul_of_nonneg_left hLowerX ha0
  have hG' : ((T * ∑ i, P.σ P.j₁ i + Finset.univ.sup (P.σ P.j₁) + (P.y P.j₁ + 3) * a : ℕ) : ℤ) * q ≤
      ((P.G P.j₁ + T * a : ℕ) : ℤ) * q := mul_le_mul_of_nonneg_right (by exact_mod_cast hG) hqNonneg
  zify
  push_cast at hG' hsum hWeightedLe ⊢
  rw [hsum]
  linarith

theorem slot_sum_le_of_index_lt_threshold {p m D T Γ θ' n : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] (hD : D + 1 ≤ T)
    (hΓ : Γ = stageWeightParameter m D n) (hθ : θ' ≤ stageThresholdBound m D n) (I : WittMultiIndex fun _ : κ => m + 1)
    (hI : index p m Γ I < (θ' + 1) * p ^ m) : ∑ k, slotDegree p I k ≤ ((n - 1) * T + 3) * p ^ m := by
  set E := (n - 1) * (D + 1) with hE
  have hsplit : 2 * m * (E + 3) = 2 * m * (E + 2) + 2 * m := by ring
  have hG : Γ - 2 * m = 2 * m * (E + 2) + 2 := by
    rw [hΓ, stageWeightParameter, ← hE, hsplit]; omega
  have hlast : θ' + 1 ≤ (E + 3) * (Γ - 2 * m) := by
    have h0 : θ' + 1 ≤ Γ * (E + 1) + 1 := by
      have : stageThresholdBound m D n = Γ * (E + 1) := by rw [stageThresholdBound, hΓ]
      omega
    have hGammaEq : Γ = 2 * m * (E + 3) + 2 := by rw [hΓ, stageWeightParameter]
    rw [hG]
    refine h0.trans ?_
    rw [hGammaEq]
    nlinarith
  have h1 := sub_mul_slot_degree_sum_le_index (p := p) (Γ := Γ) I
  have h2 : (Γ - 2 * m) * ∑ k, slotDegree p I k < (Γ - 2 * m) * ((E + 3) * p ^ m) := by
    calc (Γ - 2 * m) * ∑ k, slotDegree p I k < (θ' + 1) * p ^ m := lt_of_le_of_lt h1 hI
      _ ≤ (E + 3) * (Γ - 2 * m) * p ^ m := Nat.mul_le_mul_right _ hlast
      _ = (Γ - 2 * m) * ((E + 3) * p ^ m) := by ring
  have h3 := (Nat.lt_of_mul_lt_mul_left h2).le
  refine h3.trans (Nat.mul_le_mul_right _ ?_)
  have : E ≤ (n - 1) * T := Nat.mul_le_mul_left _ hD
  omega

theorem cube_mul_succ_le_fifth_power {g k θ' : ℕ} (hk : θ' ≤ k) : (g + 2) ^ 3 * (θ' + 1) ≤ (g + k + 2) ^ 5 := by
  have h1 : (g + 2) ^ 3 ≤ (g + k + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h2 : θ' + 1 ≤ (g + k + 2) ^ 2 := le_trans (by omega : θ' + 1 ≤ g + k + 2) (Nat.le_self_pow (by norm_num) _)
  calc (g + 2) ^ 3 * (θ' + 1) ≤ (g + k + 2) ^ 3 * (g + k + 2) ^ 2 := Nat.mul_le_mul h1 h2
    _ = (g + k + 2) ^ 5 := by rw [← pow_add]

end ActiveKeyBoundReduction

open ActiveKeyBoundReduction in
theorem active_key_bound_reduction : ActiveKeyBoundReduction := by
  intro hSL hL2 hInO hDomainAux hFI p _ m D W T θ B e t g Γ θ' k K S η _ _ _ _ s r φ P ρ Q z w 𝔅 hC hΓ hθ hk hVanish I hI
  have hjs : P.j₁ ≤ s := hC.shapeSpec.2.1
  obtain ⟨M, -, hcSpec, hMSpec⟩ := hFI p m D W T θ B e t g K S η s r φ P ρ Q z w ⟨P.j₁, by omega⟩ hC
  have hStageInv : P.auxiliary z P.j₁ * M = 1 := hcSpec
  have hGammaGe : 2 * m + 1 ≤ Γ := by
    have : 2 * m ≤ 2 * m * ((s + r - 1) * (D + 1) + 3) := Nat.le_mul_of_pos_right _ (by omega)
    rw [hΓ, stageWeightParameter]; omega
  obtain ⟨towerBound, hPowerBound, hEval⟩ := hL2 p m Γ K (Fin (s + r)) (Fin s ⊕ Fin r) (by omega)
  have hShiftCoeff : (shift p m z.x Q).coeff I = (segmentPoint p m z.x (P.auxiliary z P.j₁ * M) Q).coeff I := by
    rw [hStageInv, hInO]
  rw [hShiftCoeff, (hEval S M I).1 _ z.x (P.auxiliary z P.j₁) Q]
  refine Submodule.sum_mem _ fun I' _ => ?_
  by_cases h0 : towerBound I' I = 0
  · simp [h0]
  obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 h0)
  obtain ⟨-, -, hind⟩ := hPowerBound I' I b hb
  have hI' : index p m Γ I' < (θ' + 1) * p ^ m := by omega
  have hmem : (segmentPoint p m z.x (P.auxiliary z P.j₁) Q).coeff I' ∈ 𝔅 :=
    hVanish ⟨I', hI', isStageIndex_of_slot_sum_le P hC.shapeSpec I' (slot_sum_le_of_index_lt_threshold hC.degree_lt hΓ hθ I' hI'), rfl⟩
  have hSlotSumLe2 : ∑ l, slotDegree p I l ≤ (θ' + 1) * p ^ m := by
    have := sub_mul_slot_degree_sum_le_index (p := p) (Γ := Γ) I
    have h1 : 1 ≤ Γ - 2 * m := by omega
    nlinarith
  have hd : towerBound I' I ∈ weightAtMost p _ K 1 ((θ' + 1 : ℕ) : ℝ) := by
    refine hDomainAux p m K (Fin (s + r) × (Fin s ⊕ Fin r)) (towerBound I' I) (θ' + 1) fun b' hb' => ?_
    obtain ⟨-, hSlotBound, -⟩ := hPowerBound I' I b' hb'
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simpa only [hSlotBound] using hSlotSumLe2
  have hJ1 : ev K _ (fun q : Fin (s + r) × (Fin s ⊕ Fin r) => M q.1 q.2) (towerBound I' I) ∈
      evalSpace p K (m + 1) (fun q : Fin (s + r) × (Fin s ⊕ Fin r) => M q.1 q.2) ((θ' + 1 : ℕ) : ℝ) :=
    Submodule.mem_map_of_mem hd
  have hJ2 := (hSL p K (m + 1) η S w).2.2.2.2.2.2.2 _ (fun q : Fin (s + r) × (Fin s ⊕ Fin r) => M q.1 q.2)
    ((g + 2) ^ 3) ((θ' + 1 : ℕ) : ℝ) (fun q => hMSpec q.1 q.2) hJ1
  have hle : (((g + 2) ^ 3 : ℕ) : ℝ) * ((θ' + 1 : ℕ) : ℝ) ≤ (((g + k + 2) ^ 5 : ℕ) : ℝ) := by
    rw [← Nat.cast_mul]; exact_mod_cast cube_mul_succ_le_fifth_power (by omega)
  exact Submodule.mul_mem_mul hmem ((hSL p K (m + 1) η S w).1 hle hJ2)

end ArithmeticCore.FixedDegree2
