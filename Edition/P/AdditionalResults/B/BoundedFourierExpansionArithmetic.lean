/- Reading edition
Proves that bounded Fourier expansions persist under multiplication by roots of unity,
negation, finite sums, products, powers and determinants with explicit exponent bounds.
-/

import P.AdditionalResults.F.FourierExpansionAlgebraAndAnalyticity
import P.AdditionalResults.R.RootOfUnitySumCoefficientBounds

namespace HeightConstants

variable {σ : Type} [Fintype σ] {H : Set (σ → ℂ)} {A B : ℕ} {F G : (σ → ℂ) → ℂ} {z : ℂ}

theorem HasBoundedFourierExpansion.mono (h : HasBoundedFourierExpansion H A F) (hAB : A ≤ B) : HasBoundedFourierExpansion H B F := by
  obtain ⟨a, ha, hc⟩ := h
  exact ⟨a, ha, fun d => (hc d).mono (Nat.pow_le_pow_right (by omega) hAB)⟩

theorem HasBoundedFourierExpansion.congr (h : HasBoundedFourierExpansion H A F) (hFG : ∀ ξ ∈ H, F ξ = G ξ) : HasBoundedFourierExpansion H A G := by
  obtain ⟨a, ha, hc⟩ := h
  exact ⟨a, fun ξ hξ => hFG ξ hξ ▸ ha ξ hξ, hc⟩

theorem HasBoundedFourierExpansion.const (h : IsOfFinOrder z) : HasBoundedFourierExpansion H 0 fun _ => z := by
  classical
  refine ⟨MvPowerSeries.C z, HasFourierExpansion.const z, fun d => ?_⟩
  rw [pow_zero, MvPowerSeries.coeff_C]
  split_ifs
  · exact IsSumOfRootsOfUnity.of_finite_order h
  · exact IsSumOfRootsOfUnity.zero11

theorem HasBoundedFourierExpansion.root_of_unity_mul (hz : IsOfFinOrder z) (h : HasBoundedFourierExpansion H A F) : HasBoundedFourierExpansion H A fun ξ => z * F ξ := by
  obtain ⟨a, ha, hc⟩ := h
  refine ⟨MvPowerSeries.C z * a, (HasFourierExpansion.const z).mul ha, fun d => ?_⟩
  rw [MvPowerSeries.coeff_C_mul]
  simpa only [one_mul] using (IsSumOfRootsOfUnity.of_finite_order hz).mul (hc d)

theorem HasBoundedFourierExpansion.neg2 (h : HasBoundedFourierExpansion H A F) : HasBoundedFourierExpansion H A fun ξ => -F ξ := by
  have hz : IsOfFinOrder (-1 : ℂ) := isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, neg_one_sq⟩
  exact (h.root_of_unity_mul hz).congr fun ξ _ => neg_one_mul (F ξ)

theorem HasBoundedFourierExpansion.mul (hF : HasBoundedFourierExpansion H A F) (hG : HasBoundedFourierExpansion H B G) :
    HasBoundedFourierExpansion H (A + B + Fintype.card σ) fun ξ => F ξ * G ξ := by
  obtain ⟨a, ha, hca⟩ := hF
  obtain ⟨b, hb, hcb⟩ := hG
  exact ⟨a * b, ha.mul hb, coeff_mul_root_sum_bound hca hcb⟩

private theorem exists_sum_expansion_coeff_bound {ι : Type} {s : Finset ι} {F : ι → (σ → ℂ) → ℂ}
    (h : ∀ i ∈ s, HasBoundedFourierExpansion H A (F i)) :
    ∃ a, HasFourierExpansion H a (fun ξ => ∑ i ∈ s, F i ξ) ∧
      ∀ d, IsSumOfRootsOfUnity (s.card * (d.degree + 2) ^ A) (MvPowerSeries.coeff d a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨MvPowerSeries.C 0, by simpa using HasFourierExpansion.const (H := H) 0, fun d => ?_⟩
    simpa using IsSumOfRootsOfUnity.zero11
  | insert i s hi ih =>
    obtain ⟨a, ha, hca⟩ := h i (Finset.mem_insert_self i s)
    obtain ⟨b, hb, hcb⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    refine ⟨a + b, by simpa only [Finset.sum_insert hi] using ha.add hb, fun d => ?_⟩
    rw [map_add, Finset.card_insert_of_notMem hi, add_mul, one_mul, add_comm]
    exact (hca d).add (hcb d)

theorem HasBoundedFourierExpansion.sum2 {ι : Type} {s : Finset ι} {F : ι → (σ → ℂ) → ℂ} (h : ∀ i ∈ s, HasBoundedFourierExpansion H A (F i)) :
    HasBoundedFourierExpansion H (A + s.card) fun ξ => ∑ i ∈ s, F i ξ := by
  obtain ⟨a, ha, hc⟩ := exists_sum_expansion_coeff_bound h
  refine ⟨a, ha, fun d => (hc d).mono ?_⟩
  rw [pow_add, mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.lt_pow_self (by omega)).le

theorem HasBoundedFourierExpansion.abelianProd {ι : Type} {s : Finset ι} {F : ι → (σ → ℂ) → ℂ} (h : ∀ i ∈ s, HasBoundedFourierExpansion H A (F i)) :
    HasBoundedFourierExpansion H (s.card * (A + Fintype.card σ)) fun ξ => ∏ i ∈ s, F i ξ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HasBoundedFourierExpansion.const (H := H) (IsOfFinOrder.one (G := ℂ))
  | insert i s hi ih =>
    have hm := (h i (Finset.mem_insert_self i s)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
    refine (hm.mono (le_of_eq ?_)).congr fun ξ _ => by rw [Finset.prod_insert hi]
    rw [Finset.card_insert_of_notMem hi]
    ring

theorem HasBoundedFourierExpansion.pow (h : HasBoundedFourierExpansion H A F) (k : ℕ) :
    HasBoundedFourierExpansion H (k * (A + Fintype.card σ)) fun ξ => F ξ ^ k := by
  simpa using HasBoundedFourierExpansion.abelianProd (s := Finset.range k) (F := fun _ => F) fun _ _ => h

theorem HasBoundedFourierExpansion.det {ι : Type} [Fintype ι] [DecidableEq ι] {F : (σ → ℂ) → Matrix ι ι ℂ}
    (h : ∀ i j, HasBoundedFourierExpansion H A fun ξ => F ξ i j) :
    HasBoundedFourierExpansion H (Fintype.card ι * (A + Fintype.card σ) + (Fintype.card ι).factorial) fun ξ => (F ξ).det := by
  have hPermCondition : ∀ p ∈ (Finset.univ : Finset (Equiv.Perm ι)),
      HasBoundedFourierExpansion H (Fintype.card ι * (A + Fintype.card σ)) fun ξ => Equiv.Perm.sign p • ∏ i, F ξ (p i) i := by
    intro p _
    have hp := HasBoundedFourierExpansion.abelianProd (s := Finset.univ) (F := fun i ξ => F ξ (p i) i) fun i _ => h (p i) i
    rw [Finset.card_univ] at hp
    rcases Int.units_eq_one_or (Equiv.Perm.sign p) with e | e
    · exact hp.congr fun ξ _ => by rw [e, one_smul]
    · exact hp.neg2.congr fun ξ _ => by rw [e, Units.neg_smul, one_smul]
  have hs := HasBoundedFourierExpansion.sum2 hPermCondition
  rw [Finset.card_univ, Fintype.card_perm] at hs
  exact hs.congr fun ξ _ => (Matrix.det_apply (F ξ)).symm

end HeightConstants
