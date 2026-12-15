/- Reading edition
Defines scaled weight functions and balanced, degree-at-least-two, and height-comparison
predicates on Witt monomial exponents, proving their additivity and key lower bounds
involving powers of p.
-/

module
public import P.CoordinateModels.W.WittDualWeightsAndLiftConditions
public import P.CoordinateModels.G.GradedFamilyProductBounds

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials.GradedFamilies

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem prime_cast_pos : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos

theorem one_lt_prime_cast2 : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt

omit [Fact p.Prime] [DecidableEq ι] in
theorem weight_eq_sum_fintype (w : CoordIndex dep → ℝ) (s : WittMultiIndex dep) : Finsupp.weight w s = ∑ β, s β * w β := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem scaledWeight_add (ω : ι → ℝ) (s s' : WittMultiIndex dep) : dualIndexWeight p ω (s + s') =
    dualIndexWeight p ω s + dualIndexWeight p ω s' := map_add _ _ _

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem affineHeight_add (s s' : WittMultiIndex dep) : affineHeight2 p (s + s') = affineHeight2 p s + affineHeight2 p s' := map_add _ _ _

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem scaledWeight_single (ω : ι → ℝ) (β : CoordIndex dep) (e : ℕ) :
    dualIndexWeight p ω (Finsupp.single β e) = e * (ω β.1.1 / (p : ℝ) ^ β.1.2) := by
  simp [dualIndexWeight, Finsupp.weight_single]

omit [Fact p.Prime] [Fintype ι] in
theorem indicatorWeight_singleton (l l' : ι) : indicatorWeight2 {l} l' = if l' = l then 1 else 0 := by simp [indicatorWeight2]

omit [Fact p.Prime] [Fintype ι] in
theorem indicatorWeight_nonneg (l l' : ι) : 0 ≤ indicatorWeight2 {l} l' := by
  rw [indicatorWeight_singleton]
  split_ifs <;> norm_num

theorem inv_pow_le_scaledWeight_of_ne {s : WittMultiIndex dep} {β : CoordIndex dep} (h : s β ≠ 0) : 1 / (p :
    ℝ) ^ β.1.2 ≤ dualIndexWeight p (indicatorWeight2 {β.1.1}) s := by
  have hp := prime_cast_pos (p := p)
  rw [dualIndexWeight, weight_eq_sum_fintype]
  refine le_trans ?_ (Finset.single_le_sum (f := fun γ : CoordIndex dep => s γ * (indicatorWeight2 {β.1.1} γ.1.1 / (p : ℝ) ^ γ.1.2))
    (fun γ _ => mul_nonneg (Nat.cast_nonneg _) (div_nonneg (indicatorWeight_nonneg _ _) (by positivity))) (Finset.mem_univ β))
  rw [indicatorWeight_singleton, ite_eq_left rfl]
  exact le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.2 (Nat.pos_of_ne_zero h))

variable (p) in
def HasUniformWeights (u : ι → ℕ) (s : WittMultiIndex dep) : Prop := ∀ l, dualIndexWeight p (indicatorWeight2 {l}) s =
    (u l : ℝ) * p / (p : ℝ) ^ dep l

variable (p) in
def BalancedDegTwo (u : ι → ℕ) (s : WittMultiIndex dep) : Prop := HasUniformWeights p u s ∧ 2 ≤ s.degree

omit [Fact p.Prime] [Fintype ι] in
theorem balanced_additive : IsAdditiveRelation (HasUniformWeights p (dep := dep)) where
  zero l := by simp [dualIndexWeight]
  add u u' s s' h h' l := by
    rw [scaledWeight_add, h l, h' l, Pi.add_apply, Nat.cast_add]
    ring

omit [Fintype ι] in
theorem HasUniformWeights.one_le_degree {u : ι → ℕ} {s : WittMultiIndex dep} (h : HasUniformWeights p u s) (hu :
    u ≠ 0) : 1 ≤ s.degree := by
  have hp := prime_cast_pos (p := p)
  obtain ⟨l, hl⟩ := Function.ne_iff.1 hu
  rw [Nat.one_le_iff_ne_zero, Ne, Finsupp.degree_eq_zero_iff]
  rintro rfl
  have h1 : (0 : ℝ) < (u l : ℝ) * p / (p : ℝ) ^ dep l := by
    have : (0 : ℝ) < u l := Nat.cast_pos.2 (Nat.pos_of_ne_zero hl)
    positivity
  rw [← h l] at h1
  simp [dualIndexWeight] at h1

omit [Fintype ι] in
theorem balanced_add_degTwo (u u' : ι → ℕ) (s s' : WittMultiIndex dep) (hu : u ≠ 0) (hu' : u' ≠ 0) (h :
    HasUniformWeights p u s) (h' : HasUniformWeights p u' s') :
    BalancedDegTwo p (u + u') (s + s') :=
  ⟨balanced_additive.add _ _ _ _ h h', by
    rw [map_add]
    exact add_le_add (h.one_le_degree hu) (h'.one_le_degree hu')⟩

omit [Fintype ι] in
theorem balanced_single_pow (β : CoordIndex dep) {k : ℕ} (hk : k ≤ β.1.2) :
    HasUniformWeights p (Pi.single β.1.1 (p ^ (dep β.1.1 - 1 - k))) (Finsupp.single β (p ^ (β.1.2 - k))) := by
  have hp := prime_cast_pos (p := p)
  intro l
  rw [scaledWeight_single, indicatorWeight_singleton]
  split_ifs with h
  · subst h
    obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le hk
    obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_lt β.2
    have e1 : β.1.2 - k = a := by omega
    have e2 : dep β.1.1 - 1 - k = a + b := by omega
    rw [Pi.single_eq_same, e1, e2, hb, ha]
    push_cast
    field_simp
    ring
  · rw [Pi.single_eq_of_ne' h]
    simp

variable (p) in
def SameWeightHeightLe (a s : WittMultiIndex dep) : Prop := (∀ l, dualIndexWeight p (indicatorWeight2 {l}) s =
    dualIndexWeight p (indicatorWeight2 {l}) a) ∧ affineHeight2 p a ≤ affineHeight2 p s

variable (p) in
def SameWeightHeightLt (a s : WittMultiIndex dep) : Prop := (∀ l, dualIndexWeight p (indicatorWeight2 {l}) s =
    dualIndexWeight p (indicatorWeight2 {l}) a) ∧ affineHeight2 p a < affineHeight2 p s

omit [Fact p.Prime] [Fintype ι] in
theorem sameWeightHeightLe_additive : IsAdditiveRelation (SameWeightHeightLe p (dep := dep)) where
  zero := ⟨fun _ => rfl, le_rfl⟩
  add a b s s' h h' := ⟨fun l => by rw [scaledWeight_add, scaledWeight_add, h.1, h'.1], by
    rw [affineHeight_add, affineHeight_add]
    exact add_le_add h.2 h'.2⟩

omit [Fact p.Prime] [Fintype ι] in
theorem heightLt_add_heightLe (a b s s' : WittMultiIndex dep) (h : SameWeightHeightLt p a s) (h' :
    SameWeightHeightLe p b s') : SameWeightHeightLt p (a + b) (s + s') :=
  ⟨fun l => by rw [scaledWeight_add, scaledWeight_add, h.1, h'.1], by
    rw [affineHeight_add, affineHeight_add]
    exact add_lt_add_of_lt_of_le h.2 h'.2⟩

theorem BalancedDegTwo.to_heightLt_single {β : CoordIndex dep} {s : WittMultiIndex dep} (h : BalancedDegTwo p
    (Pi.single β.1.1 (p ^ (dep β.1.1 - 1 - β.1.2))) s) :
    SameWeightHeightLt p (Finsupp.single β 1) s := by
  have hp := prime_cast_pos (p := p)
  have hSingletonWeightEq : ∀ l, dualIndexWeight p (indicatorWeight2 {l}) s = dualIndexWeight p (indicatorWeight2 {l})
      (Finsupp.single β 1) := fun l => by
    have := balanced_single_pow (p := p) β le_rfl l
    rw [Nat.sub_self, pow_zero] at this
    rw [h.1 l, this]
  have hβ : dualIndexWeight p (indicatorWeight2 {β.1.1}) s = 1 / (p : ℝ) ^ β.1.2 := by
    rw [hSingletonWeightEq, scaledWeight_single, indicatorWeight_singleton, ite_eq_left rfl, Nat.cast_one, one_mul]
  have hSupportIndex : ∀ γ, s γ ≠ 0 → γ.1.1 = β.1.1 ∧ β.1.2 ≤ γ.1.2 := fun γ hγ => by
    have h1 := inv_pow_le_scaledWeight_of_ne (p := p) hγ
    have hl : γ.1.1 = β.1.1 := by
      by_contra hNonzero
      rw [hSingletonWeightEq, scaledWeight_single, indicatorWeight_singleton, ite_eq_right (Ne.symm hNonzero), zero_div, mul_zero] at h1
      exact absurd h1 (not_le.2 (by positivity))
    rw [hl, hβ, one_div_le_one_div (by positivity) (by positivity), pow_le_pow_iff_right₀ one_lt_prime_cast2] at h1
    exact ⟨hl, h1⟩
  obtain ⟨γ, hγ, hlt⟩ : ∃ γ, s γ ≠ 0 ∧ β.1.2 < γ.1.2 := by
    by_contra hn
    have hs : s = Finsupp.single β (s β) := by
      ext γ
      by_cases e : γ = β
      · simp [e]
      · rw [Finsupp.single_eq_of_ne e]
        by_contra hγ
        exact e (Subtype.ext (Prod.ext (hSupportIndex γ hγ).1 (le_antisymm (not_lt.1 fun hlt => hn ⟨γ, hγ, hlt⟩)
          (hSupportIndex γ hγ).2)))
    have h2 := h.2
    rw [hs, Finsupp.degree_single] at h2
    rw [hs, scaledWeight_single, indicatorWeight_singleton, ite_eq_left rfl, mul_eq_right₀ (by positivity), Nat.cast_eq_one] at hβ
    omega
  refine ⟨hSingletonWeightEq, ?_⟩
  have e : affineHeight2 p (Finsupp.single β 1) = β.1.2 * dualIndexWeight p (indicatorWeight2 {β.1.1}) s := by
    rw [hβ, affineHeight2, Finsupp.weight_single, one_smul, mul_one_div]
  have key : ∀ γ : CoordIndex dep, s γ ≠ 0 → (β.1.2 : ℝ) * (s γ * (indicatorWeight2 {β.1.1} γ.1.1 / (p : ℝ) ^ γ.1.2)) =
      s γ * (β.1.2 / (p : ℝ) ^ γ.1.2) := fun γ hγ => by
    rw [indicatorWeight_singleton, ite_eq_left (hSupportIndex γ hγ).1]
    ring
  rw [e, dualIndexWeight, affineHeight2, weight_eq_sum_fintype, weight_eq_sum_fintype, Finset.mul_sum]
  refine Finset.sum_lt_sum (fun γ _ => ?_) ⟨γ, Finset.mem_univ _, ?_⟩
  · by_cases h0 : s γ = 0
    · simp [h0]
    · rw [key γ h0]
      gcongr
      exact (hSupportIndex γ h0).2
  · rw [key γ hγ]
    have : (0 : ℝ) < s γ := Nat.cast_pos.2 (Nat.pos_of_ne_zero hγ)
    gcongr

theorem HasUniformWeights.prime_le_sum_shift_of_large {l : ι} {n : ℕ} {s : WittMultiIndex dep} (h :
    HasUniformWeights p (Pi.single l n) s) (hn : p ^ dep l ≤ n) (D : ℕ) :
    (p : ℝ) ≤ ∑ β, ((p ^ D * s β : ℕ) : ℝ) / (p : ℝ) ^ (D + β.1.2) := by
  have hp := prime_cast_pos (p := p)
  have h1 : (p : ℝ) ≤ dualIndexWeight p (indicatorWeight2 {l}) s := by
    rw [h l, Pi.single_eq_same, le_div_iff₀ (by positivity), mul_comm]
    gcongr
    exact_mod_cast hn
  rw [dualIndexWeight, weight_eq_sum_fintype] at h1
  refine h1.trans (Finset.sum_le_sum fun β _ => ?_)
  have e : ((p ^ D * s β : ℕ) : ℝ) / (p : ℝ) ^ (D + β.1.2) = s β * (1 / (p : ℝ) ^ β.1.2) := by
    push_cast
    rw [pow_add]
    field_simp
  rw [e, indicatorWeight_singleton]
  gcongr
  split_ifs <;> norm_num

theorem geom_sum_le_two_mul (D j : ℕ) : ∑ i ∈ Finset.range D, p ^ (j + 1) * p ^ i ≤ 2 * p ^ (D + j) := by
  induction D with
  | zero => simp
  | succ D ih =>
    have h2 : 2 * p ^ (D + j) ≤ p * p ^ (D + j) := Nat.mul_le_mul_right _ (Fact.out : p.Prime).two_le
    have e1 : p ^ (j + 1) * p ^ D = p * p ^ (D + j) := by ring
    have e2 : p ^ (D + 1 + j) = p * p ^ (D + j) := by ring
    rw [Finset.sum_range_succ, e1, e2]
    omega

end AuxiliaryTheory.CoordinateModels.WittPolynomials.GradedFamilies
