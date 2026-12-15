/- Reading edition
Expresses projective heights through locally maximal coordinates and sums logarithmic
inequalities over all places using the product formula and finite support.
-/

import P.Curves.W.WeightedCopyIngredientChain

noncomputable section

namespace ArithmeticCore.SmoothCurveData.WeightedCopyFamily



namespace number_field_height_estimate
open NumberField

variable {E : Type} [Field E] [NumberField E]

theorem sum_log_places_eq_zero9 {x : E} (hx : x ≠ 0) :
    ∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log (v x) +
      ∑ᶠ v : FinitePlace E, Real.log (v x) = 0 := by
  have hi : ∀ v : InfinitePlace E, 0 < v x := fun v => InfinitePlace.pos_iff.2 hx
  have hf : ∀ v : FinitePlace E, 0 < v x := fun v => FinitePlace.pos_iff.2 hx
  have h := congrArg Real.log (prod_abs_eq_one hx)
  rw [Real.log_mul (Finset.prod_pos fun v _ => pow_pos (hi v) _).ne'
    (finprod_induction (0 < ·) one_pos (fun _ _ => mul_pos) fun v => hf v).ne',
    Real.log_prod fun v _ => (pow_pos (hi v) _).ne', Real.log_finprod fun v => hf v,
    Real.log_one] at h
  simpa only [Real.log_pow] using h

omit [NumberField E] in
theorem exists_ne_zero_attaining_sup {n : ℕ} (w : AbsoluteValue E ℝ) {x : Fin n → E} (hx : x ≠ 0) :
    ∃ i, x i ≠ 0 ∧ ⨆ j, w (x j) = w (x i) := by
  obtain ⟨i₀, h₀⟩ := Function.ne_iff.1 hx
  have : Nonempty (Fin n) := ⟨i₀⟩
  obtain ⟨i, e⟩ := exists_eq_ciSup_of_finite (f := fun i => w (x i))
  exact ⟨i, w.pos_iff.1 ((w.pos h₀).trans_le (e ▸ Finite.le_ciSup (fun i => w (x i)) i₀)), e.symm⟩

theorem logHeight_eq_sum_log_max_coords {n : ℕ} {x : Fin n → E} (hx : x ≠ 0) (I : AbsoluteValue E ℝ → Fin n)
    (hI : ∀ w : AbsoluteValue E ℝ, x (I w) ≠ 0)
    (hs : ∀ w : AbsoluteValue E ℝ, ⨆ j, w (x j) = w (x (I w))) :
    Height.logHeight x = ∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log (v (x (I v.1))) +
      ∑ᶠ v : FinitePlace E, Real.log (v (x (I v.1))) := by
  have hi : ∀ v : InfinitePlace E, 0 < v (x (I v.1)) := fun v => InfinitePlace.pos_iff.2 (hI _)
  have hf : ∀ v : FinitePlace E, 0 < v (x (I v.1)) := fun v => FinitePlace.pos_iff.2 (hI _)
  have e₁ : ∀ v : InfinitePlace E, ⨆ j, v (x j) = v (x (I v.1)) := fun v => hs v.1
  have e₂ : ∀ v : FinitePlace E, ⨆ j, v (x j) = v (x (I v.1)) := fun v => hs v.1
  rw [Height.logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hx]
  simp only [e₁, e₂]
  rw [Real.log_mul (Finset.prod_pos fun v _ => pow_pos (hi v) _).ne'
    (finprod_induction (0 < ·) one_pos (fun _ _ => mul_pos) fun v => hf v).ne',
    Real.log_prod fun v _ => (pow_pos (hi v) _).ne', Real.log_finprod fun v => hf v]
  simp only [Real.log_pow]

theorem finiteSupport_log_place_of_finite_range {f : FinitePlace E → E} (hf : (Set.range f).Finite) (h0 : ∀ v, f v ≠ 0) :
    (fun v : FinitePlace E => Real.log (v (f v))).HasFiniteSupport := by
  refine ((hf.inter_of_left {x | x ≠ 0}).biUnion fun x hx =>
    FinitePlace.hasFiniteMulSupport hx.2).subset fun v hWitness =>
      Set.mem_biUnion (x := f v) (⟨⟨v, rfl⟩, h0 v⟩ : f v ∈ Set.range f ∩ {x | x ≠ 0}) ?_
  intro e
  exact hWitness (by simp [e])

theorem logarithmic_bound {p q r s t : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (m k : ℕ) (h : p * q ^ m ≤ r * s ^ m * t ^ k) :
    Real.log p + m * Real.log q ≤ Real.log r + m * Real.log s + k * Real.log t := by
  have := Real.log_le_log (by positivity) h
  rwa [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_pow] at this

theorem finiteSupport_const_mul {f : FinitePlace E → ℝ} (c : ℝ) (hf : f.HasFiniteSupport) :
    (fun v => c * f v).HasFiniteSupport :=
  hf.subset fun v hWitness e => hWitness (by simp only [e, mul_zero])

theorem has_finite_support_add {f g : FinitePlace E → ℝ} (hf : f.HasFiniteSupport) (hg : g.HasFiniteSupport) :
    (fun v => f v + g v).HasFiniteSupport :=
  (hf.union hg).subset (Function.support_add f g)

end number_field_height_estimate

theorem number_field_height_estimate : FrameHeightStep := open NumberField ArithmeticCore.SmoothCurveData.WeightedCopyFamily.number_field_height_estimate in by
  intro _ E _ _ n n' m k N a b l α α' hm hN ha hb hl hα' hinf hfin
  choose Ia hEnergy2 hsa using fun w => exists_ne_zero_attaining_sup (E := E) w ha
  choose box2 hINeBot hsb using fun w => exists_ne_zero_attaining_sup (E := E) w hb
  rw [logHeight_eq_sum_log_max_coords ha Ia hEnergy2 hsa, logHeight_eq_sum_log_max_coords hb box2 hINeBot hsb]
  have top : ∀ (w : AbsoluteValue E ℝ) j, w (b j) ≤ w (b (box2 w)) := fun w j =>
    hsb w ▸ le_ciSup (f := fun j => w (b j)) (Set.finite_range _).bddAbove j
  have hNBound : (N : E) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hI : ∀ v : InfinitePlace E, Real.log (v l) + m * Real.log (v (a (Ia v.1))) ≤
      Real.log N + m * Real.log (v (b (box2 v.1))) + k * Real.log (v (α v)) := by
    intro v
    obtain ⟨hα0, j, hj⟩ := hinf v
    obtain ⟨G, hG, e⟩ := hj (Ia v.1)
    refine logarithmic_bound (InfinitePlace.pos_iff.2 hl) (InfinitePlace.pos_iff.2 (hEnergy2 _))
      (Nat.cast_pos.2 hN) (InfinitePlace.pos_iff.2 (hINeBot _)) (InfinitePlace.pos_iff.2 hα0) m k ?_
    have e' := congrArg v e
    simp only [map_mul, map_pow] at e'
    rw [e']
    gcongr
    exact top v.1 j
  have hF : ∀ v : FinitePlace E, Real.log (v N) + Real.log (v l) + m * Real.log (v (a (Ia v.1)))
      ≤ m * Real.log (v (b (box2 v.1))) + k * Real.log (v (α' v)) := by
    intro v
    obtain ⟨hα0, j, hj⟩ := hfin v
    obtain ⟨G, hG, e⟩ := hj (Ia v.1)
    have p : ∀ {x : E}, x ≠ 0 → 0 < v x := fun hx => FinitePlace.pos_iff.2 hx
    have h := logarithmic_bound (mul_pos (p hNBound) (p hl)) (p (hEnergy2 v.1)) one_pos (p (hINeBot v.1)) (p hα0) m k ?_
    · rw [Real.log_mul (p hNBound).ne' (p hl).ne', Real.log_one] at h
      linarith
    have e' := congrArg v e
    simp only [map_mul, map_pow] at e' hG
    calc v N * v l * v (a (Ia v.1)) ^ m = v N * (v l * v (a (Ia v.1)) ^ m) := by ring
      _ = (v N * v G) * (v (b j) ^ m * v (α' v) ^ k) := by rw [e']; ring
      _ ≤ 1 * (v (b (box2 v.1)) ^ m * v (α' v) ^ k) := by
        gcongr
        exact top v.1 j
      _ = 1 * v (b (box2 v.1)) ^ m * v (α' v) ^ k := by ring
  have sl := finiteSupport_log_place_of_finite_range (f := fun _ => l)
    ((Set.finite_singleton l).subset Set.range_const_subset) fun _ => hl
  have boxAverage := finiteSupport_log_place_of_finite_range (f := fun _ => (N : E))
    ((Set.finite_singleton _).subset Set.range_const_subset) fun _ => hNBound
  have haStep := finiteSupport_log_place_of_finite_range (f := fun v => a (Ia v.1)) ((Set.finite_range a).subset
    (Set.range_subset_iff.2 fun _ => ⟨_, rfl⟩)) fun _ => hEnergy2 _
  have hbStep := finiteSupport_log_place_of_finite_range (f := fun v => b (box2 v.1)) ((Set.finite_range b).subset
    (Set.range_subset_iff.2 fun _ => ⟨_, rfl⟩)) fun _ => hINeBot _
  have sα := finiteSupport_log_place_of_finite_range (f := α') hα' fun v => (hfin v).1
  have hMeasA2 := finiteSupport_const_mul (m : ℝ) haStep
  have hMeasB := finiteSupport_const_mul (m : ℝ) hbStep
  have hMulCard := finiteSupport_const_mul (k : ℝ) sα
  have sF := finsum_le_finsum (has_finite_support_add (has_finite_support_add boxAverage sl) hMeasA2)
    (has_finite_support_add hMeasB hMulCard) hF
  rw [finsum_add_distrib (has_finite_support_add boxAverage sl) hMeasA2, finsum_add_distrib boxAverage sl,
    finsum_add_distrib hMeasB hMulCard, ← mul_finsum, ← mul_finsum, ← mul_finsum] at sF
  have hSumLe := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (hI v) (Nat.cast_nonneg (α := ℝ) v.mult)
  simp only [mul_add, Finset.sum_add_distrib] at hSumLe
  have c1 : ∀ c : ℝ, ∀ g : InfinitePlace E → ℝ,
      ∑ v, (v.mult : ℝ) * (c * g v) = c * ∑ v, (v.mult : ℝ) * g v := fun c g => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [c1, c1, c1] at hSumLe
  have hd : ∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log N =
      Module.finrank ℚ E * Real.log N := by
    rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  have hN' : ∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log (v (N : E)) =
      Module.finrank ℚ E * Real.log N := by
    simp only [InfinitePlace.map_natCast]; exact hd
  have pl := sum_log_places_eq_zero9 hl
  have shiftedPoint := sum_log_places_eq_zero9 hNBound
  rw [hd] at hSumLe
  linarith

end ArithmeticCore.SmoothCurveData.WeightedCopyFamily
