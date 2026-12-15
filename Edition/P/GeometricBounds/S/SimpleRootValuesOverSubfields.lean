/- Reading edition
Uses a generator of the restricted valuation ideal and coefficient denominator clearing to
realize nonzero polynomial values at simple integral roots by elements of the base
subfield.
-/

import P.GeometricBounds.C.ConeHeightDescentRequirements
import P.GeometricBounds.S.SpecializedFrameHeightsAndDiscriminants

noncomputable section

namespace ArithmeticCore.MilnorWood2.Cone
open Polynomial NumberField

section Values
variable {E : Type} [Field E] [NumberField E] (v : FinitePlace E)

private def subfieldValuationRing (K : Subfield E) : Subring E where
  carrier := {a | a ∈ K ∧ v a ≤ 1}
  mul_mem' ha hb := ⟨K.mul_mem ha.1 hb.1, by
    rw [map_mul]; exact (mul_le_mul ha.2 hb.2 (apply_nonneg v _) zero_le_one).trans (by simp)⟩
  one_mem' := ⟨K.one_mem, by simp⟩
  add_mem' ha hb := ⟨K.add_mem ha.1 hb.1, (FinitePlace.add_le v _ _).trans (max_le ha.2 hb.2)⟩
  zero_mem' := ⟨K.zero_mem, by simp⟩
  neg_mem' ha := ⟨K.neg_mem ha.1, by rw [map_neg_eq_map]; exact ha.2⟩

private lemma value_eq_pos_pow_of_gap (ϖ : E) (hVarpiPos : ϖ ≠ 0) (hGapLe : ∀ x, v x < 1 → v x ≤ v ϖ) :
    ∀ (N : ℕ) (x : E), v ϖ ^ N < v x → v x < 1 → ∃ n : ℕ, v x = v ϖ ^ (n + 1) := by
  have hpos : 0 < v ϖ := FinitePlace.pos_iff.mpr hVarpiPos
  intro N
  induction N with
  | zero => intro x h1 h2; rw [pow_zero] at h1; linarith
  | succ N ih =>
    intro x hN hx
    rcases (hGapLe x hx).lt_or_eq with hlt | heq
    · have h1 : v (x / ϖ) < 1 := by rw [map_div₀, div_lt_one hpos]; exact hlt
      have h2 : v ϖ ^ N < v (x / ϖ) := by rw [map_div₀, lt_div_iff₀ hpos, ← pow_succ]; exact hN
      obtain ⟨n, hn⟩ := ih _ h2 h1
      refine ⟨n + 1, ?_⟩
      rw [map_div₀, div_eq_iff hpos.ne'] at hn
      rw [hn, ← pow_succ]
    · exact ⟨0, by rw [zero_add, pow_one]; exact heq⟩

private lemma exists_generator_of_subfield_maximal_ideal (ϖ : E) (hVarpiPos : ϖ ≠ 0) (hϖ : v ϖ < 1) (hGapLe : ∀ x, v x < 1 → v x ≤ v ϖ)
    (K : Subfield E) : ∃ π ∈ subfieldValuationRing v K, v π < 1 ∧
      ∀ a ∈ subfieldValuationRing v K, v a < 1 → ∃ b ∈ subfieldValuationRing v K, a = π * b := by
  classical
  have hpos : ∀ x : E, x ≠ 0 → 0 < v x := fun x hx => FinitePlace.pos_iff.mpr hx
  by_cases trivialData2 : ∀ a ∈ K, a ≠ 0 → v a = 1
  · refine ⟨0, ⟨K.zero_mem, by simp⟩, by simp, fun a ha hva => ⟨0, ⟨K.zero_mem, by simp⟩, ?_⟩⟩
    by_contra hNonzero
    have ha0 : a ≠ 0 := by intro h; apply hNonzero; simp [h]
    exact absurd (trivialData2 a ha.1 ha0) hva.ne
  push Not at trivialData2
  obtain ⟨a0, haZeroMem4, ha0, hValANonzero⟩ := trivialData2
  have key : ∀ x : E, x ≠ 0 → v x < 1 → ∃ n : ℕ, v x = v ϖ ^ (n + 1) := by
    intro x hx hx1
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (hpos x hx) hϖ
    exact value_eq_pos_pow_of_gap v ϖ hVarpiPos hGapLe N x hN hx1
  have hex : ∃ n : ℕ, ∃ a ∈ K, a ≠ 0 ∧ v a = v ϖ ^ (n + 1) := by
    rcases lt_or_gt_of_ne hValANonzero with hlt | hgt
    · obtain ⟨n, hn⟩ := key a0 ha0 hlt
      exact ⟨n, a0, haZeroMem4, ha0, hn⟩
    · have hi : v a0⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hgt
      obtain ⟨n, hn⟩ := key a0⁻¹ (inv_ne_zero ha0) hi
      exact ⟨n, a0⁻¹, K.inv_mem haZeroMem4, inv_ne_zero ha0, hn⟩
  obtain ⟨π, hPiEq3, hPiNeZero, hValPi⟩ := Nat.find_spec hex
  have hVarpiPos2 := hpos ϖ hVarpiPos
  have hPiValue : v π < 1 := by rw [hValPi]; exact pow_lt_one₀ hVarpiPos2.le hϖ (Nat.succ_ne_zero _)
  refine ⟨π, ⟨hPiEq3, hPiValue.le⟩, hPiValue, fun a ha hva => ?_⟩
  by_cases ha0 : a = 0
  · exact ⟨0, ⟨K.zero_mem, by simp⟩, by simp [ha0]⟩
  obtain ⟨m, hm⟩ := key a ha0 hva
  have hnm : Nat.find hex ≤ m := Nat.find_min' hex ⟨a, ha.1, ha0, hm⟩
  have hle : v a ≤ v π := by
    rw [hm, hValPi]; exact pow_le_pow_of_le_one hVarpiPos2.le hϖ.le (by omega)
  refine ⟨a / π, ⟨K.div_mem ha.1 hPiEq3, ?_⟩, ?_⟩
  · rw [map_div₀, div_le_one (hpos π hPiNeZero)]; exact hle
  · field_simp

private lemma finite_place_sum_lt2 {ι : Type} (s : Finset ι) (t : ι → E) {r : ℝ} (hr : 0 < r)
    (h : ∀ i ∈ s, v (t i) < r) : v (∑ i ∈ s, t i) < r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (FinitePlace.add_le v _ _).trans_lt (max_lt (h j (Finset.mem_insert_self j s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

private lemma finite_place_root_le_one_of_monic (θ : E) (P : E[X]) (hP : P.Monic) (hc : ∀ i, v (P.coeff i) ≤ 1)
    (h0 : P.eval θ = 0) : v θ ≤ 1 := by
  by_contra hgt
  push Not at hgt
  have hRealization : θ ^ P.natDegree = -∑ i ∈ Finset.range P.natDegree, P.coeff i * θ ^ i := by
    have h := h0
    rw [hP.as_sum] at h
    simp only [eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C] at h
    linear_combination h
  have hbound : v (∑ i ∈ Finset.range P.natDegree, P.coeff i * θ ^ i) < v θ ^ P.natDegree := by
    refine finite_place_sum_lt2 v _ _ (pow_pos (zero_lt_one.trans hgt) _) fun i hi => ?_
    rw [map_mul, map_pow]
    calc v (P.coeff i) * v θ ^ i ≤ 1 * v θ ^ i :=
          mul_le_mul_of_nonneg_right (hc i) (pow_nonneg (apply_nonneg v _) _)
      _ < v θ ^ P.natDegree := by
          rw [one_mul]; exact pow_lt_pow_right₀ hgt (Finset.mem_range.mp hi)
  have h := congrArg v hRealization
  rw [map_neg_eq_map, map_pow] at h
  linarith

private lemma finite_place_nat_cast_le_one15 (n : ℕ) : v (n : E) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact (FinitePlace.add_le v _ _).trans (max_le ih (by simp))

private lemma finite_place_sum_lt_one (s : Finset ℕ) (t : ℕ → E) (h : ∀ i ∈ s, v (t i) < 1) : v (∑ i ∈ s, t i) < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact lt_of_le_of_lt (FinitePlace.add_le v _ _)
      (max_lt (h j (Finset.mem_insert_self j s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

private lemma finite_place_sum_le_one2 (s : Finset ℕ) (t : ℕ → E) (h : ∀ i ∈ s, v (t i) ≤ 1) : v (∑ i ∈ s, t i) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (FinitePlace.add_le v _ _).trans
      (max_le (h j (Finset.mem_insert_self j s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

private lemma integral_eval_value_from_subfield (π : E) (K : Subfield E) (hπ : π ∈ subfieldValuationRing v K) (hPiValue : v π < 1)
    (hDivEq2 : ∀ a ∈ subfieldValuationRing v K, v a < 1 → ∃ b ∈ subfieldValuationRing v K, a = π * b) (θ : E) (hθ : v θ ≤ 1)
    (P : (subfieldValuationRing v K)[X]) (hP : P.Monic) (h0 : P.eval₂ (subfieldValuationRing v K).subtype θ = 0)
    (h1 : v ((derivative P).eval₂ (subfieldValuationRing v K).subtype θ) = 1) (f : (subfieldValuationRing v K)[X])
    (hf : f.eval₂ (subfieldValuationRing v K).subtype θ ≠ 0) : ∃ a ∈ K, v (f.eval₂ (subfieldValuationRing v K).subtype θ) = v a := by
  classical
  have hmem : ∀ a : (subfieldValuationRing v K), (a : E) ∈ K ∧ v a ≤ 1 := fun a => a.2
  have hAdd2 : ∀ a b : E, v a < 1 → v b < 1 → v (a + b) < 1 := fun a b ha hb =>
    lt_of_le_of_lt (FinitePlace.add_le v _ _) (max_lt ha hb)
  have hsub : ∀ a b : E, v a < 1 → v b < 1 → v (a - b) < 1 := fun a b ha hb => by
    rw [sub_eq_add_neg]; exact hAdd2 a _ ha (by rwa [map_neg_eq_map])
  have hmul : ∀ a b : E, v a < 1 → v b ≤ 1 → v (a * b) < 1 := fun a b ha hb => by
    rw [map_mul]; exact (mul_le_mul_of_nonneg_left hb (apply_nonneg v a)).trans_lt (by rwa [mul_one])
  have hRealization : ∀ f : (subfieldValuationRing v K)[X], v (f.eval₂ (subfieldValuationRing v K).subtype θ) ≤ 1 := by
    intro f
    rw [eval₂_eq_sum_range]
    refine finite_place_sum_le_one2 v _ _ fun i _ => ?_
    rw [map_mul, map_pow]
    exact (mul_le_mul (hmem _).2 (pow_le_one₀ (apply_nonneg v _) hθ) (by positivity) zero_le_one).trans
      (by simp)
  have hUpper : ∀ f : (subfieldValuationRing v K)[X], (∀ i, v (f.coeff i : E) < 1) →
      v (f.eval₂ (subfieldValuationRing v K).subtype θ) < 1 := by
    intro f hf
    rw [eval₂_eq_sum_range]
    refine finite_place_sum_lt_one v _ _ fun i _ => ?_
    rw [map_mul, map_pow]
    exact (mul_le_mul_of_nonneg_left (pow_le_one₀ (apply_nonneg v _) hθ) (apply_nonneg v _)).trans_lt
      (by rw [mul_one]; exact hf i)
  have hderiv : ∀ f : (subfieldValuationRing v K)[X], (∀ i, v (f.coeff i : E) < 1) → ∀ i, v ((derivative f).coeff i : E) < 1 := by
    intro f hf i
    rw [coeff_derivative]
    push_cast
    exact hmul _ _ (hf _) (by exact_mod_cast finite_place_nat_cast_le_one15 v (i + 1))
  have hdvd : ∀ s : (subfieldValuationRing v K)[X], (∀ i, v (s.coeff i : E) < 1) → ∃ s₁ : (subfieldValuationRing v K)[X],
      s = C ⟨π, hπ⟩ * s₁ := by
    intro s hs
    rw [← dvd_def, C_dvd_iff_dvd_coeff]
    intro i
    obtain ⟨b, hb, hab⟩ := hDivEq2 _ (s.coeff i).2 (hs i)
    exact ⟨⟨b, hb⟩, Subtype.ext hab⟩
  have hEvalC2 : (C (⟨π, hπ⟩ : (subfieldValuationRing v K))).eval₂ (subfieldValuationRing v K).subtype θ = π := by rw [eval₂_C]; rfl
  have hex : ∃ n, ∃ g : (subfieldValuationRing v K)[X], g.Monic ∧ g.natDegree = n ∧
      v (g.eval₂ (subfieldValuationRing v K).subtype θ) < 1 :=
    ⟨_, P, hP, rfl, by rw [h0, map_zero]; exact zero_lt_one⟩
  obtain ⟨g, hgm, hgd, hgEq⟩ := Nat.find_spec hex
  have hMin2 : ∀ q : (subfieldValuationRing v K)[X], q.Monic → q.natDegree < Nat.find hex →
      ¬ v (q.eval₂ (subfieldValuationRing v K).subtype θ) < 1 :=
    fun q hq hd hWitness => Nat.find_min hex hd ⟨q, hq, rfl, hWitness⟩
  have hReductionBound : ∀ m, ∀ r : (subfieldValuationRing v K)[X], r.natDegree = m → r.natDegree < Nat.find hex →
      v (r.eval₂ (subfieldValuationRing v K).subtype θ) < 1 → ∀ i, v (r.coeff i : E) < 1 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
    intro r hrm hrd hrv
    by_cases hr0 : r = 0
    · intro i; simp [hr0]
    have hlc : v (r.leadingCoeff : E) < 1 := by
      by_contra hlc
      have hLamBound2 : v (r.leadingCoeff : E) = 1 := le_antisymm (hmem _).2 (not_lt.1 hlc)
      have hLowerBound : (r.leadingCoeff : E) ≠ 0 := fun h => by rw [h, map_zero] at hLamBound2; exact zero_ne_one hLamBound2
      have hinv : (r.leadingCoeff : E)⁻¹ ∈ (subfieldValuationRing v K) := ⟨K.inv_mem (hmem _).1, by rw [map_inv₀, hLamBound2, inv_one]⟩
      have hu : (⟨_, hinv⟩ : (subfieldValuationRing v K)) * r.leadingCoeff = 1 := Subtype.ext (inv_mul_cancel₀ hLowerBound)
      have hu0 : (⟨_, hinv⟩ : (subfieldValuationRing v K)) ≠ 0 := fun h => by
        rw [h, zero_mul] at hu; exact zero_ne_one hu
      refine hMin2 (C ⟨_, hinv⟩ * r) (monic_C_mul_of_mul_leadingCoeff_eq_one hu)
        (by rw [natDegree_C_mul hu0]; exact hrd) ?_
      rw [eval₂_mul, eval₂_C, map_mul]
      change v (r.leadingCoeff : E)⁻¹ * _ < 1
      rwa [map_inv₀, hLamBound2, inv_one, one_mul]
    have hlead : v ((C r.leadingCoeff * X ^ r.natDegree).eval₂ (subfieldValuationRing v K).subtype θ) < 1 := by
      rw [eval₂_mul, eval₂_C, eval₂_X_pow]
      exact hmul _ _ hlc (by rw [map_pow]; exact pow_le_one₀ (apply_nonneg v _) hθ)
    have hE : ∀ i, v (r.eraseLead.coeff i : E) < 1 := by
      rcases eraseLead_natDegree_lt_or_eraseLead_eq_zero r with hlt | he
      · refine ih _ (hrm ▸ hlt) r.eraseLead rfl (hlt.trans hrd) ?_
        have hsplit := eraseLead_add_C_mul_X_pow r
        have : r.eraseLead.eval₂ (subfieldValuationRing v K).subtype θ = r.eval₂ (subfieldValuationRing v K).subtype θ -
            (C r.leadingCoeff * X ^ r.natDegree).eval₂ (subfieldValuationRing v K).subtype θ := by
          rw [eq_sub_iff_add_eq, ← eval₂_add, hsplit]
        rw [this]; exact hsub _ _ hrv hlead
      · intro i; simp [he]
    intro i
    by_cases hi : i = r.natDegree
    · rw [hi]; exact hlc
    · rw [← eraseLead_coeff_of_ne i hi]; exact hE i
  have hg1 : g ≠ 1 := by
    rintro rfl; rw [eval₂_one, map_one] at hgEq; exact lt_irrefl _ hgEq
  have hDiff3 : ∀ f : (subfieldValuationRing v K)[X], v (f.eval₂ (subfieldValuationRing v K).subtype θ) < 1 →
      ∀ i, v ((f %ₘ g).coeff i : E) < 1 := by
    intro f hf
    refine hReductionBound _ _ rfl (hgd ▸ natDegree_modByMonic_lt f hgm hg1) ?_
    have : (f %ₘ g).eval₂ (subfieldValuationRing v K).subtype θ = f.eval₂ (subfieldValuationRing v K).subtype θ -
        g.eval₂ (subfieldValuationRing v K).subtype θ * (f /ₘ g).eval₂ (subfieldValuationRing v K).subtype θ := by
      rw [eq_sub_iff_add_eq, ← eval₂_mul, ← eval₂_add, modByMonic_add_div]
    rw [this]; exact hsub _ _ hf (hmul _ _ hgEq (hRealization _))
  have hDecomp21 := modByMonic_add_div P g
  have hρ := hDiff3 P (by rw [h0, map_zero]; exact zero_lt_one)
  have hh : v ((P /ₘ g).eval₂ (subfieldValuationRing v K).subtype θ) = 1 := by
    refine le_antisymm (hRealization _) (not_lt.1 fun hlt => ?_)
    have hDivAdd := modByMonic_add_div (P /ₘ g) g
    have hRhoEstimate := hDiff3 _ hlt
    have hStrict3 : v ((derivative P).eval₂ (subfieldValuationRing v K).subtype θ) < 1 := by
      rw [← hDecomp21, ← hDivAdd, derivative_add, derivative_mul]
      simp only [eval₂_add, eval₂_mul]
      refine hAdd2 _ _ (hUpper _ (hderiv _ hρ)) (hAdd2 _ _ ?_ (hmul _ _ hgEq (hRealization _)))
      rw [mul_comm]
      exact hmul _ _ (hAdd2 _ _ (hUpper _ hRhoEstimate) (hmul _ _ hgEq (hRealization _))) (hRealization _)
    rw [h1] at hStrict3
    exact lt_irrefl _ hStrict3
  have hdesc : ∀ f : (subfieldValuationRing v K)[X], v (f.eval₂ (subfieldValuationRing v K).subtype θ) < 1 →
      ∃ f₂ : (subfieldValuationRing v K)[X], f.eval₂ (subfieldValuationRing v K).subtype θ * (P /ₘ g).eval₂
          (subfieldValuationRing v K).subtype θ = π * f₂.eval₂ (subfieldValuationRing v K).subtype θ := by
    intro f hf
    obtain ⟨r₁, hr₁⟩ := hdvd _ (hDiff3 f hf)
    obtain ⟨ρ₁, hRho6⟩ := hdvd _ hρ
    refine ⟨r₁ * (P /ₘ g) - (f /ₘ g) * ρ₁, ?_⟩
    have hf' := congrArg (fun q => q.eval₂ (subfieldValuationRing v K).subtype θ) (modByMonic_add_div f g)
    have hP' := congrArg (fun q => q.eval₂ (subfieldValuationRing v K).subtype θ) hDecomp21
    have hr := congrArg (fun q => q.eval₂ (subfieldValuationRing v K).subtype θ) hr₁
    have hComp3 := congrArg (fun q => q.eval₂ (subfieldValuationRing v K).subtype θ) hRho6
    simp only [eval₂_add, eval₂_mul, eval₂_sub, hEvalC2] at hf' hP' hr hComp3 ⊢
    rw [h0] at hP'
    linear_combination (-(P /ₘ g).eval₂ (subfieldValuationRing v K).subtype θ) * hf' + ((f /ₘ g).eval₂
        (subfieldValuationRing v K).subtype θ) * hP' +
      ((P /ₘ g).eval₂ (subfieldValuationRing v K).subtype θ) * hr - ((f /ₘ g).eval₂ (subfieldValuationRing v K).subtype θ) * hComp3
  have hind : ∀ k : ℕ, ∀ f : (subfieldValuationRing v K)[X], f.eval₂ (subfieldValuationRing v K).subtype θ ≠ 0 →
      v π ^ k < v (f.eval₂ (subfieldValuationRing v K).subtype θ) →
      ∃ a ∈ K, v (f.eval₂ (subfieldValuationRing v K).subtype θ) = v a := by
    intro k
    induction k with
    | zero =>
      intro f _ hk
      rw [pow_zero] at hk
      exact absurd (hRealization f) (not_le.2 hk)
    | succ k ih =>
      intro f hf hk
      rcases (hRealization f).lt_or_eq with hlt | heq
      · obtain ⟨f₂, hf₂⟩ := hdesc f hlt
        have hvf := congrArg v hf₂
        rw [map_mul, map_mul, hh, mul_one] at hvf
        have hpos : 0 < v π * v (f₂.eval₂ (subfieldValuationRing v K).subtype θ) := hvf ▸ FinitePlace.pos_iff.2 hf
        have hPiNeZero : 0 < v π := lt_of_le_of_ne (apply_nonneg v _) fun h => by
          rw [← h, zero_mul] at hpos; exact lt_irrefl _ hpos
        have h2 : 0 < v (f₂.eval₂ (subfieldValuationRing v K).subtype θ) := lt_of_le_of_ne (apply_nonneg v _) fun h => by
          rw [← h, mul_zero] at hpos; exact lt_irrefl _ hpos
        rw [hvf, pow_succ'] at hk
        obtain ⟨a, ha, hva⟩ := ih f₂ (FinitePlace.pos_iff.1 h2) (lt_of_mul_lt_mul_left hk hPiNeZero.le)
        exact ⟨π * a, K.mul_mem (hmem ⟨π, hπ⟩).1 ha, by rw [hvf, hva, map_mul]⟩
      · exact ⟨1, K.one_mem, by rw [heq, map_one]⟩
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (FinitePlace.pos_iff.2 hf) hPiValue
  exact hind k f hf hk

private lemma exists_nonzero_subfield_mul_le_one (K : Subfield E) (c : ℕ → E) (hc : ∀ i, c i ∈ K) (s : Finset ℕ) :
    ∃ b ∈ K, b ≠ 0 ∧ ∀ i ∈ s, v (b * c i) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, K.one_mem, one_ne_zero, by simp⟩
  | insert j s hj ih =>
    obtain ⟨b, hKAux, hNonneg6, hb⟩ := ih
    by_cases hj1 : v (b * c j) ≤ 1
    · refine ⟨b, hKAux, hNonneg6, fun i hi => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact hj1
      · exact hb i hi
    · push Not at hj1
      have hpos : 0 < v (b * c j) := one_pos.trans hj1
      have hNonzero : b * c j ≠ 0 := FinitePlace.pos_iff.1 hpos
      refine ⟨b * (b * c j)⁻¹, K.mul_mem hKAux (K.inv_mem (K.mul_mem hKAux (hc j))),
        mul_ne_zero hNonneg6 (inv_ne_zero hNonzero), fun i hi => ?_⟩
      have key : v (b * (b * c j)⁻¹ * c i) = v (b * c i) / v (b * c j) := by
        rw [mul_right_comm, map_mul, map_inv₀, div_eq_mul_inv]
      rw [key, div_le_one hpos]
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact le_rfl
      · exact (hb i hi).trans hj1.le

private lemma simple_root_eval_value_from_subfield (hR : UniformizerAndRestrictionFacts) (K : Subfield E) (θ :
    E) (P : E[X]) (hP : P.Monic)
    (hc : ∀ i, P.coeff i ∈ K ∧ v (P.coeff i) ≤ 1) (h0 : P.eval θ = 0) (h1 : v (P.derivative.eval θ) = 1)
    (f : E[X]) (hf : ∀ i, f.coeff i ∈ K) (hNonzero : f.eval θ ≠ 0) : ∃ a ∈ K, v (f.eval θ) = v a := by
  obtain ⟨ϖ, hVarpiPos, hϖ, -, hGapLe⟩ := (hR E v).1
  obtain ⟨π, hπ, hPiValue, hDivEq2⟩ := exists_generator_of_subfield_maximal_ideal v ϖ hVarpiPos hϖ hGapLe K
  have hθ : v θ ≤ 1 := finite_place_root_le_one_of_monic v θ P hP (fun i => (hc i).2) h0
  obtain ⟨b, hKAux, hNonneg6, hb⟩ := exists_nonzero_subfield_mul_le_one v K f.coeff hf f.support
  have hb' : ∀ i, v (b * f.coeff i) ≤ 1 := by
    intro i
    by_cases hi : i ∈ f.support
    · exact hb i hi
    · rw [notMem_support_iff.1 hi]; simp
  have height_condition_of_normalization : C b * f ∈ lifts (subfieldValuationRing v K).subtype := by
    rw [lifts_iff_coeff_lifts]
    intro n
    rw [coeff_C_mul]
    exact ⟨⟨b * f.coeff n, K.mul_mem hKAux (hf n), hb' n⟩, rfl⟩
  obtain ⟨hAtZero3, hfNeZero2⟩ := (mem_lifts _).1 height_condition_of_normalization
  have hLogP2 : P ∈ lifts (subfieldValuationRing v K).subtype := by
    rw [lifts_iff_coeff_lifts]
    exact fun n => ⟨⟨P.coeff n, hc n⟩, rfl⟩
  obtain ⟨P0, hP0, -, hP0Monic⟩ := lifts_and_natDegree_eq_and_monic hLogP2 hP
  have hRealization : ∀ g : (subfieldValuationRing v K)[X],
      g.eval₂ (subfieldValuationRing v K).subtype θ = (g.map (subfieldValuationRing v K).subtype).eval θ :=
    fun g => (eval_map _ _).symm
  have hEvalEq35 : hAtZero3.eval₂ (subfieldValuationRing v K).subtype θ = b * f.eval θ := by
    rw [hRealization, hfNeZero2, eval_mul, eval_C]
  obtain ⟨a, haK, ha⟩ := integral_eval_value_from_subfield v π K hπ hPiValue hDivEq2 θ hθ P0 hP0Monic
    (by rw [hRealization, hP0, h0]) (by rw [hRealization, ← derivative_map, hP0, h1])
    hAtZero3 (by rw [hEvalEq35]; exact mul_ne_zero hNonneg6 hNonzero)
  refine ⟨a / b, K.div_mem haK hKAux, ?_⟩
  rw [hEvalEq35, map_mul] at ha
  have hvb : 0 < v b := FinitePlace.pos_iff.2 hNonneg6
  rw [map_div₀, ← ha, mul_div_cancel_left₀ _ hvb.ne']

end Values

theorem simple_root_of_uniformizer_facts : SimpleRootFromUniformizerFacts := by
  intro hR F E _ _ _ _ v T θ P hT hP hc h0 h1
  set K := IntermediateField.adjoin F T with hK
  have hint : IsIntegral K θ := by
    have hl : P ∈ lifts (algebraMap K E) := by
      rw [lifts_iff_coeff_lifts]
      exact fun n => ⟨⟨P.coeff n, (hc n).1⟩, rfl⟩
    obtain ⟨Q, hQ, -, hQ2⟩ := lifts_and_natDegree_eq_and_monic hl hP
    exact ⟨Q, hQ2, by rw [eval₂_eq_eval_map, hQ, h0]⟩
  have hle : IntermediateField.adjoin F (insert θ T) ≤
      (IntermediateField.adjoin K {θ}).restrictScalars F := by
    rw [IntermediateField.adjoin_le_iff]
    rintro x (rfl | hx)
    · exact IntermediateField.mem_adjoin_simple_self K x
    · exact (IntermediateField.adjoin K {θ}).algebraMap_mem ⟨x, IntermediateField.subset_adjoin F T hx⟩
  intro y hy
  have hy' : y ∈ (IntermediateField.adjoin K {θ}).toSubalgebra := hle hy
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic,
    Algebra.adjoin_singleton_eq_range_aeval] at hy'
  obtain ⟨g, rfl⟩ := hy'
  by_cases hg : aeval θ g = 0
  · exact ⟨0, by simp [hg]⟩
  have hgm : (aeval θ g) = (g.map (algebraMap K E)).eval θ := by rw [aeval_def, eval_map]
  change ∃ b, v (aeval θ g) = _
  rw [hgm] at hg ⊢
  obtain ⟨a, ha, hva⟩ := simple_root_eval_value_from_subfield v hR K.toSubfield θ P hP hc h0 h1 _
    (fun i => by rw [coeff_map]; exact (g.coeff i).2) hg
  obtain ⟨b, hb⟩ := hT a ha
  exact ⟨b, hva.trans hb⟩

end ArithmeticCore.MilnorWood2.Cone
