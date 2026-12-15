/- Reading edition
Extends tensor functionals along split injections while preserving original distances and
bounding new distances by averages over a finite family of retractions.
-/

module
public import Q.AdditionalResults.F.FalsePropositionIndicator

@[expose] public section

namespace TensorRestrictions
open Finset
set_option linter.unusedSectionVars false

variable {K V W X Y : Type} [Field K] [Fintype V] [DecidableEq V] [Inhabited V] [Fintype W]
  [DecidableEq W] [Inhabited W] [Fintype X] [Fintype Y] {φ : FiniteTensor K V → ℝ}

def up (f : V → W) (T : (V → X) → K) (z : W → X) : K := T fun v => z (f v)

lemma SubFamily.ext' (h : SubFamily φ) (f : V → W) (σ : W → V) (hσ : ∀ v, σ (f v) = v) (B : FiniteTensor K W → ℝ)
    (hBOne : B 1 = 1) (CompatibleReduction : ∀ S T, B (S * T) = B S * B T)
    (hLeOfRestricts : ∀ (T : FiniteTensor K V) S, RatRestricts (up f T.f) S.f → φ T ≤ B S) :
    ∃ φ' : FiniteTensor K W → ℝ, SubFamily φ' ∧ (∀ S, 0 < B S → φ' S ≤ B S) ∧
      ∀ T : FiniteTensor K V, φ T ≤ φ' (ofFunction (up f T.f)) := by
  let E : FiniteTensor K W → Set ℝ := fun U =>
    {r | ∃ (T : FiniteTensor K V) (S : FiniteTensor K W), 0 < B S ∧ RatRestricts (up f T.f) (tensor2 U.f S.f) ∧ r = φ T / B S}
  have hi : ∀ U (T : FiniteTensor K V) S, 0 < B S → RatRestricts (up f T.f) (tensor2 U.f S.f) → φ T ≤ sSup (E U) * B S :=
    fun U T S hS R => by
      rw [← div_le_iff₀ hS]
      refine le_csSup ⟨B U, ?_⟩ ⟨T, S, hS, R, rfl⟩
      rintro _ ⟨T, S, hS, R, rfl⟩
      rw [div_le_iff₀ hS, ← CompatibleReduction]; exact hLeOfRestricts T (U * S) R
  have z0 : ∀ U : FiniteTensor K W, RatRestricts (up f (0 : (V → Empty) → K)) (tensor2 U.f (1 : FiniteTensor K W).f) := fun U =>
    ⟨0, fun x => (x default).elim⟩
  have lo : ∀ U b, (∀ (T : FiniteTensor K V) S, 0 < B S → RatRestricts (up f T.f) (tensor2 U.f S.f) → φ T ≤ b * B S) →
      sSup (E U) ≤ b := fun U b H => csSup_le ⟨_, ofFunction _, 1, by simp [hBOne], z0 U, rfl⟩ (by
    rintro _ ⟨T, S, hS, R, rfl⟩; rw [div_le_iff₀ hS]; exact H T S hS R)
  have nn : ∀ U, 0 ≤ sSup (E U) := fun U => by
    simpa [hBOne, h.zero] using hi U (ofFunction _) 1 (by simp [hBOne]) (z0 U)
  have hψ : AsympRestriction fun U => sSup (E U) := ⟨fun S T H => lo _ _ fun T' S' hS R =>
      hi T T' S' hS (R.trans (H.mul (RatRestricts.refl2 _))),
    fun X _ F G => lo _ _ fun T S hS ⟨A, hA⟩ => by
      rcases isEmpty_or_nonempty T.X with e | ⟨⟨x0⟩⟩
      · have : T = ofFunction (0 : (V → T.X) → K) := congrArg ofFunction (Subsingleton.elim T.f 0)
        rw [this, h.zero]; exact mul_nonneg (add_nonneg (nn _) (nn _)) hS.le
      let c : ((W → X) → K) → (V → T.X) → K := fun F x => ∑ y : W → X × S.X,
        (∏ v, A v (if f (σ v) = v then x (σ v) else x0) (y v)) * tensor2 F S.f y
      have hc : ∀ F, RatRestricts (up f (c F)) (tensor2 F S.f) := fun F =>
        ⟨fun v s => A v (if f (σ v) = v then s else x0), fun x => sum_congr rfl fun y _ => by
          congr 1; refine prod_congr rfl fun v _ => ?_
          by_cases q : f (σ v) = v <;> simp [q]⟩
      have : T = ofFunction (c F + c G) := congrArg ofFunction (funext fun x => by
        have := hA fun v => if f (σ v) = v then x (σ v) else x0
        simp only [up, hσ, if_true] at this
        rw [this]; simp [c, tensor2, add_mul, mul_add, sum_add_distrib])
      have a := h.add _ (c F) (c G)
      rw [← this] at a
      linarith [hi (ofFunction F) (ofFunction (c F)) S hS (hc F), hi (ofFunction G) (ofFunction (c G)) S hS (hc G)],
    fun X _ => le_antisymm (lo _ _ fun T S hS ⟨A, hA⟩ => by
      have : T = ofFunction (0 : (V → T.X) → K) := congrArg ofFunction (funext fun x => by
        simpa [up, hσ, tensor2] using hA fun v => x (σ v))
      rw [this, h.zero, zero_mul]) (nn _)⟩
  obtain ⟨φ', h', H⟩ := hψ.toFamily2 (le_antisymm (lo _ _ fun T S hS R => by
      simpa [CompatibleReduction, hBOne] using hLeOfRestricts T (1 * S) R) (by
      simpa [hBOne, h.one] using hi 1 1 1 (by simp [hBOne])
        (RatRestricts.sub' (fun _ _ => ((), ())) fun _ => (mul_one _).symm)))
    ({r | ∃ S, 0 < B S ∧ r = (1, S, B S, 1)} ∪ {r | ∃ T, r = (φ T, 1, 1, ofFunction (up f T.f))}) (by
      rintro _ (⟨S, hS, rfl⟩ | ⟨T, rfl⟩) U
      · rw [one_mul]
        refine lo _ _ fun T S' hS' R => (hi (1 * U) T (S * S') (by rw [CompatibleReduction]; positivity) (R.trans
          (RatRestricts.sub' (S := tensor2 (tensor2 S.f U.f) S'.f) (T := tensor2 (tensor2 (1 :
              FiniteTensor K W).f U.f) (tensor2 S.f S'.f))
          (fun _ s => (((), s.1.2), s.1.1, s.2)) fun x => by
            show _ * _ * _ = 1 * _ * (_ * _); ring))).trans (le_of_eq ?_)
        rw [CompatibleReduction]; ring
      · rw [one_mul]
        rcases (h.nonneg2 T).eq_or_lt with h0 | h0
        · simpa [← h0] using nn _
        simp only
        rw [← le_div_iff₀' h0]
        refine lo _ _ fun T' S hS R => ?_
        rw [div_mul_eq_mul_div, le_div_iff₀' h0, ← h.mul]
        exact hi (ofFunction (up f T.f) * U) (T * T') S hS (((RatRestricts.refl2 (up f T.f)).mul R).trans
          (RatRestricts.sub' (S := tensor2 (up f T.f) (tensor2 (tensor2 (1 : FiniteTensor K W).f U.f) S.f))
          (T := tensor2 (tensor2 (up f T.f) U.f) S.f) (fun _ s => ((s.1, s.2.1.2), s.2.2)) fun x => by
            show _ * (1 * _ * _) = _ * _ * _; ring)))
  exact ⟨φ', h', fun S hS => by simpa [h'.one] using H _ (Or.inl ⟨S, hS, rfl⟩),
    fun T => by simpa [h'.one] using H _ (Or.inr ⟨T, rfl⟩)⟩

def push (σ : W → V) (T : (W → X) → K) (z : V → W → X) : K := T fun w => z (σ w) w

lemma RatRestricts.push (σ : W → V) {S : (W → X) → K} {T : (W → Y) → K} (h : RatRestricts S T) :
    RatRestricts (push σ S) (push σ T) := by
  obtain ⟨A, hA⟩ := h
  rcases isEmpty_or_nonempty Y with e | ⟨⟨hyNonneg⟩⟩
  · exact ⟨0, fun x => by simp [TensorRestrictions.push, hA]⟩
  refine ⟨fun v s t => ∏ w, if σ w = v then A w (s w) (t w) else indicator2 (t w = hyNonneg), fun x => ?_⟩
  simp only [TensorRestrictions.push, hA]
  refine Fintype.sum_of_injective (fun η v w => if σ w = v then η w else hyNonneg)
    (fun a b e => funext fun w => by simpa using congrFun (congrFun e (σ w)) w) _ _
    (fun y hy => by_contra fun hc => hy ⟨fun w => y (σ w) w, funext fun v => funext fun w => ?_⟩)
    fun η => ?_
  · have := prod_ne_zero_iff.1 (prod_ne_zero_iff.1 (left_ne_zero_of_mul hc) v (mem_univ _)) w
      (mem_univ _)
    by_cases q : σ w = v
    · simp [q]
    · simp only [q, if_false] at this ⊢
      exact (by_contra fun e => this (boolIndicator_of_false e) : y v w = hyNonneg).symm
  · rw [prod_comm]
    simp only [if_true]
    congr 1
    refine prod_congr rfl fun w _ => ?_
    rw [Fintype.prod_eq_single (σ w) fun v hVNeSigmaW => by simp [hVNeSigmaW.symm]]; simp

theorem SubFamily.exists_extension_of_left_inverses (h : SubFamily φ) (f : V → W) {n : ℕ} (hn : 0 < n) (σ : ℕ → W → V)
    (hσ : ∀ ω v, σ ω (f v) = v) : ∃ φ' : FiniteTensor K W → ℝ, SubFamily φ' ∧
      (∀ T : FiniteTensor K V, φ T ≤ φ' (ofFunction fun z : W → T.X => T.f fun v => z (f v))) ∧
      (∀ u v, d φ' (f u) (f v) = d φ u v) ∧
      ∀ a b, n * d φ' a b ≤ ∑ ω ∈ range n, d φ (σ ω a) (σ ω b) := by
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨φ', h', H1, H2⟩ := h.ext' f (σ 0) (hσ 0)
    (fun S => (∏ ω ∈ range n, φ (ofFunction (push (σ ω) S.f))) ^ (n:ℝ)⁻¹)
    (by rw [prod_eq_one (f := fun ω => φ (ofFunction (push (σ ω) (1 : FiniteTensor K W).f))) fun ω _ =>
          le_antisymm (h.single_coordinate_le_one default fun _ => 1)
          (h.one_le_height _ (fun _ _ => ()) one_ne_zero), Real.one_rpow])
    (fun S T => by
      rw [← Real.mul_rpow (prod_nonneg fun _ _ => h.nonneg2 _) (prod_nonneg fun _ _ => h.nonneg2 _),
        ← prod_mul_distrib]
      congr 1
      refine prod_congr rfl fun ω _ => ?_
      rw [← h.mul']
      exact le_antisymm (h.sub2 (S := push _ (tensor2 S.f T.f))
        (fun _ s => (fun w => (s w).1, fun w => (s w).2)) fun _ => rfl)
        (h.sub2 (T := push _ (tensor2 S.f T.f)) (fun _ s w => (s.1 w, s.2 w)) fun _ => rfl))
    fun T S R => by
      rw [Real.le_rpow_inv_iff_of_pos (h.nonneg2 _) (prod_nonneg fun _ _ => h.nonneg2 _) n0,
        Real.rpow_natCast]
      refine le_trans (by simp) (prod_le_prod₀ (f := fun _ => φ T) (fun _ _ => h.nonneg2 _)
        fun ω _ => le_trans ?_ (h.upper_companion (R.push (σ ω))))
      exact h.sub2 (S := T.f) (fun _ s _ => s) fun x => by simp [push, up, hσ]
  have key : ∀ a b, n * d φ' a b ≤ ∑ ω ∈ range n, d φ (σ ω a) (σ ω b) := fun a b => by
    have := H1 (ofFunction (wittVariables K Bool a b b)) (Real.rpow_pos_of_pos (prod_pos fun ω _ => one_pos.trans_le
      (h.one_le_height _ (fun _ _ => true) (by simp [push, wittVariables]))) _)
    rw [Real.le_rpow_inv_iff_of_pos (h'.nonneg2 _) (prod_nonneg fun _ _ => h.nonneg2 _) n0,
      h'.triple_eq_bool_eq_two_rpow, ← Real.rpow_mul two_pos.le, mul_comm] at this
    refine le_of_two_rpow_le_two_rpow (this.trans ?_)
    rw [Real.rpow_sum_of_pos two_pos]
    refine prod_le_prod₀ (fun _ _ => h.nonneg2 _) fun ω _ => ?_
    have := h.exists_basis_rank_le_card_sq (X := Bool) (r := 1) (by simp) (σ ω a) (σ ω b)
      (fun (s : W → Bool) i => indicator2 (s a = i)) fun s i => indicator2 (i = s b)
    simp only [sum_indicator_eq_mul, one_mul] at this
    exact le_trans (h.sub2 (fun _ s => s) fun x => by simp [push, wittVariables]) this
  refine ⟨φ', h', H2, fun u v => le_antisymm (le_of_mul_le_mul_left ((key ..).trans ?_) n0)
    (le_of_two_rpow_le_two_rpow ?_), key⟩
  · simp [hσ]
  · rw [d, d, ← h.triple_eq_bool_eq_two_rpow, ← h'.triple_eq_bool_eq_two_rpow]; exact H2 (ofFunction (wittVariables K Bool u v v))

lemma SubFamily.sum_distance_two_cutoffs (h : SubFamily φ) {k k' n : ℕ} (h1 : k ≤ k') (h2 : k' ≤ n) (a b x : V) :
    ∑ ω ∈ range n, d φ (if ω < k then a else x) (if ω < k' then b else x) =
      k * d φ a b + (k' - k) * d φ x b := by
  have c : ∀ k ≤ n, ∑ ω ∈ range n, (if ω < k then (1:ℝ) else 0) = k := fun k hk => by
    rw [sum_boole, show (range n).filter (· < k) = range k by ext; simp; omega, card_range]
  rw [← c k (h1.trans h2), ← c k' h2, ← sum_sub_distrib, sum_mul, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun ω _ => ?_
  split_ifs <;> simp [h.d_self]; omega

end TensorRestrictions
