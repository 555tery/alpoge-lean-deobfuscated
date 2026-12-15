/- Reading edition
Combines prime unit invertibility, step-count logarithmic bounds, and exponential
coefficient estimates to construct finite renaming actions realizing frame shifts and
transfer approximations.
-/

import P.ExplicitBounds.C.ChainIndexWeightsAndShears
import P.ExplicitBounds.M.MultiShearRenamingAndInvariance

open scoped NNReal BigOperators
noncomputable section
namespace ArithBounds.InfiniteDepthScaling
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

variable {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : ScaleParameters d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem isUnit_prime_zmod_pow {q P : Nat.Primes} (h : P ≠ q) (k : ℕ) :
    IsUnit (((q : ℕ) : ZMod ((P : ℕ) ^ k))) :=
  (ZMod.isUnit_iff_coprime _ _).2 <|
    ((Nat.coprime_primes q.2 P.2).2 fun e => h (Subtype.ext e.symm)).pow_right k

theorem inv_action_of_transfer_close (h : K.NumericalBounds3) (hs : DepthWeightBounds K dep τ)
    (R : ChainFrame K dep τ) (q : Nat.Primes) (m : ℕ) (g : finiteRenamingGroup)
    (hoff : FamilyDisagreementBound (renameFamily g R.Z) (transformFrame (chainPrefixTransform K dep τ (((q : ℕ) : ℤ) ^ m)) R.Z) (K.π
        / 4)) :
    Symmetrization.IndepApproxExists K.level R.I R.eventual_base_mem g⁻¹ (10 * K.π) 1 := by
  set u : ℤ := ((q : ℕ) : ℤ) ^ m
  set L : IsPlaneNorm dep → IntRandomVariable :=
      fun β ω => transformFrame (chainPrefixTransform K dep τ u) R.Z (endpointIndex K dep τ β) ω
  have hπ : 0 < K.π := h.pi_lower_bounds.1
  obtain ⟨B, hB, hOutsideB⟩ := (ScaleParameters.frame_conditions_of_size_bounds h (g := 1) (Z' := R.Z ∘ Sum.inr)
    (box_law_restrict R.Z (extendedFrameSize K dep) 0 R.hCoordFamily Function.Embedding.inr)
    (fun α => (scaleAt_mem_sizes_and_ge_base h (.inr α)).2) (card_indexTypes_le_pow h hs).2.2).1
  have hQuarterPiBound : FamilyDisagreementBound L (renameFamily g R.eventual_base_mem) (K.π / 4) :=
    coupled_symm _ _ _ (coupled_map _ _ _ hoff fun β v => v (endpointIndex K dep τ β))
  refine ⟨insert q B, ?_, fun P hP hPNotMemInsert => ?_⟩
  · have : ((insert q B).card : ℝ) ≤ B.card + 1 := by exact_mod_cast Finset.card_insert_le q B
    linarith
  have hPNeQ : P ≠ q := fun e => hPNotMemInsert (e ▸ Finset.mem_insert_self q B)
  obtain ⟨E₀, hEZero⟩ := hOutsideB P hP fun h => hPNotMemInsert (Finset.mem_insert_of_mem h)
  obtain ⟨E, hE, hind⟩ := (Symmetrization.symmetrization_laws_hold coupling_laws_hold height_prime_laws_hold
      TowerApproximation2.general_approximation_statements).2.2.2.2.2.2.1 _
    (R.Z ∘ Sum.inr) R.I R.I' E₀ K.π (fun α => R.rightDepends α) R.hDisjoint7 hEZero
  let U := (isUnit_prime_zmod_pow hPNeQ n).unit ^ m
  let f : SignedDigitExpansion dep → (ChainPosition K dep → ℤ) → ℤ := fun β => (transfer_embed_false_decomp hs u β).choose
  let Y : PrimeCoordinates.Locality.localConfig R.I → ChainPosition K dep → ℤ :=
    fun c x => R.Z (.inl x) (extend2 R.I c)
  let w : IsPlaneNorm dep → (ZMod ((P : ℕ) ^ n))ˣ := fun α =>
    if α.2 then 1 else U ^ chainLength2 K τ (G.SignedDigitExpansion.slot α.1)
  let s : PrimeCoordinates.Locality.localConfig R.I → IsPlaneNorm dep → ZMod ((P : ℕ) ^ n) := fun c α =>
    if α.2 then 0 else ((f α.1 (Y c) : ℤ) : ZMod ((P : ℕ) ^ n))
  let e : PrimeCoordinates.Locality.localConfig R.I →
      (IsPlaneNorm dep → ZMod ((P : ℕ) ^ n)) ≃ (IsPlaneNorm dep → ZMod ((P : ℕ) ^ n)) :=
    fun c => Equiv.piCongrRight fun α => (Units.mulLeft (w α)).trans (Equiv.addLeft (s c α))
  obtain ⟨hU, hI⟩ := PrimeCoordinates.Indep.shearMatrix hE.1 hind e
  let E₁ : IsPlaneNorm dep → SampleDomain → ZMod ((P : ℕ) ^ n) := fun α ω =>
    e (PrimeCoordinates.restrictTo R.I ω) (fun α => E α ω) α
  have key : ∀ ω, (∀ α, E α ω = ((R.Z (.inr α) ω : ℤ) : ZMod ((P : ℕ) ^ n))) → ∀ β,
      E₁ β ω = ((L β ω : ℤ) : ZMod ((P : ℕ) ^ n)) := by
    rintro ω hω ⟨β, _ | _⟩
    · have hY : Y (PrimeCoordinates.restrictTo R.I ω) = (fun α => R.Z α ω) ∘ Sum.inl :=
        funext fun x => PrimeCoordinates.Locality.apply_extend_restrict (R.leftDepends x) ω
      change s (PrimeCoordinates.restrictTo R.I ω) (β, false) + (w (β, false) : ZMod ((P : ℕ) ^ n)) *
        E (β, false) ω = _
      simp only [s, w, L, U, transformFrame, Bool.false_eq_true, ↓reduceIte, hY, hω,
        (transfer_embed_false_decomp hs u β).choose_spec (fun α => R.Z α ω)]
      push_cast [Units.val_pow_eq_pow_val, IsUnit.unit_spec, u]
      ring
    · change s (PrimeCoordinates.restrictTo R.I ω) (β, true) + (w (β, true) : ZMod ((P : ℕ) ^ n)) *
        E (β, true) ω = _
      simp [s, w, L, hω, transformFrame, endpointIndex, chainPrefixTransform]
  have hEOneMeasure : NondegenerateModApprox ((P : ℕ) ^ n) L E₁ K.π := by
    refine ⟨hU, le_trans (MeasureTheory.measureReal_mono fun ω hω => ?_) hE.2⟩
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra hc
    push Not at hc
    obtain ⟨α, hα⟩ := hω
    exact hα (key ω hc α)
  have hEOneAux := mod_approx_rename _ (renameFamily g R.eventual_base_mem) E₁ _ (mod_approx_of_coupled _ _ _ E₁ K.π (K.π /
      4) hEOneMeasure hQuarterPiBound)
    (fun β => (R.hCoordFamily.1 (endpointIndex K dep τ β)).rename2 g) g⁻¹
  have hInvActionCancel : renameFamily g⁻¹ (renameFamily g R.eventual_base_mem) = R.eventual_base_mem := by
    funext β
    change rename2 (g⁻¹ * g) (R.eventual_base_mem β) = R.eventual_base_mem β
    rw [inv_mul_cancel]
    rfl
  rw [hInvActionCancel] at hEOneAux
  refine ⟨fun α => rename2 g⁻¹ (E₁ α), mod_approx_mono _ _ _ _ _ hEOneAux (by linarith), ?_⟩
  have hfix : (fun ω α => rename2 g⁻¹⁻¹ (rename2 g⁻¹ (E₁ α)) ω) = fun ω α => E₁ α ω := by
    funext ω α
    change rename2 (g⁻¹⁻¹ * g⁻¹) (E₁ α) ω = E₁ α ω
    rw [inv_mul_cancel]
    rfl
  rwa [hfix]

namespace PrimeStepConditions
variable {R : ChainFrame K dep τ} {q : Nat.Primes} {m : ℕ}

private theorem mul_stepCount_log_prime_bounds (h : K.NumericalBounds3) (hs : DepthWeightBounds K dep τ)
    (hg : PrimeStepConditions R q m) (l : ι) :
    τ l * K.J ≤ (m * chainLength2 K τ l : ℕ) * Real.log (q : ℕ) ∧
      (m * chainLength2 K τ l : ℕ) * Real.log (q : ℕ) ≤ 2 * K.J := by
  obtain ⟨-, hr, hlo, hhi⟩ := stepCount_bounds hs l
  have hTauNonneg : (0 : ℝ) ≤ τ l := (τ l).coe_nonneg
  have hr' : (chainLength2 K τ l : ℝ) ≤ (K.Q : ℝ) ^ 13 + 1 := by exact_mod_cast hr
  have hQ := h.hundred_mul_q_pow_le_real (i := 0) (j := 13) (by norm_num)
  have hQPowMulEqJ : (K.Q : ℝ) ^ 13 * K.chainSpacing = K.J := h.q_pow_mul_chain_spacing
  have hb : (K.Q : ℝ) ^ 13 * (K.J / (K.Q : ℝ) ^ 60) = K.J / (K.Q : ℝ) ^ 47 :=
    h.q_pow_mul_div_q_pow K.J (by norm_num)
  have hb' : 100 * (K.J / (K.Q : ℝ) ^ 47) ≤ K.chainSpacing :=
    h.hundred_mul_div_q_pow_le h.j_pos.le (by norm_num)
  have hX := h.scaleWidthBound.1
  have hL := h.chain_spacing_pos
  rw [Nat.cast_mul, mul_comm (m : ℝ), mul_assoc]
  have hx0 : 0 ≤ (m : ℝ) * Real.log (q : ℕ) := by nlinarith [hg.lo]
  constructor
  · nlinarith [mul_le_mul hlo hg.lo (by nlinarith) (by positivity), mul_le_mul_of_nonneg_left
      (h.q_pow_pos 13).le hTauNonneg]
  · nlinarith [mul_le_mul hr' (hg.hi.trans (by linarith : _ ≤ K.chainSpacing)) hx0 (by positivity)]

private theorem shift_coeff_exp_le_target_exp (h : K.NumericalBounds3) (hs : DepthWeightBounds K dep τ)
    (hg : PrimeStepConditions R q m) {z : ι → ℤ}
    (hz : withinShiftBounds K q (fun l => m * chainLength2 K τ l) z) (β : SignedDigitExpansion dep) :
    |(z (G.SignedDigitExpansion.slot β) : ℝ)| * Real.exp (extendedFrameSize K dep (.inr (β, true)) + K.scaleSq) ≤
      Real.exp (extendedFrameSize K dep (endpointIndex K dep τ (β, false))) := by
  set r := chainLength2 K τ (G.SignedDigitExpansion.slot β)
  have hW : extendedFrameSize K dep (endpointIndex K dep τ (β, false)) = K.errorTerm + r * K.chainSpacing :=
    scaleAt_chainIndex β (stepCount_bounds hs _).2.1
  have hr : (1 : ℝ) ≤ r := by exact_mod_cast (stepCount_bounds hs _).1
  have hq : (0 : ℝ) < (q : ℕ) := Nat.cast_pos.2 q.2.pos
  have hQPowLeExp : ((q : ℕ) : ℝ) ^ (m * r) ≤ Real.exp (r * K.chainSpacing) := by
    rw [← Real.exp_log (pow_pos hq _), Real.log_pow, Real.exp_le_exp, Nat.cast_mul]
    have := mul_le_mul_of_nonneg_left (hg.hi.trans (sub_le_self _ h.scaleWidthBound.1))
      (by positivity : (0 : ℝ) ≤ r)
    linarith
  rw [hW, show extendedFrameSize K dep (.inr (β, true)) = K.scaleSq from rfl]
  calc |(z (G.SignedDigitExpansion.slot β) : ℝ)| * Real.exp (K.scaleSq + K.scaleSq)
      ≤ Real.exp (r * K.chainSpacing) * Real.exp (K.J / (K.Q : ℝ) ^ 12) *
          Real.exp (K.scaleSq + K.scaleSq) := by gcongr; exact (hz _).trans (by gcongr)
    _ ≤ Real.exp (K.errorTerm + r * K.chainSpacing) := by
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      linarith [h.scaleWidthBound.2.2.2.1]

theorem chain_length_bounds_and_exists_renaming (h : K.NumericalBounds3) (hs : DepthWeightBounds K dep τ) (hg :
    PrimeStepConditions R q m) :
    (∀ l, τ l * K.J ≤ (m * chainLength2 K τ l : ℕ) * Real.log (q : ℕ) ∧
        (m * chainLength2 K τ l : ℕ) * Real.log (q : ℕ) ≤ 2 * K.J) ∧
      ∃ mv : (ι → ℤ) → finiteRenamingGroup, mv 0 = 1 ∧
        ∀ z, withinShiftBounds K q (fun l => m * chainLength2 K τ l) z →
          FamilyDisagreementBound (renameFamily (mv z) R.Z) (transformFrame (endpointShear K dep τ z) R.Z) K.π ∧
            FamilyDisagreementBound (renameFamily (mv z) R.eventual_base_mem) (G.survives dep z R.eventual_base_mem) K.π := by
  refine ⟨hg.mul_stepCount_log_prime_bounds h hs, ?_⟩
  have hsep : separatedShearIndices (fun β : SignedDigitExpansion dep => endpointIndex K dep τ (β, false))
      fun β => (.inr (β, true) : ExtendedFrameIndex K dep) :=
    ⟨fun β β' e => (Prod.mk.inj (embed_injective hs e)).1,
      fun β β' e => Bool.false_ne_true (Prod.mk.inj (embed_injective hs e)).2⟩
  have hex : ∀ z, ∃ g : finiteRenamingGroup, withinShiftBounds K q (fun l => m * chainLength2 K τ l) z →
      FamilyDisagreementBound (renameFamily g R.Z) (transformFrame (endpointShear K dep τ z) R.Z) K.π := fun z => by
    by_cases hz : withinShiftBounds K q (fun l => m * chainLength2 K τ l) z
    · obtain ⟨g, hg'⟩ := h.exists_renaming_approx_multiShear (fun β => z (G.SignedDigitExpansion.slot β)) hsep hs.cardLe
        R.hCoordFamily (hg.shift_coeff_exp_le_target_exp h hs hz)
      exact ⟨g, fun _ => hg'.trans (by linarith [h.pi_lower_bounds.1])⟩
    · exact ⟨1, fun h => absurd h hz⟩
  classical
  refine ⟨fun z => if z = 0 then 1 else (hex z).choose, by simp, fun z hz => ?_⟩
  have key : FamilyDisagreementBound (renameFamily (if z = 0 then 1 else (hex z).choose) R.Z)
      (transformFrame (endpointShear K dep τ z) R.Z) K.π := by
    split_ifs with h0
    · subst h0
      have e : transformFrame (endpointShear K dep τ 0) R.Z = R.Z := by
        funext x ω
        simp [transformFrame, endpointShear, coordinateShear]
      rw [e, show renameFamily 1 R.Z = R.Z from rfl]
      simp [FamilyDisagreementBound, PrimeCoordinates.prob, h.pi_lower_bounds.1.le]
    · exact (hex z).choose_spec hz
  refine ⟨key, ?_⟩
  have e : G.survives dep z R.eventual_base_mem =
      fun α ω => transformFrame (endpointShear K dep τ z) R.Z (endpointIndex K dep τ α) ω := by
    funext α ω
    have e := congrFun (topShear_comp_embed hs z fun x => R.Z x ω) α
    rcases α with ⟨β, _ | _⟩ <;> simpa [G.survives, ChainFrame.eventual_base_mem, transformFrame] using e.symm
  rw [e]
  exact coupled_map _ _ _ key fun α v => v (endpointIndex K dep τ α)

end PrimeStepConditions

end ArithBounds.InfiniteDepthScaling
