/- Reading edition
Proves that separated row additions preserve linear independence and local frames, then
combines adaptation and local representation estimates to establish transfer laws.
-/

import P.NumberFields.B.BoundedSlopeProofDependencies
import P.NumberFields.A.AdmissibleValueContextInequalitiesPart3

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone
open ArithmeticCore.E (IntegerObservable IsAdapted renameFamily2)
open ArithmeticCore.E.InfiniteDepthScaling (map_mem2 SeparatedByPoints)

namespace UniversalLocalFactorNetworkLaws

theorem linear_independent_row_add {K V σ B : Type} [Field K] [AddCommGroup V] [Module K V] [Finite σ]
    [DecidableEq σ] [Fintype B] {top bot : B → σ} (hsep : SeparatedByPoints top bot) (t : B → K) {v : σ → V}
    (hWitness : LinearIndependent K v) :
    LinearIndependent K fun α => v α + ∑ β, if top β = α then t β • v (bot β) else 0 := by
  have := Fintype.ofFinite σ
  rw [Fintype.linearIndependent_iff] at hWitness ⊢
  intro g hg
  set g' : σ → K := fun γ => g γ + ∑ β, if bot β = γ then g (top β) * t β else 0 with hg'
  have e1 : ∑ α, g α • (v α + ∑ β, if top β = α then t β • v (bot β) else 0) =
      ∑ α, g α • v α + ∑ β, g (top β) • t β • v (bot β) := by
    simp only [smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_ite, _root_.smul_zero]
    congr 1
    rw [Finset.sum_comm]
    simp
  have e2 : ∑ γ, g' γ • v γ = ∑ γ, g γ • v γ + ∑ β, g (top β) • t β • v (bot β) := by
    simp only [hg', add_smul, Finset.sum_add_distrib, Finset.sum_smul, ite_smul, _root_.zero_smul]
    congr 1
    rw [Finset.sum_comm]
    simp [mul_smul]
  have h0 := hWitness g' (by rw [e2, ← e1, hg])
  have htop : ∀ β, g (top β) = 0 := by
    intro β
    have hSepNe : ∀ β', ¬bot β' = top β := fun β' h => hsep.2 β β' h.symm
    simpa [hg', hSepNe] using h0 (top β)
  intro γ
  simpa [hg', htop] using h0 γ

theorem row_add_neg_cancel {R 𝒜 σ B : Type} [CommRing R] [Fintype B] [DecidableEq σ] {top bot : B → σ}
    (hsep : SeparatedByPoints top bot) (c : B → R) (w : σ → 𝒜 → R) :
    addRowsWithCoefficients top bot (-c) (addRowsWithCoefficients top bot c w) = w := by
  funext α l
  have hb : ∀ β, addRowsWithCoefficients top bot c w (bot β) l = w (bot β) l := fun β => by
    simp [addRowsWithCoefficients, hsep.2 _ β]
  simp only [addRowsWithCoefficients] at hb ⊢
  simp only [hb, Pi.neg_apply]
  rw [add_assoc, ← Finset.sum_add_distrib, add_eq_left]
  exact Finset.sum_eq_zero fun β _ => by split_ifs <;> ring

theorem compatible_row_add_of_separated {A : LocalExpansionData} {𝒜 σ B : Type} [Finite σ] [DecidableEq σ] [Fintype B] (P : A.pairConsistencyIndicator)
    {top bot : B → σ} (hsep : SeparatedByPoints top bot) (c : B → A.CoordPolynomial) {w : σ → 𝒜 → A.CoordPolynomial} (h : IsFrameAtPrime P w) :
    IsFrameAtPrime P (addRowsWithCoefficients top bot c w) := by
  unfold IsFrameAtPrime IsFrame2 at h ⊢
  convert linear_independent_row_add hsep (fun β => (P.2 (c β)).coeff 0) h using 1
  funext α l
  simp only [Matrix.of_apply, addRowsWithCoefficients, map_add, map_sum, Finset.sum_apply, Pi.add_apply]
  rw [← WittVector.constantCoeff_apply, map_add, map_sum]
  simp only [apply_ite, map_mul, map_zero, WittVector.constantCoeff_apply, ite_apply, Pi.smul_apply,
    Pi.zero_apply, smul_eq_mul]

theorem local_frame_row_add_iff {A : LocalExpansionData} {𝒜 σ B : Type} [Finite σ] [DecidableEq σ] [Fintype B]
    (P : A.pairConsistencyIndicator) {top bot : B → σ} (hsep : SeparatedByPoints top bot) (c : B → A.CoordPolynomial) (w : σ → 𝒜 → A.CoordPolynomial) :
    IsFrameAtPrime P (addRowsWithCoefficients top bot c w) ↔ IsFrameAtPrime P w := by
  refine ⟨fun h => ?_, compatible_row_add_of_separated P hsep c⟩
  simpa [row_add_neg_cancel hsep c w] using compatible_row_add_of_separated P hsep (-c) h

theorem adapted_inverse_rename_of_left_inverse {𝒜 : Type} {Z : 𝒜 → IntegerObservable} {φ ψ : (𝒜 → ℤ) → 𝒜 → ℤ} {g : finiteRenamingGroup} {π : ℝ}
    (hoff : IsAdapted (renameFamily2 g Z) (map_mem2 φ Z) π) (hψ : ∀ v, ψ (φ v) = v) : IsAdapted (renameFamily2 g⁻¹ Z) (map_mem2 ψ Z) π := by
  let e : SampleDomain ≃ᵐ SampleDomain :=
    { toEquiv := g.1, measurable_toFun := measurable_renaming g, measurable_invFun := measurable_renaming g⁻¹ }
  have hP : pairConsistencyIndicator.map e = pairConsistencyIndicator := map_renaming_eq_self g
  unfold IsAdapted PrimeCoordinates.prob at hoff ⊢
  refine le_trans (measureReal_mono (s₂ := e ⁻¹' {ω | ∃ α, renameFamily2 g Z α ω ≠ map_mem2 φ Z α ω})
    fun ω hω => ?_) (le_of_eq_of_le ?_ hoff)
  · obtain ⟨β, hβ⟩ := hω
    by_contra hc
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, not_exists, not_not] at hc
    have hWitness : (fun α => Z α ω) = φ fun α => Z α (g.1 ω) := funext fun α => by
      simpa [renameFamily2, map_mem2, e] using hc α
    apply hβ
    change Z β (g.1 ω) = ψ (fun α => Z α ω) β
    rw [hWitness, hψ]
  · simp only [Measure.real]
    rw [← e.map_apply, hP]

theorem mono_error_antitone_parameter {A : LocalExpansionData} {n : ℕ} (S : IntervalDimensionModel A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] {P : A.pairConsistencyIndicator} {Z : 𝒜 → IntegerObservable} {w : σ → 𝒜 → A.CoordPolynomial} {a : σ × Fin n → ℝ≥0} {y : A.M.F}
    {e e' p p' : ℝ} (h : S.IsFrameApproximationAtPrime P Z w a y e p) (he : e ≤ e') (hp : p' ≤ p) :
    S.IsFrameApproximationAtPrime P Z w a y e' p' :=
  ⟨h.1, fun E hE => (h.2 E ⟨hE.1, hE.2.trans hp⟩).trans he⟩

theorem zero_weights_zero_target {A : LocalExpansionData} {n : ℕ} (S : IntervalDimensionModel A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] {P : A.pairConsistencyIndicator} (hP : P ∈ S.W) (Z : 𝒜 → IntegerObservable) {w : σ → 𝒜 → A.CoordPolynomial} (hw : IsFrameAtPrime P w)
    (p : ℝ) : S.IsFrameApproximationAtPrime P Z w 0 0 0 p := by
  refine ⟨hw, fun E hE => ?_⟩
  have hξ := (S.cont P hP).spanningFamily.smul E (Matrix.of fun α l => P.2 (w α l)) 0 0 hE.1 hw
  have hr := LocalExpansionData.reduce_smul P (0 : ℝ≥0) (0 : A.M.F)
  rw [_root_.smul_zero] at hξ
  simp only [MetricCone.zero_smul'] at hr hξ
  have hXiZero : S.point2 w 0 P E = 0 := hξ
  rw [hr, hXiZero, dist_self]

end UniversalLocalFactorNetworkLaws

open UniversalLocalFactorNetworkLaws in
theorem value_representation_reduction : transferInputReduction := by
  intro hPrimeDensity transfer point move hSwitch hStep A n K hN 𝒜 σ _ _ _ _ Z w
  have hL := hStep K hN
  have hM := hPrimeDensity K.S
  have hπ : 0 < K.π := hN.piBound2.1
  have hMuBound : K.S.levelBounds3 ≤ K.μ := by
    have hQ : (1 : ℝ) ≤ (K.Q : ℝ) ^ 20 :=
      one_le_pow₀ (by exact_mod_cast (by linarith [hN.Q_lower_bound] : 1 ≤ K.Q))
    nlinarith [hN.levelBounds3.1, hN.levelBounds3.2.1]
  have hμ : 0 ≤ K.μ := hN.levelBounds3.1.trans hMuBound
  have hSmall : K.S.translateWitt ≤ 1 := by
    have hQ : (1 : ℝ) ≤ (K.Q : ℝ) ^ 60 :=
      one_le_pow₀ (by exact_mod_cast (by linarith [hN.Q_lower_bound] : 1 ≤ K.Q))
    exact hN.tr.1.trans (div_le_one_of_le₀ hQ (by positivity))
  refine
    { mono := ?_, carry := ?_, back := ?_, box := ?_, smul := ?_, hCardBound4 := ?_, zero := ?_,
      shearMatrix := ?_, hSwitch := ?_ }
  · intro a y e e' i i' c c' h he hi hc
    refine ⟨hL.mono c c' y h.1 hc, hM.mono h.2
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hμ) fun P _ hq => mono_error_antitone_parameter K.S hq he
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hπ.le)⟩
  · intro 𝒜' _ _ Z' φ w' g a y e i i' c hloc hoff hCompat34 h
    refine ⟨(hL.mv g y h.1.1).2.2.1 c h.1, hM.mono h.2 le_rfl fun P hP hq => ?_⟩
    have h' := (move K.S P Z w a y e _ hP hq).carry Z' φ w' g _ hloc hoff hCompat34
    have hc : ((i + i' : ℕ) : ℝ) * K.π - i' * K.π = i * K.π := by push_cast; ring
    rwa [hc] at h'
  · intro φ ψ w' g a y e i c hloc hoff hψ hCompat34 h
    refine ⟨(hL.mv g⁻¹ y h.1.1).2.2.1 c h.1, hM.mono h.2 le_rfl fun P hP hq => ?_⟩
    have h' := (move K.S P Z w a y e _ hP hq).carry Z ψ w' g⁻¹ _ hloc (adapted_inverse_rename_of_left_inverse hoff hψ) hCompat34
    have hc : ((i + 1 : ℕ) : ℝ) * K.π - K.π = i * K.π := by push_cast; ring
    rwa [hc] at h'
  · intro a b y y' e e' i c c' h h' hcc
    have hQPow : K.Q ^ 60 ≤ K.Q ^ 200 := Nat.pow_le_pow_right (by linarith [hN.Q_lower_bound]) (by norm_num)
    have hlo : K.S.ActiveKeysBounded y := hL.low c y h.1 ((Nat.le_add_right c c').trans (hcc.trans hQPow))
    have hLow : K.S.ActiveKeysBounded y' := hL.low c' y' h'.1 ((Nat.le_add_left c' c).trans (hcc.trans hQPow))
    refine ⟨hL.box c c' y y' h.1 h'.1 hcc, hM.mono (hM.and (hM.and h.2 h'.2)
      (transfer K.S y y' hlo hLow).2.2) ?_ fun P hP hq => ?_⟩
    · push_cast
      linarith
    · exact mono_error_antitone_parameter K.S ((move K.S P Z w a y e _ hP hq.1.1).box b y' e' _ hq.1.2 hq.2.2.1)
        (by linarith) le_rfl
  · intro a y e i c N h
    refine ⟨hL.mono (N * c) ((N + 1) * c) _ (hL.smul N c y h.1)
      (Nat.mul_le_mul_right c (Nat.le_succ N)), hM.mono h.2 ?_ fun P hP hq => ?_⟩
    · refine mul_le_mul_of_nonneg_right ?_ hμ
      exact_mod_cast Nat.le_mul_of_pos_left c (Nat.succ_pos N)
    · have h' := (move K.S P Z w a y e _ hP hq).smul (N : ℝ≥0)
      rwa [NNReal.coe_natCast] at h'
  · intro a y e i hs h
    refine ⟨hL.hCardBound4 y hs, hM.mono h.2 le_rfl fun P hP hq => ?_⟩
    have h' := (move K.S P Z w a y e _ hP hq).smul (K.k : ℝ≥0)
    rwa [NNReal.coe_natCast] at h'
  · intro i hw
    refine ⟨hL.zero, ?_⟩
    have h0 := hM.of_forall (q := fun P => K.S.IsFrameApproximationAtPrime P Z w 0 0 0 (i * K.π))
      fun P hP => zero_weights_zero_target K.S hP Z (hw P) _
    simpa [IntervalDimensionModel.IsWittRepresentation] using h0
  · intro B _ top bot c a y e i m hsep hc
    refine and_congr Iff.rfl ⟨fun h => hM.mono h le_rfl fun P hP hq => ?_,
      fun h => hM.mono h le_rfl fun P hP hq => ?_⟩
    · have hw : IsFrameAtPrime P w := (local_frame_row_add_iff P hsep c w).1 hq.1
      refine ⟨hw, fun E hE => ?_⟩
      rw [← ((point K.S P w E hP hw hE.1).shearMatrix top bot c hsep).2 a hc]
      exact hq.2 E hE
    · refine ⟨compatible_row_add_of_separated P hsep c hq.1, fun E hE => ?_⟩
      rw [((point K.S P w E hP hq.1 hE.1).shearMatrix top bot c hsep).2 a hc]
      exact hq.2 E hE
  · intro a y e i c h
    exact (hSwitch K.S Z).rep w a y e _ _ h.2

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
