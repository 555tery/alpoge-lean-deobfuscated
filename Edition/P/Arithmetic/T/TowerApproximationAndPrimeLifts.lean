/- Reading edition
Derives explicit approximation exponents at each tower level and combines uniform lift
bounds with scale assumptions to obtain prime combination lifts.
-/

module

public import P.CoordinateModels.S.SeparatedIntervalFrameApproximation
public import P.PrimeCoordinates.R.RationalLiftAndBoxApproximationConditions
public import P.PrimeCoordinates.T.TransferLiftAndCoordinateHypotheses
public import P.PrimeCoordinates.T.TransferInitialSumProductState
public import P.PrimeCoordinates.T.TransferSymmetricSumProductIteration
public import P.PrimeCoordinates.T.TransferFourPointLiftInduction
public import P.PrimeCoordinates.G.GradedBoxLiftInductionTransfer

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.canTransfer
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone

section OrderedLevels
variable [K : logT] {A : ArithmeticModel} {d : DegreeTheory A} {C : ℝ} {n C₀ : ℕ}

theorem eventually_inv_log_pow_and_lam_pow_le {a a' c c' : ℕ} (ha : a' ≤ a) (hc : c ≤ c') : ∀ᶠ s : Sc in scaleFilter,
    s.invLogPow a ≤ s.invLogPow a' ∧ s.lam ^ c ≤ s.lam ^ c' := by
  filter_upwards [eventually_invPowers_pos_antitone, eventually_scale_pos] with s h₁ h₂
  exact ⟨h₁.2.1 ha, pow_le_pow_right₀ (by linarith [h₂.1, h₂.2.1]) hc⟩

theorem HasBoundedInputLifts.mono {j a a' c c' : ℕ} (h : HasBoundedInputLifts d n C₀ j a c) (ha : a' ≤ a) (hc : c ≤ c') :
    HasBoundedInputLifts d n C₀ j a' c' := by
  filter_upwards [h, eventually_inv_log_pow_and_lam_pow_le ha hc] with s H m 𝒮 V hV hb
  obtain ⟨y, hy, hl⟩ := H 𝒮 V hV hb
  exact ⟨y, hy.mono le_rfl m.2, hl.mono m.1 m.1⟩

theorem HasLinearBoxLiftBound.mono {C₁ : ℝ} {j a c c' : ℕ} (h : HasLinearBoxLiftBound d n C₀ C₁ j a c) (hc : c ≤ c') :
    HasLinearBoxLiftBound d n C₀ C₁ j a c' := by
  filter_upwards [h, eventually_inv_log_pow_and_lam_pow_le (le_refl a) hc] with s H m 𝒮 z h₁ h₂ L hL
  obtain ⟨y, hy, hl⟩ := H 𝒮 z h₁ h₂ L hL
  exact ⟨y, hy.mono le_rfl (by linarith [m.2]), hl⟩

def levelLiftExponent : ℕ → ℕ
  | 0 => 0
  | j + 1 => 2 * levelLiftExponent j + 1729
omit K in
theorem levelLiftExponent_add_eq (j : ℕ) : levelLiftExponent j + 1729 = 1729 * 2 ^ j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [levelLiftExponent, pow_succ]; omega

variable [Control (n : ℝ)] [Control (C₀ : ℝ)] [Control C]

theorem bounded_input_lifts_of_degree_estimates (hA : d.DegreeEstimates C) (h₀ : 10 ≤ C₀) :
    ∀ j ≤ n, ∀ a, 1755 ^ j * (a + 3) ≤ K.al → levelLiftExponent j ≤ K.be → HasBoundedInputLifts d n C₀ j a (levelLiftExponent j) := by
  intro j
  induction j with
  | zero => exact fun _ a _ _ => hasBoundedInputLifts_zero hA a
  | succ j ih =>
    intro hj a₅ hAlLower hbe
    have pos : 1 ≤ 1755 ^ j := Nat.one_le_pow _ _ (by norm_num)
    have e : 1755 ^ (j + 1) * (a₅ + 3) = 1755 ^ j * (1755 * a₅ + 5265) := by ring
    have low : 1755 * a₅ + 5265 ≤ K.al := (Nat.le_mul_of_pos_left _ pos).trans (e ▸ hAlLower)
    rw [levelLiftExponent] at hbe ⊢
    obtain ⟨a₄, e₄, h₅⟩ := is_unit_of_componentwise_is_unit hA h₀ hj a₅ (by omega)
    obtain ⟨a₃, e₃, h₄⟩ := exists_transfer_parameters hA h₀ hj a₄ (by omega)
    obtain ⟨a₂, e₂, h₃⟩ := residue_zero_iff_exists_nsmul hA h₀ hj a₃ (by omega)
    obtain ⟨a₁, e₁, h₂⟩ := eq_zero_of_zsmul_eq_zero hA h₀ hj a₂ (by omega)
    have hc := ih (Nat.le_of_lt hj) a₁ ((Nat.mul_le_mul_left _ (by omega)).trans (e ▸ hAlLower)) (by omega)
    obtain ⟨c₂, f₂, k₂⟩ := h₂ (levelLiftExponent j) (by omega)
    obtain ⟨c₃, f₃, k₃⟩ := h₃ c₂ (by omega)
    obtain ⟨c₄, f₄, k₄⟩ := h₄ c₃ (by omega)
    obtain ⟨nextConstant, f₅, hFinalStep⟩ := h₅ c₄ (by omega)
    exact (hFinalStep (k₄ (k₃ (k₂ hc)) (hc.mono (by omega) (by omega)))).mono le_rfl (by omega)

theorem linear_box_lift_bound_of_degree_estimates (hA : d.DegreeEstimates C) (h₀ : 10 ≤ C₀) (C₁ : ℝ) [Control C₁] :
    ∀ j ≤ n, ∀ a, 1755 ^ j * (a + 12) ≤ K.al → levelLiftExponent j + 225 ≤ K.be → HasLinearBoxLiftBound d n C₀ C₁ j a (levelLiftExponent j + 224) := by
  intro j
  induction j with
  | zero => exact fun _ a _ _ => (graded_approximation_zero hA h₀ C₁ a).mono (Nat.zero_le _)
  | succ j ih =>
    intro hj a' hAlLower hbe
    have pos : 1 ≤ 1755 ^ j := Nat.one_le_pow _ _ (by norm_num)
    have e : 1755 ^ (j + 1) * (a' + 12) = 1755 ^ j * (1755 * a' + 21060) := by ring
    have low : 1755 * a' + 21060 ≤ K.al := (Nat.le_mul_of_pos_left _ pos).trans (e ▸ hAlLower)
    have hS : levelLiftExponent (j + 1) = 2 * levelLiftExponent j + 1729 := rfl
    obtain ⟨a, hASpec, h⟩ := graded_approximation_succ hA h₀ C₁ hj a' (by omega)
    have h₁ := bounded_input_lifts_of_degree_estimates hA h₀ (j + 1) hj a ((Nat.mul_le_mul_left _ (by omega)).trans hAlLower) (by omega)
    have h₂ := ih (Nat.le_of_lt hj) a ((Nat.mul_le_mul_left _ (by omega)).trans (e ▸ hAlLower)) (by omega)
    obtain ⟨c, hCEq, hc⟩ := h (levelLiftExponent (j + 1)) (by omega)
    exact hCEq ▸ hc h₁ (h₂.mono (by omega))

theorem eventually_level_bound (hA : d.DegreeEstimates C) (h₀ : 10 ≤ C₀) (C₁ : ℝ) [Control C₁] (hAlLower : 17 * 1755 ^ n ≤ K.al)
    {c : ℕ} (hc : 1729 * 2 ^ n ≤ c) (hbe : c ≤ K.be) : ∀ᶠ s : Sc in scaleFilter, ∀ j : Fin n,
    ∀ (𝒮 : StructuralData A n C₀ s) (z : ℝ), 10 * s.logSizeBound n C₀ ≤ z → z ≤ C₁ * s.J →
      HasBoxLawLifts d 𝒮 (fun p => (𝒮 p).T.G (j + 1)) z (s.invLogPow 5) (s.residueRatio * ((j : ℕ) + 1 : ℕ) * z + s.lam ^ c) := by
  refine eventually_all.2 fun j => ?_
  have h₁ : 1755 ^ ((j : ℕ) + 1) ≤ 1755 ^ n := Nat.pow_le_pow_right (by norm_num) j.2
  have h₂ : 2 ^ ((j : ℕ) + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) j.2
  have h₃ := levelLiftExponent_add_eq ((j : ℕ) + 1)
  exact (linear_box_lift_bound_of_degree_estimates hA h₀ C₁ (j + 1) j.2 5 (by omega) (by omega)).mono (by omega)
end OrderedLevels

open Classical in
def HasFiltrationApproximation {A : ArithmeticModel} (d : DegreeTheory A)
    (Q : ∀ (p : Nat.Primes) (n : ℕ) (η : ℝ) (Λ : Finset ℝ), CombinationSystem (p := p) (A.res p) n η Λ → Prop)
    (n C₀ : ℕ) (C₁ : ℝ) (b C : ℕ) (J : ℝ) : Prop :=
    ∀ Λ : Finset ℝ, (∀ l ∈ Λ, Real.log J ^ b / 2 ≤ l ∧ l ≤ Real.log J ^ b) →
    (∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → upperWindow ((Real.log J)⁻¹ ^ 2) l ≤ lo ((Real.log J)⁻¹ ^ 2) l') →
    ∃ 𝒥 : ∀ p : Nat.Primes, J ^ C₀ ≤ (p : ℕ) → (p : ℕ) ≤ 2 * J ^ C₀ →
        CombinationSystem (p := p) (A.res p) n ((Real.log J)⁻¹ ^ 2) Λ,
      (∀ p h h', (𝒥 p h h').SatisfiesFiberIdentity ∧ Q p _ _ _ (𝒥 p h h')) ∧
      ∀ (l : Λ) (j : Fin n) (z : ℝ) (L : SampleDomain → ℤ), C * Real.log J ≤ z → z ≤ C₁ * J → BoxLaw J z L →
        ∃ (y : A.M.F) (badLocus : Finset ℕ), A.isFiniteBasic y ∧ y.mean2 = 0 ∧
          y.step (Real.log J + 2) = ⊥ ∧ y.step (-(Real.log J + 2)) = ⊤ ∧
          d.D y ≤ (1 + 3 / √(Real.log J)) * (j + 1) * lo ((Real.log J)⁻¹ ^ 2) l * dyadicScale ((Real.log J)⁻¹ ^ 2) * z +
            Real.log J ^ C ∧
          (badLocus.card : ℝ) ≤ (Real.log J)⁻¹ ^ 5 *
            ((Finset.Icc ⌈J ^ C₀⌉₊ ⌊2 * J ^ C₀⌋₊).filter Nat.Prime).card ∧
          ∀ (p : Nat.Primes) h h', p.1 ∉ badLocus → ∀ (E : SampleDomain → ZMod ((p : ℕ) ^ n)) (I : Finset CoordSlot), Uniform2 E →
            CoordIndex.On2 (Setoid.ker E) I → CoordIndex.On2 (Setoid.ker L) I →
            finiteProb I (fun ω => E ω ≠ L ω) ≤ J⁻¹ ^ 4 →
            dist (A.restrictValue p y) ((𝒥 p h h').comb (fun _ : Unit => E) fun q => if q.2 = (l, j) then 1 else 0) ≤
              2 * (Real.log J)⁻¹ ^ 5

theorem filtration_approximation_of_degree_estimates {A : ArithmeticModel} (d : DegreeTheory A) {C : ℝ} (h : d.DegreeEstimates C) {n C₀ m b c : ℕ} {C₁ J : ℝ} (h₀ : 10 ≤ C₀)
    (combinedGeneratorSystem : n ≤ m) (hCZeroLeM : C₀ ≤ m) (hCOneLeM2 : C₁ ≤ m) (hInCone : C ≤ m) (hb : 17 * 1755 ^ n + m + 5 ≤ b)
    (hc : 1729 * 2 ^ n ≤ c)
    (hT : 10 ^ 6 * ((m : ℝ) + 1) ^ 3 ≤ Real.log J) (hLogPowLe4 : Real.log J ^ (b * c) ≤ J) :
    HasFiltrationApproximation d (fun p _ _ _ 𝒥 => HasFrameApproximation (p := p) 𝒥) n C₀ C₁ b
      (max (b * c) (10 * ((n + 4) * C₀ + 21))) J := by
  have two : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  let K : logT := ⟨m, b - 1, c, by omega, by omega⟩
  have : Control (n : ℝ) := ⟨Nat.cast_le.2 combinedGeneratorSystem⟩
  have : Control (C₀ : ℝ) := ⟨Nat.cast_le.2 hCZeroLeM⟩
  have : Control C₁ := ⟨hCOneLeM2⟩
  have : Control C := ⟨hInCone⟩
  have all := eventually_scale_iff.1 ((eventually_level_bound (n := n) h h₀ C₁ (show _ ≤ b - 1 by omega) hc le_rfl).and
    ((eventually_size_and_log_bounds n (C₀ := C₀) (by omega)).and (eventually_scale_pos.and (eventually_mul_lambda_pow_le_J 2 1 (ArithmeticCore.canTransfer.le_T_of_le_million (by norm_num)) (ArithmeticCore.canTransfer.affineLineGrading (by intro _ _; omega))))))
  have hSevenLeLogJ : (7 : ℝ) ≤ Real.log J := (le_T_of_le_million (by norm_num)).trans hT
  have ht : (3 : ℝ) ≤ Real.log J := by linarith
  have hSevenLeJ : (7 : ℝ) ≤ J :=
    hSevenLeLogJ.trans ((le_self_pow₀ (by linarith) (Nat.mul_ne_zero (by omega) (by omega))).trans hLogPowLe4)
  have ok : ∀ l : ℝ, Real.log J ^ b / 2 ≤ l → l ≤ Real.log J ^ b → logT.withinBounds ⟨J, l⟩ := fun l hl hl' => by
    have hLogPowLe : Real.log J ^ (b - 1) ≤ l :=
      calc Real.log J ^ (b - 1) = Real.log J ^ (b - 1) * 2 / 2 := by ring
        _ ≤ Real.log J ^ (b - 1) * Real.log J / 2 := by gcongr; linarith
        _ = Real.log J ^ b / 2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        _ ≤ l := hl
    refine ⟨hT, hLogPowLe, ?_⟩
    calc l ^ c ≤ (Real.log J ^ b) ^ c := pow_le_pow_left₀ (le_trans (by positivity) hLogPowLe) hl' c
      _ ≤ J := by rwa [← pow_mul]
  have H := fun l hl hl' => all ⟨J, l⟩ (ok l hl hl')
  clear all ok hT hLogPowLe4 hSevenLeLogJ
  intro Λ hΛ hd
  have hη : (0 : ℝ) < (Real.log J)⁻¹ ^ 2 := by positivity
  have hLogInvSq : (Real.log J)⁻¹ ^ 2 < 1 / 4 := by
    rw [inv_pow, inv_lt_comm₀ (by positivity) (by norm_num)]; nlinarith
  have hJC : J ≤ J ^ C₀ := le_self_pow₀ (by linarith) (by omega)
  have ex := fun (p : Nat.Primes) (h₁ : J ^ C₀ ≤ (p : ℕ)) (_ : ((p : ℕ) : ℝ) ≤ 2 * J ^ C₀) =>
    exists_combination_with_frame_approx (p := p) (A.res p) n _ Λ hη hLogInvSq (fun l hl => by
      obtain ⟨-, -, ⟨k₁, k₂, -⟩, k₃⟩ := H l (hΛ l hl).1 (hΛ l hl).2
      exact ⟨k₁.trans k₂, by simp only [pow_one] at k₃; linarith⟩) hd
      (by exact_mod_cast (hSevenLeJ.trans hJC).trans h₁)
  choose 𝒥 hKN S hS using ex
  refine ⟨𝒥, hKN, fun l j z L hz hz' hL => ?_⟩
  obtain ⟨hT, ⟨-, hD, -⟩, ⟨k₁, k₂, -⟩, -⟩ := H l (hΛ l l.2).1 (hΛ l l.2).2
  have hz₀ : 10 * Sc.logSizeBound ⟨J, l⟩ n C₀ ≤ z := by
    refine le_trans ?_ hz
    have : ((10 * ((n + 4) * C₀ + 21) : ℕ) : ℝ) ≤ (max (b * c) (10 * ((n + 4) * C₀ + 21)) : ℕ) := by
      exact_mod_cast le_max_right _ _
    have h2 := mul_le_mul_of_nonneg_right this (show 0 ≤ Real.log J by linarith)
    simp only [Sc.t] at hD
    push_cast at h2 ⊢
    linarith
  obtain ⟨y, hy, badLocus, hBadCard, hGood⟩ := hT j (fun p => S p.1 p.2.1 p.2.2 l) z hz₀ hz' L hL
  refine ⟨y, badLocus, hy.fin, hy.mean, hy.range.2 _ (by simp [Sc.t]), ?_, hy.ht.trans ?_, hBadCard, ?_⟩
  · exact top_le_iff.1 (hy.range.1 ▸ y.anti (by simp [Sc.t]))
  · have h1 : (l : ℝ) ^ c ≤ Real.log J ^ max (b * c) (10 * ((n + 4) * C₀ + 21)) :=
      (pow_le_pow_left₀ (by linarith [k₁.trans k₂]) (hΛ l l.2).2 c).trans
        (by rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (le_max_left _ _))
    simp only [Sc.residueRatio, Sc.t, Sc.etaOfScale]
    push_cast
    nlinarith [h1]
  · intro p h₁ h₂ hp E I hE hI hI' hpr
    have hDependsOn : DependsOn (fun ω => E ω ≠ project2 _ L ω) (I : Set CoordSlot) := fun ω ω' hω => by
      simp only [project2, dependsOn_iff_kerOn.2 hI hω, dependsOn_iff_kerOn.2 hI' hω]
    have := hGood ⟨p, h₁, h₂⟩ hp E ⟨hE, (prob_eq_local hDependsOn).trans_le hpr⟩
    rw [hS p h₁ h₂ l j E hE]
    have h5 : (0 : ℝ) ≤ (Real.log J)⁻¹ ^ 5 := by positivity
    exact this.trans (by simp only [Sc.invLogPow, Sc.t]; linarith)

end ArithmeticCore.canTransfer
