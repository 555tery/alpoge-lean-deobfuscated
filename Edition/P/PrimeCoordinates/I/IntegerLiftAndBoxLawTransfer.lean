/- Reading edition
Shows that sufficiently large uniform modular inputs and approximate box distributions
satisfy the size conditions for prime power approximation, and bounds the entropy error.
-/

module
public import P.PrimeCoordinates.A.AsymptoticScalesAndExceptionalPrimes
public import P.AdditionalResults.S.SevenModuleAggregateImport
import P.PrimeCoordinates.M.ModularDigitCouplingsAndCenteredShears
public import P.Arithmetic.E.ExplicitScaleFilterEstimates
public import P.PrimeCoordinates.M.ModularBoxesAndUniformIntegerApproximations

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
variable [ArithmeticCore.canTransfer.logT]
open MetricCone
variable {Γ Δ : Type}
namespace Box
variable {q q' : ℕ} (B : Box q q')
end Box
private theorem _root_.ArithmeticCore.canTransfer.eventually_prime_pow_mul_J_pow_le (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀)
    [ArithmeticCore.canTransfer.Control (n : ℝ)] : ∀ᶠ s : Sc in ArithmeticCore.canTransfer.scaleFilter, s.J ^ 20 ≤ s.base_proof n C₀ ∧
    ∀ p : PowerOfTwoConstraints C₀ s.J, (((p.1 : ℕ) ^ n : ℕ) : ℝ) * s.J ^ 20 ≤ s.base_proof n C₀ := by
  filter_upwards [ArithmeticCore.canTransfer.eventually_size_and_log_bounds n h,
    ArithmeticCore.canTransfer.eventually_le_J 1 (ArithmeticCore.canTransfer.le_T_of_le_million (by norm_num))] with s hs hIndexJ
  have h1 : 1 ≤ 2 * s.J ^ C₀ := by linarith [one_le_pow₀ (n := C₀) hIndexJ]
  refine ⟨le_trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ h1)) hs.2.2, fun p => le_trans ?_ hs.2.2⟩
  push_cast
  gcongr
  exact (pow_le_pow_left₀ (by positivity) p.2.2 n).trans (pow_le_pow_right₀ h1 (by omega))
private theorem ratio_bound_of_mul_pow_le {J a q : ℝ} (hIndexJ : 2 ≤ J) (ha : 0 ≤ a) (h : a * J ^ 15 ≤ q) (hq : 0 < q) :
    a ≤ q ∧ 64 * (a / q) ≤ J⁻¹ ^ 5 := by
  have hJPowBound : (64 : ℝ) ≤ J ^ 10 := le_trans (by norm_num) (pow_le_pow_left₀ zero_le_two hIndexJ 10)
  refine ⟨(le_mul_of_one_le_right ha (one_le_pow₀ (by linarith))).trans h, ?_⟩
  rw [inv_pow, ← mul_div_assoc, ← one_div, div_le_div_iff₀ hq (by positivity), one_mul]
  calc 64 * a * J ^ 5 ≤ J ^ 10 * a * J ^ 5 := by gcongr
    _ = a * J ^ 15 := by ring
    _ ≤ q := h
private theorem _root_.ArithmeticCore.canTransfer.eventually_exists_approx_shifted_lift (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀)
    [ArithmeticCore.canTransfer.Control (n : ℝ)] : ∀ᶠ s : Sc in ArithmeticCore.canTransfer.scaleFilter, ∀ (q : ℕ) [NeZero q] (X : SampleDomain → ZMod q)
    (c : ℤ), s.base_proof n C₀ ≤ q → Uniform2 X → ∀ p : PowerOfTwoConstraints C₀ s.J, ∃ E : SampleDomain → ZMod ((p.1 : ℕ) ^ n), Uniform2 E ∧
      prob (fun ω => E ω ≠ project2 _ (fun ω => lift2 X ω - c) ω) ≤ s.J⁻¹ ^ 5 := by
  filter_upwards [ArithmeticCore.canTransfer.eventually_prime_pow_mul_J_pow_le n h,
    ArithmeticCore.canTransfer.eventually_le_J 2 (ArithmeticCore.canTransfer.le_T_of_le_million (by norm_num))] with s hs hIndexJ q _ X c hq hX p
  have hq' : (s.base_proof n C₀ : ℝ) ≤ q := by exact_mod_cast hq
  have hPowerBound13 : s.J ^ 15 ≤ s.J ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
  obtain ⟨hm, hτ⟩ := ratio_bound_of_mul_pow_le hIndexJ (Nat.cast_nonneg ((p.1 : ℕ) ^ n)) (q := q)
    (le_trans (by gcongr) ((hs.2 p).trans hq')) (by exact_mod_cast NeZero.pos q)
  obtain ⟨E, hE, -, hEProp⟩ := FiniteProbability.exists_subquotient_orderHom (Nat.cast_le.1 hm) hX (FiniteProbability.indep_const_unit hX.1)
  refine ⟨fun ω => E ω - c, hE.comp (uniform_fibers_equiv (Equiv.subRight (c : ZMod ((p.1 : ℕ) ^ n)))),
    (FiniteProbability.prob_not_le_of_imp hEProp fun ω e => by simp [project2, lift2, e]).trans ?_⟩
  linarith [(by positivity : 0 ≤ (((p.1 : ℕ) ^ n : ℕ) : ℝ) / q)]
theorem _root_.ArithmeticCore.canTransfer.eventually_integerLift_sizeParams (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀)
    [ArithmeticCore.canTransfer.Control (n : ℝ)] : ∀ᶠ s : Sc in ArithmeticCore.canTransfer.scaleFilter, ∀ (q : ℕ) [NeZero q] (X : SampleDomain → ZMod q),
    s.base_proof n C₀ ≤ q → Uniform2 X → SizeParams s n C₀ (lift2 X) := by
  filter_upwards [ArithmeticCore.canTransfer.eventually_exists_approx_shifted_lift n h,
    ArithmeticCore.canTransfer.eventually_le_J 0 (ArithmeticCore.canTransfer.le_T_of_le_million (by norm_num))] with s hs hIndexJ q _ X hq hX
  refine ⟨hX.1.comp fun x => (x.val : ℤ), fun p => ?_⟩
  obtain ⟨E, hE, hτ⟩ := hs q X 0 hq hX p
  simp only [sub_zero] at hτ
  exact ⟨E, hE, hτ.trans (le_mul_of_one_le_left (by positivity) one_le_two)⟩
theorem _root_.ArithmeticCore.canTransfer.eventually_exists_approx_of_size_params : ∀ᶠ s : Sc in ArithmeticCore.canTransfer.scaleFilter, ∀ {n C₀ : ℕ} {V : SampleDomain → ℤ}, SizeParams s n C₀ V → ∀ p : PowerOfTwoConstraints C₀ s.J,
    ∃ E : SampleDomain → ZMod ((p.1 : ℕ) ^ n), PrimePowerApproximation s E V := by
  filter_upwards [ArithmeticCore.canTransfer.eventually_le_J 2 (ArithmeticCore.canTransfer.le_T_of_le_million (by norm_num))] with s hIndexJ n C₀ V hV p
  obtain ⟨E, hE, hτ⟩ := hV.2 p
  refine ⟨E, hE, hτ.trans ?_⟩
  calc 2 * s.J⁻¹ ^ 5 ≤ s.J * s.J⁻¹ ^ 5 := by gcongr
    _ = s.J⁻¹ ^ 4 := by field_simp
theorem _root_.ArithmeticCore.canTransfer.eventually_entropy_error_le (c : ℕ)
    (hExp3 : 4 * c + 1 ≤ ArithmeticCore.canTransfer.logT.be) : ∀ᶠ s : Sc in ArithmeticCore.canTransfer.scaleFilter, ∀ τ N : ℝ, 0 ≤ τ → τ ≤ s.J⁻¹ ^ 3 → N ≤ s.J →
    s.lam ^ c * √(Real.binEntropy τ + τ * N) ≤ s.invLambdaPow c := by
  filter_upwards [ArithmeticCore.canTransfer.eventually_mul_lambda_pow_le_J 3 (4 * c) (ArithmeticCore.canTransfer.le_T_of_le_million (by norm_num)) (ArithmeticCore.canTransfer.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.canTransfer.eventually_le_J 1 (ArithmeticCore.canTransfer.le_T_of_le_million (by norm_num)),
    ArithmeticCore.canTransfer.eventually_le_lambda 1 (ArithmeticCore.canTransfer.le_T_of_le_million (by norm_num))] with s hc hIndexJ hl τ N h0 hτ hN
  clear hExp3
  have hJNonneg : 0 < s.J := by linarith
  have hi : s.J⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hIndexJ
  have h32 : s.J⁻¹ ^ 3 ≤ s.J⁻¹ ^ 2 := pow_le_pow_of_le_one (by positivity) hi (by norm_num)
  have hH : Real.binEntropy τ ≤ 2 * s.J⁻¹ :=
    (FiniteProbability.bin_entropy_le_two_mul_sqrt h0 (hτ.trans (pow_le_one₀ (by positivity) hi))).trans
      (by gcongr; exact Real.sqrt_le_iff.2 ⟨by positivity, hτ.trans h32⟩)
  have hTauNLe : τ * N ≤ s.J⁻¹ :=
    calc τ * N ≤ τ * s.J := by gcongr
      _ ≤ s.J⁻¹ ^ 2 * s.J := by gcongr; exact hτ.trans h32
      _ = s.J⁻¹ := by field_simp
  have hsq : √(Real.binEntropy τ + τ * N) ≤ s.lam⁻¹ ^ (2 * c) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, le_trans (show _ ≤ 3 * s.J⁻¹ by linarith) ?_⟩
    rw [← pow_mul, inv_pow, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ hJNonneg (by positivity), one_mul,
      show 2 * c * 2 = 4 * c by ring]
    exact hc
  calc s.lam ^ c * √(Real.binEntropy τ + τ * N) ≤ s.lam ^ c * s.lam⁻¹ ^ (2 * c) := by gcongr
    _ = s.invLambdaPow c := by rw [Sc.invLambdaPow, two_mul, pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by positivity)]; simp
open Classical in
private theorem boxLaw_iff {J z : ℝ} {L : SampleDomain → ℤ} : BoxLaw J z L ↔ Loc L ∧ ∀ A : Set ℤ, |prob (fun ω => L ω ∈ A) -
    𝔼 a ∈ Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊, if a ∈ A then (1 : ℝ) else 0| ≤ J⁻¹ ^ 5 := by
  have box : ∀ A : Set ℤ, (𝔼 a ∈ Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊, if a ∈ A then (1 : ℝ) else 0) =
      (((Finset.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋).filter (· ∈ A)).card : ℝ) / (2 * ⌊Real.exp z⌋ + 1) := fun A => by
    have c : (Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊).card = 2 * ⌊Real.exp z⌋₊ + 1 := by
      rw [Int.card_Icc]; omega
    rw [Finset.expect_eq_sum_div_card, Finset.sum_boole, c, ← Int.natCast_floor_eq_floor (Real.exp_pos z).le]
    push_cast
    rfl
  have count : ∀ {I : Finset CoordSlot}, DependsOn L (I : Set CoordSlot) → ∀ A : Set ℤ,
      prob (fun ω => L ω ∈ A) = finiteProb I fun ω => L ω ∈ A := fun hI A => prob_eq_local fun _ _ e => by rw [hI e]
  simp only [box]
  exact ⟨fun ⟨I, hI, h⟩ => ⟨⟨I, dependsOn_iff_kerOn.2 hI⟩, fun A => count (dependsOn_iff_kerOn.2 hI) A ▸ h A⟩,
    fun ⟨⟨I, hI⟩, h⟩ => ⟨I, dependsOn_iff_kerOn.1 hI, fun A => count hI A ▸ h A⟩⟩
private theorem centered_modulus_ge_two {z : ℝ} (hz : 0 ≤ z) : 2 ≤ 2 * ⌊Real.exp z⌋₊ + 1 := by
  have : 1 ≤ ⌊Real.exp z⌋₊ := Nat.le_floor (by simpa using hz)
  omega
open Classical in
private theorem centeredCoord_prob_eq_average {z : ℝ} (hz : 0 ≤ z) (l : ℕ) (A : Set ℤ) : prob (fun ω => centeredCoord z l ω ∈ A) =
    𝔼 a ∈ Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊, if a ∈ A then (1 : ℝ) else 0 := by
  have hX := FiniteProbability.nondegenerate_coord (centered_modulus_ge_two hz) l
  refine (FiniteProbability.prob_eq_average_indicator hX fun x => (x.val : ℤ) + -⌊Real.exp z⌋₊ ∈ A).trans
    ((FiniteProbability.average_zmod_val_add_eq_Ico _ _ fun a => if a ∈ A then (1 : ℝ) else 0).trans (Finset.expect_congr ?_ fun _ _ => rfl))
  ext a
  rw [Finset.mem_Ico, Finset.mem_Icc]
  omega
private theorem loc_uniform (z : ℝ) (l : ℕ) : Loc (centeredCoord z l) :=
  Loc.comp ⟨_, coord_dependsOn_singleton _ l⟩ fun x : ZMod (2 * ⌊Real.exp z⌋₊ + 1) => (x.val : ℤ) - ⌊Real.exp z⌋₊
theorem _root_.ArithmeticCore.canTransfer.eventually_size_params_of_lower_bound (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀)
    [ArithmeticCore.canTransfer.Control (n : ℝ)] : ∀ᶠ s : Sc in ArithmeticCore.canTransfer.scaleFilter, ∀ (z : ℝ) (L : SampleDomain → ℤ),
    s.logSizeBound n C₀ ≤ z → BoxLaw s.J z L → SizeParams s n C₀ L := by
  filter_upwards [ArithmeticCore.canTransfer.eventually_exists_approx_shifted_lift n h,
    ArithmeticCore.canTransfer.eventually_size_and_log_bounds n h,
    ArithmeticCore.canTransfer.eventually_le_log 1 (ArithmeticCore.canTransfer.le_T_of_le_million (by norm_num))] with s hs hD ht z L hz hL
  have hZNonneg : 0 ≤ z := by linarith [hD.1]
  refine ⟨hL.compare_of_coordinate_dependence, fun p => ?_⟩
  have hq : s.base_proof n C₀ ≤ 2 * ⌊Real.exp z⌋₊ + 1 := by
    have : s.base_proof n C₀ ≤ ⌊Real.exp z⌋₊ :=
      Nat.le_floor ((Real.le_exp_log _).trans (Real.exp_le_exp.2 hz))
    omega
  obtain ⟨E, hE, hτ⟩ := hs _ _ ⌊Real.exp z⌋₊ hq (FiniteProbability.nondegenerate_coord (centered_modulus_ge_two hZNonneg) 0) p
  obtain ⟨I, hI, hI'⟩ := FiniteProbability.exists_common_support (loc_uniform z 0) hL.compare_of_coordinate_dependence
  obtain ⟨g, -, hg⟩ := exists_renaming_mismatch_le hI hI' (ε := s.J⁻¹ ^ 5) fun A => by
    rw [centeredCoord_prob_eq_average hZNonneg]
    exact (abs_sub_le_iff.1 ((boxLaw_iff.1 hL).2 A)).2
  replace hτ := (prob_rename g (FiniteProbability.loc_comp_binary hE.1 (loc_uniform z 0) fun e v => e ≠ (v : ZMod _))).trans_le hτ
  refine ⟨rename2 g E, hE.rename2 g, le_trans (FiniteProbability.event_measure_le_add_of_imp_or fun ω h₁ h₂ => ?_) ((add_le_add hτ hg).trans_eq (by ring))⟩
  rw [project2, ← not_not.1 h₂]
  exact h₁
theorem _root_.ArithmeticCore.canTransfer.eventually_split_scale_coords (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀)
    [ArithmeticCore.canTransfer.Control (n : ℝ)] : ∀ᶠ s : Sc in ArithmeticCore.canTransfer.scaleFilter, ∀ (z : ℝ) (l l' : ℕ), 30 * s.logSizeBound n C₀ ≤ z →
    centeredCoordIndex (z / 2 + s.logSizeBound n C₀) l ≠ centeredCoordIndex (z - Real.log (halfExpFloor z)) l' →
    let X := centeredCoord (z / 2 + s.logSizeBound n C₀) l
    let Y := centeredCoord (z - Real.log (halfExpFloor z)) l'
    let L := fun ω => X ω + halfExpFloor z * Y ω
    BoxLaw s.J z L ∧
    (∀ v : ℤ, |(v : ℝ)| ≤ s.lam → ∃ g : RenamingGroup,
      prob (fun ω => rename2 g (pair2 X Y) ω ≠ (X ω + v * Y ω, Y ω)) ≤ s.J⁻¹ ^ 5) ∧
    ∀ p : PowerOfTwoConstraints C₀ s.J, ∃ E : SampleDomain → ZMod ((p.1 : ℕ) ^ n), Uniform2 E ∧ Indep E L ∧
      prob (fun ω => E ω ≠ project2 _ Y ω) ≤ s.J⁻¹ ^ 5 := by
  filter_upwards [ArithmeticCore.canTransfer.eventually_prime_pow_mul_J_pow_le n h,
    ArithmeticCore.canTransfer.eventually_le_J 2 (ArithmeticCore.canTransfer.le_T_of_le_million (by norm_num)),
    ArithmeticCore.canTransfer.eventually_scale_pos] with s hs hIndexJ hpos z l l' hz ne X Y L
  set D : ℝ := (s.base_proof n C₀ : ℝ)
  have hPowerBound13 : ∀ a : ℝ, a ≤ s.J ^ 5 → a * s.J ^ 15 ≤ D := fun a ha =>
    le_trans (by rw [show 20 = 5 + 15 from rfl, pow_add]; gcongr) hs.1
  have hJLePow : s.J ≤ s.J ^ 5 := le_self_pow₀ (by linarith) (by norm_num)
  have hD : 2 ≤ D := (hIndexJ.trans (le_self_pow₀ (by linarith) (by norm_num))).trans hs.1
  have hD0 : 0 < D := by linarith
  have hExpEq : Real.exp (s.logSizeBound n C₀) = D := Real.exp_log hD0
  have hΔ : 0 ≤ s.logSizeBound n C₀ := Real.log_nonneg (by linarith)
  have hx : D ^ 2 ≤ Real.exp (z / 2) := by
    rw [← hExpEq, ← Real.exp_nat_mul]
    exact Real.exp_le_exp.2 (by push_cast; linarith)
  have hQ : 0 < halfExpFloor z := Nat.floor_pos.2 (Real.one_le_exp (by linarith))
  have hExpSq : Real.exp z = Real.exp (z / 2) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  obtain ⟨⟨hA, hB, hM₁, hM₂⟩, hk, e₁, e₂, e₃, e₄⟩ := FiniteProbability.floor_scale_parameter_bounds hD hx (A := ⌊Real.exp (z / 2 + s.logSizeBound n C₀)⌋₊)
    (B := ⌊Real.exp (z - Real.log (halfExpFloor z))⌋₊) (Q := halfExpFloor z) (M := ⌊Real.exp z⌋₊) (by rw [Real.exp_add, hExpEq]) rfl
    (by rw [Real.exp_sub, Real.exp_log (by exact_mod_cast hQ), hExpSq]) (by rw [hExpSq]) rfl
  have : NeZero (halfExpFloor z) := ⟨hQ.ne'⟩
  have : NeZero ((2 * ⌊Real.exp (z / 2 + s.logSizeBound n C₀)⌋₊ + 1) / halfExpFloor z) := ⟨fun e => by
    rw [e, Nat.cast_zero] at hk
    linarith⟩
  have hXY := nondegenerate_pair_iff.2 ⟨FiniteProbability.nondegenerate_coord (l := l) (by omega), FiniteProbability.nondegenerate_coord (l := l') (by omega),
    FiniteProbability.indep_coord_of_digit_index_ne ne⟩
  have small := (ratio_bound_of_mul_pow_le hIndexJ zero_le_one (hPowerBound13 1 (by linarith)) hD0).2
  have hSixDiv : 6 / D = 6 * (1 / D) := by ring
  have h0 : 0 ≤ 1 / D := by positivity
  refine ⟨boxLaw_iff.2 ⟨FiniteProbability.loc_comp_binary (loc_uniform _ l) (loc_uniform _ l') fun a b => a + halfExpFloor z * b, fun A =>
    (FiniteProbability.centered_sum_prob_sub_average_le rfl hXY hM₁ hM₂ A).trans (by linarith)⟩, fun v hvMem => ?_, fun p => ?_⟩
  · obtain ⟨g, hg⟩ := FiniteProbability.exists_approx_centered_shear_renaming hXY v
    refine ⟨g, hg.trans ?_⟩
    have hv' := (ratio_bound_of_mul_pow_le hIndexJ (abs_nonneg (v : ℝ)) (hPowerBound13 _ (by linarith [hpos.2.2])) hD0).2
    calc _ ≤ |(v : ℝ)| * (2 / D) := by rw [mul_div_assoc]; gcongr
      _ = 2 * (|(v : ℝ)| / D) := by ring
      _ ≤ _ := by linarith [(by positivity : 0 ≤ |(v : ℝ)| / D)]
  ·
    have hm : (((p.1 : ℕ) ^ n : ℕ) : ℝ) * 4 * s.J ^ 15 ≤ D := by
      refine le_trans ?_ (hs.2 p)
      rw [mul_assoc, show 20 = 5 + 15 from rfl, pow_add]
      gcongr
      exact le_trans (by norm_num) (pow_le_pow_left₀ zero_le_two hIndexJ 5)
    obtain ⟨hm₁, hm₂⟩ := ratio_bound_of_mul_pow_le hIndexJ (Nat.cast_nonneg ((p.1 : ℕ) ^ n)) (le_trans (by linarith) hk) (by linarith)
    obtain ⟨E, hE, hi, hτ⟩ := FiniteProbability.exists_indep_centered_residue rfl (Nat.cast_le.1 hm₁) hXY
    have hJNonneg : 0 ≤ s.J⁻¹ ^ 5 := by positivity
    exact ⟨E, hE, hi, hτ.trans (by linarith)⟩
end AuxiliaryTheory.PrimeCoordinates
