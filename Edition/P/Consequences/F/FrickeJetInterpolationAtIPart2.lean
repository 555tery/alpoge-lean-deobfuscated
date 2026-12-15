/- Reading edition
Uses square lattice symmetry, Fricke derivatives, and finite Fourier inversion to realize
prescribed even eigenvectors as values or first derivatives at i for p ≥ 1000.
-/

module
public import P.Consequences.G.GaloisDescentForFrickeExpansionsPart3

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

private lemma sum_matrix_two_by_columns (F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) :
    ∑ Z, F Z = ∑ a : Fin 2 → ZMod p, ∑ b : Fin 2 → ZMod p, F !![a 0, b 0; a 1, b 1] := by
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_bijective (fun exists_fourth_roots : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) =>
    !![exists_fourth_roots.1 0, exists_fourth_roots.2 0; exists_fourth_roots.1 1, exists_fourth_roots.2 1])
        (Function.bijective_iff_has_inverse.2
      ⟨fun Y => (fun i => Y i 0, fun i => Y i 1), fun exists_fourth_roots => ?_, fun Y => ?_⟩) _ _
        fun _ => rfl).symm
  · ext i <;> fin_cases i <;> rfl
  · exact (Matrix.eta_fin_two Y).symm

private lemma sum_symplectic_char_orthogonality (u : Fin 2 → ZMod p) :
    ∑ v : Fin 2 → ZMod p, ZMod.stdAddChar (v 0 * u 1 - v 1 * u 0) =
      if u = 0 then (p : ℂ) ^ 2 else 0 := by
  have h : ∀ a b : ZMod p, ZMod.stdAddChar (a * u 1 - b * u 0) =
      ZMod.stdAddChar (a * u 1) * ZMod.stdAddChar (b * -u 0) := fun a b => by
    rw [← AddChar.map_add_eq_mul, mul_neg, sub_eq_add_neg]
  rw [← (finTwoArrowEquiv (ZMod p)).symm.sum_comp, Fintype.sum_prod_type]
  simp only [finTwoArrowEquiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one, h,
    ← Finset.mul_sum, ← Finset.sum_mul, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p),
    ZMod.card, funext_iff, Fin.forall_fin_two, Pi.zero_apply, neg_eq_zero]
  by_cases h0 : u 0 = 0 <;> by_cases h1 : u 1 = 0 <;> simp [h0, h1, sq]

private lemma symplectic_fourier_double_sum (f : (Fin 2 → ZMod p) → ℂ) (u : Fin 2 → ZMod p) :
    ∑ v : Fin 2 → ZMod p, (∑ w, f w * ZMod.stdAddChar (w 0 * v 1 - w 1 * v 0)) *
      ZMod.stdAddChar (v 0 * u 1 - v 1 * u 0) = (p : ℂ) ^ 2 * f u := by
  have h : ∀ v w : Fin 2 → ZMod p, f w * ZMod.stdAddChar (w 0 * v 1 - w 1 * v 0) *
      ZMod.stdAddChar (v 0 * u 1 - v 1 * u 0) =
        f w * ZMod.stdAddChar (v 0 * (u - w) 1 - v 1 * (u - w) 0) := fun v w => by
    rw [mul_assoc, ← AddChar.map_add_eq_mul, Pi.sub_apply, Pi.sub_apply]
    congr 2
    ring
  simp only [Finset.sum_mul, h]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, sum_symplectic_char_orthogonality, sub_eq_zero, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_comm]

private lemma partial_fourier_involutive (φ : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) :
    secondColumnFourierTransform (secondColumnFourierTransform φ) = φ := by
  funext Y
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have h := symplectic_fourier_double_sum (fun w => φ !![Y 0 0, w 0; Y 1 0, w 1]) fun i => Y i 1
  simp only [← Matrix.eta_fin_two] at h
  simp only [secondColumnFourierTransform, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_assoc (p : ℂ)⁻¹, ← Finset.mul_sum, h]
  field_simp

private lemma partial_fourier_fourier_eq_right_S (f : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (Y : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    secondColumnFourierTransform (matrixFourierTransform f) Y = secondColumnFourierTransform f (Y * !![0, -1; 1, 0]) := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have h := symplectic_fourier_double_sum (fun a => ∑ b : Fin 2 → ZMod p,
    f !![a 0, b 0; a 1, b 1] * ZMod.stdAddChar (b 0 * -Y 1 0 - b 1 * -Y 0 0)) fun i => Y i 1
  have e : ∀ v : Fin 2 → ZMod p, matrixFourierTransform f !![Y 0 0, v 0; Y 1 0, v 1] =
      ((p : ℂ) ^ 2)⁻¹ * ∑ a : Fin 2 → ZMod p, (∑ b : Fin 2 → ZMod p, f !![a 0, b 0; a 1, b 1] *
        ZMod.stdAddChar (b 0 * -Y 1 0 - b 1 * -Y 0 0)) *
          ZMod.stdAddChar (a 0 * v 1 - a 1 * v 0) := by
    intro v
    simp only [matrixFourierTransform, sum_matrix_two_by_columns, Finset.sum_mul]
    refine congrArg _ (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_)
    rw [mul_assoc, ← AddChar.map_add_eq_mul, mul_comm]
    congr 2
    simp [traceAdjugatePairing, Matrix.adjugate_fin_two, Matrix.trace_fin_two]
    ring
  have hY : Y * !![0, -1; 1, 0] = !![Y 0 1, -Y 0 0; Y 1 1, -Y 1 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  simp only [secondColumnFourierTransform, e, mul_assoc ((p : ℂ) ^ 2)⁻¹, ← Finset.mul_sum, h, hY,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [inv_mul_cancel_left₀ (pow_ne_zero 2 hp0)]

private lemma I_mul_mem_square_lattice {x : ℂ} (hx : x ∈ (periodPairOf I).lattice) :
    Complex.I * x ∈ (periodPairOf I).lattice := by
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.1 hx
  refine PeriodPair.mem_lattice.2 ⟨-n, m, ?_⟩
  simp only [periodPairOf, coe_I, Int.cast_neg]
  linear_combination (-(n : ℂ)) * Complex.I_sq

private def squareLatticeMulIEquiv : (periodPairOf I).lattice ≃ (periodPairOf I).lattice where
  toFun l := ⟨Complex.I * l, I_mul_mem_square_lattice l.2⟩
  invFun l := ⟨-Complex.I * l, by rw [neg_mul]; exact neg_mem (I_mul_mem_square_lattice l.2)⟩
  left_inv l := Subtype.ext (by
    change -Complex.I * (Complex.I * (l : ℂ)) = l
    linear_combination (-(l : ℂ)) * Complex.I_sq)
  right_inv l := Subtype.ext (by
    change Complex.I * (-Complex.I * (l : ℂ)) = l
    linear_combination (-(l : ℂ)) * Complex.I_sq)

private lemma square_lattice_G_six_eq_zero : (periodPairOf I).G 6 = 0 := by
  rw [← CharZero.eq_neg_self_iff, PeriodPair.G, ← tsum_neg, ← squareLatticeMulIEquiv.tsum_eq]
  congr 1 with l
  change ((Complex.I * l) ^ 6)⁻¹ = -((l : ℂ) ^ 6)⁻¹
  have h6 : Complex.I ^ 6 = -1 := by
    rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, Complex.I_sq]
    norm_num
  rw [mul_pow, h6, neg_one_mul, inv_neg]

private lemma lattice_c6_I_eq_zero : latticeC6 I = 0 := by
  simp [latticeC6, PeriodPair.g₃, square_lattice_G_six_eq_zero]

private lemma lattice_discriminant_I_ne_zero (hS : wpDifferenceUnits) (hIndexJ : latticeJEqJ) (hO : jRamificationOrder) :
    latticeDiscriminant I ≠ 0 := by
  let p := 2
  intro h0
  have ha : (![1, 0] : Fin 2 → ZMod p) ≠ 0 := fun h => by simpa using congrFun h 0
  have hb : (![0, 1] : Fin 2 → ZMod p) ≠ 0 := fun h => by simpa using congrFun h 1
  have hab : (![1, 0] : Fin 2 → ZMod p) ≠ ![0, 1] := fun h => by simpa using congrFun h 0
  have hab' : (![1, 0] : Fin 2 → ZMod p) ≠ -![0, 1] := fun h => by simpa using congrFun h 0
  obtain ⟨hNonzero, m, A, β, β', -, h1, h2⟩ := hS p _ _ ha hb hab hab'
  set u := wpDifferenceRatio p ![1, 0] ![0, 1] with hu
  have hc : ContinuousAt (fun τ => ((p : ℂ) ^ m * u τ) * ((p : ℂ) ^ m / u τ)) I :=
    h1.1.continuous.continuousAt.mul h2.1.continuous.continuousAt
  have hu0 : u I = 0 := by simp [hu, wpDifferenceRatio, h0]
  have hpos : (0 : ℝ) < ‖((p : ℂ) ^ m) ^ 2‖ := by
    exact norm_pos_iff.2 (pow_ne_zero _ (pow_ne_zero _
      (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)))
  have hRealization : ∀ᶠ τ in nhds I, modularJ τ = 0 := by
    filter_upwards [hc.eventually (Metric.ball_mem_nhds _ hpos)] with τ hτ
    have huAux11 : u τ = 0 := by
      by_contra hne'
      have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
      have : (p : ℂ) ^ m * u τ * ((p : ℂ) ^ m / u τ) = ((p : ℂ) ^ m) ^ 2 := by
        field_simp
      simp only [hu0, mul_zero, div_zero, dist_zero_right, this] at hτ
      exact lt_irrefl _ hτ
    have hd : latticeDiscriminant τ = 0 := by
      simp only [hu, wpDifferenceRatio, div_eq_zero_iff, pow_eq_zero_iff, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, sub_eq_zero] at huAux11
      exact huAux11.resolve_left (hNonzero τ)
    rw [← hIndexJ, latticeJ, hd, div_zero]
  have hcont : ContinuousAt ofComplex (I : ℂ) :=
    (mdifferentiableAt_ofComplex (by simp : 0 < (I : ℂ).im)).continuousAt
  rw [ContinuousAt, ofComplex_apply] at hcont
  have hz : ∀ᶠ z in nhds (I : ℂ), modularJ (ofComplex z) - modularJ I = 0 :=
    (hcont.eventually hRealization).mono fun z hz => by rw [hz, hRealization.self_of_nhds, sub_zero]
  have h3 := hO I
  rw [analyticOrderAt_eq_top.2 hz, hRealization.self_of_nhds] at h3
  simp at h3

private lemma lattice_c4_I_ne_zero (hS : wpDifferenceUnits) (hIndexJ : latticeJEqJ) (hO : jRamificationOrder) :
    latticeC4 I ≠ 0 := by
  intro h
  apply lattice_discriminant_I_ne_zero hS hIndexJ hO
  simp [latticeDiscriminant, h, lattice_c6_I_eq_zero]

private lemma j_at_I_eq_1728 (hS : wpDifferenceUnits) (hIndexJ : latticeJEqJ) (hO : jRamificationOrder) : modularJ I = 1728 := by
  have h4 := lattice_c4_I_ne_zero hS hIndexJ hO
  rw [← hIndexJ, latticeJ, latticeDiscriminant, lattice_c6_I_eq_zero]
  field_simp
  ring

omit [Fact p.Prime] in
private lemma fricke_zero_I_eq_zero (v : Fin 2 → ZMod p) : frickeFunction 0 p v I = 0 := by
  simp [frickeFunction, lattice_c6_I_eq_zero]

private lemma eq_or_neg_of_torsion_wp_eq_at_I (hS : wpDifferenceUnits) {a b : Fin 2 → ZMod p} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : torsionWeierstrassP p a I = torsionWeierstrassP p b I) : b = a ∨ b = -a := by
  by_contra hNonzero
  push Not at hNonzero
  exact (hS p a b ha hb (Ne.symm hNonzero.1) fun h' => hNonzero.2 (by rw [h', neg_neg])).1 I h

private def quarterTurn (p : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod p) := !![0, -1; 1, 0]

private lemma quarter_turn_mul_vec (a : Fin 2 → ZMod p) : (quarterTurn p).mulVec a = ![-a 1, a 0] := by
  ext i
  fin_cases i <;> simp [quarterTurn, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma quarter_turn_sq : quarterTurn p ^ 2 = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quarterTurn, sq, Matrix.mul_apply, Fin.sum_univ_two]

private lemma quarter_turn_ne_zero_self_or_neg (hp : 1000 ≤ p) {a : Fin 2 → ZMod p} (ha : a ≠ 0) :
    ![-a 1, a 0] ≠ 0 ∧ ![-a 1, a 0] ≠ a ∧ ![-a 1, a 0] ≠ -a := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h))
    omega
  have key : a 0 = 0 → a 1 = 0 → False := fun h0 h1 =>
    ha (by ext i; fin_cases i <;> simp [h0, h1])
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    have e0 := congrFun h 0 <;> have e1 := congrFun h 1 <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.neg_apply, Pi.zero_apply] at e0 e1
  · exact key e1 (neg_eq_zero.1 e0)
  · have h1 : a 1 = 0 :=
      (mul_eq_zero.1 (by linear_combination -e1 - e0 : (2 : ZMod p) * a 1 = 0)).resolve_left h2
    exact key (by rw [e1, h1]) h1
  · have h0 : a 0 = 0 :=
      (mul_eq_zero.1 (by linear_combination e1 + e0 : (2 : ZMod p) * a 0 = 0)).resolve_left h2
    exact key h0 (by linear_combination h0 - e0)

private lemma fricke_quarter_turn_S (hW : frickeInvariance) (k : Fin 3) (a : Fin 2 → ZMod p) (τ : ℍ) :
    frickeFunction k p ((quarterTurn p).mulVec a) (ModularGroup.S • τ) = frickeFunction k p a τ := by
  rw [← hW k p ModularGroup.S a]
  congr 2
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ModularGroup.S, quarterTurn]

omit [Fact p.Prime] in
private lemma wp_eq_or_neg_of_fricke_one_eq_I (hS : wpDifferenceUnits) (hIndexJ : latticeJEqJ) (hO : jRamificationOrder)
    {a b : Fin 2 → ZMod p} (h : frickeFunction 1 p b I = frickeFunction 1 p a I) :
    torsionWeierstrassP p b I = torsionWeierstrassP p a I ∨ torsionWeierstrassP p b I = -torsionWeierstrassP p a I := by
  have h4 := lattice_c4_I_ne_zero hS hIndexJ hO
  have hd := lattice_discriminant_I_ne_zero hS hIndexJ hO
  simp only [frickeFunction] at h
  field_simp at h
  exact sq_eq_sq_iff_eq_or_eq_neg.1 h

private lemma wp_quarter_turn_neg_and_ne_zero (hW : frickeInvariance) (hS : wpDifferenceUnits) (hIndexJ :
    latticeJEqJ) (hO : jRamificationOrder)
    (hp : 1000 ≤ p) {a : Fin 2 → ZMod p} (ha : a ≠ 0) :
    torsionWeierstrassP p ![-a 1, a 0] I = -torsionWeierstrassP p a I ∧ torsionWeierstrassP p a I ≠ 0 := by
  obtain ⟨h0, h1, h2⟩ := quarter_turn_ne_zero_self_or_neg hp ha
  have hNonzero : torsionWeierstrassP p ![-a 1, a 0] I ≠ torsionWeierstrassP p a I := (hS p _ _ h0 ha h1 h2).1 I
  have h := fricke_quarter_turn_S hW 1 a I
  rw [show ModularGroup.S • I = I by rw [modular_S_smul]; ext; simp, quarter_turn_mul_vec] at h
  have e := (wp_eq_or_neg_of_fricke_one_eq_I hS hIndexJ hO h).resolve_left hNonzero
  exact ⟨e, fun h => hNonzero (by rw [e, h, neg_zero])⟩

private lemma quarter_turn_orbit_of_fricke_eq_I (hW : frickeInvariance) (hS : wpDifferenceUnits)
    (hIndexJ : latticeJEqJ) (hO : jRamificationOrder) (hp : 1000 ≤ p) {a b : Fin 2 → ZMod p} (ha : a ≠ 0)
    (hb : b ≠ 0) (h : frickeFunction 1 p b I = frickeFunction 1 p a I) :
    ∃ n : Fin 4, b = (quarterTurn p ^ n.val).mulVec a := by
  have h3 : quarterTurn p ^ 3 = -quarterTurn p := by rw [pow_succ, quarter_turn_sq, neg_one_mul]
  rcases wp_eq_or_neg_of_fricke_one_eq_I hS hIndexJ hO h with hx | hx
  · rcases eq_or_neg_of_torsion_wp_eq_at_I hS ha hb hx.symm with e | e
    · exact ⟨0, by simp [e]⟩
    · exact ⟨2, by simp [e, quarter_turn_sq, Matrix.neg_mulVec]⟩
  · rcases eq_or_neg_of_torsion_wp_eq_at_I hS (quarter_turn_ne_zero_self_or_neg hp ha).1 hb
      (by rw [(wp_quarter_turn_neg_and_ne_zero hW hS hIndexJ hO hp ha).1, hx]) with e | e
    · exact ⟨1, by rw [e, Fin.val_one, pow_one, quarter_turn_mul_vec]⟩
    · exact ⟨3, by
        rw [e, show ((3 : Fin 4) : ℕ) = 3 from rfl, h3, Matrix.neg_mulVec, quarter_turn_mul_vec]⟩

private lemma eq_quarter_turn_pow_of_pointwise (hp : 1000 ≤ p) {M : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (h : ∀ a : Fin 2 → ZMod p, a ≠ 0 → ∃ n : Fin 4, M.mulVec a = (quarterTurn p ^ n.val).mulVec a) :
    ∃ n : ℕ, M = quarterTurn p ^ n := by
  have hNonzero : ∀ t : ZMod p, (![1, t] : Fin 2 → ZMod p) ≠ 0 := fun t e => by
    simpa using congrFun e 0
  choose n hn using fun t => h _ (hNonzero t)
  obtain ⟨s, t, hst, e⟩ := Fintype.exists_ne_map_eq_of_card_lt n
    (by rw [ZMod.card, Fintype.card_fin]; omega)
  refine ⟨n s, ?_⟩
  have hs := hn s
  have ht := hn t
  rw [← e] at ht
  generalize quarterTurn p ^ (n s).val = U at hs ht
  have hAction4 : ∀ i, M i 1 = U i 1 ∧ M i 0 = U i 0 := fun i => by
    have e1 := congrFun hs i
    have e2 := congrFun ht i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one] at e1 e2
    have e3 : M i 1 = U i 1 :=
      mul_right_cancel₀ (sub_ne_zero.2 hst) (by linear_combination e1 - e2)
    exact ⟨e3, by linear_combination e1 - s * e3⟩
  ext i j
  fin_cases j
  exacts [(hAction4 i).2, (hAction4 i).1]

private lemma fricke_analytic_at_I (hE : frickeIntegralExpansion) (k : Fin 3) {a : Fin 2 → ZMod p}
    (ha : a ≠ 0) : AnalyticAt ℂ (fun z => frickeFunction k p a (ofComplex z)) Complex.I := by
  obtain ⟨β, -, hβ, -⟩ := hE k p a ha
  have hm : (frickeScale k p : ℂ) ≠ 0 := Nat.cast_ne_zero.2
    (pow_ne_zero _ (mul_ne_zero (by norm_num) (Fact.out : p.Prime).ne_zero))
  have h1 := (UpperHalfPlane.mdifferentiable_iff.1 hβ).analyticAt
    (isOpen_upperHalfPlaneSet.mem_nhds (show 0 < Complex.I.im by simp))
  have h2 : (fun z => frickeFunction k p a (ofComplex z)) = fun z => (frickeScale k p : ℂ)⁻¹ *
      ((fun τ => frickeScale k p * frickeFunction k p a τ) ∘ ofComplex) z := by
    funext z
    simp [hm]
  rw [h2]
  exact analyticAt_const.mul h1

private lemma of_complex_I : ofComplex Complex.I = I := ofComplex_apply I

private noncomputable def frickeZeroDerivAtI (a : Fin 2 → ZMod p) : ℂ :=
  deriv (fun z => frickeFunction 0 p a (ofComplex z)) Complex.I

private lemma fricke_zero_deriv_I_ne_zero (hW : frickeInvariance) (hE : frickeIntegralExpansion) (hS : wpDifferenceUnits)
    (hIndexJ : latticeJEqJ) (hR : frickeRelations) (hO : jRamificationOrder) (hp : 1000 ≤ p) {a : Fin 2 → ZMod p}
    (ha : a ≠ 0) : frickeZeroDerivAtI a ≠ 0 := by
  intro h
  have h0 := fricke_analytic_at_I hE 0 ha
  have h1 := fricke_analytic_at_I hE 1 ha
  have hj : analyticOrderAt (fun z : ℂ => modularJ (ofComplex z) - 1728) Complex.I = 2 := by
    simpa [j_at_I_eq_1728 hS hIndexJ hO] using hO I
  have hajNe : AnalyticAt ℂ (fun z : ℂ => modularJ (ofComplex z) - 1728) Complex.I :=
    (analyticOrderAt_ne_zero.1 (by rw [hj]; norm_num)).1
  have hOrder9 : analyticOrderAt (fun z => frickeFunction 1 p a (ofComplex z)) Complex.I = 0 := by
    rw [h1.analyticOrderAt_eq_zero, of_complex_I]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (lattice_c4_I_ne_zero hS hIndexJ hO))
      (pow_ne_zero _ (wp_quarter_turn_neg_and_ne_zero hW hS hIndexJ hO hp ha).2)) (lattice_discriminant_I_ne_zero hS hIndexJ hO)
  have h2 : ((2 : ℕ) : ℕ∞) ≤ analyticOrderAt (fun z => frickeFunction 0 p a (ofComplex z)) Complex.I := by
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero h0]
    intro i hi
    interval_cases i
    · rw [iteratedDeriv_zero, of_complex_I, fricke_zero_I_eq_zero]
    · rw [iteratedDeriv_one]
      exact h
  have e : (fun z => frickeFunction 0 p a (ofComplex z)) * (fun z => frickeFunction 0 p a (ofComplex z)) =
      (fun z : ℂ => modularJ (ofComplex z) - 1728) * fun z => frickeFunction 1 p a (ofComplex z) := by
    funext z
    simpa [sq] using (hR p a (ofComplex z)).1
  have e2 := congrArg (analyticOrderAt · Complex.I) e
  simp only [analyticOrderAt_mul h0 h0, analyticOrderAt_mul hajNe h1, hj, hOrder9] at e2
  have h3 := add_le_add h2 h2
  rw [e2] at h3
  exact absurd h3 (by decide)

private lemma fricke_zero_deriv_I_quarter_turn (hW : frickeInvariance) (hE : frickeIntegralExpansion) (hp : 1000 ≤ p)
    {a : Fin 2 → ZMod p} (ha : a ≠ 0) : frickeZeroDerivAtI ((quarterTurn p).mulVec a) = -frickeZeroDerivAtI a := by
  have hb : (quarterTurn p).mulVec a ≠ 0 := by
    rw [quarter_turn_mul_vec]
    exact (quarter_turn_ne_zero_self_or_neg hp ha).1
  have hI : (-Complex.I)⁻¹ = Complex.I := by simp
  have hinv : HasDerivAt (fun z : ℂ => (-z)⁻¹) (-1) Complex.I := by
    convert (hasDerivAt_neg Complex.I).inv (neg_ne_zero.2 Complex.I_ne_zero) using 1
    simp
  have hd := (fricke_analytic_at_I hE 0 hb).differentiableAt.hasDerivAt
  rw [← hI] at hd
  have hc := hd.comp Complex.I hinv
  have hRealization : (fun z => frickeFunction 0 p a (ofComplex z)) =ᶠ[nhds Complex.I]
      (fun z => frickeFunction 0 p ((quarterTurn p).mulVec a) (ofComplex z)) ∘ fun z : ℂ => (-z)⁻¹ := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds (show 0 < Complex.I.im by simp)] with z hz
    rw [← fricke_quarter_turn_S hW, ofComplex_apply_of_im_pos hz, modular_S_smul,
      Function.comp_apply, ← ofComplex_apply (UpperHalfPlane.mk _ _)]
  rw [frickeZeroDerivAtI, frickeZeroDerivAtI, (hc.congr_of_eventuallyEq hRealization).deriv, hI]
  ring

private lemma fricke_deriv_I_quarter_turn_pow (hW : frickeInvariance) (hE : frickeIntegralExpansion) (hp : 1000 ≤ p)
    {a : Fin 2 → ZMod p} (ha : a ≠ 0) (n : ℕ) : (quarterTurn p ^ n).mulVec a ≠ 0 ∧
      frickeZeroDerivAtI ((quarterTurn p ^ n).mulVec a) = (-1) ^ n * frickeZeroDerivAtI a := by
  induction n with
  | zero => simp [ha]
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, fricke_zero_deriv_I_quarter_turn hW hE hp ih.1, ih.2,
      quarter_turn_mul_vec]
    exact ⟨(quarter_turn_ne_zero_self_or_neg hp ih.1).1, by ring⟩

private noncomputable def frickeAtAdjugate (h : GL (Fin 2) (ZMod p)) (τ : ℍ)
    (lift2 : Fin 3 × {v : Fin 2 → ZMod p // v ≠ 0}) : ℂ :=
  frickeFunction lift2.1 p ((h : Matrix (Fin 2) (Fin 2) (ZMod p)).adjugate.mulVec lift2.2.1) τ

private noncomputable def partialFourierRightTranslate (w : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (h : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ :=
  secondColumnFourierTransform fun Y => w (Y * (h⁻¹ : GL (Fin 2) (ZMod p)))

private lemma weighted_fricke_sum_eq_gl_sum (w : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (f : MvPolynomial (Fin 3 × {v : Fin 2 → ZMod p // v ≠ 0}) ℚ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) (τ : ℍ) :
    ∑ Y₀, w Y₀ * fourierFrickeOrbitSum f Y₀ 0 X τ =
      ∑ h, partialFourierRightTranslate w h X * MvPolynomial.aeval (frickeAtAdjugate h τ) f := by
  have key : ∀ Y, ∑ Y₀, w Y₀ * twistedFrickeOrbitSum f Y₀ 0 Y τ = ∑ h : GL (Fin 2) (ZMod p),
      w (Y * (h⁻¹ : GL (Fin 2) (ZMod p))) * MvPolynomial.aeval (frickeAtAdjugate h τ) f := by
    intro Y
    simp only [twistedFrickeOrbitSum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    simp only [← Units.mul_inv_eq_iff_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, zero_mul, AddChar.map_zero_eq_one, one_mul]
    rfl
  calc ∑ Y₀, w Y₀ * fourierFrickeOrbitSum f Y₀ 0 X τ
      = secondColumnFourierTransform (fun Y => ∑ Y₀, w Y₀ * twistedFrickeOrbitSum f Y₀ 0 Y τ) X := by
        simp only [fourierFrickeOrbitSum, secondColumnFourierTransform, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
        simp only [key, partialFourierRightTranslate, secondColumnFourierTransform, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private lemma weighted_fricke_gl_sum_mem_span (hW : frickeInvariance) (hE : frickeIntegralExpansion) (hG : frickeGaloisAction)
    (w : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (g : MvPolynomial (Fin 3 × {v : Fin 2 → ZMod p // v ≠ 0}) ℂ) :
    (fun X τ => ∑ h, partialFourierRightTranslate w h X * MvPolynomial.eval (frickeAtAdjugate h τ) g) ∈
      Submodule.span ℂ {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ | IsBoundedDenominatorMatrixForm F} := by
  induction g using MvPolynomial.induction_on' with
  | monomial m a =>
    have e : (fun X τ => ∑ h, partialFourierRightTranslate w h X *
        MvPolynomial.eval (frickeAtAdjugate h τ) (MvPolynomial.monomial m a)) =
        a • ∑ Y₀, w Y₀ • fourierFrickeOrbitSum (MvPolynomial.monomial m 1) Y₀ 0 := by
      funext X τ
      simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, weighted_fricke_sum_eq_gl_sum,
        MvPolynomial.eval_monomial, MvPolynomial.aeval_monomial, map_one, one_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun Y₀ _ => Submodule.smul_mem _ _
      (Submodule.subset_span (transformed_fricke_sum_rational_data hW hE hG _ _ _)))
  | add f g hf hg =>
    convert Submodule.add_mem _ hf hg using 1
    funext X τ
    simp only [map_add, mul_add, Finset.sum_add_distrib, Pi.add_apply]

open Classical in
private lemma exists_polynomial_point_indicator {ι σ : Type*} [Fintype ι] (x : ι → σ → ℂ) (x₀ : σ → ℂ) :
    ∃ g : MvPolynomial σ ℂ, ∀ i, MvPolynomial.eval (x i) g = if x i = x₀ then 1 else 0 := by
  have h : ∀ i, ∃ g : MvPolynomial σ ℂ, MvPolynomial.eval x₀ g = 1 ∧
      (x i ≠ x₀ → MvPolynomial.eval (x i) g = 0) := by
    intro i
    by_cases hi : x i = x₀
    · exact ⟨1, map_one _, fun h => absurd hi h⟩
    · obtain ⟨s, hs⟩ := Function.ne_iff.1 hi
      refine ⟨MvPolynomial.C (x₀ s - x i s)⁻¹ * (MvPolynomial.X s - MvPolynomial.C (x i s)),
        ?_, fun _ => by simp⟩
      simp [sub_ne_zero.2 hs.symm]
  choose g hg using h
  refine ⟨∏ i, g i, fun i => ?_⟩
  rw [map_prod]
  split_ifs with hi
  · simp [hi, fun j => (hg j).1]
  · exact Finset.prod_eq_zero (Finset.mem_univ i) ((hg i).2 hi)

private lemma fricke_polynomial_differentiable_I (hE : frickeIntegralExpansion) (h : GL (Fin 2) (ZMod p))
    (g : MvPolynomial (Fin 3 × {v : Fin 2 → ZMod p // v ≠ 0}) ℂ) :
    DifferentiableAt ℂ (fun z => MvPolynomial.eval (frickeAtAdjugate h (ofComplex z)) g) Complex.I := by
  induction g using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simpa using hf.fun_add hg
  | mul_X f lift2 hf =>
    simpa [frickeAtAdjugate] using hf.fun_mul
      (fricke_analytic_at_I hE lift2.1 (gl_adjugate_mul_vec_ne_zero h lift2.2.2)).differentiableAt

private lemma fricke_stabilizer_I_quarter_turn_pow (hW : frickeInvariance) (hS : wpDifferenceUnits) (hIndexJ : latticeJEqJ)
    (hO : jRamificationOrder) (hp : 1000 ≤ p) {h : GL (Fin 2) (ZMod p)}
    (e : frickeAtAdjugate h I = frickeAtAdjugate 1 I) :
    ∃ n : ℕ, (h : Matrix (Fin 2) (Fin 2) (ZMod p)).adjugate = quarterTurn p ^ n ∧
      ((h⁻¹ : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) = quarterTurn p ^ n := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (h : Matrix (Fin 2) (Fin 2) (ZMod p)).adjugate = quarterTurn p ^ n :=
    eq_quarter_turn_pow_of_pointwise hp fun a ha =>
      quarter_turn_orbit_of_fricke_eq_I hW hS hIndexJ hO hp ha (gl_adjugate_mul_vec_ne_zero h ha)
        (by simpa [frickeAtAdjugate] using congrFun e (1, ⟨a, ha⟩))
  refine ⟨n, hn, Units.inv_eq_of_mul_eq_one_right ?_⟩
  have hDetAux4 := congrArg Matrix.det hn
  rw [Matrix.det_adjugate, Matrix.det_pow] at hDetAux4
  simp only [Fintype.card_fin, Nat.add_one_sub_one, pow_one, quarterTurn, Matrix.det_fin_two_of,
    mul_zero, mul_one, zero_sub, neg_neg, one_pow] at hDetAux4
  rw [← hn, Matrix.mul_adjugate, hDetAux4, one_smul]

private lemma translated_fourier_eigen_quarter_turn {v : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} {ε : ℂ}
    (hU : ∀ X, matrixFourierTransform v X = ε * v X) {h : GL (Fin 2) (ZMod p)} {n : ℕ}
    (hn : ((h⁻¹ : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) = quarterTurn p ^ n)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    partialFourierRightTranslate (secondColumnFourierTransform v) h X = ε ^ n * v X := by
  have hLin2 : ∀ (c : ℂ) (f : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) Y,
      secondColumnFourierTransform (fun Z => c * f Z) Y = c * secondColumnFourierTransform f Y := by
    intro c f Y
    simp only [secondColumnFourierTransform, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hPowBound8 : ∀ (m : ℕ) Y,
      secondColumnFourierTransform v (Y * quarterTurn p ^ m) = ε ^ m * secondColumnFourierTransform v Y := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro Y
      rw [pow_succ, ← Matrix.mul_assoc, quarterTurn, ← partial_fourier_fourier_eq_right_S,
        show matrixFourierTransform v = fun Z => ε * v Z from funext hU, hLin2, ← quarterTurn, ih]
      ring
  rw [partialFourierRightTranslate, hn]
  simp only [hPowBound8]
  rw [hLin2, partial_fourier_involutive]

theorem exists_fricke_jet_at_I (hW : frickeInvariance) (hE : frickeIntegralExpansion) (hG : frickeGaloisAction)
    (hS : wpDifferenceUnits) (hIndexJ : latticeJEqJ)
    (hR : frickeRelations) (hO : jRamificationOrder) (hp : 1000 ≤ p) (k : ℕ) (hk : k < 2) (v : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (hWitness : ∀ X, v (-X) = v X) (hU : ∀ X, matrixFourierTransform v X = (-1) ^ k * v X) :
    ∃ (n : ℕ) (F : Fin n → Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ) (a : Fin n → ℂ), (∀ i, IsBoundedDenominatorMatrixForm (F i)) ∧
      ∀ X, (∀ l < k, iteratedDeriv l (fun z => ∑ i, a i * F i X (ofComplex z)) Complex.I = 0) ∧
        iteratedDeriv k (fun z => ∑ i, a i * F i X (ofComplex z)) Complex.I = v X := by
  classical
  have _ := hWitness
  obtain ⟨g, hg⟩ := exists_polynomial_point_indicator (fun h : GL (Fin 2) (ZMod p) => frickeAtAdjugate h I)
    (frickeAtAdjugate 1 I)
  set T := Finset.univ.filter fun h : GL (Fin 2) (ZMod p) => frickeAtAdjugate h I = frickeAtAdjugate 1 I
    with hT
  have hN : (T.card : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨1, by simp [hT]⟩)
  have ha : (![1, 0] : Fin 2 → ZMod p) ≠ 0 := fun e => by simpa using congrFun e 0
  have hD := fricke_zero_deriv_I_ne_zero hW hE hS hIndexJ hR hO hp ha
  obtain ⟨n, a, F, hF⟩ := Submodule.mem_span_set'.1 (weighted_fricke_gl_sum_mem_span hW hE hG
    (secondColumnFourierTransform v) (MvPolynomial.C ((T.card : ℂ) * frickeZeroDerivAtI ![(1 : ZMod p), 0] ^ k)⁻¹ *
      MvPolynomial.X (0, ⟨_, ha⟩) ^ k * g))
  refine ⟨n, fun i => (F i).1, a, fun i => (F i).2, fun X => ?_⟩
  have e : (fun z => ∑ i, a i * (F i).1 X (ofComplex z)) = fun z => ∑ h,
      partialFourierRightTranslate (secondColumnFourierTransform v) h X *
        (((T.card : ℂ) * frickeZeroDerivAtI ![(1 : ZMod p), 0] ^ k)⁻¹ *
          frickeAtAdjugate h (ofComplex z) (0, ⟨_, ha⟩) ^ k *
            MvPolynomial.eval (frickeAtAdjugate h (ofComplex z)) g) := by
    funext z
    simpa using congrFun (congrFun hF X) (ofComplex z)
  have hsum : ∀ d : GL (Fin 2) (ZMod p) → ℂ, (∀ h ∈ T, d h = (T.card : ℂ)⁻¹ * v X) →
      ∑ h, d h * MvPolynomial.eval (frickeAtAdjugate h I) g = v X := by
    intro d hd
    simp only [hg, mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter, Finset.sum_congr rfl hd, Finset.sum_const, nsmul_eq_mul]
    field_simp
  rw [e]
  interval_cases k
  · refine ⟨fun l hl => absurd hl (Nat.not_lt_zero l), ?_⟩
    simp only [iteratedDeriv_zero, of_complex_I, ← mul_assoc]
    refine hsum _ fun h hh => ?_
    obtain ⟨m, -, hm⟩ := fricke_stabilizer_I_quarter_turn_pow hW hS hIndexJ hO hp (Finset.mem_filter.1 hh).2
    rw [translated_fourier_eigen_quarter_turn hU hm]
    simp [mul_comm]
  · refine ⟨fun l hl => ?_, ?_⟩
    · obtain rfl : l = 0 := by omega
      simp [of_complex_I, frickeAtAdjugate,   fricke_zero_I_eq_zero]
    · have hDerivative := HasDerivAt.fun_sum (u := Finset.univ) fun (h : GL (Fin 2) (ZMod p)) _ =>
        ((((fricke_analytic_at_I hE 0
          (gl_adjugate_mul_vec_ne_zero h ha)).differentiableAt.hasDerivAt.const_mul
            ((T.card : ℂ) * frickeZeroDerivAtI ![(1 : ZMod p), 0])⁻¹).mul
          (fricke_polynomial_differentiable_I hE h g).hasDerivAt).const_mul
            (partialFourierRightTranslate (secondColumnFourierTransform v) h X))
      simp only [iteratedDeriv_one, pow_one]
      refine hDerivative.deriv.trans ?_
      simp only [of_complex_I, fricke_zero_I_eq_zero, mul_zero, zero_mul, add_zero, ← mul_assoc]
      refine hsum _ fun h hh => ?_
      obtain ⟨m, hm', hm⟩ :=
        fricke_stabilizer_I_quarter_turn_pow hW hS hIndexJ hO hp (Finset.mem_filter.1 hh).2
      rw [translated_fourier_eigen_quarter_turn hU hm, hm', ← frickeZeroDerivAtI,
        (fricke_deriv_I_quarter_turn_pow hW hE hp ha m).2]
      have hsq : ((-1 : ℂ) ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
      rw [pow_one]
      field_simp
      rw [hsq]
      ring

end ArithmeticResults
