/- Reading edition
Constructs ideals filtered by the number of derivatives in chosen directions and controls
how projected iterated derivations lower the filtration level.
-/

import Mathlib
import P.AdditionalResults.M.MultiplicityEstimateReduction
import P.AdditionalResults.C.CommutingDerivationsAndMixedVanishing

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.PeriodMethod.ZeroEstimateAuxiliaries

open CyclicIsogenyBounds.PeriodMethod CyclicIsogenyBounds.PeriodMethod.Z MvPolynomial

noncomputable section

section Basic

variable {l : ℂ} (Λ : PeriodData l)

theorem directional_deriv_comm (v w : Fin 4 → ℂ) (b : ArithmeticCompatibleForms) : Λ.coordWeight v (Λ.coordWeight w b) = Λ.coordWeight w (Λ.coordWeight v b) := by
  have h := congrArg (fun D : Derivation ℂ ArithmeticCompatibleForms ArithmeticCompatibleForms => D b) (AuxiliaryDerivations.directional_deriv_lie_zero Λ v w)
  simp only [Derivation.commutator_apply] at h
  exact sub_eq_zero.mp h

theorem coordWeight_sub (v w : Fin 4 → ℂ) : Λ.coordWeight (v - w) = Λ.coordWeight v - Λ.coordWeight w := by
  have : v - w = v + (-1 : ℂ) • w := by rw [neg_one_smul, sub_eq_add_neg]
  rw [this, Z.derivation_add2, Z.directional_deriv_smul, neg_one_smul, sub_eq_add_neg]

theorem coordinate_deriv_x (i : Fin 4) : Λ.hWittSpec i (periodVariable i) = 2 * conicParam i := by
  have h := AuxiliaryDerivations.coordinate_deriv_var Λ i (Fin.castAdd 4 i)
  rw [Pi.single_eq_same, Pi.single_apply, if_neg (AuxiliaryDerivations.x_index_ne_y_index i i)] at h
  simpa [periodVariable] using h

theorem coordinate_deriv_y (i : Fin 4) :
    Λ.hWittSpec i (conicParam i) = Polynomial.aeval (periodVariable i) (Polynomial.derivative (Λ.toPoint2 i)) := by
  have h := AuxiliaryDerivations.coordinate_deriv_var Λ i (Fin.natAdd 4 i)
  rw [Pi.single_eq_same, Pi.single_apply,
    if_neg (fun e => AuxiliaryDerivations.x_index_ne_y_index i i e.symm)] at h
  simpa [conicParam] using h

theorem coordinate_deriv_curve_relation (k i : Fin 4) :
    Λ.hWittSpec k (conicParam i ^ 2 - Polynomial.aeval (periodVariable i) (Λ.toPoint2 i)) = 0 := by
  rw [map_sub, Derivation.leibniz_pow, Derivation.map_aeval]
  by_cases h : k = i
  · subst h
    rw [coordinate_deriv_x, coordinate_deriv_y]
    simp only [smul_eq_mul, nsmul_eq_mul]
    push_cast
    ring
  · rw [AuxiliaryDerivations.coordinate_deriv_other_x Λ h, AuxiliaryDerivations.coordinate_deriv_other_y Λ h]
    simp

theorem coordWeight_conic_relation (v : Fin 4 → ℂ) (i : Fin 4) :
    Λ.coordWeight v (conicParam i ^ 2 - Polynomial.aeval (periodVariable i) (Λ.toPoint2 i)) = 0 := by
  have key : ∀ t : Finset (Fin 4),
      (∑ k ∈ t, v k • Λ.hWittSpec k) (conicParam i ^ 2 - Polynomial.aeval (periodVariable i) (Λ.toPoint2 i)) = 0 := by
    intro t
    classical
    induction t using Finset.induction_on with
    | empty => simp
    | insert j t hj ih =>
      rw [Finset.sum_insert hj, Derivation.add_apply, Derivation.smul_apply, ih, coordinate_deriv_curve_relation]
      simp
  exact key Finset.univ

theorem proj_mem_and_sub_mem {J : Finset (Fin 4)} {V : Submodule ℂ (Fin 4 → ℂ)} (h : IsCompl (coordinateSubspace J) V)
    (x : Fin 4 → ℂ) : proj h x ∈ coordinateSubspace J ∧ x - proj h x ∈ V := by
  refine ⟨by simp [proj], ?_⟩
  have := Submodule.projection_add_projection_eq_self h x
  have h2 : x - proj h x = V.projection (coordinateSubspace J) h.symm x := by
    rw [sub_eq_iff_eq_add, add_comm]
    exact this.symm
  rw [h2]
  simp

theorem uniformization_add_lattice (x la : Fin 4 → ℂ) (hla : la ∈ Λ.productPeriodLattice) : Λ.energy (x + la) = Λ.energy x := by
  have hl : ∀ i, la i ∈ (Λ.matrixBlock i).lattice := fun i =>
    hla i (Set.mem_univ i)
  unfold PeriodData.energy
  funext k
  refine Fin.addCases (fun i => ?_) (fun i => ?_) k
  · simp only [Fin.addCases_left, PeriodData.shiftedWeierstrassX3, Pi.add_apply]
    rw [PeriodPair.weierstrassP_add_coe (Λ.matrixBlock i) (x i) ⟨la i, hl i⟩]
  · simp only [Fin.addCases_right, PeriodData.weierstrassY3, Pi.add_apply]
    rw [PeriodPair.derivWeierstrassP_add_coe (Λ.matrixBlock i) (x i) ⟨la i, hl i⟩]

theorem vanish_at_projected_lattice_shift (hSetup2 : ZeroSetStableUnderTranslation) (p : Ideal ArithmeticCompatibleForms) {J : Finset (Fin 4)}
    (h : IsCompl (coordinateSubspace J) (Stab Λ p)) (z la : Fin 4 → ℂ) (hla : la ∈ Λ.productPeriodLattice) (hz : z ∈ scaledOrbitSet Λ p)
    (hf : avoidsCoordinateLattices Λ (z + proj h la)) : ∀ b ∈ p, MvPolynomial.aeval (Λ.energy (z + proj h la)) b = 0 := by
  obtain ⟨_, hWitness⟩ := proj_mem_and_sub_mem h la
  set v := la - proj h la with hvDef
  have hl : ∀ i, la i ∈ (Λ.matrixBlock i).lattice := fun i =>
    hla i (Set.mem_univ i)
  have e : z + proj h la = (z + -v) + la := by
    rw [hvDef]
    abel
  have hfin : avoidsCoordinateLattices Λ (z + -v) := by
    intro i hi
    apply hf i
    rw [e]
    exact (Λ.matrixBlock i).lattice.add_mem hi (hl i)
  have hmem := hSetup2 l Λ p z (-v) hz (Submodule.neg_mem _ hWitness) hfin
  intro b hb
  rw [e, uniformization_add_lattice Λ _ _ hla]
  exact hmem.2 b hb

end Basic

section CMFieldProperties2

variable {l : ℂ} (Λ : PeriodData l)

def map_mem2 (ws : List (Bool × (Fin 4 → ℂ))) (b : ArithmeticCompatibleForms) : ArithmeticCompatibleForms :=
  ws.foldl (fun acc x => Λ.coordWeight x.2 acc) b

def left_independent_input_proof (ws : List (Bool × (Fin 4 → ℂ))) : ℕ := ws.countP (fun x => x.1)

def LettersInSubspaces (V W : Submodule ℂ (Fin 4 → ℂ)) (ws : List (Bool × (Fin 4 → ℂ))) : Prop :=
  ∀ x ∈ ws, (x.1 = true → x.2 ∈ W) ∧ (x.1 = false → x.2 ∈ V)

theorem applyWord_cons2 (x : Bool × (Fin 4 → ℂ)) (ws : List (Bool × (Fin 4 → ℂ))) (b : ArithmeticCompatibleForms) :
    map_mem2 Λ (x :: ws) b = map_mem2 Λ ws (Λ.coordWeight x.2 b) := rfl

theorem applyWord_nil2 (b : ArithmeticCompatibleForms) : map_mem2 Λ [] b = b := rfl

theorem marked_count_cons (x : Bool × (Fin 4 → ℂ)) (ws : List (Bool × (Fin 4 → ℂ))) :
    left_independent_input_proof (x :: ws) = left_independent_input_proof ws + if x.1 then 1 else 0 := by
  unfold left_independent_input_proof
  rw [List.countP_cons]

theorem applyWord_add (ws : List (Bool × (Fin 4 → ℂ))) (a b : ArithmeticCompatibleForms) :
    map_mem2 Λ ws (a + b) = map_mem2 Λ ws a + map_mem2 Λ ws b := by
  induction ws generalizing a b with
  | nil => rfl
  | cons x ws ih => rw [applyWord_cons2, applyWord_cons2, applyWord_cons2, map_add, ih]

theorem applyWord_smul (ws : List (Bool × (Fin 4 → ℂ))) (c : ℂ) (b : ArithmeticCompatibleForms) :
    map_mem2 Λ ws (c • b) = c • map_mem2 Λ ws b := by
  induction ws generalizing b with
  | nil => rfl
  | cons x ws ih => rw [applyWord_cons2, applyWord_cons2, Derivation.map_smul, ih]

theorem applyWord_zero (ws : List (Bool × (Fin 4 → ℂ))) : map_mem2 Λ ws 0 = 0 := by
  simpa using applyWord_smul Λ ws 0 0

theorem word_deriv_comm_directional_deriv (ws : List (Bool × (Fin 4 → ℂ))) (v : Fin 4 → ℂ) (b : ArithmeticCompatibleForms) :
    map_mem2 Λ ws (Λ.coordWeight v b) = Λ.coordWeight v (map_mem2 Λ ws b) := by
  induction ws generalizing b with
  | nil => rfl
  | cons x ws ih => rw [applyWord_cons2, applyWord_cons2, directional_deriv_comm, ih]

variable (p : Ideal ArithmeticCompatibleForms) (V W : Submodule ℂ (Fin 4 → ℂ))

theorem applyWord_mul_mem (ws : List (Bool × (Fin 4 → ℂ))) (hws : LettersInSubspaces V W ws) :
    ∀ (t : ℕ) (c b : ArithmeticCompatibleForms), (∀ ws', LettersInSubspaces V W ws' → left_independent_input_proof ws' ≤ t → map_mem2 Λ ws' b ∈ p) →
      left_independent_input_proof ws ≤ t → map_mem2 Λ ws (c * b) ∈ p := by
  induction ws with
  | nil =>
    intro t c b hb _
    exact p.mul_mem_left c (hb [] (fun x hx => absurd hx List.not_mem_nil) (Nat.zero_le _))
  | cons x ws ih =>
    intro t c b hb hc
    have hwSize : LettersInSubspaces V W ws := fun y hy => hws y (List.mem_cons_of_mem _ hy)
    have hx := hws x List.mem_cons_self
    rw [marked_count_cons] at hc
    rw [applyWord_cons2, Derivation.leibniz, smul_eq_mul, smul_eq_mul, applyWord_add]
    refine p.add_mem ?_ ?_
    · refine ih hwSize (t - if x.1 then 1 else 0) c (Λ.coordWeight x.2 b) (fun ws' hWitness hWeights => ?_) (by omega)
      rw [← applyWord_cons2]
      refine hb (x :: ws') (fun y hy => ?_) ?_
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact hx
        · exact hWitness y hy
      · rw [marked_count_cons]
        omega
    · rw [mul_comm]
      exact ih hwSize t (Λ.coordWeight x.2 c) b hb (by omega)

def filteredDerivIdeal (t : ℕ) : Ideal ArithmeticCompatibleForms where
  carrier := {b | ∀ ws, LettersInSubspaces V W ws → left_independent_input_proof ws ≤ t → map_mem2 Λ ws b ∈ p}
  add_mem' := by
    intro a b ha hb ws hWitness hc
    rw [applyWord_add]
    exact p.add_mem (ha ws hWitness hc) (hb ws hWitness hc)
  zero_mem' := by
    intro ws _ _
    rw [applyWord_zero]
    exact p.zero_mem
  smul_mem' := by
    intro c b hb ws hWitness hc
    exact applyWord_mul_mem Λ p V W ws hWitness _ c b hb hc

theorem mem_filtered_deriv_ideal_iff {t : ℕ} {b : ArithmeticCompatibleForms} :
    b ∈ filteredDerivIdeal Λ p V W t ↔ ∀ ws, LettersInSubspaces V W ws → left_independent_input_proof ws ≤ t → map_mem2 Λ ws b ∈ p := Iff.rfl

theorem mem_of_mem_filtered_deriv_ideal {t : ℕ} {b : ArithmeticCompatibleForms} (hb : b ∈ filteredDerivIdeal Λ p V W t) : b ∈ p :=
  hb [] (fun x hx => absurd hx List.not_mem_nil) (Nat.zero_le _)

theorem mem_filtered_deriv_ideal_of_le {t t' : ℕ} (hTLe21 : t' ≤ t) {b : ArithmeticCompatibleForms} (hb : b ∈ filteredDerivIdeal Λ p V W t) :
    b ∈ filteredDerivIdeal Λ p V W t' :=
  fun ws hWitness hc => hb ws hWitness (hc.trans hTLe21)

theorem deriv_mem_filtered_ideal_of_mem_left {t : ℕ} {v : Fin 4 → ℂ} (hWitness : v ∈ V) {b : ArithmeticCompatibleForms} (hb : b ∈ filteredDerivIdeal Λ p V W t) :
    Λ.coordWeight v b ∈ filteredDerivIdeal Λ p V W t := by
  intro ws hws hc
  rw [← applyWord_cons2 Λ (false, v)]
  refine hb _ (fun y hy => ?_) (by rw [marked_count_cons]; simpa using hc)
  rcases List.mem_cons.mp hy with rfl | hy
  · exact ⟨fun h => absurd h (by simp), fun _ => hWitness⟩
  · exact hws y hy

theorem deriv_mem_filtered_ideal_of_mem_right {t : ℕ} {w : Fin 4 → ℂ} (hw : w ∈ W) {b : ArithmeticCompatibleForms} (hb : b ∈ filteredDerivIdeal Λ p V W (t + 1)) :
    Λ.coordWeight w b ∈ filteredDerivIdeal Λ p V W t := by
  intro ws hws hc
  rw [← applyWord_cons2 Λ (true, w)]
  refine hb _ (fun y hy => ?_) (by rw [marked_count_cons]; simpa using hc)
  rcases List.mem_cons.mp hy with rfl | hy
  · exact ⟨fun _ => hw, fun h => absurd h (by simp)⟩
  · exact hws y hy

end CMFieldProperties2

section AuxiliaryEstimates4

variable {l : ℂ} (Λ : PeriodData l)

theorem projected_deriv_mem_filtered_ideal (p : Ideal ArithmeticCompatibleForms) {J : Finset (Fin 4)} (h : IsCompl (coordinateSubspace J) (Stab Λ p)) {t : ℕ}
    {x : Fin 4 → ℂ} (hx : x ∈ Λ.periodGraphPlane.map (proj h)) {b : ArithmeticCompatibleForms}
    (hb : b ∈ filteredDerivIdeal Λ p (Stab Λ p) Λ.periodGraphPlane (t + 1)) : Λ.coordWeight x b ∈ filteredDerivIdeal Λ p (Stab Λ p) Λ.periodGraphPlane t := by
  obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hx
  have e : proj h w = w - (w - proj h w) := by abel
  rw [e, coordWeight_sub, Derivation.sub_apply]
  exact Submodule.sub_mem _ (deriv_mem_filtered_ideal_of_mem_right Λ p _ _ hw hb)
    (mem_filtered_deriv_ideal_of_le Λ p _ _ (Nat.le_succ t) (deriv_mem_filtered_ideal_of_mem_left Λ p _ _ (proj_mem_and_sub_mem h w).2 hb))

def SubFamily (F : MvPolynomial (Fin 4) ℂ) (s : ℕ) : Submodule ℂ ArithmeticCompatibleForms :=
  Submodule.span ℂ {b | ∃ κ : Fin 2 → ℕ, κ 0 + κ 1 ≤ s ∧ b = Λ.iteratedDerivation4 κ (embedXVariables F)}

theorem exists_direction_linear_combination {w : Fin 4 → ℂ} (hw : w ∈ Λ.periodGraphPlane) :
    ∃ c0 c1 : ℂ, w = c0 • Λ.hWidthBound + c1 • Λ.periodVector3 := by
  obtain ⟨c, rfl⟩ := hw
  refine ⟨c 0, c 1, ?_⟩
  funext k
  simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, PeriodData.hWidthBound, PeriodData.periodVector3,
    mul_comm]

theorem first_deriv_multi_deriv (κ : Fin 2 → ℕ) (b : ArithmeticCompatibleForms) :
    Λ.coordWeight Λ.hWidthBound (Λ.iteratedDerivation4 κ b) = Λ.iteratedDerivation4 ![κ 0 + 1, κ 1] b := by
  simp only [PeriodData.iteratedDerivation4, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [Function.iterate_succ_apply']

theorem second_deriv_multi_deriv (κ : Fin 2 → ℕ) (b : ArithmeticCompatibleForms) :
    Λ.coordWeight Λ.periodVector3 (Λ.iteratedDerivation4 κ b) = Λ.iteratedDerivation4 ![κ 0, κ 1 + 1] b := by
  have hc : Function.Commute (Λ.coordWeight Λ.periodVector3) (Λ.coordWeight Λ.hWidthBound) := fun x => directional_deriv_comm Λ _ _ x
  simp only [PeriodData.iteratedDerivation4, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [(hc.iterate_right (κ 0)) _, Function.iterate_succ_apply']

theorem deriv_mem_deriv_span_succ (F : MvPolynomial (Fin 4) ℂ) (s : ℕ) {w : Fin 4 → ℂ} (hw : w ∈ Λ.periodGraphPlane) {b : ArithmeticCompatibleForms}
    (hb : b ∈ SubFamily Λ F s) : Λ.coordWeight w b ∈ SubFamily Λ F (s + 1) := by
  obtain ⟨c0, c1, rfl⟩ := exists_direction_linear_combination Λ hw
  have hle : SubFamily Λ F s ≤ (SubFamily Λ F (s + 1)).comap (Λ.coordWeight (c0 • Λ.hWidthBound + c1 • Λ.periodVector3)).toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨κ, hκ, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    show Λ.coordWeight (c0 • Λ.hWidthBound + c1 • Λ.periodVector3) (Λ.iteratedDerivation4 κ (embedXVariables F)) ∈ SubFamily Λ F (s + 1)
    rw [Z.derivation_add2, Z.directional_deriv_smul, Z.directional_deriv_smul, Derivation.add_apply, Derivation.smul_apply,
      Derivation.smul_apply, first_deriv_multi_deriv, second_deriv_multi_deriv]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ?_))
      (Submodule.smul_mem _ _ (Submodule.subset_span ?_))
    · exact ⟨_, by simp; omega, rfl⟩
    · exact ⟨_, by simp; omega, rfl⟩
  exact hle hb

theorem deriv_span_mem_of_ideal_le (F : MvPolynomial (Fin 4) ℂ) (p : Ideal ArithmeticCompatibleForms) {s N : ℕ} (hsN : s ≤ N)
    (hp : vanishingIdeal5 Λ F N ≤ p) {b : ArithmeticCompatibleForms} (hb : b ∈ SubFamily Λ F s) : b ∈ p := by
  have : SubFamily Λ F s ≤ p.restrictScalars ℂ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨κ, hκ, rfl⟩
    exact hp (Ideal.mem_sup_right (Ideal.subset_span ⟨κ, hκ.trans hsN, rfl⟩))
  exact this hb

theorem word_deriv_mem_of_order_bound (F : MvPolynomial (Fin 4) ℂ) (p : Ideal ArithmeticCompatibleForms) (N : ℕ) (hp : vanishingIdeal5 Λ F N ≤ p)
    (ws : List (Bool × (Fin 4 → ℂ))) (hws : LettersInSubspaces (Stab Λ p) Λ.periodGraphPlane ws) :
    ∀ (t s : ℕ) (b : ArithmeticCompatibleForms), left_independent_input_proof ws ≤ t → b ∈ SubFamily Λ F s → s + t + 1 ≤ N → map_mem2 Λ ws b ∈ p := by
  induction ws with
  | nil => intro t s b _ hb hst; exact deriv_span_mem_of_ideal_le Λ F p (by omega) hp hb
  | cons x ws ih =>
    intro t s b hc hb hst
    have hwSize : LettersInSubspaces (Stab Λ p) Λ.periodGraphPlane ws := fun y hy => hws y (List.mem_cons_of_mem _ hy)
    have hx := hws x List.mem_cons_self
    rw [marked_count_cons] at hc
    rw [applyWord_cons2]
    cases hx1 : x.1 with
    | true =>
      rw [hx1] at hc
      simp only [if_true] at hc
      exact ih hwSize (t - 1) (s + 1) _ (by omega) (deriv_mem_deriv_span_succ Λ F s (hx.1 hx1) hb) (by omega)
    | false =>
      rw [hx1] at hc
      rw [word_deriv_comm_directional_deriv]
      exact (hx.2 hx1) _ (ih hwSize t s b (by simpa using hc) hb hst)

theorem deriv_ideal_le_filtered_deriv_ideal (F : MvPolynomial (Fin 4) ℂ) (p : Ideal ArithmeticCompatibleForms) (T' r : ℕ) (hT : 1 ≤ T')
    (hp : vanishingIdeal5 Λ F ((r + 1) * T') ≤ p) : vanishingIdeal5 Λ F (r * T') ≤ filteredDerivIdeal Λ p (Stab Λ p) Λ.periodGraphPlane (T' - 1) := by
  refine sup_le ?_ ?_
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩ ws _ _
    cases ws with
    | nil => exact hp (Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩))
    | cons x ws => rw [applyWord_cons2, coordWeight_conic_relation, applyWord_zero]; exact p.zero_mem
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨κ, hκ, rfl⟩ ws hws hc
    refine word_deriv_mem_of_order_bound Λ F p _ hp ws hws (T' - 1) (r * T') _ hc
      (Submodule.subset_span ⟨κ, hκ, rfl⟩) ?_
    rw [add_mul, one_mul]
    omega

theorem iterate_projected_deriv_mem (p : Ideal ArithmeticCompatibleForms) {J : Finset (Fin 4)} (h : IsCompl (coordinateSubspace J) (Stab Λ p))
    {x : Fin 4 → ℂ} (k : ℕ) (hx : 0 < k → x ∈ Λ.periodGraphPlane.map (proj h)) :
    ∀ (t : ℕ) (b : ArithmeticCompatibleForms), k ≤ t → b ∈ filteredDerivIdeal Λ p (Stab Λ p) Λ.periodGraphPlane t →
      (⇑(Λ.coordWeight x))^[k] b ∈ filteredDerivIdeal Λ p (Stab Λ p) Λ.periodGraphPlane (t - k) := by
  induction k with
  | zero => intro t b _ hb; simpa using hb
  | succ k ih =>
    intro t b hk hb
    rw [Function.iterate_succ_apply']
    have h1 := ih (fun hStep => hx (Nat.succ_pos k)) t b (by omega) hb
    have e : t - k = (t - (k + 1)) + 1 := by omega
    rw [e] at h1
    exact projected_deriv_mem_filtered_ideal Λ p h (hx (Nat.succ_pos k)) h1

theorem fold_projected_derivs_mem (p : Ideal ArithmeticCompatibleForms) {J : Finset (Fin 4)} (h : IsCompl (coordinateSubspace J) (Stab Λ p)) {m : ℕ}
    (u : Fin m → Fin 4 → ℂ) (μ : Fin m →₀ ℕ)
    (hu : ∀ j, 0 < μ j → u j ∈ Λ.periodGraphPlane.map (proj h)) (L : List (Fin m)) :
    ∀ (t : ℕ) (b : ArithmeticCompatibleForms), (L.map μ).sum ≤ t → b ∈ filteredDerivIdeal Λ p (Stab Λ p) Λ.periodGraphPlane t →
      (L.foldr (fun j g => (⇑(Λ.coordWeight (u j)))^[μ j] ∘ g) id) b ∈
        filteredDerivIdeal Λ p (Stab Λ p) Λ.periodGraphPlane (t - (L.map μ).sum) := by
  induction L with
  | nil => intro t b _ hb; simpa using hb
  | cons j L ih =>
    intro t b hs hb
    simp only [List.map_cons, List.sum_cons] at hs ⊢
    simp only [List.foldr_cons, Function.comp_apply]
    have h1 := ih t b (by omega) hb
    have h2 := iterate_projected_deriv_mem Λ p h (μ j) (hu j) _ _ (by omega) h1
    have e : t - (L.map μ).sum - μ j = t - (μ j + (L.map μ).sum) := by omega
    rwa [e] at h2

def weightedOrderIdeal2 {m : ℕ} (w : Fin m → ℕ) (N : ℕ) : Ideal (MvPowerSeries (Fin m) ℂ) where
  carrier := {f | ∀ d, Finsupp.weight w d < N → MvPowerSeries.coeff d f = 0}
  add_mem' := by
    intro a b ha hb d hd
    rw [map_add, ha d hd, hb d hd, add_zero]
  zero_mem' := by
    intro d _
    simp
  smul_mem' := by
    intro c f hf d hd
    classical
    rw [smul_eq_mul, MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have : Finsupp.weight w x.2 < N := by
      refine lt_of_le_of_lt ?_ hd
      rw [← hx, map_add]
      exact Nat.le_add_left _ _
    rw [hf _ this, mul_zero]

end AuxiliaryEstimates4

end

end CyclicIsogenyBounds.PeriodMethod.ZeroEstimateAuxiliaries

namespace CyclicIsogenyBounds.PeriodMethod

open CyclicIsogenyBounds.PeriodMethod.Z CyclicIsogenyBounds.PeriodMethod.ZeroEstimateAuxiliaries

theorem weighted_vanishing_of_setup (hSetup2 : ZeroSetStableUnderTranslation) : TranslatedTaylorWeightedOrderBound := by
  intro l Λ F T' r p J h Γ p1 m u hp hu hΓ γ hγ f hf
  rcases Nat.eq_zero_or_pos T' with hT | hT
  · subst hT
    simp
  have hle : translatedTaylorIdeal Λ F (r * T') p J Γ p1 u γ ≤ weightedOrderIdeal2 (wt (sig Λ h) T') T' := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨z, b, hz, hb, rfl⟩ d hd
    obtain ⟨la, hla, hLambdaSpec3⟩ := hΓ γ hγ
    have hw : Finsupp.weight (wt (sig Λ h) T') d = ∑ j, d j * wt (sig Λ h) T' j := by
      rw [Finsupp.weight_apply, Finsupp.sum_fintype]
      · simp [smul_eq_mul]
      · intro i; simp
    have hsupp : ∀ j, 0 < d j → (j : ℕ) < sig Λ h := by
      intro j hj
      by_contra hn
      have h1 : d j * wt (sig Λ h) T' j ≤ ∑ j, d j * wt (sig Λ h) T' j :=
        Finset.single_le_sum (f := fun j => d j * wt (sig Λ h) T' j) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ j)
      have h2 : wt (sig Λ h) T' j = T' := by simp [wt, hn]
      rw [h2] at h1
      have : T' ≤ d j * T' := Nat.le_mul_of_pos_left T' hj
      omega
    have hsum : ((List.finRange m).map d).sum ≤ T' - 1 := by
      rw [← Fin.sum_univ_def]
      have : ∑ j, d j = ∑ j, d j * wt (sig Λ h) T' j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rcases Nat.eq_zero_or_pos (d j) with h0 | h0
        · simp [h0]
        · simp [wt, hsupp j h0]
      omega
    have hStageBound := deriv_ideal_le_filtered_deriv_ideal Λ F p T' r hT hp hb
    have hGenerated := fold_projected_derivs_mem Λ p h u d (fun j hj => hu j (hsupp j hj)) (List.finRange m) (T' - 1)
      b hsum hStageBound
    have hLocalEstimate := vanish_at_projected_lattice_shift Λ hSetup2 p h z la hla hz.1 (by rw [hLambdaSpec3]; exact (hz.2.2 γ hγ).1)
      _ (mem_of_mem_filtered_deriv_ideal Λ p _ _ hGenerated)
    rw [hLambdaSpec3] at hLocalEstimate
    show (∏ j, ((d j).factorial : ℂ))⁻¹ *
      (MvPolynomial.aeval (Λ.energy (z + γ))).toRingHom (multiDeriv (fun j => Λ.coordWeight (u j)) d b) = 0
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, multiDeriv]
    rw [hLocalEstimate, mul_zero]
  exact MvPowerSeries.nat_le_weightedOrder _ (hle hf)

end CyclicIsogenyBounds.PeriodMethod
