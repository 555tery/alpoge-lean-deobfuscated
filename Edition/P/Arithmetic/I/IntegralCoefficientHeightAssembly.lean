/- Reading edition
Establishes coefficient height bounds for integer polynomials and their extended relation
systems, bounds heights of candidate integer points, and assembles these estimates into
the integral coefficient bound statements.
-/

module
public import P.Arithmetic.E.ExtendedRelationLiftMembership

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.UniformSelection.HasSmallRelation3
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.UniformSelection.Core ArithmeticCore.UniformSelection.SplitGadget

namespace ExtendedRelationSystem
variable {α β σ φ ι : Type} {κ : ℕ}

theorem integerLogHeight_nonneg (x : ℤ) : 0 ≤ integerLogHeight x := Real.log_nonneg (le_max_left _ _)

theorem height_mul_le4 (x y : ℤ) : integerLogHeight (x * y) ≤ integerLogHeight x + integerLogHeight y := by
  unfold integerLogHeight
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · rw [Int.cast_mul, abs_mul]
    exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity)

def CoeffBound2 (B : ℝ) (F : MvPolynomial ι ℤ) : Prop := ∀ a, |((F.coeff a : ℤ) : ℝ)| ≤ B

namespace CoeffBound2
variable {B B' : ℝ} {F G : MvPolynomial ι ℤ}

theorem mono (h : CoeffBound2 B F) (hB : B ≤ B') : CoeffBound2 B' F := fun a => (h a).trans hB

theorem add (h : CoeffBound2 B F) (h' : CoeffBound2 B' G) : CoeffBound2 (B + B') (F + G) := fun a => by
  have : (F + G).coeff a = F.coeff a + G.coeff a := by simp
  rw [this, Int.cast_add]
  exact (abs_add_le _ _).trans (add_le_add (h a) (h' a))

theorem sub2 (h : CoeffBound2 B F) (h' : CoeffBound2 B' G) : CoeffBound2 (B + B') (F - G) := fun a => by
  rw [coeff_sub, Int.cast_sub]
  exact (abs_sub _ _).trans (add_le_add (h a) (h' a))

theorem monomial_one2 (b : ι →₀ ℕ) : CoeffBound2 1 (monomial b (1 : ℤ)) := fun a => by
  classical
  rw [coeff_monomial]
  split_ifs <;> simp

theorem mul_X2 (h : CoeffBound2 B F) (l : ι) : CoeffBound2 B (F * X l) := fun a => by
  classical
  rw [coeff_mul_X']
  split_ifs
  · exact h _
  · simpa using (abs_nonneg _).trans (h 0)

theorem rename {ι' : Type} {f : ι → ι'} (hf : Function.Injective f) (h : CoeffBound2 B F) : CoeffBound2 B (rename f F) := fun a => by
  by_cases h0 : (MvPolynomial.rename f F).coeff a = 0
  · simpa [h0] using (abs_nonneg _).trans (h 0)
  · obtain ⟨b, rfl, -⟩ := coeff_rename_ne_zero f F a h0
    rw [coeff_rename_mapDomain f hf]
    exact h b

theorem of_polynomialBound {k Q : ℕ} {J : ℝ} (h : SmallHeight k (2 * Q + 1) J F) : CoeffBound2 (Real.exp (J / (2 * Q + 1))) F := fun a => by
  have h₁ : integerLogHeight (F.coeff a) ≤ J / (2 * Q + 1) := by
    rw [le_div_iff₀' (by positivity)]
    exact_mod_cast h.2 a
  exact (le_max_right 1 _).trans ((Real.log_le_iff_le_exp (by positivity)).1 h₁)

theorem hLift4 {k Q : ℕ} {J : ℝ} (hIndexJ : 4 * Q ≤ J) (hd : F.totalDegree ≤ k) (h : CoeffBound2 (3 * Real.exp (J / (2 * Q + 1))) F) :
    SmallHeight k Q J F := by
  have hQ : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hx : 0 ≤ J / (2 * Q + 1) := div_nonneg (by linarith) (by positivity)
  refine ⟨hd, fun a => ?_⟩
  have h₁ : integerLogHeight (F.coeff a) ≤ 2 + J / (2 * Q + 1) := by
    refine (Real.log_le_iff_le_exp (by positivity)).2 (max_le (Real.one_le_exp (by linarith)) ((h a).trans ?_))
    rw [Real.exp_add]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (2 : ℝ)]) (Real.exp_pos _).le
  have h₂ : (2 * Q + 1) * (J / (2 * Q + 1)) = J := by field_simp
  nlinarith [mul_le_mul_of_nonneg_left h₁ hQ]

end CoeffBound2

theorem primary_injective : Function.Injective (to_combined_input (α := α) β σ κ) := fun _ _ h => Sum.inl_injective (Sum.inl_injective h)

theorem relationPoly_polynomialBound {den : MvPolynomial α ℤ} {num : β → MvPolynomial α ℤ} (e : σ → α) {k E tolerance3 Q : ℕ} {J : ℝ} (hIndexJ : 4 * Q ≤ J)
    (hden : SmallHeight k (2 * Q + 1) J den) (hnum : ∀ l, SmallHeight k (2 * Q + 1) J (num l)) (hKAux3 : k + E + κ + 2 ≤ tolerance3) (i : RelationIndex5 β σ κ) :
    SmallHeight tolerance3 Q J (extendedRelation κ den num e E i) := by
  have one : 1 ≤ Real.exp (J / (2 * Q + 1)) :=
    Real.one_le_exp (div_nonneg (le_trans (by positivity) hIndexJ) (by positivity))
  have hBase5 : ∀ l : ExtendedVariable2 α β σ κ, CoeffBound2 1 (X l) := fun l => CoeffBound2.monomial_one2 _
  have dX : ∀ l : ExtendedVariable2 α β σ κ, (X l : MvPolynomial _ ℤ).totalDegree ≤ 1 := fun l => (totalDegree_X l).le
  have hCompatR2 := (CoeffBound2.of_polynomialBound hden).rename (primary_injective (β := β) (σ := σ) (κ := κ))
  have D_apply := (totalDegree_rename_le (to_combined_input β σ κ) den).trans hden.1
  rcases i with w | j | ⟨b, i⟩
  · refine CoeffBound2.hLift4 hIndexJ ((totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans ?_) ?_))
      (((hCompatR2.mul_X2 _).sub2 ((CoeffBound2.of_polynomialBound (hnum w)).rename primary_injective)).mono (by linarith))
    · exact (Nat.add_le_add D_apply (dX _)).trans (by omega)
    · exact ((totalDegree_rename_le _ _).trans (hnum w).1).trans (by omega)
  · rw [extendedRelation]
    split_ifs
    · exact CoeffBound2.hLift4 hIndexJ ((totalDegree_sub _ _).trans (max_le ((dX _).trans (by omega)) (D_apply.trans (by omega))))
        (((hBase5 _).sub2 hCompatR2).mono (by linarith))
    · refine CoeffBound2.hLift4 hIndexJ ((totalDegree_sub _ _).trans (max_le ((dX _).trans (by omega))
        ((totalDegree_add _ _).trans (max_le (by simp) ((totalDegree_mul _ _).trans ?_))))) ?_
      · exact (Nat.add_le_add (dX _) (totalDegree_X_pow _ _).le).trans (by omega)
      · rw [mul_comm (X _), X_pow_eq_monomial]
        exact ((hBase5 _).sub2 ((CoeffBound2.monomial_one2 0).add ((CoeffBound2.monomial_one2 _).mul_X2 _))).mono (by linarith)
  · refine CoeffBound2.hLift4 hIndexJ ((totalDegree_sub _ _).trans (max_le ((dX _).trans (by omega))
      ((totalDegree_add _ _).trans (max_le ((totalDegree_mul _ _).trans ?_) ((totalDegree_mul _ _).trans ?_))))) ?_
    · have : i.1.sum (fun _ => id) = κ := i.2
      exact (Nat.add_le_add (dX _) ((totalDegree_rename_le _ _).trans (totalDegree_monomial_le _ _))).trans (by omega)
    · exact (Nat.add_le_add (dX _) (dX _)).trans (by omega)
    · rw [extendedRelation, mul_comm (X (tVar b)), rename_monomial]
      exact ((hBase5 _).sub2 (((CoeffBound2.monomial_one2 _).mul_X2 _).add ((hBase5 _).mul_X2 _))).mono (by linarith)

def extendedAssignment (z : α ⊕ β → ℤ) (c : Fin 3 → ℤ) (t : DegreeExponent2 σ κ → ℤ) (w y : DegreeExponent2 σ κ → DegreeExponent2 σ κ → ℤ) : ExtendedVariable2 α β σ κ → ℤ :=
  Sum.elim z (Sum.elim c (Sum.elim t (Sum.elim (Function.uncurry w) (Function.uncurry y))))

def extendedWeight3 (τ : α ⊕ β → ℝ) (c c' : ℝ) : ExtendedVariable2 α β σ κ → ℝ :=
  Sum.elim τ (Sum.elim (fun _ => c) (Sum.elim (fun _ => c) (Sum.elim (fun _ => c) fun _ => c')))

theorem master_bound_components {k κ E k' m C a tolerance3 : ℕ} (hk : 0 < k) (h : refactorParamBound k κ E k' m C a ≤ tolerance3) :
    k * k' + κ * k + E * (k ^ 2 + 2) + 4 ≤ tolerance3 ∧ k + (k ^ 2 + 2) + C * (k * k' + κ * k + E * (k ^ 2 + 2) + 4) ≤ tolerance3 ∧
      4 * m ≤ tolerance3 ∧ 2 * (k' + k * E + κ + 1) + 2 ≤ tolerance3 ∧ a ≤ tolerance3 ∧ k + E + κ + 2 ≤ tolerance3 := by
  rw [refactorParamBound] at h
  obtain ⟨S, hS⟩ : ∃ S, S = k * k' + κ * k + E * (k ^ 2 + 2) + 4 := ⟨_, rfl⟩
  have e : k * k' + κ * k + E * (k ^ 2 + 2) + k + 4 = S + k := by omega
  have hE : k * E ≤ E * (k ^ 2 + 2) := by nlinarith [Nat.mul_le_mul_left E (by nlinarith : k ≤ k ^ 2 + 2)]
  have h4 : 4 ≤ S := by omega
  have h1 : C * S + (k ^ 2 + 2 * k + 1) * (S + k) ≤ (C + 1) * (k + 1) ^ 2 * (S + k) := by
    nlinarith [Nat.zero_le (C * k), Nat.zero_le (C * (k ^ 2 + 2 * k) * (S + k))]
  have h2 : 2 * S + k ^ 2 + 2 * k + 2 ≤ (k ^ 2 + 2 * k + 1) * (S + k) := by
    nlinarith [Nat.mul_le_mul_right S hk, Nat.mul_le_mul_left (k ^ 2) h4, Nat.zero_le (k ^ 2 * k), Nat.mul_le_mul_left k hk]
  rw [e] at h
  rw [← hS]
  omega

theorem eval_relationPoly_extension_eq_zero {den : MvPolynomial α ℤ} {num : β → MvPolynomial α ℤ} {e : σ → α} {E : ℕ} {z : α ⊕ β → ℤ} {a : ℤ}
    {t : DegreeExponent2 σ κ → ℤ} {w y : DegreeExponent2 σ κ → DegreeExponent2 σ κ → ℤ}
    (hrel : ∀ l, eval (z ∘ .inl) den * z (.inr l) = eval (z ∘ .inl) (num l))
    (hy : ∀ b i, y b i = t b * eval (fun s => z (.inl (e s))) (monomial i.1 1) + (1 + a * eval (z ∘ .inl) den ^ E) * w b i)
    (i : RelationIndex5 β σ κ) :
    eval (extendedAssignment z ![eval (z ∘ .inl) den, a, 1 + a * eval (z ∘ .inl) den ^ E] t w y) (extendedRelation κ den num e E i) = 0 := by
  rcases i with l | j | ⟨b, i⟩
  · simp only [extendedRelation, map_sub, map_mul, eval_X, eval_rename]
    exact sub_eq_zero.2 (hrel l)
  · rw [extendedRelation]
    split_ifs
    · simp only [map_sub, eval_X, eval_rename]
      exact sub_self _
    · simp only [map_sub, map_add, map_mul, map_pow, map_one, eval_X]
      exact sub_self _
  · simp only [extendedRelation, map_sub, map_add, map_mul, eval_X, eval_rename]
    exact sub_eq_zero.2 (hy b i)

theorem extensionCandidates_height_le {z : α ⊕ β → ℤ} {c : Fin 3 → ℤ} {t : DegreeExponent2 σ κ → ℤ} {w y : DegreeExponent2 σ κ → DegreeExponent2 σ κ → ℤ} {τ : α ⊕ β → ℝ}
    {x x' J : ℝ} (hz : ∀ l, integerLogHeight (z l) ≤ τ l * J ∧ τ l ≤ x) (hc : ∀ j, integerLogHeight (c j) ≤ x * J) (ht : ∀ b, integerLogHeight (t b) ≤ x * J)
    (hw : ∀ b i, integerLogHeight (w b i) ≤ x * J) (hy : ∀ b i, integerLogHeight (y b i) ≤ x' * J) (hx : x' ≤ x) (l : ExtendedVariable2 α β σ κ) :
    integerLogHeight (extendedAssignment z c t w y l) ≤ extendedWeight3 τ x x' l * J ∧ extendedWeight3 τ x x' l ≤ x := by
  rcases l with l | j | b | ⟨b, i⟩ | ⟨b, i⟩
  exacts [hz l, ⟨hc j, le_rfl⟩, ⟨ht b, le_rfl⟩, ⟨hw b i, le_rfl⟩, ⟨hy b i, hx⟩]

theorem slot_heights_and_gaps [Fintype φ] (z : ι → ℤ) (lv : ι) (hLabelCoord : φ → ι) {tolerance3 Q a : ℕ} {J : ℝ} {γ : ℕ → ℝ} (hIndexJ : 4 * Q ≤ J)
    (h1 : 1 ≤ tolerance3) (ha : a ≤ tolerance3) (hWitness : 0 < z lv ∧ integerLogHeight (z lv) ≤ tolerance3 * J) (hu : ∀ f, 0 < z (hLabelCoord f) ∧ integerLogHeight (z (hLabelCoord f)) ≤ tolerance3 * J)
    (hcop : Pairwise fun f f' => IsCoprime (z (hLabelCoord f)) (z (hLabelCoord f'))) (hγ : ∀ j, 0 ≤ γ j)
    (hStepAux5 : γ 0 + 1 / tolerance3 ≤ integerLogHeight (z lv) / J) (g1 : γ 1 + 1 / tolerance3 ≤ a * ∑ f, integerLogHeight (z (hLabelCoord f)) / J) (g2 : γ 2 + 1 / tolerance3 ≤ integerLogHeight (z lv) / J) :
    ∀ j < 3, (∀ f, SmallHeight tolerance3 Q J (slot_optional_label_card_le (X lv) (fun f => X (hLabelCoord f)) j f) ∧ slot_optional_label_card_le 1 (fun _ => a) j f ≤ tolerance3 ∧
        0 < eval z (slot_optional_label_card_le (X lv) (fun f => X (hLabelCoord f)) j f) ∧ integerLogHeight (eval z (slot_optional_label_card_le (X lv) (fun f => X (hLabelCoord f)) j f)) ≤ tolerance3 * J) ∧
      Pairwise (fun f f' => IsCoprime (eval z (slot_optional_label_card_le (X lv) (fun f => X (hLabelCoord f)) j f))
        (eval z (slot_optional_label_card_le (X lv) (fun f => X (hLabelCoord f)) j f'))) ∧ 0 ≤ γ j ∧
      γ j + 1 / tolerance3 ≤ ∑ f, (slot_optional_label_card_le 1 (fun _ => a) j f : ℕ) * (integerLogHeight (eval z (slot_optional_label_card_le (X lv) (fun f => X (hLabelCoord f)) j f)) / J) := by
  have hJ8 : 0 ≤ J := le_trans (by positivity) hIndexJ
  have hMonomialBound2 : ∀ b : ι →₀ ℕ, (monomial b (1 : ℤ)).totalDegree ≤ 1 → SmallHeight tolerance3 Q J (monomial b 1) := fun b hb =>
    CoeffBound2.hLift4 hIndexJ (hb.trans h1) ((CoeffBound2.monomial_one2 b).mono (by
      linarith [Real.one_le_exp (show 0 ≤ J / (2 * Q + 1) by positivity)]))
  have hOneBound7 : SmallHeight tolerance3 Q J (1 : MvPolynomial ι ℤ) := hMonomialBound2 0 (by simp)
  have hXBound15 : ∀ l, SmallHeight tolerance3 Q J (X l : MvPolynomial ι ℤ) := fun l => hMonomialBound2 _ (totalDegree_X l).le
  have hLogHeightOne : integerLogHeight 1 = 0 := by simp [integerLogHeight]
  have hWJNonneg : (0 : ℝ) ≤ tolerance3 * J := by positivity
  intro j hj
  obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  all_goals refine ⟨?_, ?_, hγ _, ?_⟩
  · rintro (_ | f) <;> simp [slot_optional_label_card_le, hOneBound7, hXBound15, h1, hWitness, hLogHeightOne, hWJNonneg]
  · rintro (_ | f) (_ | f') h <;> simp_all [slot_optional_label_card_le, isCoprime_one_left, isCoprime_one_right]
  · simpa [Fintype.sum_option, slot_optional_label_card_le, hLogHeightOne] using hStepAux5
  · rintro (_ | f) <;> simp [slot_optional_label_card_le, hOneBound7, hXBound15, h1, ha, hu, hLogHeightOne, hWJNonneg]
  · rintro (_ | f) (_ | f') h
    · exact absurd rfl h
    · simp [slot_optional_label_card_le, isCoprime_one_left]
    · simp [slot_optional_label_card_le, isCoprime_one_right]
    · simp only [slot_optional_label_card_le, eval_X]
      exact hcop fun e' => h (congrArg some e')
  · simpa [Fintype.sum_option, slot_optional_label_card_le, hLogHeightOne, Finset.mul_sum] using g1
  · rintro (_ | f) <;> simp [slot_optional_label_card_le, hOneBound7, hXBound15, h1, hWitness, hLogHeightOne, hWJNonneg]
  · rintro (_ | f) (_ | f') h <;> simp_all [slot_optional_label_card_le, isCoprime_one_left, isCoprime_one_right]
  · simpa [Fintype.sum_option, slot_optional_label_card_le, hLogHeightOne] using g2

open DegreeOneLift

theorem frobeniusLift_slot_pow {p : ℕ} [Fact p.Prime] {n : ℕ} (lv : ι) (hLabelCoord : φ → ι) (a : ℕ) :
    (fun j f => wittFrobeniusSubstitution p (fun _ => n) (PrimeCoordinates.PrimeFieldClosure p) (MvPolynomial.map (Int.castRingHom _)
      (slot_optional_label_card_le (X lv) (fun f => X (hLabelCoord f)) j f)) ^ slot_optional_label_card_le 1 (fun _ => a) j f) =
      slot_optional_label_card_le (frobeniusLiftInt p n _ (X lv)) fun f => frobeniusLiftInt p n _ (X (hLabelCoord f)) ^ a := by
  funext j f
  rcases j with _ | _ | j <;> rcases f with _ | f <;> simp [slot_optional_label_card_le, intFrobeniusLift_apply]

theorem denominatorPower_eval_ne_zero {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 0 < n) {z : α ⊕ β → ℤ} {den : MvPolynomial α ℤ}
    (hd : ((eval (z ∘ .inl) den : ℤ) : PrimeCoordinates.PrimeFieldClosure p) ≠ 0) : denominatorFrobeniusPower p (PrimeCoordinates.PrimeFieldClosure p) n (β := β) (up p den) ≠ 0 := fun h => by
  have h₁ := ev_denominatorFrobeniusPower hn (integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p) z) den
  have h₂ := ringHom_aeval2 (Int.castRingHom (WittVector p (PrimeCoordinates.PrimeFieldClosure p))) (z ∘ .inl) den
  rw [h, map_zero] at h₁
  refine hd ?_
  rw [← map_intCast (iteratedFrobeniusConst p n (PrimeCoordinates.PrimeFieldClosure p)), h₁]
  exact congrArg _ h₂

theorem eq_zero_of_det_ne_zero [Fintype (DegreeExponent2 σ κ)] [DecidableEq (DegreeExponent2 σ κ)] {K : Type} [Field K] {h : MvPolynomial σ K}
    (hh : h.IsHomogeneous κ) {y : DegreeExponent2 σ κ → DegreeExponent2 σ κ → ℤ} (hDetAux4 : (((Matrix.of y).det : ℤ) : K) ≠ 0)
    (h0 : ∀ b, ∑ i : DegreeExponent2 σ κ, h.coeff i.1 * (y b i : K) = 0) : h = 0 := by
  have hc : (fun i : DegreeExponent2 σ κ => h.coeff i.1) = 0 := by
    refine Matrix.eq_zero_of_mulVec_eq_zero (M := (Int.castRingHom K).mapMatrix (Matrix.of y)) ?_ ?_
    · rw [← RingHom.map_det]
      exact hDetAux4
    · funext b
      rw [Pi.zero_apply, ← h0 b]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  exact (homogeneous_eq_sum_exactDegree hh).trans (Finset.sum_eq_zero fun i _ => by rw [show h.coeff i.1 = 0 from congrFun hc i, zero_smul])

end ExtendedRelationSystem
open ExtendedRelationSystem DegreeOneLift

theorem integral_main_assembly : IntegerRelationAssembly := by
  intro hT h3 hB hGrowth3 hSelect α β σ φ _ _ _ _ _ n k t κ E k' m J₁ C₁ tolerance3 baseBound7 heightScale _ _ hn hk hm hAlg hMinimal hCApplied hKAux3
    J z den num e u τ γ M hIndexJ he hz hden hnum hdNonneg hrel hu hcop hγ hsum hM hLeJ hP
  by_contra hno
  obtain ⟨c1, c2, finiteness_branch_of_auxiliary_results, slotLabels, widthFactor, hPowerLower2⟩ := master_bound_components hk hKAux3
  obtain ⟨a, ha⟩ : ∃ a, a = k * (k * t + 1) := ⟨_, rfl⟩
  rw [← ha] at hAlg widthFactor
  push_cast at hIndexJ
  have p1 : (0 : ℝ) ≤ baseBound7 := Nat.cast_nonneg _
  have p2 : (0 : ℝ) ≤ J₁ := Nat.cast_nonneg _
  have hStep16 : (0 : ℝ) ≤ k * Fintype.card α := by positivity
  have hSucc : (0 : ℝ) ≤ heightScale := Nat.cast_nonneg _
  have hOneLeJ : 1 ≤ J := by linarith only [hIndexJ, p1, p2, hStep16, hSucc]
  have hLeJ3 : 4 * heightScale ≤ J := by linarith only [hIndexJ, p1, p2, hStep16, hSucc]
  have hJ8 : 0 < J := one_pos.trans_le hOneLeJ
  have hK6 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  have m1 : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
  have hKLe15 : (k : ℝ) ≤ tolerance3 := Nat.cast_le.2 (by omega)
  have local_expansion_of_pointwise_membership : ∀ l, integerLogHeight (z l) ≤ k * J := fun l => (hz l).1.trans (mul_le_mul_of_nonneg_right (hz l).2.2 hJ8.le)
  have carryDifference : integerLogHeight (eval (z ∘ .inl) den) ≤ (k ^ 2 + 2) * J := by
    have := hSelect α den (z ∘ .inl) k J (k * J) hden.1 hJ8.le (by positivity) (fun b => le_trans
      (le_mul_of_one_le_left (integerLogHeight_nonneg _) (Nat.one_le_cast.2 (Nat.succ_pos _))) (hden.2 b)) fun l => local_expansion_of_pointwise_membership _
    linarith only [this, hIndexJ, p1, p2, hSucc]
  obtain ⟨a', v0, hGrowthLower2, hGrowthUpper2, hGrowthSpec2⟩ := hGrowth3 _ E ((k * k' + κ * k + 2) * J) hdNonneg (by positivity)
  have hFirstProduct : (0 : ℝ) ≤ k * k' * J := by positivity
  have hSecondProduct : (0 : ℝ) ≤ κ * k * J := by positivity
  have hDeltaLe4 : (0 : ℝ) ≤ E * (k ^ 2 + 2) * J := by positivity
  obtain ⟨t', w, y, hy, hDetAux4, hDetNe18, hAtomCount2⟩ := hMinimal J (fun s => z (.inl (e s))) _ (by linarith only [hIndexJ, p1, hStep16, hSucc])
    (fun s => local_expansion_of_pointwise_membership _) v0 (by linarith only [hGrowthLower2, hFirstProduct]) hno
  have hRelationAux := eval_relationPoly_extension_eq_zero hrel hy
  generalize 1 + a' * eval (z ∘ .inl) den ^ E = v at v0 hGrowthLower2 hGrowthUpper2 hDetNe18 hAtomCount2 hRelationAux
  have vS : integerLogHeight v ≤ (k * k' + κ * k + E * (k ^ 2 + 2) + 4) * J := by
    linarith only [hGrowthUpper2, hOneLeJ, mul_le_mul_of_nonneg_left carryDifference (Nat.cast_nonneg (α := ℝ) E)]
  have FrobeniusProjectiveFiltration : (k * k' + κ * k + E * (k ^ 2 + 2) + 4 : ℝ) * J ≤ tolerance3 * J :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast c1) hJ8.le
  have queryTagVar : integerLogHeight v ≤ tolerance3 * J := vS.trans FrobeniusProjectiveFiltration
  have hBSize : (k ^ 2 + 2 : ℝ) * J ≤ tolerance3 * J :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k ^ 2 + 2 ≤ tolerance3)) hJ8.le
  have hMul2 : 1 / (4 * (m : ℝ)) ≤ 1 := (div_le_one (by positivity)).2 (by linarith only [m1])
  have m0 : 0 ≤ 1 / (4 * (m : ℝ)) := by positivity
  have periodRelation : k * k' + 2 ≤ integerLogHeight v / J := (le_div_iff₀ hJ8).2 (by linarith only [hGrowthLower2, hSecondProduct])
  have hLogDivLe : integerLogHeight v / J ≤ tolerance3 := (div_le_iff₀ hJ8).2 queryTagVar
  have hKKNonneg : (0 : ℝ) ≤ k * k' := by positivity
  have hInvLe9 : 1 / (tolerance3 : ℝ) ≤ 1 / (4 * m) := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast finiteness_branch_of_auxiliary_results)
  have hFactorEq2 : (a : ℝ) * (1 / k) = k * t + 1 := by
    rw [ha]
    push_cast
    field_simp
  obtain ⟨γ₂, hGammaBound10⟩ : ∃ x, x = integerLogHeight v / J - 1 / (4 * m) := ⟨_, rfl⟩
  have g2 : 0 ≤ γ₂ := by linarith only [hGammaBound10, periodRelation, hKKNonneg, hMul2]
  have hGammaEq7 : integerLogHeight v - J / (4 * m) = γ₂ * J := by
    rw [hGammaBound10]
    field_simp
  obtain ⟨G, hG7, hOneLe11, G2, BoundedRepresentation⟩ : ∃ G : ℕ → ℝ, G 0 = k * k' ∧ G 1 = a * γ + k * t ∧ G 2 = γ₂ ∧ ∀ j, 0 ≤ G j :=
    ⟨fun j => if j = 0 then k * k' else if j = 1 then a * γ + k * t else γ₂, rfl, rfl, rfl, fun j => by
      dsimp only
      split_ifs <;> positivity⟩
  obtain ⟨p, hp, hpM, hkp, hF⟩ := hCApplied J (extendedAssignment z ![eval (z ∘ .inl) den, a', v] t' w y) (extendedRelation κ den num e E)
    (slot_optional_label_card_le (X (constVar 2)) fun f => X (to_combined_input β σ κ (u f))) (slot_optional_label_card_le 1 fun _ => a) (extendedWeight3 τ tolerance3 γ₂) G
    (M * eval (z ∘ .inl) den * (Matrix.of y).det) (by linarith only [hIndexJ, p2, hStep16, hSucc])
    (extensionCandidates_height_le (fun l => ⟨(hz l).1, (hz l).2.2.trans hKLe15⟩)
      (Fin.forall_fin_succ.2 ⟨carryDifference.trans hBSize, Fin.forall_fin_two.2 ⟨hGrowthSpec2.trans (by linarith only [FrobeniusProjectiveFiltration, hDeltaLe4, hOneLeJ]), queryTagVar⟩⟩)
      (fun b => (hAtomCount2 b b).2.1.trans queryTagVar) (fun b i => (hAtomCount2 b i).2.2.trans queryTagVar) (fun b i => (hAtomCount2 b i).1.trans_eq hGammaEq7)
      (by linarith only [hGammaBound10, hLogDivLe, m0]))
    (fun i => ⟨relationPoly_polynomialBound e hLeJ3 hden hnum hPowerLower2 i, hRelationAux i⟩)
    (slot_heights_and_gaps _ _ _ hLeJ3 (by omega) widthFactor ⟨v0, queryTagVar⟩ (fun f => ⟨hu f, (local_expansion_of_pointwise_membership _).trans (mul_le_mul_of_nonneg_right hKLe15 hJ8.le)⟩) hcop BoundedRepresentation
      (show _ ≤ integerLogHeight v / J by linarith only [hG7, periodRelation, hInvLe9, hMul2])
      (show _ ≤ a * ∑ f, integerLogHeight (z (.inl (u f))) / J by
        linarith only [hOneLe11, hFactorEq2, hInvLe9, hMul2, mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg (α := ℝ) a)])
      (show _ ≤ integerLogHeight v / J by linarith only [G2, hGammaBound10, hInvLe9]))
    (mul_ne_zero (mul_ne_zero hM hdNonneg) hDetAux4)
    (by
      have : (k + (k ^ 2 + 2) + C₁ * (k * k' + κ * k + E * (k ^ 2 + 2) + 4) : ℝ) * J ≤ tolerance3 * J :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast c2) hJ8.le
      linarith only [this, hLeJ, carryDifference, hDetNe18, height_mul_le4 (M * eval (z ∘ .inl) den) (Matrix.of y).det,
        height_mul_le4 M (eval (z ∘ .inl) den), mul_le_mul_of_nonneg_left vS (Nat.cast_nonneg (α := ℝ) C₁)])
  have hNonzeroMod : ∀ x : ℤ, x ∣ M * eval (z ∘ .inl) den * (Matrix.of y).det → (x : PrimeCoordinates.PrimeFieldClosure p) ≠ 0 := fun x hx h =>
    hpM (((CharP.intCast_eq_zero_iff _ p x).1 h).trans hx)
  obtain ⟨P, hPWeight, hBounds2⟩ := hP p (by omega) fun h => hpM ((h.mul_right _).mul_right _)
  have hDegreeUp : ∀ {F : MvPolynomial α ℤ}, F.totalDegree ≤ k → (up p F).totalDegree ≤ k := fun hF =>
    (Finset.sup_mono (support_map_subset _ _)).trans hF
  obtain ⟨𝒳, out⟩ := hAlg p (by omega) _ α β σ φ _ _ e u P le_rfl he (hDegreeUp hden.1) (fun l => hDegreeUp (hnum l).1)
    (denominatorPower_eval_ne_zero hn (hNonzeroMod _ ((dvd_mul_left _ _).mul_right _))) hBounds2
  obtain ⟨h, h0, hh, hMeasureZero⟩ := extended_relation_membership hT h3 hB hn hk hden.1 out (τ := extendedWeight3 τ tolerance3 γ₂) (γ := G)
    (fun l => (hz l).2) hγ hPWeight hG7 hOneLe11 (BoundedRepresentation 2) (fun _ _ => G2.ge) slotLabels
  rw [frobeniusLift_slot_pow] at hF
  refine h0 (eq_zero_of_det_ne_zero hh (hNonzeroMod _ (dvd_mul_left _ _)) fun b => ?_)
  have := hF _ (hMeasureZero b)
  simp only [map_sum, map_smul, intFrobeniusLift_X, ev_frobeniusCoord hn, integerWittPoint, map_intCast, smul_eq_mul] at this
  exact this

theorem integral_bound_from_inputs : IntegerStageFromLemmas := by
  intro h3 hB hGrowth3 hSelect hMinimal hCApplied hSM hT hAlg α β σ φ _ _ _ _ _ n k hn hk
  obtain ⟨t, ht⟩ := hAlg (Fintype.card σ) n k hn
  obtain ⟨κ, E, k', hA⟩ := ht (k * (k * t + 1))
  refine ⟨κ, fun m => ?_⟩
  obtain ⟨J₁, C₁, _, _, hS⟩ := hMinimal hSM σ κ (m + 1) k m.succ_pos
  obtain ⟨tolerance3, hKAux3⟩ : ∃ tolerance3, tolerance3 = refactorParamBound k κ E k' (m + 1) C₁ (k * (k * t + 1)) + Fintype.card (ExtendedVariable2 α β σ κ) +
    Fintype.card (RelationIndex5 β σ κ) + Fintype.card (Option φ) + n + 3 := ⟨_, rfl⟩
  have sq : tolerance3 ≤ 4 * tolerance3 ^ 2 := by nlinarith
  obtain ⟨J₀, Q, hC⟩ := hCApplied (ExtendedVariable2 α β σ κ) (RelationIndex5 β σ κ) (Option φ) n 3 (4 * tolerance3 ^ 2) (by omega) (by omega) (by omega) hn
    (by omega) (by omega)
  refine ⟨J₀ + J₁ + k * Fintype.card α + 4 * Q + 1, 2 * Q + 1, fun J z den num e u τ γ M h1 h2 h4 h5 h6 h7 hAuxBound hGrowth hAux2 hEleven h12 h13 hFour hPowLe2 => ?_⟩
  obtain ⟨H, H0, hBasis2, diagonalEqualizer, hVanish13⟩ := integral_main_assembly hT h3 hB hGrowth3 hSelect α β σ φ n k t κ E k' (m + 1) J₁ C₁ tolerance3 J₀ Q hn hk m.succ_pos hA hS
    (rescaled_prime_selection_of_bound (by omega) hC) (by omega) J z den num e u τ γ M h1 h2 h4 h5 h6 h7 hAuxBound hGrowth hAux2 hEleven h12 h13 hFour hPowLe2
  exact ⟨H, H0, hBasis2, ⟨diagonalEqualizer.1, fun b => (mul_le_mul_of_nonneg_right (Nat.cast_le.2 m.le_succ) (integerLogHeight_nonneg _)).trans (diagonalEqualizer.2 b)⟩, hVanish13⟩

end ArithmeticCore.UniformSelection.HasSmallRelation3
