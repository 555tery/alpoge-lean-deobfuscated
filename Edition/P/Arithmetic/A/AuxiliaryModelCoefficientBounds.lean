/- Reading edition
Verifies the auxiliary model construction and bounds its polynomial coefficients using
size estimates for products, powers, variable renaming and the number of stages.
-/

module
public import P.Arithmetic.A.AuxiliaryModelDenominatorConstruction
public import P.Arithmetic.S.SmallPolynomialClosure
public import P.Arithmetic.U.UniformArithmeticBoundTransfers

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.Height4.Applications6
open AuxiliaryTheory MvPolynomial ArithmeticCore.UniformSelection.Core ArithmeticCore.UniformSelection.Approximation3 ArithmeticCore.UniformSelection.PolyNorms

section Calculus
variable {σ : Type} {a b : ℕ} {P Q : MvPolynomial σ ℤ} {q q' : Polynomial (MvPolynomial σ ℤ)}

theorem bounded_mono (h : Bounded2 a P) (hab : a ≤ b) : Bounded2 b P :=
  ⟨h.1.trans hab, h.2.trans (Nat.pow_le_pow_right two_pos hab)⟩

theorem bounded_zero : Bounded2 a (0 : MvPolynomial σ ℤ) := ⟨by simp, by simp⟩

theorem bounded_one : Bounded2 a (1 : MvPolynomial σ ℤ) := ⟨by simp, coeff_l1_norm_one.le.trans Nat.one_le_two_pow⟩

theorem bounded_X (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) :=
  ⟨(totalDegree_X i).le, (coeff_l1_norm_monomial (Finsupp.single i 1) 1).le.trans (by norm_num)⟩

theorem bounded_mul68 (h : Bounded2 a P) (h' : Bounded2 b Q) : Bounded2 (a + b) (P * Q) :=
  (small_poly_closure σ 2 a b P Q le_rfl).2.2.2.1 h h'

theorem bounded_pow (h : Bounded2 a P) {k n : ℕ} (hk : k ≤ n) : Bounded2 (a * n) (P ^ k) := by
  refine bounded_mono ?_ (Nat.mul_le_mul_left a hk)
  clear hk
  induction k with
  | zero => exact pow_zero P ▸ bounded_one
  | succ k ih => exact pow_succ P k ▸ bounded_mul68 ih h

theorem bounded_prod24 {ι : Type} (t : Finset ι) {f : ι → MvPolynomial σ ℤ} (h : ∀ i, Bounded2 a (f i)) {n : ℕ}
    (hn : t.card ≤ n) : Bounded2 (a * n) (∏ i ∈ t, f i) := by
  classical
  refine bounded_mono ?_ (Nat.mul_le_mul_left a hn)
  clear hn
  induction t using Finset.induction_on with
  | empty => exact bounded_one
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, mul_add_one, add_comm]
    exact bounded_mul68 (h i) ih

theorem bounded_rename60 {τ : Type} (e : σ → τ) (h : Bounded2 a P) : Bounded2 (2 * a) (rename e P) := by
  rw [rename_eq_aeval]
  exact bounded_mono ((small_poly_closure σ 2 a 1 P P le_rfl).2.2.2.2.2 τ (X ∘ e) h fun i => bounded_X (e i))
    (by omega)

theorem boundedPoly_mono (h : BoundedCoeffPoly a q) (hab : a ≤ b) : BoundedCoeffPoly b q :=
  ⟨h.1.trans hab, fun k => bounded_mono (h.2 k) hab⟩

theorem boundedPoly_C2 (h : Bounded2 a P) : BoundedCoeffPoly a (Polynomial.C P) := by
  refine ⟨by simp, fun k => ?_⟩
  rw [Polynomial.coeff_C]
  split_ifs
  exacts [h, bounded_zero]

theorem boundedPoly_X : BoundedCoeffPoly 1 (Polynomial.X : Polynomial (MvPolynomial σ ℤ)) := by
  refine ⟨Polynomial.natDegree_X_le, fun k => ?_⟩
  rw [Polynomial.coeff_X]
  split_ifs
  exacts [bounded_one, bounded_zero]

theorem boundedPoly_C_mul (h : Bounded2 a P) (h' : BoundedCoeffPoly b q) : BoundedCoeffPoly (a + b) (Polynomial.C P * q) :=
  ⟨(Polynomial.natDegree_C_mul_le P q).trans (h'.1.trans (Nat.le_add_left _ _)), fun k => by
    rw [Polynomial.coeff_C_mul]
    exact bounded_mul68 h (h'.2 k)⟩

theorem boundedPoly_mul2 (h : BoundedCoeffPoly a q) (h' : BoundedCoeffPoly b q') : BoundedCoeffPoly (2 * (a + b)) (q * q') := by
  have deg : (q * q').natDegree ≤ a + b := Polynomial.natDegree_mul_le.trans (Nat.add_le_add h.1 h'.1)
  refine ⟨deg.trans (by omega), fun k => ?_⟩
  by_cases hk : a + b < k
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (deg.trans_lt hk)]
    exact bounded_zero
  have term : ∀ x : ℕ × ℕ, Bounded2 (a + b) (q.coeff x.1 * q'.coeff x.2) := fun x => bounded_mul68 (h.2 _) (h'.2 _)
  rw [Polynomial.coeff_mul]
  refine ⟨totalDegree_finsetSum_le fun x _ => (term x).1.trans (by omega), (coeff_l1_norm_sum_le _ _).trans
    ((Finset.sum_le_card_nsmul _ _ (2 ^ (a + b)) fun x _ => (term x).2).trans ?_)⟩
  rw [Finset.Nat.card_antidiagonal, smul_eq_mul, two_mul (a + b), pow_add 2 (a + b) (a + b)]
  exact Nat.mul_le_mul_right _ ((Nat.succ_le_succ (not_lt.1 hk)).trans (Nat.succ_le_of_lt Nat.lt_two_pow_self))

theorem boundedPoly_pow (h : BoundedCoeffPoly a q) (l : ℕ) : BoundedCoeffPoly (4 ^ l * a) (q ^ l) := by
  induction l with
  | zero =>
    rw [pow_zero q, ← Polynomial.C_1]
    exact boundedPoly_C2 bounded_one
  | succ l ih =>
    have ha : a ≤ 4 ^ l * a := Nat.le_mul_of_pos_left a (by positivity)
    rw [pow_succ q, pow_succ' 4, mul_assoc]
    exact boundedPoly_mono (boundedPoly_mul2 ih h) (by omega)

end Calculus

variable {γ Φ B : Type} [Fintype B] {s A : ℕ}

theorem build_auxiliary_model_spec (𝓜 : ImportedModel γ s Φ B) (l c W D₀ : ℕ) (stage4 : PrimeClassIndex B s A) :
    IsAuxiliaryModel 𝓜 l c W D₀ (buildAuxiliaryModel 𝓜 A l c W D₀ stage4) := by
  unfold IsAuxiliaryModel
  dsimp only
  refine ⟨fun f => by simp [buildAuxiliaryModel], rfl, fun f => ⟨rfl, rfl⟩, fun f i => ⟨rfl, rfl⟩,
    fun κ S _ x Θ => ⟨?_, fun f => ⟨fun a => ?_, ?_, fun i => ?_, ?_, ?_, fun i Ξ => ?_⟩⟩⟩
  · simp only [buildAuxiliaryModel, commonDenominator5, map_mul, map_pow, map_prod, eval_extend_variables, eval_power_scale_var, eval_scale_var,
      IsUnit.mul_iff, isUnit_pow_iff (by omega : l + 1 ≠ 0), isUnit_pow_iff (by omega : A + W + D₀ + 1 ≠ 0),
      IsUnit.prod_univ_iff, Prod.forall, Bool.forall_bool]
  · have h := congrArg (evalParameters κ x) (factor_mul_denominator_complement 𝓜 A l (A + W + D₀ + 1) f (j := 1) (a := 0) (b := 0)
      (by omega) (by omega) (by omega))
    simp only [map_mul, map_pow, eval_extend_variables, eval_power_scale_var, eval_scale_var] at h
    simp only [buildAuxiliaryModel, Sum.elim_inl, eval_constraint_mul, eval_constraint_C, eval_constraint_extend_variables, map_mul, eval_scale_var]
    linear_combination (x (.inr (f, true)) * evalConstraintExpr κ (fun i => x (.inl i)) Θ (𝓜.el a)) * h
  · simp only [buildAuxiliaryModel, Sum.elim_inr, Sum.elim_inl, eval_constraint_mul, eval_constraint_C, map_mul, eval_scale_var]
  · have he := f.exponent_bounds i
    have h := congrArg (evalParameters κ x) (factor_mul_denominator_complement 𝓜 A l (A + W + D₀ + 1) f (j := 1)
      (a := (-(f.exponent17 i + f.firstErrorBound)).toNat) (b := 0) (by omega) (by omega) (by omega))
    simp only [map_mul, map_pow, eval_extend_variables, eval_power_scale_var, eval_scale_var] at h
    simp only [buildAuxiliaryModel, Sum.elim_inr, eval_constraint_mul, eval_constraint_C, eval_constraint_pow, eval_constraint_extend_variables, map_mul, map_pow, eval_power_scale_var]
    linear_combination (x (.inr (f, false)) ^ (f.exponent17 i + f.firstErrorBound).toNat *
      evalConstraintExpr κ (fun i => x (.inl i)) Θ (𝓜.el (𝓜.inv (𝓜.fr f.1 i)))) * h
  · have hu := f.scaling_exponent_le l c W
    have h := congrArg (evalParameters κ x) (factor_mul_denominator_complement 𝓜 A l (A + W + D₀ + 1) f (j := l)
      (a := f.scalingExponent l c W) (b := D₀) (by omega) (by omega) (by omega))
    simp only [map_mul, map_pow, eval_extend_variables, eval_power_scale_var, eval_scale_var] at h
    simp only [buildAuxiliaryModel, eval_constraint_mul, eval_constraint_C, eval_constraint_pow, eval_constraint_extend_variables]
    linear_combination (evalConstraintExpr κ (fun i => x (.inl i)) Θ (𝓜.el (𝓜.twistedBlock f.1)) ^ l) * h
  · simp only [buildAuxiliaryModel, Option.elim, eval_constraint_mul, eval_constraint_C, map_mul, eval_power_scale_var]
  · have he := f.exponent_bounds i
    have h := congrArg (evalParameters κ x) (factor_mul_denominator_complement 𝓜 A l (A + W + D₀ + 1) f (j := 1)
      (a := (f.exponent17 i).toNat) (b := 0) (by omega) (by omega) (by omega))
    simp only [map_mul, map_pow, eval_extend_variables, eval_power_scale_var, eval_scale_var] at h
    simp only [buildAuxiliaryModel, Option.elim, eval_constraint_mul, eval_constraint_C, eval_constraint_X, eval_constraint_pow, map_mul, map_pow, eval_power_scale_var]
    linear_combination (x (.inr (f, false)) ^ (-f.exponent17 i).toNat * Ξ) * h

def auxiliarySchemeSize (b n l E : ℕ) : ℕ := 2 * b * (l + 1) + 2 * E * n + 3 * E + 4 ^ l * (2 * b) + 1

theorem built_auxiliary_scheme_bounded {𝓜 : ImportedModel γ s Φ B} {b n l c W D₀ E g : ℕ} (h : BoundedModel b 𝓜)
    (hn : Fintype.card (PrimeClassIndex B s A) ≤ n) (hE : A + W + D₀ + 1 ≤ E) (hg : auxiliarySchemeSize b n l E ≤ g)
    (stage4 : PrimeClassIndex B s A) : schemeDataBounded g (buildAuxiliaryModel 𝓜 A l c W D₀ stage4) := by
  classical
  obtain ⟨hdl, hW, heAux, hmp, -⟩ := h
  have reindex2 : ∀ {q : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)}, BoundedCoeffPoly b q →
      BoundedCoeffPoly (2 * b) (q.map (extendVariables2 γ B s A)) := fun hq =>
    ⟨Polynomial.natDegree_map_le.trans (hq.1.trans (by omega)), fun k => by
      rw [Polynomial.coeff_map]
      exact bounded_rename60 _ (hq.2 k)⟩
  have dl : Bounded2 (2 * b) (extendVariables2 γ B s A 𝓜.dl) := bounded_rename60 _ hdl
  have u : ∀ f : PrimeClassIndex B s A, Bounded2 1 (primeClassVariable (γ := γ) f) := fun _ => bounded_X _
  have w : ∀ f : PrimeClassIndex B s A, Bounded2 1 (scaleVar2 (γ := γ) f) := fun _ => bounded_X _
  have torusReflectionPair : ∀ f : PrimeClassIndex B s A, Bounded2 (2 * E) ((primeClassVariable (γ := γ) f * scaleVar2 f) ^ (A + W + D₀ + 1)) := fun f =>
    bounded_pow (bounded_mul68 (u f) (w f)) hE
  have den : Bounded2 (2 * b * (l + 1) + 2 * E * n) (commonDenominator5 𝓜 A l (A + W + D₀ + 1)) :=
    bounded_mul68 (bounded_pow dl le_rfl) (bounded_prod24 _ torusReflectionPair hn)
  have cof : ∀ f j x y, Bounded2 (2 * b * (l + 1) + 2 * E * n + 1 * E + 1 * E)
      (denominatorComplement 𝓜 A l (A + W + D₀ + 1) f j x y) := fun f j x y =>
    bounded_mul68 (bounded_mul68 (bounded_mul68 (bounded_pow dl (Nat.sub_le _ _))
      (bounded_prod24 _ torusReflectionPair ((Finset.card_le_univ _).trans hn))) (bounded_pow (u f) ((Nat.sub_le _ _).trans hE)))
      (bounded_pow (w f) ((Nat.sub_le _ _).trans hE))
  have hb : 2 * b ≤ 4 ^ l * (2 * b) := Nat.le_mul_of_pos_left _ (by positivity)
  rw [auxiliarySchemeSize] at hg
  generalize 2 * b * (l + 1) + 2 * E * n = Z at den cof hg
  refine ⟨bounded_mono den (by omega), boundedPoly_mono (reindex2 hW) (by omega),
    fun f => boundedPoly_mono (boundedPoly_C_mul (cof _ _ _ _) (boundedPoly_pow (reindex2 (heAux _)) l)) (by omega),
    ?_, ?_, ?_, ?_⟩
  · rintro f (a | _ | i)
    · exact boundedPoly_mono (boundedPoly_C_mul (bounded_mul68 (cof _ _ _ _) (w f)) (reindex2 (heAux a))) (by omega)
    · exact boundedPoly_mono (boundedPoly_C2 (bounded_mul68 den (w f))) (by omega)
    · have he := f.exponent_bounds i
      have hε : f.firstErrorBound ≤ 1 := by
        unfold PrimeClassIndex.firstErrorBound
        split_ifs <;> omega
      have hk : (f.exponent17 i + f.firstErrorBound).toNat ≤ E := by omega
      exact boundedPoly_mono (boundedPoly_C_mul (bounded_mul68 (cof _ _ _ _) (bounded_pow (u f) hk)) (reindex2 (heAux _)))
        (by omega)
  · rintro f (_ | i)
    · exact ⟨Nat.zero_le _, fun _ => bounded_zero⟩
    · exact boundedPoly_mono (reindex2 (heAux _)) (by omega)
  · rintro f (_ | i)
    · exact boundedPoly_mono boundedPoly_X (by omega)
    · exact boundedPoly_mono (reindex2 (hmp _)) (by omega)
  · rintro f (_ | i)
    · exact boundedPoly_mono (boundedPoly_C2 (bounded_mul68 den (u f))) (by omega)
    · have he := f.exponent_bounds i
      have hk : (-f.exponent17 i).toNat ≤ E := by omega
      exact boundedPoly_mono (boundedPoly_C_mul (bounded_mul68 (cof _ _ _ _) (bounded_pow (u f) hk)) boundedPoly_X)
        (by omega)

theorem stage_index_card_le {b A' : ℕ} (hB : Fintype.card B ≤ b) (hs : s ≤ b) (hA : A ≤ A') :
    Fintype.card (PrimeClassIndex B s A) ≤ b * (3 * (2 * A' + 1) ^ b) := by
  have card : Fintype.card (Set.Icc (-(A : ℤ)) A) ≤ 2 * A' + 1 := by
    have h := Int.card_fintype_Icc_of_le (a := -(A : ℤ)) (b := A) (by omega)
    omega
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  exact Nat.mul_le_mul hB (Nat.mul_le_mul_left 3
    ((Nat.pow_le_pow_left card s).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hs)))

end ArithmeticCore.UniformSelection.Height4.Applications6
