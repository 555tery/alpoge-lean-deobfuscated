/- Reading edition
Verifies homogeneity, nonvanishing, vanishing self-values and gluing for the lifted
log-form coefficients on the enlarged coordinates, using directional derivative rules and
the defining relations.
-/

module
public import P.Consequences.U.UnitCoordinateEmbedding

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.heightBoundTransfer
open MvPolynomial ArithmeticCore.Specialization16
variable {S : Type} [Fintype S] [DecidableEq S] {r : ℕ} {k : Type} [Field k] {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k}

private theorem aeval_smul_of_homogeneous7 {R A σ : Type} [CommSemiring R] [CommSemiring A] [Algebra R A]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : A) (x : σ → A) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  ring

private def directionalDerivative5 {σ : Type} [Fintype σ] {L : Type} [Field L] [Algebra k L] (x y : σ → L)
    (P : MvPolynomial σ k) : L :=
  ∑ j, y j * aeval x (pderiv j P)

section directionalDerivative5
variable {σ τ : Type} [Fintype σ] [Fintype τ] {L : Type} [Field L] [Algebra k L]

private theorem directional_derivative_add2 (x y : σ → L) (P Q : MvPolynomial σ k) :
    directionalDerivative5 x y (P + Q) = directionalDerivative5 x y P + directionalDerivative5 x y Q := by
  simp [directionalDerivative5, mul_add, Finset.sum_add_distrib]

private theorem directional_derivative_sub2 (x y : σ → L) (P Q : MvPolynomial σ k) :
    directionalDerivative5 x y (P - Q) = directionalDerivative5 x y P - directionalDerivative5 x y Q := by
  simp [directionalDerivative5, mul_sub, Finset.sum_sub_distrib]

private theorem directional_derivative_mul3 (x y : σ → L) (P Q : MvPolynomial σ k) :
    directionalDerivative5 x y (P * Q) = aeval x P * directionalDerivative5 x y Q + aeval x Q * directionalDerivative5 x y P := by
  simp only [directionalDerivative5, Derivation.leibniz, smul_eq_mul, map_add, map_mul, Finset.mul_sum, mul_add,
    Finset.sum_add_distrib]
  congr 1 <;> exact Finset.sum_congr rfl fun j _ => by ring

private theorem directional_derivative_X3 [DecidableEq σ] (x y : σ → L) (i : σ) :
    directionalDerivative5 x y (X i : MvPolynomial σ k) = y i := by
  simp only [directionalDerivative5, pderiv_X]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_apply, Ne.symm hj]
  · simp

private theorem directional_derivative_C (x y : σ → L) (c : k) : directionalDerivative5 x y (C c : MvPolynomial σ k) = 0 := by
  simp [directionalDerivative5]

private theorem directional_deriv_rename [DecidableEq σ] [DecidableEq τ] (f : σ → τ) (x y : τ → L)
    (P : MvPolynomial σ k) : directionalDerivative5 x y (rename f P) = directionalDerivative5 (x ∘ f) (y ∘ f) P := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [rename_C, directional_derivative_C, directional_derivative_C]
  | add p q hp hq => rw [map_add, directional_derivative_add2, directional_derivative_add2, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, rename_X, directional_derivative_mul3, directional_derivative_mul3, directional_derivative_X3, directional_derivative_X3, hp, aeval_rename]
    simp

end directionalDerivative5

section Point
variable {L : Type} [Field L] [Algebra k L] {x : Fin (dim S r + 1) → L}

private theorem sum_eq_sum_leading_coefficient_space {M : Type} [AddCommMonoid M] (F : Fin (dim S r + 1) → M) :
    ∑ j, F j = ∑ l, ∑ κ, F (leadingCoefficientSpace S r (l, κ)) := by
  rw [← (leadingCoefficientSpace S r).sum_comp, Fintype.sum_prod_type]

private theorem mem_liftedLambda_iff {Λ : Fin (r + 1) → Finset (Fin (r + 1))} {l b : Fin (r + 1)} {κ κ' : ExtendedCoeffIndex S} :
    leadingCoefficientSpace S r (l, κ') ∈ liftedLambda Λ (leadingCoefficientSpace S r (b, κ)) ↔ (l ∈ Λ b ∧ κ' = κ) ∨ (κ ≠ none ∧ l = b) := by
  simp only [liftedLambda, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]

private theorem exists_base_of_interior {Λ : Fin (r + 1) → Finset (Fin (r + 1))} (h : Interior2 (liftedLambda (S := S) Λ) x) :
    ∃ o, Λ o = ∅ ∧ x (leadingCoefficientSpace S r (o, none)) ≠ 0 := by
  obtain ⟨j, hj, hx⟩ := h
  obtain ⟨⟨o, κ⟩, rfl⟩ := (leadingCoefficientSpace S r).surjective j
  have hκ : κ = none := by
    by_contra hκ
    have : leadingCoefficientSpace S r (o, κ) ∈ liftedLambda (S := S) Λ (leadingCoefficientSpace S r (o, κ)) := mem_liftedLambda_iff.2 (Or.inr ⟨hκ, rfl⟩)
    simp [hj] at this
  subst hκ
  refine ⟨o, ?_, hx⟩
  by_contra hNonzero
  obtain ⟨l, hl⟩ := Finset.nonempty_iff_ne_empty.2 hNonzero
  have : leadingCoefficientSpace S r (l, none) ∈ liftedLambda (S := S) Λ (leadingCoefficientSpace S r (o, none)) := mem_liftedLambda_iff.2 (Or.inl ⟨hl, rfl⟩)
  simp [hj] at this

variable (hx : ∀ i, aeval x (eqns (S := S) ρ i) = 0)
include hx

private theorem coord_mul_coord_eq_swap (l : Fin (r + 1)) (κ : ExtendedCoeffIndex S) (l' : Fin (r + 1)) (κ' : ExtendedCoeffIndex S) :
    x (leadingCoefficientSpace S r (l, κ)) * x (leadingCoefficientSpace S r (l', κ')) = x (leadingCoefficientSpace S r (l, κ')) * x (leadingCoefficientSpace S r (l', κ)) := by
  have := hx (.inl ((l, κ), (l', κ')))
  simp only [eqns, Y, map_sub, map_mul, aeval_X] at this
  exact sub_eq_zero.1 this

private theorem aeval_rho_slice_eq_zero (i : ι) (κ : ExtendedCoeffIndex S) : aeval (fun m => x (leadingCoefficientSpace S r (m, κ))) (ρ i) = 0 := by
  have := hx (.inr (.inl (i, κ)))
  simpa [eqns, aeval_rename, Function.comp_def] using this

private theorem num_mul_den_eq_sq (b : Fin (r + 1)) (s : S) (t : Fin 2) :
    x (leadingCoefficientSpace S r (b, valueOrComplementIndex s t)) * x (leadingCoefficientSpace S r (b, den s t)) = x (leadingCoefficientSpace S r (b, none)) ^ 2 := by
  fin_cases t
  · simpa [eqns, inverseComplementRelation, Y, valueOrComplementIndex, den, sub_eq_zero] using hx (.inr (.inr (b, s, 0)))
  · simpa [eqns, inverseComplementRelation, Y, valueOrComplementIndex, den, sub_eq_zero] using hx (.inr (.inr (b, s, 2)))

private theorem coord_ne_zero_of_none_ne_zero {b : Fin (r + 1)} (hb : x (leadingCoefficientSpace S r (b, none)) ≠ 0) (κ : ExtendedCoeffIndex S) :
    x (leadingCoefficientSpace S r (b, κ)) ≠ 0 := by
  rcases κ with _ | ⟨s, t⟩
  · exact hb
  · have h0 : x (leadingCoefficientSpace S r (b, some (s, 0))) * x (leadingCoefficientSpace S r (b, some (s, 1))) ≠ 0 := by
      have := num_mul_den_eq_sq hx b s 0
      simp only [valueOrComplementIndex, den, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at this
      rw [this]; exact pow_ne_zero 2 hb
    have h2 : x (leadingCoefficientSpace S r (b, some (s, 2))) * x (leadingCoefficientSpace S r (b, some (s, 3))) ≠ 0 := by
      have := num_mul_den_eq_sq hx b s 1
      simp only [valueOrComplementIndex, den, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at this
      rw [this]; exact pow_ne_zero 2 hb
    fin_cases t
    · exact left_ne_zero_of_mul h0
    · exact right_ne_zero_of_mul h0
    · exact left_ne_zero_of_mul h2
    · exact right_ne_zero_of_mul h2

private theorem none_ne_zero_of_coord_ne_zero {o : Fin (r + 1)} (ho : x (leadingCoefficientSpace S r (o, none)) ≠ 0) {b : Fin (r + 1)} {κ : ExtendedCoeffIndex S}
    (hb : x (leadingCoefficientSpace S r (b, κ)) ≠ 0) : x (leadingCoefficientSpace S r (b, none)) ≠ 0 := by
  intro h
  have := coord_mul_coord_eq_swap hx b κ o none
  rw [h, zero_mul] at this
  exact mul_ne_zero hb ho this

end Point

section Values
variable {L : Type} [Field L] [Algebra k L] {x : Fin (dim S r + 1) → L}

private theorem tangent_cross_relation {y : Fin (dim S r + 1) → L} (hxy : IsTangentData (eqns (S := S) ρ) x y) (l : Fin (r + 1))
    (κ : ExtendedCoeffIndex S) (l' : Fin (r + 1)) (κ' : ExtendedCoeffIndex S) :
    y (leadingCoefficientSpace S r (l, κ)) * x (leadingCoefficientSpace S r (l', κ')) + x (leadingCoefficientSpace S r (l, κ)) * y (leadingCoefficientSpace S r (l', κ')) -
      y (leadingCoefficientSpace S r (l, κ')) * x (leadingCoefficientSpace S r (l', κ)) - x (leadingCoefficientSpace S r (l, κ')) * y (leadingCoefficientSpace S r (l', κ)) = 0 := by
  have := (hxy.2 (.inl ((l, κ), (l', κ')))).2
  change directionalDerivative5 x y _ = 0 at this
  simp only [eqns, Y, directional_derivative_sub2, directional_derivative_mul3, directional_derivative_X3, aeval_X] at this
  linear_combination this

private theorem tangent_base_slice {y : Fin (dim S r + 1) → L} (hxy : IsTangentData (eqns (S := S) ρ) x y) {o : Fin (r + 1)}
    (ho : x (leadingCoefficientSpace S r (o, none)) ≠ 0) :
    IsTangentData ρ (fun m => x (leadingCoefficientSpace S r (m, none))) (fun m => y (leadingCoefficientSpace S r (m, none))) := by
  refine ⟨fun h => ho (congrFun h o), fun i => ⟨aeval_rho_slice_eq_zero (fun i => (hxy.2 i).1) i none, ?_⟩⟩
  have := (hxy.2 (.inr (.inl (i, none)))).2
  change directionalDerivative5 x y _ = 0 at this
  simp only [eqns] at this
  rw [directional_deriv_rename] at this
  exact this

private theorem logValue_add_smul (M : ℕ) (c : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k)
    (Λ : Finset (Fin (r + 1))) (b : Fin (r + 1)) (X W : Fin (r + 1) → L) (t : L) :
    logValue2 M c Λ b X (fun m => W m + t * X m) = logValue2 M c Λ b X W + t * logValue2 M c Λ b X X := by
  simp only [logValue2]
  rw [mul_div_assoc', ← add_div, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun l _ => by ring

private theorem lifted_logValue_original (hx : ∀ i, aeval x (eqns (S := S) ρ i) = 0) (ω : importedLogForms ρ) {o : Fin (r + 1)}
    (hLambdaEmpty : ω.Λ o = ∅) (ho : x (leadingCoefficientSpace S r (o, none)) ≠ 0) (a : Fin ω.g) {b : Fin (r + 1)} {κ : ExtendedCoeffIndex S}
    (hj : x (leadingCoefficientSpace S r (b, κ)) ≠ 0) (y : Fin (dim S r + 1) → L) :
    logValue2 (ω.M + 1) (coeff ω (coeffIndexEquiv S ω.g (.inl a)) (leadingCoefficientSpace S r (b, κ))) (liftedLambda ω.Λ (leadingCoefficientSpace S r (b, κ)))
      (leadingCoefficientSpace S r (b, κ)) x y =
    logValue2 ω.M (ω.c a b) (ω.Λ b) b (fun m => x (leadingCoefficientSpace S r (m, none)))
      (fun m => y (leadingCoefficientSpace S r (m, κ)) * x (leadingCoefficientSpace S r (b, none)) / x (leadingCoefficientSpace S r (b, κ))) := by
  have hBAux2 := none_ne_zero_of_coord_ne_zero hx ho hj
  have hunit : ∀ l ∈ ω.Λ b, x (leadingCoefficientSpace S r (l, none)) ≠ 0 :=
    ω.unit L _ (fun i => aeval_rho_slice_eq_zero hx i none) ⟨o, hLambdaEmpty, ho⟩ b hBAux2
  have hcol : (x ∘ fun m => leadingCoefficientSpace S r (m, κ)) =
      (x (leadingCoefficientSpace S r (b, κ)) / x (leadingCoefficientSpace S r (b, none))) • fun m => x (leadingCoefficientSpace S r (m, none)) := by
    funext m
    have := coord_mul_coord_eq_swap hx m κ b none
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination this
  have hf : ∀ l, (if leadingCoefficientSpace S r (l, κ) ∈ liftedLambda ω.Λ (leadingCoefficientSpace S r (b, κ)) then
      x (leadingCoefficientSpace S r (b, κ)) / x (leadingCoefficientSpace S r (l, κ)) else 1) =
      (if l ∈ ω.Λ b then x (leadingCoefficientSpace S r (b, none)) / x (leadingCoefficientSpace S r (l, none)) else 1) := by
    intro l
    by_cases hl : l ∈ ω.Λ b
    · rw [if_pos (mem_liftedLambda_iff.2 (Or.inl ⟨hl, rfl⟩)), if_pos hl]
      have := coord_mul_coord_eq_swap hx l κ b none
      have hLowerBound := hunit l hl
      have hRowNe := coord_ne_zero_of_none_ne_zero hx hLowerBound κ
      rw [div_eq_div_iff hRowNe hLowerBound]
      linear_combination -this
    · rw [if_neg hl]
      split_ifs with h
      · rcases mem_liftedLambda_iff.1 h with ⟨h', -⟩ | ⟨-, rfl⟩
        · exact absurd h' hl
        · exact div_self hj
      · rfl
  have key : ∀ l, ∑ κ', aeval x (coeff ω (coeffIndexEquiv S ω.g (.inl a)) (leadingCoefficientSpace S r (b, κ)) (leadingCoefficientSpace S r (l, κ'))) *
      (if leadingCoefficientSpace S r (l, κ') ∈ liftedLambda ω.Λ (leadingCoefficientSpace S r (b, κ)) then x (leadingCoefficientSpace S r (b, κ)) / x (leadingCoefficientSpace S r (l, κ')) else 1) *
      y (leadingCoefficientSpace S r (l, κ')) = x (leadingCoefficientSpace S r (b, κ)) ^ (ω.M + 2) / x (leadingCoefficientSpace S r (b, none)) ^ (ω.M + 1) *
      (aeval (fun m => x (leadingCoefficientSpace S r (m, none))) (ω.c a b l) *
        (if l ∈ ω.Λ b then x (leadingCoefficientSpace S r (b, none)) / x (leadingCoefficientSpace S r (l, none)) else 1) *
        (y (leadingCoefficientSpace S r (l, κ)) * x (leadingCoefficientSpace S r (b, none)) / x (leadingCoefficientSpace S r (b, κ)))) := by
    intro l
    rw [Finset.sum_eq_single κ (fun κ' _ h => by simp [coeff, liftedCoeff, h]) (by simp), hf l]
    simp only [coeff, Equiv.symm_apply_apply, liftedCoeff, if_true, map_mul, Y, aeval_X, aeval_rename, hcol,
      aeval_smul_of_homogeneous7 (ω.homogeneous a b l), div_pow]
    field_simp
    ring
  simp only [logValue2]
  rw [sum_eq_sum_leading_coefficient_space, Finset.sum_congr rfl fun l _ => key l, ← Finset.mul_sum,
    div_eq_div_iff (pow_ne_zero _ hj) (pow_ne_zero _ hBAux2), div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_eq_iff (pow_ne_zero _ hBAux2)]
  ring

private theorem lifted_logValue_unit (hx : ∀ i, aeval x (eqns (S := S) ρ i) = 0) (ω : importedLogForms ρ) (s : S) (t : Fin 2)
    {b : Fin (r + 1)} (hAction4 : ∀ κ, x (leadingCoefficientSpace S r (b, κ)) ≠ 0) (κ : ExtendedCoeffIndex S) (y : Fin (dim S r + 1) → L) :
    logValue2 (ω.M + 1) (coeff ω (coeffIndexEquiv S ω.g (.inr (s, t))) (leadingCoefficientSpace S r (b, κ))) (liftedLambda ω.Λ (leadingCoefficientSpace S r (b, κ)))
      (leadingCoefficientSpace S r (b, κ)) x y =
    y (leadingCoefficientSpace S r (b, valueOrComplementIndex s t)) / x (leadingCoefficientSpace S r (b, valueOrComplementIndex s t)) - y (leadingCoefficientSpace S r (b, none)) / x (leadingCoefficientSpace S r (b, none)) := by
  have hNonzero : (b, (none : ExtendedCoeffIndex S)) ≠ (b, valueOrComplementIndex s t) := by simp [valueOrComplementIndex]
  simp only [logValue2]
  rw [Fintype.sum_eq_add (leadingCoefficientSpace S r (b, none)) (leadingCoefficientSpace S r (b, valueOrComplementIndex s t)) ((leadingCoefficientSpace S r).injective.ne hNonzero) ?_]
  · have hnd := num_mul_den_eq_sq hx b s t
    have h0 := hAction4 none
    have hn := hAction4 (valueOrComplementIndex s t)
    have hj := hAction4 κ
    rcases κ with _ | hKappa
    · have e1 : (if leadingCoefficientSpace S r (b, none) ∈ liftedLambda ω.Λ (leadingCoefficientSpace S r (b, none)) then
          x (leadingCoefficientSpace S r (b, none)) / x (leadingCoefficientSpace S r (b, none)) else 1) = 1 := by
        split_ifs <;> simp [h0]
      have e2 : leadingCoefficientSpace S r (b, valueOrComplementIndex s t) ∉ liftedLambda ω.Λ (leadingCoefficientSpace S r (b, none)) := by
        rw [mem_liftedLambda_iff]; simp [valueOrComplementIndex]
      have hd : x (leadingCoefficientSpace S r (b, den s t)) = x (leadingCoefficientSpace S r (b, none)) ^ 2 / x (leadingCoefficientSpace S r (b, valueOrComplementIndex s t)) := by
        rw [eq_div_iff hn, ← hnd, mul_comm]
      rw [e1, if_neg e2]
      simp only [coeff, Equiv.symm_apply_apply, unitCoordCoeff, if_true, Ne.symm hNonzero, if_false, map_neg, map_pow,
        map_mul, Y, aeval_X, hd]
      field_simp
      ring
    · have e1 : leadingCoefficientSpace S r (b, none) ∈ liftedLambda ω.Λ (leadingCoefficientSpace S r (b, some hKappa)) := mem_liftedLambda_iff.2 (Or.inr ⟨by simp, rfl⟩)
      have e2 : leadingCoefficientSpace S r (b, valueOrComplementIndex s t) ∈ liftedLambda ω.Λ (leadingCoefficientSpace S r (b, some hKappa)) := mem_liftedLambda_iff.2 (Or.inr ⟨by simp, rfl⟩)
      rw [if_pos e1, if_pos e2]
      simp only [coeff, Equiv.symm_apply_apply, unitCoordCoeff, if_true, Ne.symm hNonzero, if_false, map_neg, map_pow,
        map_mul, Y, aeval_X, reduceCtorEq]
      field_simp
      ring
  · intro j ⟨h1, h2⟩
    obtain ⟨q, rfl⟩ := (leadingCoefficientSpace S r).surjective j
    have hFirst : q ≠ (b, none) := fun h => h1 (by rw [h])
    have h2' : q ≠ (b, valueOrComplementIndex s t) := fun h => h2 (by rw [h])
    simp [coeff, unitCoordCoeff, hFirst, h2']

private theorem tangent_coord_relation {y : Fin (dim S r + 1) → L} (hxy : IsTangentData (eqns (S := S) ρ) x y) {b : Fin (r + 1)}
    {κ : ExtendedCoeffIndex S} (hBAux2 : x (leadingCoefficientSpace S r (b, none)) ≠ 0) (hj : x (leadingCoefficientSpace S r (b, κ)) ≠ 0) :
    (fun m => y (leadingCoefficientSpace S r (m, κ)) * x (leadingCoefficientSpace S r (b, none)) / x (leadingCoefficientSpace S r (b, κ))) =
      fun m => y (leadingCoefficientSpace S r (m, none)) + (y (leadingCoefficientSpace S r (b, κ)) / x (leadingCoefficientSpace S r (b, κ)) -
        y (leadingCoefficientSpace S r (b, none)) / x (leadingCoefficientSpace S r (b, none))) * x (leadingCoefficientSpace S r (m, none)) := by
  funext m
  have Mi := coord_mul_coord_eq_swap (fun i => (hxy.2 i).1) m κ b none
  have D := tangent_cross_relation hxy m κ b none
  have key : y (leadingCoefficientSpace S r (m, κ)) * x (leadingCoefficientSpace S r (b, none)) * x (leadingCoefficientSpace S r (b, none)) =
      y (leadingCoefficientSpace S r (m, none)) * x (leadingCoefficientSpace S r (b, none)) * x (leadingCoefficientSpace S r (b, κ)) +
      (y (leadingCoefficientSpace S r (b, κ)) * x (leadingCoefficientSpace S r (b, none)) - x (leadingCoefficientSpace S r (b, κ)) * y (leadingCoefficientSpace S r (b, none))) *
        x (leadingCoefficientSpace S r (m, none)) := by
    linear_combination x (leadingCoefficientSpace S r (b, none)) * D - y (leadingCoefficientSpace S r (b, none)) * Mi
  rw [← mul_div_mul_right _ _ hBAux2, key]
  field_simp

end Values

theorem coeff_isHomogeneous (ω : importedLogForms ρ) (a : Fin (ω.g + Fintype.card (S × Fin 2)))
    (j j' : Fin (dim S r + 1)) : (coeff ω a j j').IsHomogeneous (ω.M + 1) := by
  have hp : ∀ (i : Fin (dim S r + 1)) (n : ℕ), ((X i : MvPolynomial _ k) ^ n).IsHomogeneous n :=
    fun i n => by simpa using (isHomogeneous_X k i).pow n
  obtain ⟨a, rfl⟩ := (coeffIndexEquiv S ω.g).surjective a
  rcases a with a | ⟨s, t⟩
  · simp only [coeff, Equiv.symm_apply_apply, liftedCoeff]
    split_ifs
    · have h := (isHomogeneous_X k (leadingCoefficientSpace S r (((leadingCoefficientSpace S r).symm j).1, ((leadingCoefficientSpace S r).symm j).2))).mul
        ((ω.homogeneous a ((leadingCoefficientSpace S r).symm j).1 ((leadingCoefficientSpace S r).symm j').1).rename_isHomogeneous
          (f := fun m => leadingCoefficientSpace S r (m, ((leadingCoefficientSpace S r).symm j).2)))
      rw [show 1 + ω.M = ω.M + 1 from Nat.add_comm _ _] at h
      exact h
    · exact isHomogeneous_zero _ _ _
  · simp only [coeff, Equiv.symm_apply_apply, unitCoordCoeff]
    split_ifs
    · exact (hp _ _).neg
    · exact (hp _ _).mul (isHomogeneous_X _ _)
    · exact hp _ _
    · exact isHomogeneous_zero _ _ _

theorem coord_ne_zero_of_mem_liftedLambda (ω : importedLogForms ρ) (L : Type) [Field L] [Algebra k L] (x : Fin (dim S r + 1) → L)
    (hx : ∀ i, aeval x (eqns ρ i) = 0) (hint : Interior2 (liftedLambda ω.Λ) x) (b : Fin (dim S r + 1)) (hb : x b ≠ 0) :
    ∀ l ∈ liftedLambda ω.Λ b, x l ≠ 0 := by
  obtain ⟨o, hLambdaEmpty, ho⟩ := exists_base_of_interior hint
  obtain ⟨⟨b, κ⟩, rfl⟩ := (leadingCoefficientSpace S r).surjective b
  have hBAux2 := none_ne_zero_of_coord_ne_zero hx ho hb
  intro l hl
  obtain ⟨⟨l, κ'⟩, rfl⟩ := (leadingCoefficientSpace S r).surjective l
  rcases mem_liftedLambda_iff.1 hl with ⟨hl, -⟩ | ⟨-, rfl⟩
  · exact coord_ne_zero_of_none_ne_zero hx (ω.unit L _ (fun i => aeval_rho_slice_eq_zero hx i none) ⟨o, hLambdaEmpty, ho⟩ b hBAux2 l hl) κ'
  · exact coord_ne_zero_of_none_ne_zero hx hBAux2 κ'

theorem logValue_self_eq_zero (ω : importedLogForms ρ) (L : Type) [Field L] [Algebra k L] (x : Fin (dim S r + 1) → L)
    (hx : ∀ i, aeval x (eqns ρ i) = 0) (hint : Interior2 (liftedLambda ω.Λ) x) (a : Fin (ω.g + Fintype.card (S × Fin 2)))
    (b : Fin (dim S r + 1)) (hb : x b ≠ 0) :
    logValue2 (ω.M + 1) (coeff ω a b) (liftedLambda ω.Λ b) b x x = 0 := by
  obtain ⟨o, hLambdaEmpty, ho⟩ := exists_base_of_interior hint
  obtain ⟨⟨b, κ⟩, rfl⟩ := (leadingCoefficientSpace S r).surjective b
  obtain ⟨a, rfl⟩ := (coeffIndexEquiv S ω.g).surjective a
  have hBAux2 := none_ne_zero_of_coord_ne_zero hx ho hb
  rcases a with a | ⟨s, t⟩
  · rw [lifted_logValue_original hx ω hLambdaEmpty ho a hb]
    have : (fun m => x (leadingCoefficientSpace S r (m, κ)) * x (leadingCoefficientSpace S r (b, none)) / x (leadingCoefficientSpace S r (b, κ))) =
        fun m => x (leadingCoefficientSpace S r (m, none)) := by
      funext m
      rw [div_eq_iff hb]
      exact coord_mul_coord_eq_swap hx m κ b none
    rw [this]
    exact ω.linearRelation2 L _ (fun i => aeval_rho_slice_eq_zero hx i none) ⟨o, hLambdaEmpty, ho⟩ a b hBAux2
  · rw [lifted_logValue_unit hx ω s t (coord_ne_zero_of_none_ne_zero hx hBAux2), div_self (coord_ne_zero_of_none_ne_zero hx hBAux2 _), div_self hBAux2, sub_self]

theorem logValue_glue (ω : importedLogForms ρ) (L : Type) [Field L] [Algebra k L] (x y : Fin (dim S r + 1) → L)
    (hxy : IsTangentData (eqns (S := S) ρ) x y) (hint : Interior2 (liftedLambda ω.Λ) x) (a : Fin (ω.g + Fintype.card (S × Fin 2)))
    (b b' : Fin (dim S r + 1)) (hb : x b ≠ 0) (hb' : x b' ≠ 0) :
    logValue2 (ω.M + 1) (coeff ω a b) (liftedLambda ω.Λ b) b x y = logValue2 (ω.M + 1) (coeff ω a b') (liftedLambda ω.Λ b') b' x y := by
  have hx : ∀ i, aeval x (eqns (S := S) ρ i) = 0 := fun i => (hxy.2 i).1
  obtain ⟨o, hLambdaEmpty, ho⟩ := exists_base_of_interior hint
  obtain ⟨⟨b, κ⟩, rfl⟩ := (leadingCoefficientSpace S r).surjective b
  obtain ⟨⟨b', κ'⟩, rfl⟩ := (leadingCoefficientSpace S r).surjective b'
  obtain ⟨a, rfl⟩ := (coeffIndexEquiv S ω.g).surjective a
  have hBAux2 := none_ne_zero_of_coord_ne_zero hx ho hb
  have hRoots4 := none_ne_zero_of_coord_ne_zero hx ho hb'
  have hX : ∀ i, aeval (fun m => x (leadingCoefficientSpace S r (m, none))) (ρ i) = 0 := fun i => aeval_rho_slice_eq_zero hx i none
  rcases a with a | ⟨s, t⟩
  · rw [lifted_logValue_original hx ω hLambdaEmpty ho a hb, lifted_logValue_original hx ω hLambdaEmpty ho a hb', tangent_coord_relation hxy hBAux2 hb, tangent_coord_relation hxy hRoots4 hb',
      logValue_add_smul, logValue_add_smul, ω.linearRelation2 L _ hX ⟨o, hLambdaEmpty, ho⟩ a b hBAux2,
      ω.linearRelation2 L _ hX ⟨o, hLambdaEmpty, ho⟩ a b' hRoots4, mul_zero, mul_zero, add_zero, add_zero]
    exact ω.glue L _ _ (tangent_base_slice hxy ho) ⟨o, hLambdaEmpty, ho⟩ a b b' hBAux2 hRoots4
  · rw [lifted_logValue_unit hx ω s t (coord_ne_zero_of_none_ne_zero hx hBAux2), lifted_logValue_unit hx ω s t (coord_ne_zero_of_none_ne_zero hx hRoots4)]
    have Mi := coord_mul_coord_eq_swap hx b (valueOrComplementIndex s t) b' none
    have D := tangent_cross_relation hxy b (valueOrComplementIndex s t) b' none
    rw [div_sub_div _ _ (coord_ne_zero_of_none_ne_zero hx hBAux2 _) hBAux2, div_sub_div _ _ (coord_ne_zero_of_none_ne_zero hx hRoots4 _) hRoots4,
      div_eq_div_iff (mul_ne_zero (coord_ne_zero_of_none_ne_zero hx hBAux2 _) hBAux2) (mul_ne_zero (coord_ne_zero_of_none_ne_zero hx hRoots4 _) hRoots4)]
    linear_combination x (leadingCoefficientSpace S r (b, none)) * x (leadingCoefficientSpace S r (b', valueOrComplementIndex s t)) * D -
      (y (leadingCoefficientSpace S r (b, none)) * x (leadingCoefficientSpace S r (b', valueOrComplementIndex s t)) + y (leadingCoefficientSpace S r (b', valueOrComplementIndex s t)) * x (leadingCoefficientSpace S r (b, none))) * Mi

end ArithmeticResults.LogCotangent2.heightBoundTransfer
