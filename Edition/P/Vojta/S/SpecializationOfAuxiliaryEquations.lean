/- Reading edition
Proves compatibility of polynomial specialization with evaluation, renaming and
coefficient maps, then constructs an explicit solution of the specialized auxiliary
equations.
-/

import P.ExplicitBounds.P.PeriodTransferConditions

section

noncomputable section
namespace ArithmeticCore.V.QuotientAndDeterminantSizeBounds.AuxiliaryPolynomials2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

section Substitution
variable {γ α α' ι S T : Type} [CommRing S] [CommRing T]

theorem specialize_rename_map (k : α → α') (f : ι → MvPolynomial α S) (P : MvPolynomial ι ℤ) :
    rename k (aeval f P) = aeval (rename k ∘ f) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P i hP => simp [hP]

theorem eval_two_specialize (f : S →+* T) (c : γ → S) (y : α → T) (P : MvPolynomial (γ ⊕ α) ℤ) :
    eval₂ f y (ArithBounds.PeriodBounds.QuotientAndDeterminantSizeBounds.specialize c P) = ArithBounds.evalParamsAndVars (f ∘ c) y P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [ArithBounds.PeriodBounds.QuotientAndDeterminantSizeBounds.specialize,
      ArithBounds.evalParamsAndVars]; exact map_intCast (eval₂Hom f y) a
  | add P Q hP hQ => simp_all [ArithBounds.PeriodBounds.QuotientAndDeterminantSizeBounds.specialize, ArithBounds.evalParamsAndVars]
  | mul_X P i hP =>
    rcases i with g | l <;> simp_all [ArithBounds.PeriodBounds.QuotientAndDeterminantSizeBounds.specialize, ArithBounds.evalParamsAndVars]

theorem eval_specialize2 (c : γ → S) (y : α → S) (P : MvPolynomial (γ ⊕ α) ℤ) :
    eval y (ArithBounds.PeriodBounds.QuotientAndDeterminantSizeBounds.specialize c P) = ArithBounds.evalParamsAndVars c y P := by
  exact eval_two_specialize (RingHom.id S) c y P

theorem map_specialize (f : S →+* T) (c : γ → S) (P : MvPolynomial (γ ⊕ α) ℤ) :
    map f (ArithBounds.PeriodBounds.QuotientAndDeterminantSizeBounds.specialize c P) =
        ArithBounds.PeriodBounds.QuotientAndDeterminantSizeBounds.specialize (f ∘ c) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [ArithBounds.PeriodBounds.QuotientAndDeterminantSizeBounds.specialize]
  | add P Q hP hQ => simp_all [ArithBounds.PeriodBounds.QuotientAndDeterminantSizeBounds.specialize]
  | mul_X P i hP =>
    rcases i with g | l <;> simp_all [ArithBounds.PeriodBounds.QuotientAndDeterminantSizeBounds.specialize]

theorem map_joint_eval (f : S →+* T) (c : γ → S) (x : α → S) (P : MvPolynomial (γ ⊕ α) ℤ) :
    f (ArithBounds.evalParamsAndVars c x P) = ArithBounds.evalParamsAndVars (f ∘ c) (f ∘ x) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [ArithBounds.evalParamsAndVars]
  | add P Q hP hQ => simp_all [ArithBounds.evalParamsAndVars]
  | mul_X P i hP =>
    rcases i with g | l <;> simp_all [ArithBounds.evalParamsAndVars]

theorem specialize_rename_right (c : γ → S) (k : α → α') (P : MvPolynomial (γ ⊕ α) ℤ) :
    ArithBounds.PeriodBounds.QuotientAndDeterminantSizeBounds.specialize c (rename (Sum.map id k) P) =
        rename k (ArithBounds.PeriodBounds.QuotientAndDeterminantSizeBounds.specialize c P) := by
  simp only [ArithBounds.PeriodBounds.QuotientAndDeterminantSizeBounds.specialize, aeval_rename, specialize_rename_map]
  refine congrArg (fun f => aeval f P) ?_
  funext x
  rcases x with g | a <;> simp

theorem specialize_rename_inr_comp {σ : Type} (c : γ → S) (k : σ → α) (Q : MvPolynomial σ ℤ) :
    ArithBounds.PeriodBounds.QuotientAndDeterminantSizeBounds.specialize c (rename (Sum.inr ∘ k) Q) =
        rename k (map (Int.castRingHom S) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [ArithBounds.PeriodBounds.QuotientAndDeterminantSizeBounds.specialize]
  | add P Q hP hQ => simp_all [ArithBounds.PeriodBounds.QuotientAndDeterminantSizeBounds.specialize]
  | mul_X P i hP => simp_all [ArithBounds.PeriodBounds.QuotientAndDeterminantSizeBounds.specialize]

end Substitution

section PrimeDefects
variable {γ α β σ μ R : Type} [CommRing R]

def parametricAuxiliaryEquation (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (a E : ℕ)
    (mon : μ → σ →₀ ℕ) : β ⊕ Bool ⊕ μ × μ → MvPolynomial
        (γ ⊕ ArithBounds.PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryGraphVariable α β μ) ℤ
  | .inl l => rename (Sum.map id (Sum.inl ∘ Sum.inl)) den * X (.inr (.inl (.inr l))) -
      rename (Sum.map id (Sum.inl ∘ Sum.inl)) (num l)
  | .inr (.inl false) => X (.inr (.inr (.inl 1))) - X (.inr (.inr (.inl 0))) * rename (Sum.map id (Sum.inl ∘ Sum.inl)) den
  | .inr (.inl true) => X (.inr (.inr (.inl 2))) - X (.inr (.inl (.inl u))) ^ a * X (.inr (.inr (.inl 1))) ^ E
  | .inr (.inr (b, i)) => X (.inr (.inr (.inr (.inr (b, i, true))))) -
      (X (.inr (.inr (.inr (.inl b)))) * rename (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e) (monomial (mon i) 1) +
        X (.inr (.inr (.inl 3))) * X (.inr (.inr (.inr (.inr (b, i, false))))))

theorem specialize_parametric_auxiliary_equation (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α)
    (a E : ℕ) (mon : μ → σ →₀ ℕ) (c : γ → R) (q : β ⊕ Bool ⊕ μ × μ) :
    ArithBounds.PeriodBounds.QuotientAndDeterminantSizeBounds.specialize c (parametricAuxiliaryEquation den num e u a E mon q) =
      ArithBounds.PeriodBounds.QuotientAndDeterminantSizeBounds.auxiliaryRelations2
          (ArithBounds.PeriodBounds.QuotientAndDeterminantSizeBounds.specialize c den) (fun l =>
          ArithBounds.PeriodBounds.QuotientAndDeterminantSizeBounds.specialize c (num l)) e u a E mon q := by
  have hX : ∀ v : ArithBounds.PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryGraphVariable α β μ,
      ArithBounds.PeriodBounds.QuotientAndDeterminantSizeBounds.specialize c (X (Sum.inr v) :
      MvPolynomial (γ ⊕ ArithBounds.PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryGraphVariable α β μ) ℤ) =
      X v := fun v => by
    simp [ArithBounds.PeriodBounds.QuotientAndDeterminantSizeBounds.specialize]
  have hsub : ∀ P Q : MvPolynomial (γ ⊕ ArithBounds.PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryGraphVariable
      α β μ) ℤ, ArithBounds.PeriodBounds.QuotientAndDeterminantSizeBounds.specialize c (P - Q) =
      ArithBounds.PeriodBounds.QuotientAndDeterminantSizeBounds.specialize c P -
      ArithBounds.PeriodBounds.QuotientAndDeterminantSizeBounds.specialize c Q :=
    fun P Q => map_sub _ P Q
  have hSpecializeAdd : ∀ P Q : MvPolynomial (γ ⊕ ArithBounds.PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryGraphVariable α β μ) ℤ, ArithBounds.PeriodBounds.QuotientAndDeterminantSizeBounds.specialize c (P + Q) = ArithBounds.PeriodBounds.QuotientAndDeterminantSizeBounds.specialize c P + ArithBounds.PeriodBounds.QuotientAndDeterminantSizeBounds.specialize c Q :=
    fun P Q => map_add _ P Q
  have hmul : ∀ P Q : MvPolynomial (γ ⊕ ArithBounds.PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryGraphVariable
      α β μ) ℤ, ArithBounds.PeriodBounds.QuotientAndDeterminantSizeBounds.specialize c (P * Q) =
      ArithBounds.PeriodBounds.QuotientAndDeterminantSizeBounds.specialize c P *
      ArithBounds.PeriodBounds.QuotientAndDeterminantSizeBounds.specialize c Q :=
    fun P Q => map_mul _ P Q
  have hSpecializePow : ∀ (P : MvPolynomial (γ ⊕ ArithBounds.PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryGraphVariable α β μ) ℤ) (m : ℕ), ArithBounds.PeriodBounds.QuotientAndDeterminantSizeBounds.specialize c (P ^ m) = ArithBounds.PeriodBounds.QuotientAndDeterminantSizeBounds.specialize c P ^ m :=
    fun P m => map_pow _ P m
  rcases q with l | b | ⟨b, i⟩
  · simp only [parametricAuxiliaryEquation, ArithBounds.PeriodBounds.QuotientAndDeterminantSizeBounds.auxiliaryRelations2,
      hsub, hmul, hX, specialize_rename_right]
  · cases b <;> simp only [parametricAuxiliaryEquation,
      ArithBounds.PeriodBounds.QuotientAndDeterminantSizeBounds.auxiliaryRelations2, hsub, hmul, hSpecializePow,
      hX, specialize_rename_right]
  · simp only [parametricAuxiliaryEquation, ArithBounds.PeriodBounds.QuotientAndDeterminantSizeBounds.auxiliaryRelations2,
      hsub, hSpecializeAdd, hmul, hX]
    rw [show (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e : σ → γ ⊕
        ArithBounds.PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryGraphVariable α β μ) =
        Sum.inr ∘ (Sum.inl ∘ Sum.inl ∘ e) from rfl,
      specialize_rename_inr_comp]
    simp

def auxiliaryAssignment2 (z : α ⊕ β → R) (ζ G U w : R) (t : μ → R) (v : μ → μ → R) (y : μ →
    R) : ArithBounds.PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryGraphVariable α β μ → R
  | .inl l => z l
  | .inr (.inl j) => ![ζ, G, U, w] j
  | .inr (.inr (.inl b)) => t b
  | .inr (.inr (.inr (b, i, false))) => v b i
  | .inr (.inr (.inr (b, i, true))) => t b * y i + w * v b i

theorem eval_auxiliary_equation_eq_zero (den : MvPolynomial α R) (num : β → MvPolynomial α R) (e : σ → α) (u : α) (a E : ℕ)
    (mon : μ → σ →₀ ℕ) (z : α ⊕ β → R) (ζ w : R) (t : μ → R) (v : μ → μ → R)
    (hrel : ∀ l, eval (z ∘ Sum.inl) den * z (.inr l) = eval (z ∘ Sum.inl) (num l)) (q : β ⊕ Bool ⊕ μ × μ) :
    eval (auxiliaryAssignment2 z ζ (ζ * eval (z ∘ Sum.inl) den) (z (.inl u) ^ a * (ζ * eval (z ∘ Sum.inl) den) ^ E) w t v
      (fun i => eval (fun s => z (.inl (e s))) (monomial (mon i) 1)))
          (ArithBounds.PeriodBounds.QuotientAndDeterminantSizeBounds.auxiliaryRelations2 den num e u a E mon q) = 0 := by
  rcases q with l | b | ⟨b, i⟩
  · simp only [ArithBounds.PeriodBounds.QuotientAndDeterminantSizeBounds.auxiliaryRelations2, map_sub, map_mul, eval_rename, eval_X]
    rw [sub_eq_zero]
    exact hrel l
  · cases b <;> simp [ArithBounds.PeriodBounds.QuotientAndDeterminantSizeBounds.auxiliaryRelations2, eval_rename,
      auxiliaryAssignment2, Function.comp_def]
  · simp [ArithBounds.PeriodBounds.QuotientAndDeterminantSizeBounds.auxiliaryRelations2, eval_rename,
      auxiliaryAssignment2, Function.comp_def]

end PrimeDefects

end ArithmeticCore.V.QuotientAndDeterminantSizeBounds.AuxiliaryPolynomials2
