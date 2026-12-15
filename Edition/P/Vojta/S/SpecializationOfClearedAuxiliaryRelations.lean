/- Reading edition
Proves that parameter specialization commutes with evaluation and renaming, then
constructs an assignment satisfying the cleared auxiliary equations whenever the original
denominator relations hold.
-/

module
public import P.Vojta.I.IndependentSectionsFromPeriodBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.QuotientClosure.AuxiliaryPolynomials2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.UniformSelection.SplitGadget

section Substitution
variable {γ α α' ι S T : Type} [CommRing S] [CommRing T]

theorem specialize_rename_map (k : α → α') (f : ι → MvPolynomial α S) (P : MvPolynomial ι ℤ) :
    rename k (aeval f P) = aeval (rename k ∘ f) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P i hP => simp [hP]

theorem specialize_map_eval (f : S →+* T) (c : γ → S) (y : α → T) (P : MvPolynomial (γ ⊕ α) ℤ) :
    eval₂ f y (specialize c P) = evaluationHom2 (f ∘ c) y P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [specialize, evaluationHom2]; exact map_intCast (eval₂Hom f y) a
  | add P Q hP hQ => simp_all [specialize, evaluationHom2]
  | mul_X P i hP =>
    rcases i with g | l <;> simp_all [specialize, evaluationHom2]

theorem eval_specialize2 (c : γ → S) (y : α → S) (P : MvPolynomial (γ ⊕ α) ℤ) :
    eval y (specialize c P) = evaluationHom2 c y P := by
  exact specialize_map_eval (RingHom.id S) c y P

theorem map_specialize (f : S →+* T) (c : γ → S) (P : MvPolynomial (γ ⊕ α) ℤ) :
    map f (specialize c P) = specialize (f ∘ c) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [specialize]
  | add P Q hP hQ => simp_all [specialize]
  | mul_X P i hP =>
    rcases i with g | l <;> simp_all [specialize]

theorem map_eval_params_vars2 (f : S →+* T) (c : γ → S) (x : α → S) (P : MvPolynomial (γ ⊕ α) ℤ) :
    f (evaluationHom2 c x P) = evaluationHom2 (f ∘ c) (f ∘ x) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [evaluationHom2]
  | add P Q hP hQ => simp_all [evaluationHom2]
  | mul_X P i hP =>
    rcases i with g | l <;> simp_all [evaluationHom2]

theorem specialize_rename (c : γ → S) (k : α → α') (P : MvPolynomial (γ ⊕ α) ℤ) :
    specialize c (rename (Sum.map id k) P) = rename k (specialize c P) := by
  simp only [specialize, aeval_rename, specialize_rename_map]
  refine congrArg (fun f => aeval f P) ?_
  funext x
  rcases x with g | a <;> simp

theorem specialize_rename_inr {σ : Type} (c : γ → S) (k : σ → α) (Q : MvPolynomial σ ℤ) :
    specialize c (rename (Sum.inr ∘ k) Q) = rename k (map (Int.castRingHom S) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [specialize]
  | add P Q hP hQ => simp_all [specialize]
  | mul_X P i hP => simp_all [specialize]

end Substitution

section PrimeDefects
variable {γ α β σ μ R : Type} [CommRing R]

def clearedMonomial (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (a E : ℕ)
    (mon : μ → σ →₀ ℕ) : β ⊕ Bool ⊕ μ × μ → MvPolynomial (γ ⊕ AuxiliaryRelationVar α β μ) ℤ
  | .inl l => rename (Sum.map id (Sum.inl ∘ Sum.inl)) den * X (.inr (.inl (.inr l))) -
      rename (Sum.map id (Sum.inl ∘ Sum.inl)) (num l)
  | .inr (.inl false) => X (.inr (.inr (.inl 1))) - X (.inr (.inr (.inl 0))) * rename (Sum.map id (Sum.inl ∘ Sum.inl)) den
  | .inr (.inl true) => X (.inr (.inr (.inl 2))) - X (.inr (.inl (.inl u))) ^ a * X (.inr (.inr (.inl 1))) ^ E
  | .inr (.inr (b, i)) => X (.inr (.inr (.inr (.inr (b, i, true))))) -
      (X (.inr (.inr (.inr (.inl b)))) * rename (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e) (monomial (mon i) 1) +
        X (.inr (.inr (.inl 3))) * X (.inr (.inr (.inr (.inr (b, i, false))))))

theorem eval_cleared_monomial (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α)
    (a E : ℕ) (mon : μ → σ →₀ ℕ) (c : γ → R) (q : β ⊕ Bool ⊕ μ × μ) :
    specialize c (clearedMonomial den num e u a E mon q) =
      clearedSubstitution (specialize c den) (fun l => specialize c (num l)) e u a E mon q := by
  have hX : ∀ v : AuxiliaryRelationVar α β μ, specialize c (X (Sum.inr v) : MvPolynomial (γ ⊕ AuxiliaryRelationVar α β μ) ℤ) = X v := fun v => by
    simp [specialize]
  have hsub : ∀ P Q : MvPolynomial (γ ⊕ AuxiliaryRelationVar α β μ) ℤ, specialize c (P - Q) = specialize c P - specialize c Q :=
    fun P Q => map_sub _ P Q
  have hSpecializeAdd : ∀ P Q : MvPolynomial (γ ⊕ AuxiliaryRelationVar α β μ) ℤ, specialize c (P + Q) = specialize c P + specialize c Q :=
    fun P Q => map_add _ P Q
  have hmul : ∀ P Q : MvPolynomial (γ ⊕ AuxiliaryRelationVar α β μ) ℤ, specialize c (P * Q) = specialize c P * specialize c Q :=
    fun P Q => map_mul _ P Q
  have hSpecializePow : ∀ (P : MvPolynomial (γ ⊕ AuxiliaryRelationVar α β μ) ℤ) (m : ℕ), specialize c (P ^ m) = specialize c P ^ m :=
    fun P m => map_pow _ P m
  rcases q with l | b | ⟨b, i⟩
  · simp only [clearedMonomial, clearedSubstitution, hsub, hmul, hX, specialize_rename]
  · cases b <;> simp only [clearedMonomial, clearedSubstitution, hsub, hmul, hSpecializePow, hX, specialize_rename]
  · simp only [clearedMonomial, clearedSubstitution, hsub, hSpecializeAdd, hmul, hX]
    rw [show (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e : σ → γ ⊕ AuxiliaryRelationVar α β μ) = Sum.inr ∘ (Sum.inl ∘ Sum.inl ∘ e) from rfl,
      specialize_rename_inr]
    simp

def evalCoordsFn (z : α ⊕ β → R) (ζ G U w : R) (t : μ → R) (v : μ → μ → R) (y : μ → R) : AuxiliaryRelationVar α β μ → R
  | .inl l => z l
  | .inr (.inl j) => ![ζ, G, U, w] j
  | .inr (.inr (.inl b)) => t b
  | .inr (.inr (.inr (b, i, false))) => v b i
  | .inr (.inr (.inr (b, i, true))) => t b * y i + w * v b i

theorem den_num_degree_bound (den : MvPolynomial α R) (num : β → MvPolynomial α R) (e : σ → α) (u : α) (a E : ℕ)
    (mon : μ → σ →₀ ℕ) (z : α ⊕ β → R) (ζ w : R) (t : μ → R) (v : μ → μ → R)
    (hrel : ∀ l, eval (z ∘ Sum.inl) den * z (.inr l) = eval (z ∘ Sum.inl) (num l)) (q : β ⊕ Bool ⊕ μ × μ) :
    eval (evalCoordsFn z ζ (ζ * eval (z ∘ Sum.inl) den) (z (.inl u) ^ a * (ζ * eval (z ∘ Sum.inl) den) ^ E) w t v
      (fun i => eval (fun s => z (.inl (e s))) (monomial (mon i) 1))) (clearedSubstitution den num e u a E mon q) = 0 := by
  rcases q with l | b | ⟨b, i⟩
  · simp only [clearedSubstitution, map_sub, map_mul, eval_rename, eval_X]
    rw [sub_eq_zero]
    exact hrel l
  · cases b <;> simp [clearedSubstitution, eval_rename, evalCoordsFn, Function.comp_def]
  · simp [clearedSubstitution, eval_rename, evalCoordsFn, Function.comp_def]

end PrimeDefects

end ArithmeticCore.V.QuotientClosure.AuxiliaryPolynomials2
