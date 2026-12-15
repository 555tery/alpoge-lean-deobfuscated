/- Reading edition
Constructs a compatible auxiliary model for any distinguished stage by adjoining paired
scaling variables and clearing their powers with a common denominator.
-/

module
public import P.Arithmetic.V.ValuationModelReductionStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.Approximation3
open AuxiliaryTheory MvPolynomial ArithmeticCore.UniformSelection.Core

variable {γ Φ B : Type} {s A : ℕ}

def extendVariables2 (γ B : Type) (s A : ℕ) :
    MvPolynomial (γ ⊕ Fin s) ℤ →+* MvPolynomial (γ ⊕ (Fin s ⊕ PrimeClassIndex B s A × Bool)) ℤ :=
  (rename (Sum.map id Sum.inl) :
    MvPolynomial (γ ⊕ Fin s) ℤ →ₐ[ℤ] MvPolynomial (γ ⊕ (Fin s ⊕ PrimeClassIndex B s A × Bool)) ℤ).toRingHom

def primeClassVariable (g : PrimeClassIndex B s A) : MvPolynomial (γ ⊕ (Fin s ⊕ PrimeClassIndex B s A × Bool)) ℤ :=
  X (.inr (.inr (g, false)))

def scaleVar2 (g : PrimeClassIndex B s A) : MvPolynomial (γ ⊕ (Fin s ⊕ PrimeClassIndex B s A × Bool)) ℤ :=
  X (.inr (.inr (g, true)))

open Classical in
def otherStageProduct [Fintype B] (E : ℕ) (f : PrimeClassIndex B s A) :
    MvPolynomial (γ ⊕ (Fin s ⊕ PrimeClassIndex B s A × Bool)) ℤ :=
  ∏ g ∈ Finset.univ.erase f, (primeClassVariable g * scaleVar2 g) ^ E

open Classical in
theorem stage_factor_mul_other_stage_product [Fintype B] (E : ℕ) (f : PrimeClassIndex B s A) :
    (primeClassVariable f * scaleVar2 f : MvPolynomial (γ ⊕ (Fin s ⊕ PrimeClassIndex B s A × Bool)) ℤ) ^ E * otherStageProduct E f =
      ∏ g, (primeClassVariable g * scaleVar2 g) ^ E := by
  unfold otherStageProduct
  exact Finset.mul_prod_erase _ (fun g => (primeClassVariable g * scaleVar2 g) ^ E) (Finset.mem_univ f)

def commonDenominator5 [Fintype B] (𝓜 : ImportedModel γ s Φ B) (A l E : ℕ) :
    MvPolynomial (γ ⊕ (Fin s ⊕ PrimeClassIndex B s A × Bool)) ℤ :=
  extendVariables2 γ B s A 𝓜.dl ^ (l + 1) * ∏ g, (primeClassVariable g * scaleVar2 g) ^ E

def denominatorComplement [Fintype B] (𝓜 : ImportedModel γ s Φ B) (A l E : ℕ) (f : PrimeClassIndex B s A) (j a b : ℕ) :
    MvPolynomial (γ ⊕ (Fin s ⊕ PrimeClassIndex B s A × Bool)) ℤ :=
  extendVariables2 γ B s A 𝓜.dl ^ (l + 1 - j) * otherStageProduct E f * primeClassVariable f ^ (E - a) * scaleVar2 f ^ (E - b)

theorem factor_mul_denominator_complement [Fintype B] (𝓜 : ImportedModel γ s Φ B) (A l E : ℕ) (f : PrimeClassIndex B s A) {j a b : ℕ}
    (hj : j ≤ l + 1) (ha : a ≤ E) (hb : b ≤ E) :
    extendVariables2 γ B s A 𝓜.dl ^ j * primeClassVariable f ^ a * scaleVar2 f ^ b * denominatorComplement 𝓜 A l E f j a b =
      commonDenominator5 𝓜 A l E := by
  rw [commonDenominator5, ← stage_factor_mul_other_stage_product E f, denominatorComplement, mul_pow,
    ← pow_mul_pow_sub (extendVariables2 γ B s A 𝓜.dl) hj,
    ← pow_mul_pow_sub (primeClassVariable f : MvPolynomial (γ ⊕ (Fin s ⊕ PrimeClassIndex B s A × Bool)) ℤ) ha,
    ← pow_mul_pow_sub (scaleVar2 f : MvPolynomial (γ ⊕ (Fin s ⊕ PrimeClassIndex B s A × Bool)) ℤ) hb]
  ring

theorem eval_extend_variables (κ : γ → ℤ) {S : Type} [CommRing S] (x : Fin s ⊕ PrimeClassIndex B s A × Bool → S)
    (P : MvPolynomial (γ ⊕ Fin s) ℤ) :
    evalParameters κ x (extendVariables2 γ B s A P) = evalParameters κ (fun i => x (.inl i)) P := by
  show eval₂ (Int.castRingHom S) (Sum.elim (fun g => (κ g : S)) x) (rename (Sum.map id Sum.inl) P) =
    eval₂ (Int.castRingHom S) (Sum.elim (fun g => (κ g : S)) fun i => x (.inl i)) P
  rw [eval₂_rename]
  congr 1
  funext v
  cases v <;> rfl

theorem eval_power_scale_var (κ : γ → ℤ) {S : Type} [CommRing S] (x : Fin s ⊕ PrimeClassIndex B s A × Bool → S)
    (g : PrimeClassIndex B s A) : evalParameters κ x (primeClassVariable g) = x (.inr (g, false)) :=
  eval₂_X _ _ _

theorem eval_scale_var (κ : γ → ℤ) {S : Type} [CommRing S] (x : Fin s ⊕ PrimeClassIndex B s A × Bool → S)
    (g : PrimeClassIndex B s A) : evalParameters κ x (scaleVar2 g) = x (.inr (g, true)) :=
  eval₂_X _ _ _

section
variable {γ ι S : Type} [CommRing S] (κ : γ → ℤ) (x : ι → S) (Θ : S)

theorem eval_constraint_mul (a b : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    evalConstraintExpr κ x Θ (a * b) = evalConstraintExpr κ x Θ a * evalConstraintExpr κ x Θ b :=
  Polynomial.eval₂_mul _ _

theorem eval_constraint_C (r : MvPolynomial (γ ⊕ ι) ℤ) : evalConstraintExpr κ x Θ (Polynomial.C r) = evalParameters κ x r :=
  Polynomial.eval₂_C _ _

theorem eval_constraint_X : evalConstraintExpr κ x Θ (Polynomial.X : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) = Θ :=
  Polynomial.eval₂_X _ _

theorem eval_constraint_pow (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (n : ℕ) :
    evalConstraintExpr κ x Θ (a ^ n) = evalConstraintExpr κ x Θ a ^ n :=
  Polynomial.eval₂_pow _ _ _
end

theorem eval_constraint_extend_variables (κ : γ → ℤ) {S : Type} [CommRing S] (x : Fin s ⊕ PrimeClassIndex B s A × Bool → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    evalConstraintExpr κ x Θ (a.map (extendVariables2 γ B s A)) = evalConstraintExpr κ (fun i => x (.inl i)) Θ a := by
  unfold evalConstraintExpr
  rw [Polynomial.eval₂_map]
  congr 1
  exact RingHom.ext fun P => eval_extend_variables κ x P

theorem PrimeClassIndex.exponent_bounds (f : PrimeClassIndex B s A) (i : Fin s) : -(A : ℤ) ≤ f.exponent17 i ∧ f.exponent17 i ≤ A :=
  (f.2.2 i).2

theorem PrimeClassIndex.scaling_exponent_le (l c W : ℕ) (f : PrimeClassIndex B s A) : f.scalingExponent l c W ≤ W := by
  unfold PrimeClassIndex.scalingExponent
  split_ifs <;> omega

def buildAuxiliaryModel [Fintype B] (𝓜 : ImportedModel γ s Φ B) (A l c W D₀ : ℕ) (stage4 : PrimeClassIndex B s A) :
    AuxiliaryModel γ Φ B s A where
  D := commonDenominator5 𝓜 A l (A + W + D₀ + 1)
  W := 𝓜.W.map (extendVariables2 γ B s A)
  y f := Sum.elim
    (fun a => Polynomial.C (denominatorComplement 𝓜 A l (A + W + D₀ + 1) f 1 0 0 * scaleVar2 f) *
      (𝓜.el a).map (extendVariables2 γ B s A))
    (Sum.elim (fun _ => Polynomial.C (commonDenominator5 𝓜 A l (A + W + D₀ + 1) * scaleVar2 f)) fun i =>
      Polynomial.C (denominatorComplement 𝓜 A l (A + W + D₀ + 1) f 1 (-(f.exponent17 i + f.firstErrorBound)).toNat 0 *
        primeClassVariable f ^ (f.exponent17 i + f.firstErrorBound).toNat) * (𝓜.el (𝓜.inv (𝓜.fr f.1 i))).map (extendVariables2 γ B s A))
  be f := Polynomial.C (denominatorComplement 𝓜 A l (A + W + D₀ + 1) f l (f.scalingExponent l c W) D₀) *
    (𝓜.el (𝓜.twistedBlock f.1)).map (extendVariables2 γ B s A) ^ l
  exceptionRateNNReal f o := o.elim 0 fun i => (𝓜.el (𝓜.fr f.1 i)).map (extendVariables2 γ B s A)
  secondaryRate f o := o.elim Polynomial.X fun i => (𝓜.mp (𝓜.fr f.1 i)).map (extendVariables2 γ B s A)
  extraSets f o := o.elim (Polynomial.C (commonDenominator5 𝓜 A l (A + W + D₀ + 1) * primeClassVariable f)) fun i =>
    Polynomial.C (denominatorComplement 𝓜 A l (A + W + D₀ + 1) f 1 (f.exponent17 i).toNat 0 * primeClassVariable f ^ (-f.exponent17 i).toNat) *
      Polynomial.X
  isActive2 f := !decide (f.2.1 = 0)
  inf := stage4
  monic := ⟨𝓜.monic.1.map _, fun f o => by
    cases o with
    | none => exact Polynomial.monic_X
    | some i => exact (𝓜.monic.2 _).map _⟩

theorem auxiliary_model_exists : AuxiliaryModelExists := by
  intro γ Φ B _ s A l c W D₀ 𝓜 stage4
  refine ⟨buildAuxiliaryModel 𝓜 A l c W D₀ stage4, rfl, ?_⟩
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

end ArithmeticCore.UniformSelection.Approximation3
