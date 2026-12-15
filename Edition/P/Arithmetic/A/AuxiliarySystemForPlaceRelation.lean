/- Reading edition
Builds an extended polynomial system with auxiliary variables encoding powers, inverses
and a linear relation, then proves its solutions, Frobenius witnesses, boundedness and
variable count.
-/

module
public import P.Arithmetic.N.NormHeightBoundAssembly
public import P.Vojta.B.BoundedIntegerPolynomialClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.FrobeniusProjectiveFiltration.Vojta
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField ArithmeticCore.UniformSelection.SplitGadget ArithmeticCore.V.Vojta

abbrev AuxVars (ζ φ : Type) : Type :=
  (φ × Bool) × Bool ⊕ (φ × Bool) × Bool × ζ ⊕ (φ × Bool) ⊕ (φ × Bool) ⊕ Fin 3

abbrev ExtVars (ι φ : Type) : Type := ι ⊕ φ ⊕ (φ × Bool) × Bool ⊕ Fin 2

namespace AuxVars
variable {ζ φ : Type}

abbrev powerVar (f : φ × Bool) (s : Bool) : AuxVars ζ φ := .inl (f, s)
abbrev productVar (f : φ × Bool) (s : Bool) (i : ζ) : AuxVars ζ φ := .inr (.inl (f, s, i))
abbrev numerCoeffVar (f : φ × Bool) : AuxVars ζ φ := .inr (.inr (.inl f))
abbrev denomCoeffVar (f : φ × Bool) : AuxVars ζ φ := .inr (.inr (.inr (.inl f)))
abbrev varU : AuxVars ζ φ := .inr (.inr (.inr (.inr 0)))
abbrev varM : AuxVars ζ φ := .inr (.inr (.inr (.inr 1)))
abbrev varMu : AuxVars ζ φ := .inr (.inr (.inr (.inr 2)))

end AuxVars

namespace ExtVars
variable {ι φ : Type}

abbrev baseVar2 (l : ι) : ExtVars ι φ := .inl l
abbrev betaInvVar (f : φ) : ExtVars ι φ := .inr (.inl f)
abbrev powerInvVar (f : φ × Bool) (s : Bool) : ExtVars ι φ := .inr (.inr (.inl (f, s)))
abbrev mInvVar : ExtVars ι φ := .inr (.inr (.inr 0))
abbrev thetaInvVar : ExtVars ι φ := .inr (.inr (.inr 1))

end ExtVars

open AuxVars ExtVars

variable {ι ζ φ : Type} [Fintype φ]

def thetaPoly (A : ℕ) : MvPolynomial (AuxVars ζ φ ⊕ ExtVars ι φ) ℤ :=
  ∑ f : φ × Bool, X (.inl (numerCoeffVar f)) * X (.inl (powerVar f true)) ^ A * X (.inr (betaInvVar f.1))

abbrev RelIndex (ζ φ : Type) : Type :=
  φ ⊕ (φ × Bool) × Bool ⊕ Bool ⊕ (φ × Bool) × Bool × ζ ⊕ Unit

def auxRelation (z : φ → ζ → ι) (β : φ → ι) (A : ℕ) :
    RelIndex ζ φ → MvPolynomial (AuxVars ζ φ ⊕ ExtVars ι φ) ℤ
  | .inl f => X (.inr (betaInvVar f)) * X (.inr (baseVar2 (β f))) - 1
  | .inr (.inl q) => X (.inl (powerVar q.1 q.2)) * X (.inr (powerInvVar q.1 q.2)) - 1
  | .inr (.inr (.inl false)) => X (.inl varM) * X (.inr mInvVar) - 1
  | .inr (.inr (.inl true)) => X (.inr thetaInvVar) * thetaPoly A - 1
  | .inr (.inr (.inr (.inl q))) => X (.inl (productVar q.1 q.2.1 q.2.2)) -
      X (.inl (powerVar q.1 q.2.1)) * X (.inr (baseVar2 (z q.1.1 q.2.2)))
  | .inr (.inr (.inr (.inr _))) => X (.inl varM) * thetaPoly A - X (.inl varU) *
      (∑ f : φ × Bool, X (.inl (denomCoeffVar f)) * X (.inl (powerVar f false)) ^ A *
        X (.inr (betaInvVar f.1)) + X (.inl varMu) * thetaPoly A)

def extendedSystem3 (S : Set (MvPolynomial ι ℤ)) (z : φ → ζ → ι) (β : φ → ι) (A : ℕ) :
    Set (MvPolynomial (AuxVars ζ φ ⊕ ExtVars ι φ) ℤ) :=
  rename (fun l => Sum.inr (baseVar2 l)) '' S ∪ Set.range (auxRelation z β A)

theorem vanishes_span_iff {σ R : Type} [CommRing R] (T : Set (MvPolynomial σ ℤ)) (x : σ → R) :
    VanishesOnIdeal3 (Ideal.span T) x ↔ IsCommonZero2 T x := by
  refine ⟨fun h q hq => h q (Ideal.subset_span hq), fun h q hq => ?_⟩
  have hle : Ideal.span T ≤ RingHom.ker (aeval x : MvPolynomial σ ℤ →ₐ[ℤ] R).toRingHom :=
    Ideal.span_le.2 fun q hq => (RingHom.mem_ker).2 (h q hq)
  exact (RingHom.mem_ker).1 (hle hq)

theorem vanishes_extendedSystem_iff {R : Type} [CommRing R] {S : Set (MvPolynomial ι ℤ)}
    {z : φ → ζ → ι} {β : φ → ι} {A : ℕ} (x : AuxVars ζ φ ⊕ ExtVars ι φ → R) :
    IsCommonZero2 (extendedSystem3 S z β A) x ↔
      IsCommonZero2 S (fun l => x (.inr (baseVar2 l))) ∧ ∀ r, aeval x (auxRelation z β A r) = 0 := by
  refine ⟨fun h => ⟨fun q hq => ?_, fun r => h _ (Or.inr ⟨r, rfl⟩)⟩, ?_⟩
  · have := h _ (Or.inl ⟨q, hq, rfl⟩)
    rwa [aeval_rename] at this
  · rintro ⟨hS, hr⟩ _ (⟨q, hq, rfl⟩ | ⟨r, rfl⟩)
    · rw [aeval_rename]
      exact hS q hq
    · exact hr r

theorem extendedSystem_solution {F : Type} [Field F] [NumberField F] {S : Set (MvPolynomial ι ℤ)}
    {z : φ → ζ → ι} {β : φ → ι} {A : ℕ} {t : ι → F} (hS : IsCommonZero2 S t) (hβ : ∀ f, t (β f) ≠ 0)
    {n : φ × Bool → Bool → 𝓞 F} {w : φ × Bool → Bool → ζ → 𝓞 F} {y c : φ × Bool → 𝓞 F}
    {U M μ : 𝓞 F} {Θ : F} (hn : ∀ f s, n f s ≠ 0)
    (hw : ∀ f s i, (w f s i : F) = n f s * t (z f.1 i))
    (hM : M ≠ 0) (hΘ : Θ = ∑ f, (y f : F) * n f true ^ A / t (β f.1)) (hThetaPos : Θ ≠ 0)
    (hrel : (M : F) * Θ = U * (∑ f, (c f : F) * n f false ^ A / t (β f.1) + μ * Θ)) :
    IsCommonZero2 (extendedSystem3 S z β A)
      (Sum.elim (fun l : AuxVars ζ φ => ((Sum.elim (fun q => n q.1 q.2) <|
        Sum.elim (fun q => w q.1 q.2.1 q.2.2) <| Sum.elim y <| Sum.elim c ![U, M, μ]) l : F))
      (Sum.elim t <| Sum.elim (fun f => (t (β f))⁻¹) <|
        Sum.elim (fun q => ((n q.1 q.2 : F))⁻¹) ![(M : F)⁻¹, Θ⁻¹])) := by
  have hnNonneg : ∀ f s, (n f s : F) ≠ 0 := fun f s => by exact_mod_cast hn f s
  have hMBound : (M : F) ≠ 0 := by exact_mod_cast hM
  refine (vanishes_extendedSystem_iff _).2 ⟨hS, ?_⟩
  have hθ : aeval (Sum.elim (fun l : AuxVars ζ φ => ((Sum.elim (fun q => n q.1 q.2) <|
        Sum.elim (fun q => w q.1 q.2.1 q.2.2) <| Sum.elim y <| Sum.elim c ![U, M, μ]) l : F))
      (Sum.elim t <| Sum.elim (fun f => (t (β f))⁻¹) <|
        Sum.elim (fun q => ((n q.1 q.2 : F))⁻¹) ![(M : F)⁻¹, Θ⁻¹]))
      (thetaPoly A : MvPolynomial (AuxVars ζ φ ⊕ ExtVars ι φ) ℤ) = Θ := by
    simp [thetaPoly, hΘ, div_eq_mul_inv]
  rintro (f | q | (_ | _) | q | _) <;>
    simp only [auxRelation, map_sub, map_add, map_mul, map_one, aeval_X, hθ]
  · simp [hβ]
  · simp [hnNonneg]
  · simp [hMBound]
  · simp [hThetaPos]
  · simp [hw]
  · rw [sub_eq_zero]
    simpa [map_sum, div_eq_mul_inv] using hrel

section degrees
variable {p : ℕ} {L K : Type} [Field K]

private theorem witt_variables_coeff_zero9 (l : L) :
    (wittVariables p (fun _ : L => 2) K l).coeff 0 = X (⟨(l, 0), two_pos⟩ : CoordIndex fun _ : L => 2) := by
  simp [wittVariables]
  rfl

private def zeroCoordPow (p : ℕ) (K : Type) [Field K] (l : L) : CoordPolynomial K fun _ : L => 2 :=
  (wittVariables p (fun _ : L => 2) K l).coeff 0 ^ p

private theorem ev_zero_coord_pow [Fact p.Prime] {S : Type} [CommRing S] [Algebra K S] (x : CoordinateFamily p L S)
    (l : L) : ev K _ x (zeroCoordPow p K l) = (x l).coeff 0 ^ p := by
  rw [zeroCoordPow, map_pow, witt_variables_coeff_zero9]
  exact congrArg (· ^ p) (aeval_X _ _)

private theorem zero_coord_pow_mem_weight_at_most2 [Fact p.Prime] (ω : L → ℝ) (l : L) :
    zeroCoordPow p K l ∈ weightAtMost p (fun _ : L => 2) K ω (ω l) := by
  refine mem_weightAtMost_iff.2 fun a ha => ?_
  have hWitness : a ∈ (X (⟨(l, 0), two_pos⟩ : CoordIndex fun _ : L => 2) ^ p : CoordPolynomial K fun _ : L => 2).support := by
    rwa [zeroCoordPow, witt_variables_coeff_zero9] at ha
  rw [support_X_pow] at hWitness
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [Finset.mem_singleton.1 hWitness]
  unfold indexWeight
  erw [Finsupp.weight_single]
  simp only [coordWeight, nsmul_eq_mul]
  refine le_of_eq ?_
  field_simp
  ring

private theorem exactWeight_mem_weightAtMost [Fact p.Prime] {ω : L → ℝ} {s γ : ℝ} (h : ∀ l, ω l ≤ s)
    {Q : CoordPolynomial K fun _ : L => 2} (hQ : Q ∈ exactWeight p (fun _ : L => 2) K 1 γ) :
    Q ∈ weightAtMost p (fun _ : L => 2) K ω (s * γ) := by
  refine mem_weightAtMost_iff.2 fun a ha => (indexWeight_mono h a).trans_eq ?_
  rw [← mem_exactWeight_iff.1 hQ a ha, indexWeight, indexWeight, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum,
    Finsupp.sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by simp only [nsmul_eq_mul, Pi.one_apply]; ring

private theorem mem_weight_at_most_of_le27 [Fact p.Prime] {ω : L → ℝ} {γ γ' : ℝ} {Q : CoordPolynomial K fun _ : L => 2}
    (hQ : Q ∈ weightAtMost p (fun _ : L => 2) K ω γ) (h : γ ≤ γ') : Q ∈ weightAtMost p (fun _ : L => 2) K ω γ' :=
  mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hQ a ha).trans h

end degrees

private def powerVarEmbed (f : φ × Bool) (s : Bool) : Option ζ → AuxVars ζ φ :=
  fun o => o.elim (powerVar f s) (productVar f s)

omit [Fintype φ] in
private theorem powerVarEmbed_injective (f : φ × Bool) (s : Bool) :
    Function.Injective (powerVarEmbed (ζ := ζ) f s) := by
  rintro (_ | i) (_ | j) h <;> simp_all [powerVarEmbed]

private theorem coeff_zero_ne_zero_of_mul_eq_one {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] [Nontrivial S]
    {a b : WittVector p S} (h : a * b = 1) : a.coeff 0 ≠ 0 := by
  intro h0
  have := congrArg (fun c : WittVector p S => c.coeff 0) h
  simp [WittVector.mul_coeff_zero, h0] at this

open PrimeCoordinates (PrimeFieldClosure) in
theorem extended_system_witness [Finite ζ] (jump_iterate_property : QuantitativeInputs) {S : Set (MvPolynomial ι ℤ)}
    {z : φ → ζ → ι} {β : φ → ι} {k : ℕ} (hForms : WittGluingCondition (Ideal.span S) z β k) {k' : ℕ}
    {τ : AuxVars ζ φ → ℝ} {s γ : ℝ} (hk' : 2 * k + 3 ≤ k')
    (hTauLe5 : ∀ f, τ (powerVar f true) ≤ s ∧ ∀ i, τ (productVar f true i) ≤ s)
    (hGammaAux8 : ∀ f, τ varM + τ (numerCoeffVar f) + 2 * k * s ≤ γ) :
    WeightedWittFactorCondition (Ideal.span (extendedSystem3 S z β (2 * k))) varU k' τ γ := by
  intro p _ hp x₀ hx₀
  classical
  have := Fintype.ofFinite ζ
  have hRegularBound : HomogenizationProperty p (PrimeFieldClosure p) 2 := (jump_iterate_property p (PrimeFieldClosure p) 2).2.2.2.2
  have hIterRegular : HasInjectivePullbackProperties p (PrimeFieldClosure p) 2 := (jump_iterate_property p (PrimeFieldClosure p) 2).2.2.2.1
  let logChordalDist : WittVector p (PrimeFieldClosure p) →+* PrimeFieldClosure p := (frobenius (PrimeFieldClosure p) p).comp WittVector.constantCoeff
  have hbw : ∀ a, logChordalDist a = a.coeff 0 ^ p := fun a => by
    simp [logChordalDist, frobenius_def, WittVector.constantCoeff_apply]
  have hθ : ∀ x : CoordinateFamily p (AuxVars ζ φ ⊕ ExtVars ι φ) (PrimeFieldClosure p), aeval x (thetaPoly (2 * k)) =
      ∑ f : φ × Bool, x (.inl (numerCoeffVar f)) * x (.inl (powerVar f true)) ^ (2 * k) *
        x (.inr (betaInvVar f.1)) := fun x => by
    simp [thetaPoly]
  have hSpec10 : ∀ x : CoordinateFamily p (AuxVars ζ φ ⊕ ExtVars ι φ) (PrimeFieldClosure p),
      VanishesOnIdeal3 (Ideal.span (extendedSystem3 S z β (2 * k))) x →
      VanishesOnIdeal3 (Ideal.span S) (fun l => x (.inr (baseVar2 l))) ∧
      (∀ f s, x (.inl (powerVar f s)) * x (.inr (powerInvVar f s)) = 1) ∧
      (∀ f, x (.inr (betaInvVar f)) * x (.inr (baseVar2 (β f))) = 1) ∧
      (∀ f s i, x (.inl (productVar f s i)) =
        x (.inl (powerVar f s)) * x (.inr (baseVar2 (z f.1 i)))) ∧
      x (.inl varM) * x (.inr mInvVar) = 1 ∧
      x (.inr thetaInvVar) * aeval x (thetaPoly (2 * k)) = 1 ∧
      x (.inl varM) * aeval x (thetaPoly (2 * k)) = x (.inl varU) *
        (∑ f : φ × Bool, x (.inl (denomCoeffVar f)) * x (.inl (powerVar f false)) ^ (2 * k) *
          x (.inr (betaInvVar f.1)) + x (.inl varMu) * aeval x (thetaPoly (2 * k))) := by
    intro x hx
    obtain ⟨hS, h⟩ := (vanishes_extendedSystem_iff x).1 ((vanishes_span_iff _ x).1 hx)
    refine ⟨(vanishes_span_iff _ _).2 hS, fun f s => ?_, fun f => ?_, fun f s i => ?_, ?_, ?_, ?_⟩
    · simpa [auxRelation, sub_eq_zero] using h (.inr (.inl (f, s)))
    · simpa [auxRelation, sub_eq_zero] using h (.inl f)
    · simpa [auxRelation, sub_eq_zero] using h (.inr (.inr (.inr (.inl (f, s, i)))))
    · simpa [auxRelation, sub_eq_zero] using h (.inr (.inr (.inl false)))
    · simpa [auxRelation, sub_eq_zero] using h (.inr (.inr (.inl true)))
    · simpa [auxRelation, sub_eq_zero] using h (.inr (.inr (.inr (.inr ()))))
  have hβ : ∀ x : CoordinateFamily p (AuxVars ζ φ ⊕ ExtVars ι φ) (PrimeFieldClosure p),
      VanishesOnIdeal3 (Ideal.span (extendedSystem3 S z β (2 * k))) x →
      ∀ f, (x (.inr (baseVar2 (β f)))).coeff 0 ≠ 0 := fun x hx f =>
    coeff_zero_ne_zero_of_mul_eq_one ((mul_comm _ _).trans ((hSpec10 x hx).2.2.1 f))
  have hkp : k < p := by omega
  obtain ⟨R, hDegR, hRNeZero, hREq5⟩ := hForms p hkp _ (hSpec10 x₀ hx₀).1 (hβ x₀ hx₀)
  choose R' hWeightSum hRPrimeBound2 hRPrimeEval using fun f => hRegularBound k (R f) two_pos (hDegR f)
  let Q : φ × Bool → Bool → CoordPolynomial (PrimeFieldClosure p) fun _ : AuxVars ζ φ => 2 :=
    fun f s => pull p (PrimeFieldClosure p) 2 (powerVarEmbed f s) (R' f.1)
  have hGeneralAux3 : ∀ x : CoordinateFamily p (AuxVars ζ φ ⊕ ExtVars ι φ) (PrimeFieldClosure p),
      VanishesOnIdeal3 (Ideal.span (extendedSystem3 S z β (2 * k))) x → ∀ f s,
      ev (PrimeFieldClosure p) _ (fun l => x (.inl l)) (Q f s) =
        logChordalDist (x (.inl (powerVar f s))) ^ (2 * k) * logChordalDist (x (.inr (betaInvVar f.1))) *
          frobeniusScaledWittEval p z β R (fun l => x (.inr (baseVar2 l))) f.1 := by
    intro x hx f s
    obtain ⟨-, hden, hMapAux, hProductSqBound, -⟩ := hSpec10 x hx
    have hb := congrArg logChordalDist (hMapAux f.1)
    rw [map_mul, map_one] at hb
    have h1 := (hIterRegular _ (powerVarEmbed_injective (ζ := ζ) f s)).2.2.1 (PrimeFieldClosure p)
      (fun l => x (.inl l)) (R' f.1)
    have h2 := hRPrimeEval f.1 (PrimeFieldClosure p) ((fun l => x (.inl l)) ∘ powerVarEmbed f s)
      (fun i => x (.inr (baseVar2 (z f.1 i)))) (coeff_zero_ne_zero_of_mul_eq_one (hden f s)) (hProductSqBound f s)
    have hBoxEq : ∀ c b t e : PrimeFieldClosure p, b * t = 1 → c * e = c * b * (t * e) := fun c b t e h => by
      linear_combination (-(c * e)) * h
    change ev (PrimeFieldClosure p) _ (fun l => x (.inl l)) (pull p (PrimeFieldClosure p) 2 (powerVarEmbed f s) (R' f.1)) = _
    rw [h1, h2, frobeniusScaledWittEval, show p ^ (2 - 1) = p by norm_num]
    simp only [hbw] at hb ⊢
    exact hBoxEq _ _ _ _ hb
  obtain ⟨f₀⟩ : Nonempty φ := by
    by_contra hφ
    rw [not_nonempty_iff] at hφ
    have h := (hSpec10 x₀ hx₀).2.2.2.2.2.1
    simp [hθ] at h
  have hsum : ∀ x : CoordinateFamily p (AuxVars ζ φ ⊕ ExtVars ι φ) (PrimeFieldClosure p),
      VanishesOnIdeal3 (Ideal.span (extendedSystem3 S z β (2 * k))) x →
      ∀ (c : φ × Bool → AuxVars ζ φ) (s : Bool),
      ev (PrimeFieldClosure p) _ (fun l => x (.inl l)) (∑ f, zeroCoordPow p (PrimeFieldClosure p) (c f) * Q f s) =
        (∑ f : φ × Bool, logChordalDist (x (.inl (c f))) * logChordalDist (x (.inl (powerVar f s))) ^ (2 * k) *
          logChordalDist (x (.inr (betaInvVar f.1)))) *
          frobeniusScaledWittEval p z β R (fun l => x (.inr (baseVar2 l))) f₀ := by
    intro x hx c s
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [map_mul, ev_zero_coord_pow, ← hbw, hGeneralAux3 x hx f s,
      hREq5 _ (hSpec10 x hx).1 (hβ x hx) f.1 f₀]
    ring
  have hWittFamily2 : ∀ x : CoordinateFamily p (AuxVars ζ φ ⊕ ExtVars ι φ) (PrimeFieldClosure p),
      logChordalDist (aeval x (thetaPoly (2 * k))) = ∑ f : φ × Bool, logChordalDist (x (.inl (numerCoeffVar f))) *
        logChordalDist (x (.inl (powerVar f true))) ^ (2 * k) * logChordalDist (x (.inr (betaInvVar f.1))) := fun x => by
    rw [hθ]
    simp only [map_sum, map_mul, map_pow]
  have hTauQ : ∀ f, Q f true ∈ weightAtMost p _ (PrimeFieldClosure p) τ (s * ((2 * k : ℕ) : ℝ)) := fun f =>
    (hIterRegular _ (powerVarEmbed_injective f true)).1 τ _ _ (exactWeight_mem_weightAtMost (fun o => by
      cases o with
      | none => exact (hTauLe5 f).1
      | some i => exact (hTauLe5 f).2 i) (hWeightSum f.1))
  have hQAux17 : ∀ f s, Q f s ∈ weightAtMost p _ (PrimeFieldClosure p) 1 (1 * ((2 * k : ℕ) : ℝ)) := fun f s =>
    (hIterRegular _ (powerVarEmbed_injective f s)).1 1 _ _ (exactWeight_mem_weightAtMost (fun _ => le_rfl) (hWeightSum f.1))
  have hkPrimeReal : (2 * k + 3 : ℝ) ≤ k' := by exact_mod_cast hk'
  have hdeg : ∀ f s, zeroCoordPow p (PrimeFieldClosure p) (numerCoeffVar f) * Q f s ∈
      weightAtMost p _ (PrimeFieldClosure p) 1 (1 + 1 * ((2 * k : ℕ) : ℝ)) := fun f s =>
    mul_mem_weightAtMost (zero_coord_pow_mem_weight_at_most2 1 _) (hQAux17 f s)
  refine ⟨zeroCoordPow p _ varM * ∑ f, zeroCoordPow p _ (numerCoeffVar f) * Q f true,
    ∑ f, zeroCoordPow p _ (denomCoeffVar f) * Q f false +
      zeroCoordPow p _ varMu * ∑ f, zeroCoordPow p _ (numerCoeffVar f) * Q f true, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.mul_sum]
    refine Submodule.sum_mem _ fun f _ => mem_weight_at_most_of_le27 (mul_mem_weightAtMost (zero_coord_pow_mem_weight_at_most2 τ _)
      (mul_mem_weightAtMost (zero_coord_pow_mem_weight_at_most2 τ _) (hTauQ f))) ?_
    have := hGammaAux8 f
    push_cast
    linarith
  · rw [Finset.mul_sum]
    refine Submodule.sum_mem _ fun f _ => mem_weight_at_most_of_le27 (mul_mem_weightAtMost (zero_coord_pow_mem_weight_at_most2 1 _) (hdeg f true)) ?_
    push_cast
    simp only [Pi.one_apply]
    linarith
  · refine add_mem (Submodule.sum_mem _ fun f _ =>
      mem_weight_at_most_of_le27 (mul_mem_weightAtMost (zero_coord_pow_mem_weight_at_most2 1 _) (hQAux17 f false)) ?_) ?_
    · push_cast
      simp only [Pi.one_apply]
      linarith
    · rw [Finset.mul_sum]
      refine Submodule.sum_mem _ fun f _ =>
        mem_weight_at_most_of_le27 (mul_mem_weightAtMost (zero_coord_pow_mem_weight_at_most2 1 _) (hdeg f true)) ?_
      push_cast
      simp only [Pi.one_apply]
      linarith
  · obtain ⟨-, -, -, -, hCongr3, hinv, -⟩ := hSpec10 x₀ hx₀
    have hM := congrArg logChordalDist hCongr3
    have hΘ := congrArg logChordalDist hinv
    rw [map_mul, map_one] at hM hΘ
    rw [hWittFamily2] at hΘ
    rw [map_mul, ev_zero_coord_pow, ← hbw, hsum x₀ hx₀]
    exact mul_ne_zero (left_ne_zero_of_mul_eq_one hM)
      (mul_ne_zero (right_ne_zero_of_mul_eq_one hΘ) (hRNeZero f₀))
  · intro x hx
    have hrel := congrArg logChordalDist (hSpec10 x hx).2.2.2.2.2.2
    simp only [map_mul, map_add, map_sum, map_pow, hWittFamily2] at hrel
    rw [map_mul, map_add, map_mul, ev_zero_coord_pow, ev_zero_coord_pow, ← hbw, ← hbw, ← hbw,
      hsum x hx, hsum x hx]
    linear_combination frobeniusScaledWittEval p z β R (fun l => x (.inr (baseVar2 l))) f₀ * hrel

section sizes
variable {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}

omit [Fintype φ]

private theorem bounded_mono170 (h : g ≤ g') (hP : Bounded2 g P) : Bounded2 g' P :=
  (polynomial_bound_properties2 σ σ g g' P P).1 h hP

private theorem bounded_X (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) :=
  (polynomial_bound_properties2 σ σ 0 0 0 0).2.2.1 i

private theorem bounded_one : Bounded2 0 (1 : MvPolynomial σ ℤ) := by
  simpa using (polynomial_bound_properties2 σ σ 0 0 0 0).2.2.2.1 1 (by norm_num)

private theorem bounded_sub (hP : Bounded2 g P) (hQ : Bounded2 g Q) : Bounded2 (g + 1) (P - Q) := by
  rw [sub_eq_add_neg]
  exact (polynomial_bound_properties2 σ σ g g P (-Q)).2.2.2.2.2.1 hP ((polynomial_bound_properties2 σ σ g g Q Q).2.2.2.2.1 hQ)

private theorem bounded_add2 (hP : Bounded2 g P) (hQ : Bounded2 g Q) : Bounded2 (g + 1) (P + Q) :=
  (polynomial_bound_properties2 σ σ g g P Q).2.2.2.2.2.1 hP hQ

private theorem bounded_mul43 (hP : Bounded2 g P) (hQ : Bounded2 g' Q) : Bounded2 (g + g') (P * Q) :=
  (polynomial_bound_properties2 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem bounded_monomial_triple (a b c : σ) (A : ℕ) :
    Bounded2 (A + 2) (X a * X b ^ A * X c : MvPolynomial σ ℤ) := by
  have h := bounded_mul43 (bounded_mul43 (bounded_X a)
    ((polynomial_bound_properties2 σ σ 1 1 (X b) (X b)).2.2.2.2.2.2.2.1 (bounded_X b) A)) (bounded_X c)
  exact bounded_mono170 (by omega) h

private theorem bounded_sum19 {τ : Type} [Fintype τ] (f : τ → MvPolynomial σ ℤ)
    (hf : ∀ i, Bounded2 g (f i)) : Bounded2 (g + Fintype.card τ) (∑ i, f i) :=
  (polynomial_bound_properties2 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ f (fun i _ => hf i) |>.1

end sizes

theorem extendedSystem_bounded {S : Set (MvPolynomial ι ℤ)} {z : φ → ζ → ι} {β : φ → ι}
    {A g g' : ℕ} (hS : allBounded g S) (hg : g ≤ g')
    (hA : A + Fintype.card (φ × Bool) + 6 ≤ g') : allBounded g' (extendedSystem3 S z β A) := by
  set c := Fintype.card (φ × Bool)
  have hθ : Bounded2 (A + 2 + c)
      (thetaPoly A : MvPolynomial (AuxVars ζ φ ⊕ ExtVars ι φ) ℤ) :=
    bounded_sum19 _ fun _ => bounded_monomial_triple _ _ _ A
  have hProductSqBound : ∀ a b : AuxVars ζ φ ⊕ ExtVars ι φ, Bounded2 2 (X a * X b : MvPolynomial _ ℤ) :=
    fun a b => bounded_mul43 (bounded_X a) (bounded_X b)
  have hunit : ∀ a b : AuxVars ζ φ ⊕ ExtVars ι φ,
      Bounded2 g' (X a * X b - 1 : MvPolynomial _ ℤ) := fun a b =>
    bounded_mono170 (by omega) (bounded_sub (hProductSqBound a b) (bounded_mono170 (by omega) bounded_one))
  rintro _ (⟨q, hq, rfl⟩ | ⟨r, rfl⟩)
  · exact bounded_mono170 hg ((polynomial_bound_properties2 ι _ g g q q).2.2.2.2.2.2.2.2.2.1 (hS q hq) _)
  rcases r with f | q | (_ | _) | q | _
  · exact hunit _ _
  · exact hunit _ _
  · exact hunit _ _
  · exact bounded_mono170 (by omega) (bounded_sub (bounded_mul43 (bounded_X _) hθ)
      (bounded_mono170 (by omega) bounded_one))
  · exact bounded_mono170 (by omega) (bounded_sub (bounded_mono170 (by omega) (bounded_X _))
      (hProductSqBound _ _))
  · have hsum : Bounded2 (A + 2 + c) (∑ f : φ × Bool, X (.inl (denomCoeffVar f)) *
        X (.inl (powerVar f false)) ^ A * X (.inr (betaInvVar f.1)) :
          MvPolynomial (AuxVars ζ φ ⊕ ExtVars ι φ) ℤ) :=
      bounded_sum19 _ fun _ => bounded_monomial_triple _ _ _ A
    have hmAux : Bounded2 (1 + (A + 2 + c)) (X (.inl varMu) * thetaPoly A :
        MvPolynomial (AuxVars ζ φ ⊕ ExtVars ι φ) ℤ) := bounded_mul43 (bounded_X _) hθ
    have hBounds2 := bounded_add2 (bounded_mono170 (show A + 2 + c ≤ 1 + (A + 2 + c) by omega) hsum) hmAux
    have hU := bounded_mul43 (bounded_X (σ := AuxVars ζ φ ⊕ ExtVars ι φ) (.inl varU)) hBounds2
    have hM : Bounded2 (1 + (A + 2 + c)) (X (.inl varM) * thetaPoly A :
        MvPolynomial (AuxVars ζ φ ⊕ ExtVars ι φ) ℤ) := bounded_mul43 (bounded_X _) hθ
    have h := bounded_sub (bounded_mono170 (show 1 + (A + 2 + c) ≤ 1 + (1 + (A + 2 + c) + 1) by omega)
      hM) hU
    simp only [auxRelation]
    exact bounded_mono170 (by omega) h

omit [Fintype φ] in
theorem card_aux_vars [Fintype ι] [Fintype ζ] [Fintype φ] :
    Fintype.card (AuxVars ζ φ) + Fintype.card (ExtVars ι φ) =
      13 * Fintype.card φ + 4 * Fintype.card φ * Fintype.card ζ + Fintype.card ι + 5 := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  ring

end ArithmeticCore.FrobeniusProjectiveFiltration.Vojta
