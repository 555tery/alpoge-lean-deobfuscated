/- Reading edition
Combines universal Witt certificate transfer with common denominator constructions and
specialization bounds to derive the core reduction from local hypotheses.
-/

module
public import P.Arithmetic.L.LocalFrameReductionStatements
public import P.CoordinateModels.R.ReindexingAndWeightFiltrations

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.Loc
namespace coreReductionFromLocalInputs
open AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.UniformSelection.Core

theorem aeval_eval_parameters {γ ι S : Type} [CommRing S] (c : γ → ℤ) (x : ι → S) (F : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (evalParameters c (X : ι → MvPolynomial ι ℤ) F) = evalParameters c x F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [evalParameters]
  | add F G hF hG => simp only [map_add, hF, hG]
  | mul_X F v hF =>
    rw [map_mul, map_mul, map_mul, hF]
    rcases v with g | l <;> simp [evalParameters]

theorem exists_witt_certificate_of_pointwise (hG : universalWittCertificateTransfer) (p : ℕ) [Fact p.Prime] {σ ν ζ : Type} (n : ℕ) (hn : 0 < n)
    (D : MvPolynomial (σ ⊕ ν) ℤ) (b : ζ → MvPolynomial (σ ⊕ ν) ℤ) (i : ν)
    (Q₀ : CoordPolynomial (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) fun _ : σ => n) (K : ℝ)
    (h : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) Ω] [CharP Ω p]
      (x : CoordinateFamily p (σ ⊕ ν) Ω), (aeval x D).coeff 0 ≠ 0 →
      ∃ R ∈ weightAtMost p (fun _ : ζ => n) (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) 1 K, ∃ y : CoordinateFamily p ζ Ω,
        (∀ w, aeval x D * y w = aeval x (b w)) ∧
        ev _ _ (fun l => x (.inl l)) Q₀ = (x (.inr i)).coeff 0 ^ p ^ (n - 1) * ev _ _ y R) :
    ∃ R ∈ weightAtMost p (fun _ : ζ => n) (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) 1 K, wittCertificateIdentity p n D b i Q₀ R := by
  classical
  let A := CoordPolynomial (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) fun _ : σ ⊕ ν => n
  let Ω := AlgebraicClosure (FractionRing A)
  let j : A →ₐ[AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p] Ω :=
    (IsScalarTower.toAlgHom (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) (FractionRing A) Ω).comp
      (IsScalarTower.toAlgHom (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) A (FractionRing A))
  have hj : Function.Injective j := fun a b hab =>
    IsFractionRing.injective A (FractionRing A) ((algebraMap (FractionRing A) Ω).injective hab)
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) Ω).injective p
  by_cases hD : (aeval (CoordinateFamily.map j.toRingHom (wittVariables p _ (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p))) D).coeff 0 = 0
  · exact ⟨0, zero_mem _, hG p n D b i Q₀ 0 Ω j 0 hn hj (Or.inl hD)⟩
  · obtain ⟨R, hR, y, hy, hq⟩ := h Ω _ hD
    exact ⟨R, hR, hG p n D b i Q₀ R Ω j y hn hj (Or.inr ⟨hy, hq⟩)⟩


theorem ev_rename_fst {p : ℕ} [Fact p.Prime] {K ι κ : Type} [CommRing K] {dep : ι → ℕ} {depPrime : κ → ℕ} {S : Type}
    [CommRing S] [Algebra K S] (φ : κ → ι) (h : ∀ k, depPrime k = dep (φ k)) (z : CoordinateFamily p ι S) (Q : CoordPolynomial K depPrime) :
    ev K dep z (rename (SevenSlotEmbedding.mapCoordIndex φ h) Q) = ev K depPrime (fun k => z (φ k)) Q := by
  rw [ev, ev, aeval_rename]
  rfl

abbrev CombinedCoefficientIndex (σ φ : Type) (M : Option φ → ℕ) : Type := (Σ f : Option φ, Fin (M f)) ⊕ (σ ⊕ Unit)

section Data
variable {γ σ ν ζ φ : Type} [Fintype φ] {δ : ℕ} (D' : Option φ → MvPolynomial (γ ⊕ (σ ⊕ ExtendedVariableIndex ν ζ φ δ)) ℤ)
  (N M : Option φ → ℕ) (b' : ∀ f, Fin (M f) → MvPolynomial (γ ⊕ (σ ⊕ ExtendedVariableIndex ν ζ φ δ)) ℤ)

def scaleVariable : γ ⊕ (σ ⊕ ExtendedVariableIndex ν ζ φ δ) := .inr (.inr (.inr (.inl ())))

def denominatorProduct4 : MvPolynomial (γ ⊕ (σ ⊕ ExtendedVariableIndex ν ζ φ δ)) ℤ := ∏ f, D' f ^ (N f + 1)

def scaledDenominator : MvPolynomial (γ ⊕ (σ ⊕ ExtendedVariableIndex ν ζ φ δ)) ℤ := X scaleVariable * denominatorProduct4 D' N

open Classical in
def scaledBlockCoefficients (f : Option φ) : CombinedCoefficientIndex σ φ M → MvPolynomial (γ ⊕ (σ ⊕ ExtendedVariableIndex ν ζ φ δ)) ℤ :=
  Sum.elim (fun s => if s.1 = f then X scaleVariable * b' s.1 s.2 * D' s.1 * ∏ f' ∈ Finset.univ.erase s.1, D' f' ^ (N f' + 1) else 0)
    fun _ => 0

def scaledBaseCoefficients : CombinedCoefficientIndex σ φ M → MvPolynomial (γ ⊕ (σ ⊕ ExtendedVariableIndex ν ζ φ δ)) ℤ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun l => scaledDenominator D' N * X (.inr (.inl l))) fun _ => denominatorProduct4 D' N)

end Data

section Approximation3
variable {γ σ ν ζ φ : Type} [Fintype φ] {δ : ℕ} (D' : Option φ → MvPolynomial (γ ⊕ (σ ⊕ ExtendedVariableIndex ν ζ φ δ)) ℤ)
  (N M : Option φ → ℕ) (b' : ∀ f, Fin (M f) → MvPolynomial (γ ⊕ (σ ⊕ ExtendedVariableIndex ν ζ φ δ)) ℤ) (c : γ → ℤ)

theorem eval_common_denominator3 {S : Type} [CommRing S] (x : σ ⊕ ExtendedVariableIndex ν ζ φ δ → S) :
    evalParameters c x (scaledDenominator D' N) = x (.inr (.inr (.inl ()))) * ∏ f, evalParameters c x (D' f) ^ (N f + 1) := by
  simp only [scaledDenominator, denominatorProduct4, scaleVariable, evalParameters, map_mul, map_prod, map_pow, eval₂Hom_X', Sum.elim_inr]

theorem coeff_zero_ne_zero_of_common_denom {p : ℕ} [Fact p.Prime] {Ω : Type} [CommRing Ω] [IsDomain Ω] (x : CoordinateFamily p (σ ⊕ ExtendedVariableIndex ν ζ φ δ) Ω)
    (h : (evalParameters c x (scaledDenominator D' N)).coeff 0 ≠ 0) :
    (x (.inr (.inr (.inl ())))).coeff 0 ≠ 0 ∧ ∀ f, (evalParameters c x (D' f)).coeff 0 ≠ 0 := by
  have key : ∀ a : WittVector p Ω, a.coeff 0 = WittVector.constantCoeff a := fun _ => rfl
  rw [eval_common_denominator3, key, map_mul, map_prod] at h
  refine ⟨by rw [key]; exact left_ne_zero_of_mul h, fun f => ?_⟩
  have h2 := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul h) f (Finset.mem_univ f)
  rw [map_pow] at h2
  rw [key]
  exact ne_zero_pow (Nat.succ_ne_zero _) h2

theorem exists_rescaled_witt_certificate (hG : universalWittCertificateTransfer) {p : ℕ} [Fact p.Prime] (n : ℕ) (hn : 0 < n) (f : Option φ)
    (Q₀ : CoordPolynomial (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) fun _ : σ => n) (K : ℝ)
    (hprime : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) Ω] [CharP Ω p]
      (x : CoordinateFamily p (σ ⊕ ExtendedVariableIndex ν ζ φ δ) Ω) (r : CoordinateFamily p (Fin (M f)) Ω),
      (evalParameters c x (D' f)).coeff 0 ≠ 0 → (∀ a, evalParameters c x (D' f) ^ N f * r a = evalParameters c x (b' f a)) →
      ∃ R' ∈ weightAtMost p (fun _ : Fin (M f) => n) (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) 1 K,
        ev _ _ (fun l => x (.inl l)) Q₀ = (x (auxiliaryVariable f (.inr (.inr 1)))).coeff 0 ^ p ^ (n - 1) * ev _ _ r R') :
    ∃ R ∈ weightAtMost p (fun _ : CombinedCoefficientIndex σ φ M => n) (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) 1 K,
      wittCertificateIdentity p n (evalParameters c X (scaledDenominator D' N)) (fun w => evalParameters c X (scaledBlockCoefficients D' N M b' f w)) (.inr (.inr (f, .inr (.inr 1)))) Q₀ R := by
  classical
  refine exists_witt_certificate_of_pointwise hG p n hn _ _ _ Q₀ K ?_
  intro Ω _ _ _ _ x hx
  rw [aeval_eval_parameters] at hx
  obtain ⟨-, hd⟩ := coeff_zero_ne_zero_of_common_denom D' N c x hx
  have hu : ∀ g, IsUnit (evalParameters c x (D' g)) := fun g => WittVector.isUnit_of_coeff_zero_ne_zero _ (hd g)
  let r : ∀ g, Fin (M g) → WittVector p Ω := fun g a => Ring.inverse (evalParameters c x (D' g)) ^ N g * evalParameters c x (b' g a)
  have hr : ∀ g a, evalParameters c x (D' g) ^ N g * r g a = evalParameters c x (b' g a) := fun g a => by
    simp only [r]
    rw [← mul_assoc, ← mul_pow, Ring.mul_inverse_cancel _ (hu g), one_pow, one_mul]
  obtain ⟨R', hR', hq⟩ := hprime Ω x (r f) (hd f) (hr f)
  refine ⟨rename (SevenSlotEmbedding.mapCoordIndex (fun a : Fin (M f) => (Sum.inl ⟨f, a⟩ : CombinedCoefficientIndex σ φ M)) fun _ => rfl) R',
    SevenSlotEmbedding.rename_mem_weightedSubmodule (φ := fun a : Fin (M f) => (Sum.inl ⟨f, a⟩ : CombinedCoefficientIndex σ φ M)) (fun _ => rfl) hR', Sum.elim (fun s => if s.1 = f then r s.1 s.2 else 0) 0, ?_, ?_⟩
  · rintro (⟨g, a⟩ | w)
    · simp only [aeval_eval_parameters, scaledBlockCoefficients, Sum.elim_inl]
      split_ifs with hg
      · subst hg
        rw [map_mul, map_mul, map_mul, map_prod, eval_common_denominator3, ← Finset.mul_prod_erase _ _ (Finset.mem_univ g)]
        have h1 := hr g a
        simp only [evalParameters] at h1
        simp only [evalParameters, eval₂Hom_X', scaleVariable, Sum.elim_inr, map_pow]
        rw [← h1]
        ring
      · simp
    · simp [scaledBlockCoefficients]
  · rw [ev_rename_fst, hq]
    have e : (fun a => (Sum.elim (fun s : Σ g, Fin (M g) => if s.1 = f then r s.1 s.2 else 0) 0
        (Sum.inl ⟨f, a⟩ : CombinedCoefficientIndex σ φ M) : WittVector p Ω)) = r f := by
      funext a
      simp
    rw [e]
    rfl

theorem exists_identity_witt_certificate (hG : universalWittCertificateTransfer) {p : ℕ} [Fact p.Prime] (n : ℕ) (hn : 0 < n)
    (Q₀ : CoordPolynomial (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) fun _ : σ => n) (k : ℝ) (hQ : Q₀ ∈ weightAtMost p _ (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) 1 k) :
    ∃ R ∈ weightAtMost p (fun _ : CombinedCoefficientIndex σ φ M => n) (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) 1 (k + 1),
      wittCertificateIdentity p n (evalParameters c X (scaledDenominator D' N)) (fun w => evalParameters c X (scaledBaseCoefficients D' N M w)) (.inr (.inl ())) Q₀ R := by
  classical
  refine exists_witt_certificate_of_pointwise hG p n hn _ _ _ Q₀ (k + 1) ?_
  intro Ω _ _ _ _ x hx
  rw [aeval_eval_parameters] at hx
  obtain ⟨hu0, -⟩ := coeff_zero_ne_zero_of_common_denom D' N c x hx
  have hu := WittVector.isUnit_of_coeff_zero_ne_zero _ hu0
  let v : CoordIndex fun _ : CombinedCoefficientIndex σ φ M => n := ⟨(Sum.inr (Sum.inr ()), 0), hn⟩
  refine ⟨rename (SevenSlotEmbedding.mapCoordIndex (fun l : σ => (Sum.inr (Sum.inl l) : CombinedCoefficientIndex σ φ M)) fun _ => rfl) Q₀ *
    X v ^ p ^ (n - 1), ?_,
    Sum.elim 0 (Sum.elim (fun l => x (.inl l)) fun _ => Ring.inverse (x (.inr (.inr (.inl ()))))), ?_, ?_⟩
  · have e : ((p ^ (n - 1) : ℕ) : ℝ) * ((1 : CombinedCoefficientIndex σ φ M → ℝ) v.1.1 * coordWeight p v) = 1 := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
      simp only [coordWeight, v, Pi.one_apply, one_mul, Nat.cast_pow]
      field_simp
      simp only [Nat.add_sub_cancel]
      ring
    have h1 : rename (SevenSlotEmbedding.mapCoordIndex (fun l : σ => (Sum.inr (Sum.inl l) : CombinedCoefficientIndex σ φ M)) fun _ => rfl) Q₀ ∈
        weightAtMost p (fun _ : CombinedCoefficientIndex σ φ M => n) (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) 1 k :=
      SevenSlotEmbedding.rename_mem_weightedSubmodule (φ := fun l : σ => (Sum.inr (Sum.inl l) : CombinedCoefficientIndex σ φ M)) (fun _ => rfl) hQ
    have h2 : (X v ^ p ^ (n - 1) : CoordPolynomial (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) fun _ : CombinedCoefficientIndex σ φ M => n) ∈
        weightAtMost p (fun _ : CombinedCoefficientIndex σ φ M => n) (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) 1 (((p ^ (n - 1) : ℕ) : ℝ) * ((1 : CombinedCoefficientIndex σ φ M → ℝ) v.1.1 * coordWeight p v)) :=
      SevenSlotEmbedding.exactWeight_implies_upper_bound (SevenSlotEmbedding.X_pow_mem_weightedHomog v (p ^ (n - 1)))
    have h := mul_mem_weightAtMost h1 h2
    rwa [e] at h
  · rintro (s | l | w)
    · simp [scaledBaseCoefficients]
    · simp only [scaledBaseCoefficients, Sum.elim_inr, Sum.elim_inl, aeval_eval_parameters, map_mul]
      simp [evalParameters]
    · simp only [scaledBaseCoefficients, Sum.elim_inr]
      rw [aeval_eval_parameters, aeval_eval_parameters, eval_common_denominator3, denominatorProduct4, map_prod]
      simp only [map_pow]
      rw [mul_comm (x _), mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one]
  · have hinv : (x (.inr (.inr (.inl ())))).coeff 0 * (Ring.inverse (x (.inr (.inr (.inl ()))))).coeff 0 = 1 := by
      rw [← WittVector.mul_coeff_zero, Ring.mul_inverse_cancel _ hu, WittVector.one_coeff_zero]
    rw [map_mul, map_pow, ev_rename_fst, ev_X]
    simp only [v, Sum.elim_inr, Sum.elim_inl]
    rw [← mul_assoc, mul_comm (_ ^ _), mul_assoc, ← mul_pow, hinv, one_pow, mul_one]

end Approximation3

section independenceBaseChange
variable {γ σ ν ζ φ : Type} [Fintype φ] {δ : ℕ} (D' : Option φ → MvPolynomial (γ ⊕ (σ ⊕ ExtendedVariableIndex ν ζ φ δ)) ℤ)
  (N M : Option φ → ℕ) (b' : ∀ f, Fin (M f) → MvPolynomial (γ ⊕ (σ ⊕ ExtendedVariableIndex ν ζ φ δ)) ℤ) (c : γ → ℤ)
  (t : σ ⊕ ExtendedVariableIndex ν ζ φ δ → ℚ)

open Classical in
theorem eval_coordinate_numerator_div (hu : t (.inr (.inr (.inl ()))) = 1) (hD : ∀ f, evalParameters c t (D' f) ≠ 0) (f : Option φ)
    (s : Σ g, Fin (M g)) : evalParameters c t (scaledBlockCoefficients D' N M b' f (.inl s)) / evalParameters c t (scaledDenominator D' N) =
      if s.1 = f then evalParameters c t (b' s.1 s.2) / evalParameters c t (D' s.1) ^ N s.1 else 0 := by
  classical
  simp only [scaledBlockCoefficients, Sum.elim_inl]
  split_ifs with h
  · rw [eval_common_denominator3, hu, ← Finset.mul_prod_erase _ _ (Finset.mem_univ s.1)]
    simp only [map_mul, map_prod, map_pow, evalParameters, eval₂Hom_X', scaleVariable, Sum.elim_inr, hu]
    have h1 : ∏ f' ∈ Finset.univ.erase s.1, (eval₂Hom (Int.castRingHom ℚ) (Sum.elim (fun g => (c g : ℚ)) t)) (D' f') ^ (N f' + 1) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun f' _ => pow_ne_zero _ (hD f')
    have h2 := hD s.1
    simp only [evalParameters] at h2
    field_simp
    ring
  · simp

theorem eval_base_numerator_div (hd : evalParameters c t (scaledDenominator D' N) ≠ 0) (l : σ) :
    evalParameters c t (scaledBaseCoefficients D' N M (.inr (.inl l))) / evalParameters c t (scaledDenominator D' N) = t (.inl l) := by
  simp only [scaledBaseCoefficients, Sum.elim_inr, Sum.elim_inl, map_mul]
  rw [mul_div_right_comm, div_self hd, one_mul]
  simp [evalParameters]

theorem eval_unit_numerator_div (hu : t (.inr (.inr (.inl ()))) = 1) (hd : evalParameters c t (scaledDenominator D' N) ≠ 0) :
    evalParameters c t (scaledBaseCoefficients D' N M (.inr (.inr ()))) / evalParameters c t (scaledDenominator D' N) = 1 := by
  have e : evalParameters c t (scaledDenominator D' N) = evalParameters c t (denominatorProduct4 D' N) := by
    rw [scaledDenominator, map_mul]
    simp [evalParameters, scaleVariable, hu]
  simp only [scaledBaseCoefficients, Sum.elim_inr]
  rw [e] at hd ⊢
  exact div_self hd

end independenceBaseChange

theorem mem_weight_at_most_of_le31 {p : ℕ} {ι K : Type} [CommRing K] {dep : ι → ℕ} {ω : ι → ℝ} {a b : ℝ} (hab : a ≤ b)
    {Q : CoordPolynomial K dep} (h : Q ∈ weightAtMost p dep K ω a) : Q ∈ weightAtMost p dep K ω b :=
  fun _ hm => le_trans (h hm) hab

theorem polynomial_bound_mono6 {ι : Type} {k k' Q : ℕ} {J : ℝ} {F : MvPolynomial ι ℤ} (hk : k ≤ k') (h : SmallHeight k Q J F) :
    SmallHeight k' Q J F := by
  obtain ⟨h1, h2⟩ := h
  exact ⟨h1.trans hk, h2⟩

theorem le_exp_of_mul_log_max_le {a J Q : ℝ} (hQ : 0 < Q) (h : Q * Real.log (max 1 a) ≤ J) : a ≤ Real.exp (J / Q) := by
  have h1 : Real.log (max 1 a) ≤ J / Q := by rw [le_div_iff₀ hQ]; linarith
  calc a ≤ max 1 a := le_max_right _ _
    _ = Real.exp (Real.log (max 1 a)) := (Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))).symm
    _ ≤ Real.exp (J / Q) := Real.exp_le_exp.2 h1

end coreReductionFromLocalInputs

open coreReductionFromLocalInputs AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.UniformSelection.Core in
theorem core_reduction_of_local_inputs : coreReductionFromLocalInputs := by
  classical
  intro hExistsHom hPrime2 truncatedSupportFiber supportFiberLimit hRepr2 hQuadLower hPAux2 δ n hn
  obtain ⟨combinedOffset, hMemA⟩ := hPrime2 δ n
  refine ⟨δ * (δ + 1) ^ 4 * (combinedOffset + 1), ?_⟩
  intro γ σ ν η ζ φ _ _ _ _ _ _ 𝒜 kappa k hk hDense hAux32
  have hC : ∀ f : Option φ, ∃ (D' : MvPolynomial (γ ⊕ (σ ⊕ ExtendedVariableIndex ν ζ φ δ)) ℤ) (M N : ℕ)
      (b : Fin M → MvPolynomial (γ ⊕ (σ ⊕ ExtendedVariableIndex ν ζ φ δ)) ℤ), LocalCertificate (universalFrameScheme 𝒜 δ f) (combinedOffset * kappa) (k2 combinedOffset kappa k) D' N b :=
    fun f => hExistsHom _ _ _ (universalFrameScheme 𝒜 δ f) _ _ (𝒜.monic.1.map _) fun i => (𝒜.monic.2 _ i).map _
  choose D' M N b' hSmooth using hC
  have hk₂ : 0 < k2 combinedOffset kappa k := Nat.succ_pos _
  have hFEq := fun g : φ => truncatedSupportFiber γ σ ν η ζ φ 𝒜 δ k (combinedOffset * kappa) (k2 combinedOffset kappa k) (M (some g)) (N (some g)) g
    (D' (some g)) (b' (some g)) hk₂ (hSmooth (some g))
  choose hDecomp8 hF using hFEq
  obtain ⟨rowEquiv, hI⟩ := supportFiberLimit γ σ ν η ζ φ 𝒜 δ k (combinedOffset * kappa) (k2 combinedOffset kappa k) (M none) (N none) (D' none) (b' none) hk₂
    (hSmooth none)
  let auxPoly3 : Option (Option φ) → CombinedCoefficientIndex σ φ M → MvPolynomial (γ ⊕ (σ ⊕ ExtendedVariableIndex ν ζ φ δ)) ℤ := fun o =>
    o.elim (scaledBlockCoefficients D' N M b' none) fun o' => o'.elim (scaledBaseCoefficients D' N M) fun g => scaledBlockCoefficients D' N M b' (some g)
  let auxIndex : Option (Option φ) → ExtendedVariableIndex ν ζ φ δ := fun o =>
    o.elim (.inr (.inr (none, .inr (.inr 1)))) fun o' => o'.elim (.inr (.inl ())) fun g => .inr (.inr (some g, .inr (.inr 1)))
  let polynomialCandidates : Option (Option (Option φ) × CombinedCoefficientIndex σ φ M) → MvPolynomial (γ ⊕ (σ ⊕ ExtendedVariableIndex ν ζ φ δ)) ℤ := fun o =>
    o.elim (scaledDenominator D' N) fun w => auxPoly3 w.1 w.2
  choose hCubicLower hS using fun i => hQuadLower γ (σ ⊕ ExtendedVariableIndex ν ζ φ δ) (polynomialCandidates i)
  set k' := 2 * k + 2 * k2 combinedOffset kappa k + 2 + ∑ g, hDecomp8 g + rowEquiv + ∑ i, hCubicLower i with hk'
  have hAlgK : ∀ g, hDecomp8 g ≤ k' := fun g => by
    have := Finset.single_le_sum (f := hDecomp8) (fun _ _ => Nat.zero_le _) (Finset.mem_univ g); omega
  have hSPow : ∀ i, hCubicLower i ≤ k' := fun i => by
    have := Finset.single_le_sum (f := hCubicLower) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i); omega
  obtain ⟨κ, hκ⟩ := hPAux2 σ (ExtendedVariableIndex ν ζ φ δ) (CombinedCoefficientIndex σ φ M) (Option φ) n k' hn (by omega)
  refine ⟨κ, fun m => ?_⟩
  obtain ⟨J₀', Q', hApprox⟩ := hκ m
  choose localJ segmentOutputBounded hS' using fun i => hS i Q'
  refine ⟨J₀' + 2 * k + 2 * Q' * rowEquiv + 1 + ∑ i, localJ i, 2 * Q' * rowEquiv + 1 + ∑ i, segmentOutputBounded i, ?_⟩
  intro J c t entrywiseIn hIndexJ hc hThetaType hProd hD0 hsep hM hMb L _ _ _ ϑ Ps cls w τ hGalois2 hWs hFamilySplits hComparisonStep hbv hPs hProdEq hFilterSpec hyv hValNe
    hTrace4 hScaledEq2
  set BoundedFormData : ℝ := ((2 * Q' * rowEquiv + 1 + ∑ i, segmentOutputBounded i : ℕ) : ℝ) with hProductEq9
  have hJ' := hIndexJ
  push_cast at hJ'
  have hsBound : 0 ≤ ∑ i, (localJ i : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hsAux4 : 0 ≤ ∑ i, (segmentOutputBounded i : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hProdNonneg13 : (0 : ℝ) ≤ Q' * rowEquiv := by positivity
  have hkReal : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hJ1 : 1 ≤ J := by linarith
  have hJNonneg : 0 ≤ J := by linarith
  have hQLower : 1 ≤ BoundedFormData := by rw [hProductEq9]; push_cast; linarith
  have hQPos : 0 < BoundedFormData := by linarith
  have hLogHeight2 : ∀ z : ℤ, 0 ≤ integerLogHeight z := fun z => Real.log_nonneg (le_max_left _ _)
  have hCoeffBound3 : ∀ g, integerLogHeight (c g) ≤ J := fun g => le_trans (le_mul_of_one_le_left (hLogHeight2 _) hQLower) (hc g)
  have hQProp : ∀ i, (segmentOutputBounded i : ℝ) ≤ BoundedFormData := fun i => by
    rw [hProductEq9]
    exact_mod_cast (by have := Finset.single_le_sum (f := segmentOutputBounded) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i); omega)
  have hJSpec12 : ∀ i, (localJ i : ℝ) ≤ J := fun i => by
    have := Finset.single_le_sum (f := fun i => (localJ i : ℝ)) (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ i)
    linarith
  have hSRel : ∀ i g, (segmentOutputBounded i : ℝ) * integerLogHeight (c g) ≤ J := fun i g => (mul_le_mul_of_nonneg_right (hQProp i) (hLogHeight2 _)).trans (hc g)
  have hPAux : SpecializationBounds 𝒜 δ k J c t L ϑ := ⟨⟨hDense, hAux32⟩, ⟨hJ1, hCoeffBound3, hProd⟩, ⟨hThetaType, hD0, hsep⟩, ⟨hGalois2, hWs, hFamilySplits, hComparisonStep⟩, hbv⟩
  have hY := fun g : φ => hF g J c t L ϑ (Ps.filter fun q => cls q = g) w hPAux
    ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun q _ _ => Real.log_natCast_nonneg _).trans
      hProdEq) (fun q hq => by obtain ⟨hq', rfl⟩ := Finset.mem_filter.1 hq; exact hFilterSpec q hq')
  choose HasModel2 hLogHeightEq3 hNeBot3 hValEq19 hInside using hY
  set h := J / BoundedFormData with hh
  have hhNonneg2 : 0 ≤ h := div_nonneg hJNonneg hQPos.le
  obtain ⟨ChainLayerIndex, hAuxDeg, hAuxNonzero, hAuxSpec8, hAuxBound18⟩ := hI J c t L ϑ τ h hPAux hhNonneg2 (fun i => le_exp_of_mul_log_max_le hQPos (hyv i))
    (fun i => le_exp_of_mul_log_max_le hQPos (hValNe i))
  let t' : σ ⊕ ExtendedVariableIndex ν ζ φ δ → ℚ :=
    Sum.elim (fun l => t (.inl l)) (Sum.elim (fun l => t (.inr l)) (Sum.elim (fun _ => 1) fun s => s.1.elim ChainLayerIndex HasModel2 s.2))
  have hOrderOne3 : t' ∘ to_combined_input = t := by funext l; rcases l with l | l <;> rfl
  have hNonvanish7 : ∀ f, evalParameters c t' (D' f) ≠ 0 := fun f => by
    cases f with
    | none => exact (hAuxBound18 t' hOrderOne3 fun _ => rfl).1
    | some g => exact (hInside g t' hOrderOne3 fun _ => rfl).1
  have hu : t' (.inr (.inr (.inl ()))) = 1 := rfl
  have hden : evalParameters c t' (scaledDenominator D' N) ≠ 0 := by
    rw [eval_common_denominator3, hu, one_mul]
    exact Finset.prod_ne_zero_iff.2 fun f _ => pow_ne_zero _ (hNonvanish7 f)
  have hWPos : 0 < 𝒜.W.natDegree := by
    rcases Nat.eq_zero_or_pos 𝒜.W.natDegree with h0 | h0
    · exfalso
      rw [Polynomial.eq_one_of_monic_natDegree_zero 𝒜.monic.1 h0] at hComparisonStep
      simp [evalConstraintExpr] at hComparisonStep
    · exact h0
  have hKLe : (k : ℝ) ≤ k' := by exact_mod_cast (by omega : k ≤ k')
  refine hApprox J t' (evalParameters c X (scaledDenominator D' N)) (fun o w => evalParameters c X (auxPoly3 o w)) auxIndex
    (fun q => if q ∈ Ps then some (cls q) else none) entrywiseIn ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hM ?_ ?_
  · linarith
  · rintro (l | l | ⟨⟩ | ⟨_ | g, v⟩)
    · exact (hProd (.inl l)).trans (mul_le_mul_of_nonneg_right hKLe hJNonneg)
    · exact (hProd (.inr l)).trans (mul_le_mul_of_nonneg_right hKLe hJNonneg)
    · show Height.logHeight₁ (1 : ℚ) ≤ _
      rw [Height.logHeight₁_one]
      positivity
    · exact (hAuxDeg v).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : rowEquiv ≤ k')) hJNonneg)
    · exact (hLogHeightEq3 g v).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hAlgK g) hJNonneg)
  · exact polynomial_bound_mono6 (hSPow none) (hS' none J c (hJSpec12 _) (hSRel _))
  · intro o w'
    exact polynomial_bound_mono6 (hSPow (some (o, w'))) (hS' (some (o, w')) J c (hJSpec12 _) (hSRel _))
  · rw [aeval_eval_parameters]
    exact hden
  · rintro (_ | _ | g)
    · exact hAuxNonzero
    · exact one_ne_zero
    · exact hNeBot3 g
  · intro q w'
    rw [aeval_eval_parameters, aeval_eval_parameters]
    by_cases hq : q ∈ Ps
    · simp only [hq, ↓reduceIte]
      rcases w' with s | l
      · show 0 ≤ padicValRat q (evalParameters c t' (scaledBlockCoefficients D' N M b' (some (cls q)) (.inl s)) / evalParameters c t' (scaledDenominator D' N))
        rw [eval_coordinate_numerator_div D' N M b' c t' hu hNonvanish7]
        split_ifs with hs
        · obtain ⟨g', a⟩ := s
          simp only at hs
          subst hs
          exact (hInside (cls q) t' hOrderOne3 fun _ => rfl).2 q (Finset.mem_filter.2 ⟨hq, rfl⟩) a
        · simp
      · show 0 ≤ padicValRat q (evalParameters c t' 0 / _)
        simp
    · simp only [hq, ↓reduceIte]
      rcases w' with s | l | u
      · show 0 ≤ padicValRat q (evalParameters c t' 0 / _)
        simp
      · show 0 ≤ padicValRat q (evalParameters c t' (scaledBaseCoefficients D' N M (.inr (.inl l))) / _)
        rw [eval_base_numerator_div D' N M c t' hden]
        exact hPs q hq l
      · show 0 ≤ padicValRat q (evalParameters c t' (scaledBaseCoefficients D' N M (.inr (.inr ()))) / _)
        rw [eval_unit_numerator_div D' N M c t' hu hden]
        simp
  · have hDoubleProductLe : 2 * ((Q' : ℝ) * rowEquiv) ≤ BoundedFormData := by rw [hProductEq9]; push_cast; linarith
    have e2 : h * BoundedFormData = J := by rw [hh]; field_simp
    have hQe : (Q' : ℝ) * (rowEquiv * (h + 1)) ≤ J :=         by nlinarith [mul_le_mul_of_nonneg_left hDoubleProductLe hhNonneg2]
    intro w'
    rw [aeval_eval_parameters, aeval_eval_parameters]
    have hbound : |((evalParameters c t' (auxPoly3 none w') / evalParameters c t' (scaledDenominator D' N) : ℚ) : ℝ)| ≤ Real.exp (rowEquiv * (h + 1)) := by
      rcases w' with s | l
      · show |((evalParameters c t' (scaledBlockCoefficients D' N M b' none (.inl   s)) / evalParameters c t' (scaledDenominator D' N) : ℚ) : ℝ)| ≤ _
        rw [eval_coordinate_numerator_div D' N M b' c t' hu hNonvanish7]
        split_ifs with hs
        · obtain ⟨g', a⟩ := s
          simp only at hs
          subst hs
          exact (hAuxBound18 t' hOrderOne3 fun _ => rfl).2          a
        · simp only [Rat.cast_zero, abs_zero]
          positivity
      · show |((evalParameters c t' 0 / _ : ℚ) : ℝ)| ≤ _
        simp only [map_zero, zero_div, Rat.cast_zero,        abs_zero]
        positivity
    have hmax : max 1 |((evalParameters c t' (auxPoly3 none w')      / evalParameters c t' (scaledDenominator D' N) : ℚ) : ℝ)| ≤ Real.exp (rowEquiv * (h + 1)) :=
      max_le (Real.one_le_exp (by positivity)) hbound
    calc (Q' : ℝ) * Real.log (max 1 |((evalParameters c t'          (auxPoly3 none w') / evalParameters c t' (scaledDenominator D' N) : ℚ) : ℝ)|)
        ≤ Q' * (rowEquiv * (h + 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          calc _ ≤ Real.log (Real.exp (rowEquiv * (h +        1))) := Real.log_le_log (by positivity) hmax
            _ = _ := Real.log_exp _
      _ ≤ J := hQe
  · have hfin : ∑ᶠ q : Nat.Primes, (padicValRat q (t' (.inr (auxIndex (some (if q ∈ Ps then some (cls q) else none))))) : ℝ) *
        Real.log (q : ℕ) = ∑ q ∈ Ps, (padicValRat q (HasModel2 (cls q) (.inr (.inr 1))) : ℝ) * Real.log (q : ℕ) := by
      rw [finsum_eq_sum_of_support_subset _ (s := Ps) ?_]
      · refine Finset.sum_congr rfl fun q hq => ?_
        simp only [hq, ↓reduceIte]
        rfl
      · intro q hq
        rw [Function.mem_support] at hq
        by_contra hq'
        apply hq
        simp only [Finset.mem_coe] at hq'
        simp only [hq', ↓reduceIte]
        show (padicValRat q (1 : ℚ) : ℝ) * _ = 0
        simp
    rw [hfin]
    have hPointwise : ∀ q ∈ Ps, (normalizedValue2 (w q) q (𝒜.normalizedBe c t ϑ (cls q)) - 1 -
        if 𝒜.isActive2 (cls q) then ((δ * (δ + 1) ^ 4 * (combinedOffset + 1) : ℕ) : ℝ) * (kappa + 1) else 0) * Real.log (q : ℕ) ≤
        (padicValRat q (HasModel2 (cls q) (.inr (.inr 1))) : ℝ) * Real.log (q : ℕ) := by
      intro q hq
      refine mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg _)
      have h1 := hValEq19 (cls q) q (Finset.mem_filter.2 ⟨hq, rfl⟩)
      refine le_trans ?_ h1
      have : (conditionalDegreeBound δ (𝒜.isActive2 (cls q)) : ℝ) * (((combinedOffset * kappa : ℕ) : ℝ) + 1) ≤
          if 𝒜.isActive2 (cls q) then ((δ * (δ + 1) ^ 4 * (combinedOffset + 1) : ℕ) : ℝ) * (kappa + 1) else 0 := by
        unfold conditionalDegreeBound
        split_ifs
        · push_cast
          have hd : (0 : ℝ) ≤ δ * (δ + 1) ^ 4 := by positivity
          have hc0 : (0 : ℝ) ≤ combinedOffset := Nat.cast_nonneg _
          have hKappaPos : (0 : ℝ) ≤ kappa := Nat.cast_nonneg _
          nlinarith [mul_nonneg hd hc0, mul_nonneg hd hKappaPos]
        · simp
      push_cast at this ⊢
      linarith
    have hsum := Finset.sum_le_sum hPointwise
    have hNormPos11 : 0 < ‖τ (𝒜.normalizedBe c t ϑ 𝒜.inf)‖ := norm_pos_iff.2 ((map_ne_zero τ).2 (hbv _))
    have hYAux3 : 0 < |(ChainLayerIndex (.inr (.inr 1)) : ℝ)| := abs_pos.2 (by exact_mod_cast hAuxNonzero)
    have hlog : Real.log |(ChainLayerIndex (.inr (.inr 1)) : ℝ)| ≤ Real.log 2 + Real.log ‖τ (𝒜.normalizedBe c t ϑ 𝒜.inf)‖ := by
      rw [← Real.log_mul two_ne_zero hNormPos11.ne']
      exact Real.log_le_log hYAux3 hAuxSpec8
    have hLogTwoLtOne : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    have hkPos : (0 : ℝ) < k := by exact_mod_cast hk
    have hkBound6 : 2 * (k : ℝ) ≤ k' := by exact_mod_cast (by omega : 2 * k ≤ k')
    have hJBound3 : 2 * (k : ℝ) ≤ J := by linarith
    have hDivEq2 : J / k' ≤ J / (2 * k) := div_le_div_of_nonneg_left hJNonneg (by positivity) hkBound6
    have hHalf2 : J / (2 * k) = J / k - J / (2 * k) := by field_simp; ring
    have h1 : 1 ≤ J / (2 * k) := by rw [le_div_iff₀ (by positivity)]; linarith
    show J / k' ≤ _ - Real.log |((ChainLayerIndex (.inr (.inr 1)) : ℚ) : ℝ)|
    linarith
  · exact hMb.trans (mul_le_mul_of_nonneg_right hKLe hJNonneg)
  · intro p _ hp hpM
    obtain ⟨Q₀, R, hQNonneg, hQCondition, hR⟩ := hScaledEq2 p (by omega) hpM
    have hprime : ∀ f : Option φ, ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) Ω] [CharP Ω p]
        (x : CoordinateFamily p (σ ⊕ ExtendedVariableIndex ν ζ φ δ) Ω) (r : CoordinateFamily p (Fin (M f)) Ω), (evalParameters c x (D' f)).coeff 0 ≠ 0 →
        (∀ a, evalParameters c x (D' f) ^ N f * r a = evalParameters c x (b' f a)) →
        ∃ R' ∈ weightAtMost p (fun _ : Fin (M f) => n) (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) 1 ((2 * k2 combinedOffset kappa k + 2 : ℕ) : ℝ),
          ev _ _ (fun l => x (.inl l)) Q₀ = (x (auxiliaryVariable f (.inr (.inr 1)))).coeff 0 ^ p ^ (n - 1) * ev _ _ r R' :=
      fun f Ω _ _ _ _ x r hx hr => hMemA γ σ ν η ζ φ 𝒜 kappa k (M f) (N f) f (D' f) (b' f) c p Ω x r Q₀
        (R (f.getD 𝒜.inf)) hn hWPos (fun i => hAux32 _ i) (hSmooth f) hThetaType (hR _).1 (hR _).2.1 (hR _).2.2 hx hr
    have hK1 : ((2 * k2 combinedOffset kappa k + 2 : ℕ) : ℝ) ≤ k' := by exact_mod_cast (by omega : 2 * k2 combinedOffset kappa k + 2 ≤ k')
    have hK2 : (k : ℝ) + 1 ≤ k' := by exact_mod_cast (by omega : k + 1 ≤ k')
    have hRel : ∀ o : Option (Option φ), ∃ R' ∈ weightAtMost p (fun _ : CombinedCoefficientIndex σ φ M => n) (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) 1 (k' : ℝ),
        wittCertificateIdentity p n (evalParameters c X (scaledDenominator D' N)) (fun w => evalParameters c X (auxPoly3 o w)) (auxIndex o) Q₀ R' := by
      rintro (_ | _ | g)
      · obtain ⟨R', h1, h2⟩ := exists_rescaled_witt_certificate D' N M b' c hRepr2 n hn none Q₀ _ (hprime none)
        exact ⟨R', mem_weight_at_most_of_le31 hK1 h1, h2⟩
      · obtain ⟨R', h1, h2⟩ := exists_identity_witt_certificate D' N M c hRepr2 n hn Q₀ k hQCondition
        exact ⟨R', mem_weight_at_most_of_le31 hK2 h1, h2⟩
      · obtain ⟨R', h1, h2⟩ := exists_rescaled_witt_certificate D' N M b' c hRepr2 n hn (some g) Q₀ _ (hprime (some g))
        exact ⟨R', mem_weight_at_most_of_le31 hK1 h1, h2⟩
    choose hQ0Spec hWeightSpec4 using hRel
    exact ⟨Q₀, hQ0Spec, hQNonneg, mem_weight_at_most_of_le31 hKLe hQCondition, hWeightSpec4⟩

end ArithmeticCore.UniformSelection.Loc
