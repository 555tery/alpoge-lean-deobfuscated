/- Reading edition
Shows that a prime is invertible modulo every power of a distinct prime and applies this
fact under the layered transfer hypotheses.
-/

import P.Arithmetic.I.InfiniteDepthScalingReductionDependencies
import P.Arithmetic.V.ValueContextPowerAndErrorArithmetic

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.InfiniteDepthScaling
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.E ArithmeticCore.E.DegreeCompatible ArithmeticCore.E.IsAdmissibleZeta
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

theorem isUnit_prime_cast_zmod_prime_pow {q P : Nat.Primes} (h : P ≠ q) (k : ℕ) :
    IsUnit (((q : ℕ) : ZMod ((P : ℕ) ^ k))) := by
  have hQNeP : (q : ℕ) ≠ (P : ℕ) := fun e => h (Subtype.ext e.symm)
  have hc : Nat.Coprime (q : ℕ) ((P : ℕ) ^ k) :=
    Nat.Coprime.pow_right k ((Nat.coprime_primes q.2 P.2).2 hQNeP)
  rw [← ZMod.coe_unitOfCoprime _ hc]
  exact Units.isUnit _

theorem offDiagonal_holds : OffDiagonalReduction := by
  intro hDepthScaling hInitApp hInput hProductLeSaturated A d n ι _ _ K dep τ hN hS R q m g hoff
  obtain ⟨hEmbedding, -, -, -, hComponentSpec, -, -, -, -, -, -, -, -, -, -, -, -, hScaleBound, hComponent, -, -, -, -,
    offsetBound3, -, hTransport11, -⟩ := hDepthScaling.var
  obtain ⟨-, -, -, -, -, -, hScalingAux, -⟩ := hDepthScaling.patchState
  have hInit := hInitApp K dep τ hN hS
  have sl := hInput K dep τ hN hS
  have hπ : 0 < K.π := hN.piBound2.1
  have hRightZero : JointLawApproximation (R.Z ∘ Sum.inr) (budget K dep ∘ Sum.inr) 0 :=
    hEmbedding R.Z (budget K dep) 0 R.hCoordFamily Function.Embedding.inr
  obtain ⟨B, hB, hOutsideB⟩ := (hProductLeSaturated K hN (R.Z ∘ Sum.inr) (R.Z ∘ Sum.inr) (budget K dep ∘ Sum.inr) 1 hRightZero
    (fun α => (hInit.size (.inr α)).2) hInit.card.2.2).1
  have hRenamedComparison : IsAdapted (fun β ω => map_mem2 (chainPowerSum K dep τ (((q : ℕ) : ℤ) ^ m)) R.Z (base_proof K dep τ β) ω) (renameFamily2 g R.F)
      (K.π / 4) :=
    offsetBound3 _ _ _ (hComponentSpec _ _ _ hoff fun β v => v (base_proof K dep τ β))
  refine ⟨insert q B, ?_, fun P hP hPNotMemInsert => ?_⟩
  · have h1 : ((insert q B).card : ℝ) ≤ B.card + 1 := by exact_mod_cast Finset.card_insert_le q B
    linarith
  have hPNeQ : P ≠ q := fun e => hPNotMemInsert (e ▸ Finset.mem_insert_self q B)
  have hPNotMemB : P ∉ B := fun h => hPNotMemInsert (Finset.mem_insert_of_mem h)
  obtain ⟨E₀, hInitialESpec⟩ := hOutsideB P hP hPNotMemB
  obtain ⟨E, hE, hind⟩ := hScalingAux _ (R.Z ∘ Sum.inr) R.I R.I' E₀ K.π (fun α => R.hFinrankEq7 α) R.hDisjoint7 hInitialESpec
  have hq : IsUnit (((q : ℕ) : ZMod ((P : ℕ) ^ n))) := isUnit_prime_cast_zmod_prime_pow hPNeQ n
  let U : (ZMod ((P : ℕ) ^ n))ˣ := hq.unit ^ m
  let fs : SignedDigitExpansion dep → (DigitLayerIndex K dep → ℤ) → ℤ := fun β => (sl.hExistsCoeff4 (((q : ℕ) : ℤ) ^ m) β).choose
  let Y : PrimeCoordinates.Locality.localConfig R.I → DigitLayerIndex K dep → ℤ := fun c x => R.Z (.inl x) (extend2 R.I c)
  let w : IsPlaneNorm dep → (ZMod ((P : ℕ) ^ n))ˣ := fun α => if α.2 then 1 else U ^ slotExponent K τ (G.SignedDigitExpansion.slot α.1)
  let s : PrimeCoordinates.Locality.localConfig R.I → IsPlaneNorm dep → ZMod ((P : ℕ) ^ n) := fun c α =>
    if α.2 then 0 else ((fs α.1 (Y c) : ℤ) : ZMod ((P : ℕ) ^ n))
  let e : PrimeCoordinates.Locality.localConfig R.I → (IsPlaneNorm dep → ZMod ((P : ℕ) ^ n)) ≃ (IsPlaneNorm dep → ZMod ((P : ℕ) ^ n)) :=
    fun c => Equiv.piCongrRight fun α => (Units.mulLeft (w α)).trans (Equiv.addLeft (s c α))
  have he : ∀ c x α, e c x α = s c α + (w α : ZMod ((P : ℕ) ^ n)) * x α := fun _ _ _ => rfl
  obtain ⟨hU, hI⟩ := PrimeCoordinates.Indep.shearMatrix hE.1 hind e
  let E₁ : IsPlaneNorm dep → SampleDomain → ZMod ((P : ℕ) ^ n) := fun α ω => e (PrimeCoordinates.restrictTo R.I ω) (fun α => E α ω) α
  have key : ∀ ω, (∀ α, E α ω = ((R.Z (Sum.inr α) ω : ℤ) : ZMod ((P : ℕ) ^ n))) → ∀ β,
      E₁ β ω = ((map_mem2 (chainPowerSum K dep τ (((q : ℕ) : ℤ) ^ m)) R.Z (base_proof K dep τ β) ω : ℤ) : ZMod ((P : ℕ) ^ n)) := by
    intro ω h β
    obtain ⟨β, b⟩ := β
    cases b
    · have hl := (sl.hExistsCoeff4 (((q : ℕ) : ℤ) ^ m) β).choose_spec (fun α => R.Z α ω)
      have hY : Y (PrimeCoordinates.restrictTo R.I ω) = (fun α => R.Z α ω) ∘ Sum.inl :=
        funext fun x => PrimeCoordinates.Locality.apply_extend_restrict (R.hBasis16 x) ω
      have hw : ((w (β, false) : (ZMod ((P : ℕ) ^ n))ˣ) : ZMod ((P : ℕ) ^ n)) =
          (((((q : ℕ) : ℤ) ^ m) ^ slotExponent K τ (G.SignedDigitExpansion.slot β) : ℤ) : ZMod ((P : ℕ) ^ n)) := by
        simp only [w, U, Bool.false_eq_true, if_false, Units.val_pow_eq_pow_val, IsUnit.unit_spec]
        push_cast
        ring
      have hs : s (PrimeCoordinates.restrictTo R.I ω) (β, false) =
          ((fs β ((fun α => R.Z α ω) ∘ Sum.inl) : ℤ) : ZMod ((P : ℕ) ^ n)) := by
        simp only [s, Bool.false_eq_true, if_false, hY]
      calc E₁ (β, false) ω = s (PrimeCoordinates.restrictTo R.I ω) (β, false) +
            (w (β, false) : ZMod ((P : ℕ) ^ n)) * E (β, false) ω := he _ _ _
        _ = ((fs β ((fun α => R.Z α ω) ∘ Sum.inl) : ℤ) : ZMod ((P : ℕ) ^ n)) +
            (((((q : ℕ) : ℤ) ^ m) ^ slotExponent K τ (G.SignedDigitExpansion.slot β) : ℤ) : ZMod ((P : ℕ) ^ n)) *
              ((R.Z (Sum.inr (β, false)) ω : ℤ) : ZMod ((P : ℕ) ^ n)) := by
          rw [hs, hw, h (β, false)]
        _ = ((map_mem2 (chainPowerSum K dep τ (((q : ℕ) : ℤ) ^ m)) R.Z (base_proof K dep τ (β, false)) ω : ℤ) :
              ZMod ((P : ℕ) ^ n)) := by
          show _ = ((chainPowerSum K dep τ (((q : ℕ) : ℤ) ^ m) (fun α => R.Z α ω) (base_proof K dep τ (β, false)) : ℤ) :
            ZMod ((P : ℕ) ^ n))
          rw [hl]
          push_cast
          rfl
    · calc E₁ (β, true) ω = s (PrimeCoordinates.restrictTo R.I ω) (β, true) +
            (w (β, true) : ZMod ((P : ℕ) ^ n)) * E (β, true) ω := he _ _ _
        _ = ((R.Z (Sum.inr (β, true)) ω : ℤ) : ZMod ((P : ℕ) ^ n)) := by
          simp only [s, w, if_true, Units.val_one, one_mul, zero_add, h (β, true)]
        _ = _ := rfl
  have hMappedBound : ModApprox ((P : ℕ) ^ n) (fun β ω => map_mem2 (chainPowerSum K dep τ (((q : ℕ) : ℤ) ^ m)) R.Z (base_proof K dep τ β) ω)
      E₁ K.π := by
    refine ⟨hU, le_trans ?_ hE.2⟩
    refine MeasureTheory.measureReal_mono (fun ω hω => ?_)
    simp only [Set.mem_setOf_eq] at hω ⊢
    by_contra hc
    push_neg at hc
    obtain ⟨α, hα⟩ := hω
    exact hα (key ω hc α)
  have hRenamedBound : ModApprox ((P : ℕ) ^ n) (renameFamily2 g R.F) E₁ (K.π + K.π / 4) := hScaleBound _ _ _ E₁ K.π (K.π / 4) hMappedBound hRenamedComparison
  have hloc : ∀ β, Loc (renameFamily2 g R.F β) := fun β => (R.hCoordFamily.1 (base_proof K dep τ β)).rename2 g
  have hInverseComponent := hComponent _ (renameFamily2 g R.F) E₁ _ hRenamedBound hloc g⁻¹
  have hRenameInv : renameFamily2 g⁻¹ (renameFamily2 g R.F) = R.F := by
    funext β
    show rename2 (g⁻¹ * g) (R.F β) = R.F β
    rw [inv_mul_cancel]
    rfl
  rw [hRenameInv] at hInverseComponent
  refine ⟨fun α => rename2 g⁻¹ (E₁ α), hTransport11 _ _ _ _ _ hInverseComponent (by linarith), ?_⟩
  have hfix : (fun ω α => rename2 g⁻¹⁻¹ (rename2 g⁻¹ (E₁ α)) ω) = fun ω α => E₁ α ω := by
    funext ω α
    show rename2 (g⁻¹⁻¹ * g⁻¹) (E₁ α) ω = E₁ α ω
    rw [inv_mul_cancel]
    rfl
  rw [hfix]
  exact hI

end ArithmeticCore.E.InfiniteDepthScaling
