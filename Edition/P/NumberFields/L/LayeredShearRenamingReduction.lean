/- Reading edition
Shows a prime is a unit modulo any power of a different prime via coprimality, and uses it
with embedding and component hypotheses to prove the layered shear renaming reduction.
-/

import P.NumberFields.P.ProofStepStatementRegistry
import P.NumberFields.A.AdmissibleValueContextInequalities
import P.Arithmetic.W.WittCoordinateLawAssembly
import P.Arithmetic.I.IndependentApproximationAndNearFixedness

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.E
open ArithmeticCore.E.InfiniteDepthScaling (map_mem2)
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

namespace RenamedShearBound

theorem is_unit_prime_cast_zmod_prime_pow {q P : Nat.Primes} (h : P ≠ q) (k : ℕ) :
    IsUnit (((q : ℕ) : ZMod ((P : ℕ) ^ k))) := by
  have hQNeP : (q : ℕ) ≠ (P : ℕ) := fun e => h (Subtype.ext e.symm)
  have hc : Nat.Coprime (q : ℕ) ((P : ℕ) ^ k) :=
    Nat.Coprime.pow_right k ((Nat.coprime_primes q.2 P.2).2 hQNeP)
  rw [← ZMod.coe_unitOfCoprime _ hc]
  exact Units.isUnit _

end RenamedShearBound

theorem layered_shear_renaming_reduction : chainShearConsequence := by
  intro hMost hInitApp hInput hMainApp A n ι _ _ K dep τ hN hS R q m g hoff
  obtain ⟨hEmbedding, -, -, -, hComponentSpec, -, -, -, -, -, -, -, -, -, -, -, -, scaleBound, hComponent,
    -, -, -, -, offsetBound3, -, hLowerBound35, -⟩ := witt_coordinate_laws
  have hAux : HasBoundedFibers.IndependentApproximation := HasBoundedFibers.isWindowWeight.PrimePowerApproximation.exists_indep_modular_approximation witt_coordinate_laws
  have hInit := hInitApp K dep τ hN hS
  have sl := hInput K dep τ hN hS
  have hπ : 0 < K.π := hN.piBound2.1
  let e₀ : IsPlaneNorm dep × K.C ↪ LayeredIndex K dep × K.C :=
    Function.Embedding.inr.prodMap (Function.Embedding.refl _)
  have hZero : JointLawApproximation (R.Z ∘ e₀) (K.flipFirstBlock (budget K dep ∘ Sum.inr)) 0 :=
    hEmbedding R.Z (K.flipFirstBlock (budget K dep)) 0 R.hCoordFamily e₀
  have hApp := ((hMainApp K hN).2 (R.Z ∘ e₀) (budget K dep ∘ Sum.inr) hZero hInit.card.2.2).1
    (fun α => (hInit.size (.inr α)).2) 1 le_rfl
  let u : ℤ := ((q : ℕ) : ℤ) ^ m
  let L : IsPlaneNorm dep × K.C → IntegerObservable := fun β ω => map_mem2 (mapFirstCoordinate (chainPowerSum K dep τ u)) R.Z (base_proof K dep τ β.1, β.2) ω
  have hEst : IsAdapted L (renameFamily2 g R.F) (K.π / 4) :=
    offsetBound3 _ _ _ (hComponentSpec _ _ _ hoff fun (β : IsPlaneNorm dep × K.C) v => v (base_proof K dep τ β.1, β.2))
  change K.S.ForMostGoodPrimes 1 _
  refine (hMost K.S).mono ((hMost K.S).ne q) le_rfl fun P hP hPMost => ?_
  obtain ⟨E₀, hEZero⟩ := hApp P hP
  obtain ⟨E, hE, hind⟩ :=
    hAux _ (R.Z ∘ e₀) R.I R.I' E₀ _ (fun α => R.hFinrankEq7 α.1 α.2) R.hDisjoint7 hEZero
  have hq : IsUnit (((q : ℕ) : ZMod ((P.1 : ℕ) ^ n))) :=
    RenamedShearBound.is_unit_prime_cast_zmod_prime_pow hPMost n
  let U : (ZMod ((P.1 : ℕ) ^ n))ˣ := hq.unit ^ m
  let fs : SignedDigitExpansion dep → (DigitLayerIndex K dep → ℤ) → ℤ := fun β => (sl.integralCoeffs u β).choose
  let Y : PrimeCoordinates.Locality.localConfig R.I → K.C → DigitLayerIndex K dep → ℤ :=
    fun c I x => R.Z (.inl x, I) (extend2 R.I c)
  let w : IsPlaneNorm dep × K.C → (ZMod ((P.1 : ℕ) ^ n))ˣ := fun α =>
    if α.1.2 then 1 else U ^ slotExponent K τ (G.SignedDigitExpansion.slot α.1.1)
  let s : PrimeCoordinates.Locality.localConfig R.I → IsPlaneNorm dep × K.C → ZMod ((P.1 : ℕ) ^ n) := fun c α =>
    if α.1.2 then 0 else ((fs α.1.1 (Y c α.2) : ℤ) : ZMod ((P.1 : ℕ) ^ n))
  let e : PrimeCoordinates.Locality.localConfig R.I →
      (IsPlaneNorm dep × K.C → ZMod ((P.1 : ℕ) ^ n)) ≃ (IsPlaneNorm dep × K.C → ZMod ((P.1 : ℕ) ^ n)) :=
    fun c => Equiv.piCongrRight fun α => (Units.mulLeft (w α)).trans (Equiv.addLeft (s c α))
  have he : ∀ c x α, e c x α = s c α + (w α : ZMod ((P.1 : ℕ) ^ n)) * x α := fun _ _ _ => rfl
  obtain ⟨hU, hI⟩ := PrimeCoordinates.Indep.shearMatrix hE.1 hind e
  let E₁ : IsPlaneNorm dep × K.C → SampleDomain → ZMod ((P.1 : ℕ) ^ n) := fun α ω =>
    e (PrimeCoordinates.restrictTo R.I ω) (fun α => E α ω) α
  have key : ∀ ω, (∀ α, E α ω = ((R.Z (e₀ α) ω : ℤ) : ZMod ((P.1 : ℕ) ^ n))) → ∀ β,
      E₁ β ω = ((L β ω : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
    intro ω h β
    obtain ⟨⟨β, b⟩, I⟩ := β
    cases b
    · have hl := (sl.integralCoeffs u β).choose_spec (fun α => R.Z (α, I) ω)
      have hY : Y (PrimeCoordinates.restrictTo R.I ω) I = (fun α => R.Z (α, I) ω) ∘ Sum.inl :=
        funext fun x => PrimeCoordinates.Locality.apply_extend_restrict (R.hBasis16 x I) ω
      have hw : ((w ((β, false), I) : (ZMod ((P.1 : ℕ) ^ n))ˣ) : ZMod ((P.1 : ℕ) ^ n)) =
          ((u ^ slotExponent K τ (G.SignedDigitExpansion.slot β) : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
        simp only [w, U, u, Bool.false_eq_true, ite_false, Units.val_pow_eq_pow_val,
          IsUnit.unit_spec]
        push_cast
        ring
      have hs : s (PrimeCoordinates.restrictTo R.I ω) ((β, false), I) =
          ((fs β ((fun α => R.Z (α, I) ω) ∘ Sum.inl) : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
        simp only [s, Bool.false_eq_true, ite_false, hY]
      calc E₁ ((β, false), I) ω = s (PrimeCoordinates.restrictTo R.I ω) ((β, false), I) +
            (w ((β, false), I) : ZMod ((P.1 : ℕ) ^ n)) * E ((β, false), I) ω := he _ _ _
        _ = ((fs β ((fun α => R.Z (α, I) ω) ∘ Sum.inl) : ℤ) : ZMod ((P.1 : ℕ) ^ n)) +
            ((u ^ slotExponent K τ (G.SignedDigitExpansion.slot β) : ℤ) : ZMod ((P.1 : ℕ) ^ n)) *
              ((R.Z (Sum.inr (β, false), I) ω : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
          rw [hs, hw, h ((β, false), I)]
          rfl
        _ = ((L ((β, false), I) ω : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
          change _ = ((chainPowerSum K dep τ u (fun α => R.Z (α, I) ω) (base_proof K dep τ (β, false)) : ℤ) :
            ZMod ((P.1 : ℕ) ^ n))
          rw [hl]
          push_cast
          rfl
    · calc E₁ ((β, true), I) ω = s (PrimeCoordinates.restrictTo R.I ω) ((β, true), I) +
            (w ((β, true), I) : ZMod ((P.1 : ℕ) ^ n)) * E ((β, true), I) ω := he _ _ _
        _ = ((R.Z (Sum.inr (β, true), I) ω : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
          simp only [s, w, ite_true, Units.val_one, one_mul, zero_add, h ((β, true), I)]
          rfl
        _ = _ := rfl
  have hEOneBound : ModApprox ((P.1 : ℕ) ^ n) L E₁ ((1 : ℕ) * K.π) := by
    refine ⟨hU, le_trans ?_ hE.2⟩
    refine MeasureTheory.measureReal_mono (fun ω hω => ?_)
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra hc
    push Not at hc
    obtain ⟨α, hα⟩ := hω
    exact hα (key ω hc α)
  have hEOneBoundF : ModApprox ((P.1 : ℕ) ^ n) (renameFamily2 g R.F) E₁ ((1 : ℕ) * K.π + K.π / 4) :=
    scaleBound _ _ _ E₁ _ (K.π / 4) hEOneBound hEst
  have hloc : ∀ β, Loc (renameFamily2 g R.F β) := fun β => (R.hCoordFamily.1 (base_proof K dep τ β.1, β.2)).rename2 g
  have hInverseComponent := hComponent _ (renameFamily2 g R.F) E₁ _ hEOneBoundF hloc g⁻¹
  have hRenameInv : renameFamily2 g⁻¹ (renameFamily2 g R.F) = R.F := by
    funext β
    change rename2 (g⁻¹ * g) (R.F β) = R.F β
    rw [inv_mul_cancel]
    rfl
  rw [hRenameInv] at hInverseComponent
  refine ⟨fun α => rename2 g⁻¹ (E₁ α), hLowerBound35 _ _ _ _ _ hInverseComponent (by push_cast; linarith), ?_⟩
  have hfix : (fun ω α => rename2 g ((fun α => rename2 g⁻¹ (E₁ α)) α) ω) = fun ω α => E₁ α ω := by
    funext ω α
    change rename2 (g * g⁻¹) (E₁ α) ω = E₁ α ω
    rw [mul_inv_cancel]
    rfl
  rw [hfix]
  exact hI

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
