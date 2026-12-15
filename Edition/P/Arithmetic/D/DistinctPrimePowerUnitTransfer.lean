/- Reading edition
Proves that a prime is a unit modulo every power of a distinct prime and applies this to
prime frame data.
-/

import P.Arithmetic.I.InfiniteDepthScalingReductionDependencies
import P.Arithmetic.V.ValueContextPowerAndErrorArithmetic

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.InfiniteDepthScaling
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.E.DegreeCompatible ArithmeticCore.E.IsAdmissibleZeta
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

theorem prime_is_unit_mod_other_prime_pow {P q : Nat.Primes} (h : P ≠ q) (n : ℕ) :
    IsUnit (((q : ℕ) : ZMod ((P : ℕ) ^ n))) := by
  refine (ZMod.isUnit_iff_coprime _ _).2 (Nat.Coprime.pow_right n ((Nat.coprime_primes q.2 P.2).2 ?_))
  exact fun e => h (Subtype.ext e.symm)

theorem frameLemma_holds : FrameLemmaReduction := by
  intro _ hframe A d n ι _ _ K dep τ a
  refine ⟨fun z s t b => ?_, fun U x hU => ?_⟩
  · intro P hP hPowLe23 E hE h hh
    have hF := (hframe ((P : ℕ) ^ n) a.q a.SubmodulesInCoordinateSpan z E (prime_is_unit_mod_other_prime_pow hPowLe23 n)).1 hE
    obtain ⟨κ₁, l, hz⟩ := (K.S.exact P hP).zeta
    have hfix : (fun α => rename2 h (linear_theta_comparison a.q a.SubmodulesInCoordinateSpan z E α)) = linear_theta_comparison a.q a.SubmodulesInCoordinateSpan z E := by
      funext α
      rcases α with ⟨β, _ | _⟩
      · funext ω
        show rename2 h (E (β, false)) ω + ((z (G.SignedDigitExpansion.slot β) : ℤ) : ZMod ((P : ℕ) ^ n)) * rename2 h (E (β, true)) ω =
          E (β, false) ω + ((z (G.SignedDigitExpansion.slot β) : ℤ) : ZMod ((P : ℕ) ^ n)) * E (β, true) ω
        rw [hh, hh]
      · funext ω
        show ((a.q : ℕ) : ZMod ((P : ℕ) ^ n)) ^ a.SubmodulesInCoordinateSpan (G.SignedDigitExpansion.slot β) * rename2 h (E (β, true)) ω =
          ((a.q : ℕ) : ZMod ((P : ℕ) ^ n)) ^ a.SubmodulesInCoordinateSpan (G.SignedDigitExpansion.slot β) * E (β, true) ω
        rw [hh]
    show ((A.res P).act.hom h).app Unit ((K.S.ζ' P (linear_theta_comparison a.q a.SubmodulesInCoordinateSpan z E) (G.wt dep s t)).step b) =
      (K.S.ζ' P (linear_theta_comparison a.q a.SubmodulesInCoordinateSpan z E) (G.wt dep s t)).step b
    rw [← EquivariantModel.actOn_step, ← EquivariantModel.smul_eq_actOn, hz.hEquivariant _ _ h hF, hfix]
  · intro P hP hPowLe23 E hE h hh
    induction x with
    | atom i => exact hU i P hP hPowLe23 E hE h hh
    | sup x y ihx ihy =>
      show ((A.res P).act.hom h).app Unit (x.eval _ ⊔ y.eval _) = x.eval _ ⊔ y.eval _
      rw [SubmoduleModel.Hom.app_sup, ihx, ihy]
    | inf x y ihx ihy =>
      show ((A.res P).act.hom h).app Unit (x.eval _ ⊓ y.eval _) = x.eval _ ⊓ y.eval _
      rw [SubmoduleModel.Hom.app_inf, ihx, ihy]

end ArithmeticCore.E.InfiniteDepthScaling
