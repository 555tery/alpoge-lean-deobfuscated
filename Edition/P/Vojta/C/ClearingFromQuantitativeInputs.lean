/- Reading edition
Derives the homogeneous clearing statement by extracting the appropriate component from
the quantitative inputs and checking the resulting exact-weight polynomial satisfies the
scaling identity.
-/

module
public import P.Vojta.M.ModelEliminationStatementChain

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.WittConstruction
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
open ArithmeticCore.UniformSelection.SplitGadget (JetCoeffIndex QuantitativeInputs HomogenizationProperty)

theorem clearing_of_quantitative_inputs : ClearingFromInputs := by
  intro hHomogenize p _ K ζ _ _ _ n k R hn hR
  obtain ⟨R', hRPrime, -, hRelBound⟩ := (hHomogenize p K n).2.2.2.2 k R hn hR
  refine ⟨R', hRPrime, ?_⟩
  let u : CoordinateFamily p (Option ζ) (JetCoeffIndex K n (Option ζ)) := wittVariables p (fun _ : Option ζ => n) K
  let Y : CoordinateFamily p ζ (JetCoeffIndex K n (Option ζ)) := fun w => u (some w)
  let x' : CoordinateFamily p (Option ζ) (JetCoeffIndex K n (Option ζ)) := fun o => o.elim 1 Y * u none
  have hxn : x' none = u none := one_mul _
  have hu0 : (u none).coeff 0 = X (⟨(none, 0), hn⟩ : CoordIndex fun _ : Option ζ => n) := by
    simp [u, wittVariables, WittVector.coeff_mk, hn]
    rfl
  have key : ev K _ x' R' = ((u none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ Y R := by
    letI : Algebra K (FractionRing (JetCoeffIndex K n (Option ζ))) :=
      ((algebraMap (JetCoeffIndex K n (Option ζ)) (FractionRing (JetCoeffIndex K n (Option ζ)))).comp
        (algebraMap K (JetCoeffIndex K n (Option ζ)))).toAlgebra
    let φ : JetCoeffIndex K n (Option ζ) →ₐ[K] FractionRing (JetCoeffIndex K n (Option ζ)) :=
      { algebraMap (JetCoeffIndex K n (Option ζ)) (FractionRing (JetCoeffIndex K n (Option ζ))) with commutes' := fun _ => rfl }
    have hφ : Function.Injective φ := fun a b h =>
      IsFractionRing.injective (JetCoeffIndex K n (Option ζ)) (FractionRing (JetCoeffIndex K n (Option ζ))) h
    have e0 :
        (CoordinateFamily.map (φ : JetCoeffIndex K n (Option ζ) →+* FractionRing (JetCoeffIndex K n (Option ζ))) x' none).coeff 0 =
          φ ((u none).coeff 0) := by
      show (WittVector.map (φ : JetCoeffIndex K n (Option ζ) →+* FractionRing (JetCoeffIndex K n (Option ζ))) (x' none)).coeff 0 = _
      rw [WittVector.map_coeff, hxn]
      rfl
    have h0 : (CoordinateFamily.map (φ : JetCoeffIndex K n (Option ζ) →+* FractionRing (JetCoeffIndex K n (Option ζ))) x' none).coeff 0 ≠ 0 := by
      rw [e0, hu0]
      exact fun h => X_ne_zero _ (hφ (h.trans (map_zero φ).symm))
    have hx : ∀ w, CoordinateFamily.map (φ : JetCoeffIndex K n (Option ζ) →+* FractionRing (JetCoeffIndex K n (Option ζ))) x' (some w) =
        CoordinateFamily.map (φ : JetCoeffIndex K n (Option ζ) →+* FractionRing (JetCoeffIndex K n (Option ζ))) x' none *
          CoordinateFamily.map (φ : JetCoeffIndex K n (Option ζ) →+* FractionRing (JetCoeffIndex K n (Option ζ))) Y w := by
      intro w
      show WittVector.map (φ : JetCoeffIndex K n (Option ζ) →+* FractionRing (JetCoeffIndex K n (Option ζ))) (Y w * u none) =
        WittVector.map (φ : JetCoeffIndex K n (Option ζ) →+* FractionRing (JetCoeffIndex K n (Option ζ))) (x' none) *
          WittVector.map (φ : JetCoeffIndex K n (Option ζ) →+* FractionRing (JetCoeffIndex K n (Option ζ))) (Y w)
      rw [hxn, map_mul, mul_comm]
    apply hφ
    rw [ev_map_eq, hRelBound _ _ _ h0 hx, e0, map_mul, map_pow, map_pow, ev_map_eq]
  intro S _ _ x y
  let z : CoordinateFamily p (Option ζ) S := fun o => o.elim x y
  let ψ := ev K (fun _ : Option ζ => n) z
  have hu : ∀ o, WittVector.truncate n (WittVector.map (ψ : JetCoeffIndex K n (Option ζ) →+* S) (u o)) =
      WittVector.truncate n (z o) :=
    fun o => by exact truncate_map_ev_genericWitt (K := K) (S := S) (dep := fun _ : Option ζ => n) z o
  have h1 := congrArg ψ key
  rw [ev_map_eq, map_mul, map_pow, map_pow, ev_map_eq] at h1
  have e1 : ev K _ (CoordinateFamily.map (ψ : JetCoeffIndex K n (Option ζ) →+* S) x') R' =
      ev K _ (fun o : Option ζ => o.elim 1 y * x) R' := by
    refine congrArg (fun f : JetCoeffIndex K n (Option ζ) →ₐ[K] S => f R') (ev_eq_of_truncate_eq fun o => ?_)
    cases o with
    | none =>
      show WittVector.truncate n (WittVector.map (ψ : JetCoeffIndex K n (Option ζ) →+* S) (x' none)) =
        WittVector.truncate n (1 * x)
      rw [hxn, one_mul]
      exact hu none
    | some w =>
      show WittVector.truncate n (WittVector.map (ψ : JetCoeffIndex K n (Option ζ) →+* S) (u (some w) * u none)) =
        WittVector.truncate n (y w * x)
      rw [map_mul, map_mul, map_mul, hu (some w), hu none]
      rfl
  have e2 : ev K _ (CoordinateFamily.map (ψ : JetCoeffIndex K n (Option ζ) →+* S) Y) R = ev K _ y R :=
    congrArg (fun f : JetCoeffIndex K n ζ →ₐ[K] S => f R) (ev_eq_of_truncate_eq fun w => hu (some w))
  have hCoeffZero : ψ ((u none).coeff 0) = x.coeff 0 := by
    rw [hu0]
    exact ev_X z _
  rw [e1, e2, hCoeffZero] at h1
  exact h1

end ArithmeticCore.V.WittConstruction
