/- Reading edition
Uses evaluation at a transcendental element to derive an alternative between a bounded
integer specialization admitting a common zero and a bounded polynomial annihilating the
distinguished coordinate.
-/

module
public import P.Arithmetic.E.EffectiveCommonZeroCertificateStatements
public import P.Vojta.I.IntegerPolynomialBoundProperties

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.HeightGrowth
open MvPolynomial StatementData ArithmeticCore.V.Vojta
open Fintype (card)

namespace CoordinateAlternativeAssembly

def asUnivariateInLastVar {γ : Type} (p : MvPolynomial (γ ⊕ Unit) ℤ) : Polynomial (MvPolynomial γ ℤ) :=
  optionEquivLeft ℤ γ (rename (Sum.elim some fun _ => none) p)

theorem aeval_eq_eval_as_univariate {γ A B : Type} [CommRing A] {_ : Algebra ℤ A} [CommRing B] {_ : Algebra ℤ B} (ψ : A →+* B) (c : γ → A) (t : B)
    (p : MvPolynomial (γ ⊕ Unit) ℤ) :
    aeval (Sum.elim (ψ ∘ c) fun _ => t) p = (((asUnivariateInLastVar p).map (aeval c).toRingHom).map ψ).eval t := by
  suffices h : (aeval (R := ℤ) (Sum.elim (ψ ∘ c) fun _ => t)).toRingHom =
      ((Polynomial.evalRingHom t).comp (Polynomial.mapRingHom ψ)).comp
        ((Polynomial.mapRingHom (aeval c).toRingHom).comp
          ((optionEquivLeft ℤ γ : MvPolynomial (Option γ) ℤ →+* Polynomial (MvPolynomial γ ℤ)).comp
            (rename (R := ℤ) (Sum.elim some fun _ => none)).toRingHom)) from RingHom.congr_fun h p
  apply MvPolynomial.ringHom_ext
  · intro r
    simp
  · rintro (j | u) <;> simp

theorem eq_zero_of_eval_ratfunc_X_eq_zero {F : Type} [Field F] (q : Polynomial F)
    (h : (q.map (algebraMap F (AlgebraicClosure (RatFunc F)))).eval
      (algebraMap (RatFunc F) (AlgebraicClosure (RatFunc F)) RatFunc.X) = 0) : q = 0 := by
  rw [Polynomial.eval_map_algebraMap, Polynomial.aeval_algebraMap_apply, RatFunc.aeval_X_left_eq_algebraMap,
    map_eq_zero_iff _ (algebraMap (RatFunc F) _).injective,
    map_eq_zero_iff _ (IsFractionRing.injective (Polynomial F) (RatFunc F))] at h
  exact h

end CoordinateAlternativeAssembly

open CoordinateAlternativeAssembly in
theorem coordinate_alternative_of_certificate : CoordinateAlternativeAssembly := by
  intro indexType γ ι κ F _ _ _ _ _ M g Y c hcard hY
  classical
  have hCardLe : card ι ≤ M := by
    rw [Fintype.card_option] at hcard
    omega
  have hbounded : ∀ i, Bounded2 g (rename promoteOptionVar (Y i)) := fun i => PolynomialBoundProperties.bounded_rename25 (hY i) _
  obtain ⟨μ, R, hμ, hMuSpec, hR, hVanish⟩ := indexType (γ ⊕ Unit) ι κ (AlgebraicClosure (RatFunc F)) M g
    (fun i => rename promoteOptionVar (Y i))
    (Sum.elim (algebraMap F (AlgebraicClosure (RatFunc F)) ∘ c)
      fun _ => algebraMap (RatFunc F) (AlgebraicClosure (RatFunc F)) RatFunc.X) hCardLe hbounded
  have hMuMapNeZero : (asUnivariateInLastVar μ).map (aeval c).toRingHom ≠ 0 := by
    intro h0
    apply hMuSpec
    rw [aeval_eq_eval_as_univariate, h0]
    simp
  have hRMapZero : ∀ r ∈ R, (asUnivariateInLastVar r).map (aeval c).toRingHom = 0 := by
    intro r hr
    have hr0 := (hR r hr).2
    rw [aeval_eq_eval_as_univariate] at hr0
    exact eq_zero_of_eval_ratfunc_X_eq_zero _ hr0
  have hDegBound : UnivariateCoefficientBound (ArithmeticCore.HeightGrowth.certificateBound M g - 1) (asUnivariateInLastVar μ) :=
    PolynomialBoundProperties.univariate_bound_option_equiv_left (PolynomialBoundProperties.bounded_rename25 hμ _)
  by_cases hS : ArithmeticCore.HeightGrowth.HasCommonZeroAt (fun i => rename promoteOptionVar (Y i))
    (Sum.elim (algebraMap F (AlgebraicClosure (RatFunc F)) ∘ c)
      fun _ => algebraMap (RatFunc F) (AlgebraicClosure (RatFunc F)) RatFunc.X)
  · left
    obtain ⟨t, ht⟩ : ∃ t : Fin (ArithmeticCore.HeightGrowth.certificateBound M g + 1),
        ((asUnivariateInLastVar μ).map (aeval c).toRingHom).eval ((t : ℕ) : F) ≠ 0 := by
      by_contra hno
      simp only [not_exists, not_not] at hno
      refine hMuMapNeZero (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
        (f := fun t : Fin (ArithmeticCore.HeightGrowth.certificateBound M g + 1) => ((t : ℕ) : F))
        (fun a b hab => Fin.ext (Nat.cast_injective hab)) hno ?_)
      rw [Fintype.card_fin]
      have := (Polynomial.natDegree_map_le (f := (aeval c).toRingHom) (p := asUnivariateInLastVar μ)).trans hDegBound.1
      omega
    refine ⟨t, Nat.lt_succ_iff.mp t.2, ?_⟩
    have hCompEq : (algebraMap F (AlgebraicClosure F) ∘ Sum.elim c fun _ : Unit => ((t : ℕ) : F)) =
        Sum.elim (algebraMap F (AlgebraicClosure F) ∘ c) fun _ : Unit => ((t : ℕ) : AlgebraicClosure F) := by
      funext x
      rcases x with j | u <;> simp
    rw [hCompEq]
    refine (hVanish (AlgebraicClosure F) _ ?_ ?_).2 hS
    · rw [aeval_eq_eval_as_univariate, Polynomial.eval_map_algebraMap,
        ← map_natCast (algebraMap F (AlgebraicClosure F)), Polynomial.aeval_algebraMap_apply,
        Polynomial.coe_aeval_eq_eval]
      exact (map_ne_zero _).2 ht
    · intro r hr
      rw [aeval_eq_eval_as_univariate, hRMapZero r hr]
      simp
  · right
    refine ⟨asUnivariateInLastVar μ, hDegBound.1.trans (Nat.sub_le _ _),
      fun k => PolynomialBoundProperties.polynomial_bound_mono (Nat.sub_le _ _) (hDegBound.2 k), hMuMapNeZero, ?_⟩
    intro y hy
    by_contra hNonzero
    apply hS
    refine (hVanish (AlgebraicClosure F) (Sum.elim (algebraMap F (AlgebraicClosure F) ∘ c) fun _ => y none)
      ?_ ?_).1 ⟨y ∘ some, fun i => ?_⟩
    · rw [aeval_eq_eval_as_univariate, Polynomial.eval_map_algebraMap]
      exact hNonzero
    · intro r hr
      rw [aeval_eq_eval_as_univariate, hRMapZero r hr]
      simp
    · have hcomp : (Sum.elim (Sum.elim (algebraMap F (AlgebraicClosure F) ∘ c) fun _ => y none) (y ∘ some) ∘
          promoteOptionVar) = Sum.elim (algebraMap F (AlgebraicClosure F) ∘ c) y := by
        funext x
        rcases x with j | _ | l <;> rfl
      have hyi := hy i
      rw [aeval_rename, hcomp]
      simp only [aeval_def, algebraMap_int_eq] at hyi ⊢
      exact hyi

end ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.HeightGrowth
