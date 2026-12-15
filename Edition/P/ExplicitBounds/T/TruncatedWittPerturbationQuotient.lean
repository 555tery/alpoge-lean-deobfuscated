/- Reading edition
Constructs a quotient killing monomials of weight at least t + 1 and proves that equality
there preserves coefficients of weight at most t.
-/

import P.ExplicitBounds.N.NestedWittPerturbationFiltration
import P.ExplicitBounds.W.WittPerturbationPrinciples

noncomputable section
namespace ArithBounds.ProjectiveEstimates.WittConstructions
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

namespace WittExtension
open WittSubstitution

section Main
variable {γ Φ B : Type} {s : ℕ} (𝓜 : Construction6.FrameSpecialization γ s Φ B)

theorem relation_map {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') {c : γ → S}
    {T : Fin s → S} {Θ : S}
    {v : Φ → S} (h : WittPerturbations.IsFrameSolution 𝓜 c T Θ v) :
    WittPerturbations.IsFrameSolution 𝓜
        (fun g => f (c g)) (fun i => f (T i)) (f Θ) (fun g => f (v g)) := by
  have e1 : ∀ P, evalParamsAndVars
      (fun g => f (c g)) (fun i => f (T i)) P = f (evalParamsAndVars c T P) := fun P => by
    rw [evalParamsAndVars, evalParamsAndVars, coe_eval₂Hom, coe_eval₂Hom, eval₂_comp_left]
    congr 1
    · exact RingHom.ext_int _ _
    · funext x
      cases x <;> rfl
  have e2 : ∀ a, evalAtRoot
      (fun g => f (c g)) (fun i => f (T i)) (f Θ) a = f (evalAtRoot c T Θ a) :=
      fun a => by
    rw [evalAtRoot, evalAtRoot, Polynomial.hom_eval₂]
    congr 1
    exact RingHom.ext e1
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by rw [e1]; exact h1.map f, by rw [e2, h2, map_zero],
      fun g => by rw [e1, e2, ← map_mul, h3]⟩

theorem vanishes_map {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R')
    {I : Ideal (MvPolynomial γ ℤ)}
    {c : γ → R} (h : vanishesOnIdeal I c) : vanishesOnIdeal I
        fun g => f (c g) := fun P hP => by
  have h0 := congrArg f (h P hP)
  rw [map_zero, aeval_def, eval₂_comp_left] at h0
  rw [aeval_def, ← h0]
  congr 1
  exact RingHom.ext_int _ _

end Main

section Trunc
variable (p : ℕ) [Fact p.Prime]

omit [Fact p.Prime] in
theorem ev_wittVariables {K S ι : Type} [CommRing K] [CommRing S] [Algebra K S] {dep : ι → ℕ}
    (Q : CoordPolynomial K dep) :
    ev K dep (wittVariables p dep S) Q = MvPolynomial.map (algebraMap K S) Q := by
  have : ev K dep (wittVariables p dep S) = mapAlgHom (Algebra.ofId K S) := by
    refine algHom_ext fun v => ?_
    rw [ev_X, AdditionPullback.witt_variable_coeff_of_lt (p := p), mapAlgHom_apply, map_X]
  exact DFunLike.congr_fun this Q

theorem ev_map_C {K S ι σ : Type} [CommRing K] [CommRing S] [Algebra K S] {dep : ι → ℕ}
    (z : CoordinateFamily p ι S)
    (Q : CoordPolynomial K dep) : ev K dep (CoordinateFamily.map (C : S →+* MvPolynomial σ S) z) Q = C (ev K dep z Q) :=
  (ev_map_eq (IsScalarTower.toAlgHom K S (MvPolynomial σ S)) z Q).symm

variable (S : Type) [CommRing S] (s n t : ℕ)

def truncationIdeal : Ideal (CoordPolynomial S fun _ : Fin s => n) :=
  Ideal.span ((fun J => monomial J (1 : S)) '' {J | (t : ℝ) + 1 ≤ indexWeight p 1 J})

abbrev TruncatedRing : Type := CoordPolynomial S (fun _ : Fin s => n) ⧸ truncationIdeal p S s n t

def truncatedWittVariables : CoordinateFamily p (Fin s) (TruncatedRing p S s n t) :=
    CoordinateFamily.map (Ideal.Quotient.mk _) (wittVariables p _ S)

def truncatedWittMap : WittVector p S →+* WittVector p (TruncatedRing p S s n t) :=
  WittVector.map (algebraMap S _)

variable {p S s n t}

theorem ev_truncatedWittVariables {K : Type} [CommRing K] [Algebra K S] (Q : CoordPolynomial K fun _ : Fin s => n) :
    ev K _ (truncatedWittVariables p S s n t) Q = Ideal.Quotient.mk _
        (MvPolynomial.map (algebraMap K S) Q) := by
  rw [← ev_wittVariables p]
  exact (ev_map_eq (Ideal.Quotient.mkₐ K (truncationIdeal p S s n t)) (wittVariables p _ S) Q).symm

omit [Fact p.Prime] in
theorem mk_C_eq_algebraMap (x : S) : Ideal.Quotient.mk (truncationIdeal p S s n t) (C x) =
    algebraMap S (TruncatedRing p S s n t) x := rfl

theorem coeff_eq_of_mk_eq {P P' : CoordPolynomial S fun _ : Fin s => n}
    (h : Ideal.Quotient.mk (truncationIdeal p S s n t) P = Ideal.Quotient.mk _ P')
    {J : WittMultiIndex fun _ : Fin s => n}
    (hIndexJ : indexWeight p 1 J ≤ t) : P.coeff J = P'.coeff J := by
  rw [Ideal.Quotient.eq, truncationIdeal, mem_ideal_span_monomial_image] at h
  by_contra hNonzero
  obtain ⟨J', hJ', hle⟩ := h J (by rw [mem_support_iff, coeff_sub]; exact sub_ne_zero.2 hNonzero)
  have : indexWeight p 1 J' ≤ indexWeight p 1 J := by
    rw [← add_tsub_cancel_of_le hle, multiIndexWeight_add]
    exact le_add_of_nonneg_right (indexWeight_nonneg (fun _ => zero_le_one) _)
  have h' : (t : ℝ) + 1 ≤ indexWeight p 1 J' := hJ'
  linarith
end Trunc

section Main
variable {γ Φ B : Type} {s : ℕ} (𝓜 : Construction6.FrameSpecialization γ s Φ B) {p : ℕ} [Fact p.Prime] {S : Type}
    [CommRing S]
  {n t : ℕ}
variable {K : Type} [CommRing K] [Algebra K S] (κ : PeriodBounds.TowerIndex Φ B s)

def perturbedFamily {A : Type} [CommRing A] [Algebra K A]
    (ρ : CoordinateFamily p Φ (CoordPolynomial (CoordPolynomial K fun _ : Φ => n) fun _ : Fin s => n))
    (w : CoordinateFamily p Φ A) (ε : CoordinateFamily p (Fin s) A) : CoordinateFamily p Φ A := fun f =>
  1 + WittVector.map (eval₂Hom (ev K _ w).toRingHom fun x : CoordIndex (fun _ : Fin s => n) =>
      (ε x.1.1).coeff x.1.2) (ρ f)

end Main

end WittExtension

end ArithBounds.ProjectiveEstimates.WittConstructions
