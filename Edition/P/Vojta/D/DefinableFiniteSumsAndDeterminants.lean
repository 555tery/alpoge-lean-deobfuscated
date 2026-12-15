/- Reading edition
Proves that definable complex quantities are closed under bounded finite sums and
products, determinants of bounded size matrices, and that linear independence of definable
vector families is definable.
-/

import P.Vojta.D.DefinableComplexValueArithmetic
noncomputable section
namespace ArithmeticCore.Vojta.DefinableAlgebraOps
open ArithmeticCore.Vojta MvPolynomial
open scoped Classical

def finsetOfFinite {α : Type} (h : Finite α) : Finset α := @Finset.univ _ (@Fintype.ofFinite _ h)

variable (holdsAtLocal : V.Vojta.PolynomialBoundProperties) (D : DefinableLogic) {Γ : GaussianRayAgreement}
include holdsAtLocal D

theorem definable_finset_sum {K : Γ.P → Type} (s : ∀ π, Finset (K π)) (hs : ShiftChainCondition fun π => (s π).card)
    {φ : ∀ π, Γ.X π → K π → ℂ} (h : IsDefinableFamily Γ K φ) : IsDefinableValue Γ fun π x => ∑ k ∈ s π, φ π x k :=
  (definableValue_aeval holdsAtLocal D (fun π => ∑ k ∈ s π, X k) (shiftChain_size_of_bounded (g := fun π =>
      1 + (s π).card) ((ShiftChainCondition.const 1).add hs)
    fun π => bounded_finset_sum9 holdsAtLocal _ _ fun k _ => bounded_X7 holdsAtLocal k) h).congr fun _ _ => by simp

theorem definable_finset_prod {K : Γ.P → Type} (s : ∀ π, Finset (K π)) (hs : ShiftChainCondition fun π => (s π).card)
    {φ : ∀ π, Γ.X π → K π → ℂ} (h : IsDefinableFamily Γ K φ) : IsDefinableValue Γ fun π x => ∏ k ∈ s π, φ π x k :=
  (definableValue_aeval holdsAtLocal D (fun π => ∏ k ∈ s π, X k) (shiftChain_size_of_bounded (g := fun π =>
      (s π).card * 1) (hs.mul (.const 1))
    fun π => bounded_finset_prod2 holdsAtLocal _ _ fun k _ => bounded_X7 holdsAtLocal k) h).congr fun _ _ => by simp

theorem definable_sum_of_pullback {J : Γ.P → Type} {s : ∀ π, Finset (J π)} {φ : ∀ π, Γ.X π → J π →
    ℂ} (hs : ShiftChainCondition fun π => (s π).card)
    (h : ∀ (Γ' : GaussianRayAgreement) (ρ : Hom Γ' Γ) (j : ∀ π, J (ρ.par π)), (∀ π, j π ∈ s (ρ.par π)) →
      IsDefinableValue Γ' fun π x => φ (ρ.par π) (ρ.pt x) (j π)) : IsDefinableValue Γ fun π x => ∑ j ∈ s π, φ π x j :=
  (definable_finset_sum holdsAtLocal D (K := fun π => s π) (fun _ => Finset.univ) (hs.of_le2 fun _ => by simp)
    (φ := fun π x k => φ π x k.1) (IsDefinableFamily.intro fun Γ' ρ k => h Γ' ρ (fun π => (k π).1) fun π => (k π).2)).congr
    fun π x => (Finset.sum_coe_sort (s π) (φ π x)).symm

theorem definable_prod_of_pullback {J : Γ.P → Type} {s : ∀ π, Finset (J π)} {φ : ∀ π, Γ.X π → J π →
    ℂ} (hs : ShiftChainCondition fun π => (s π).card)
    (h : ∀ (Γ' : GaussianRayAgreement) (ρ : Hom Γ' Γ) (j : ∀ π, J (ρ.par π)), (∀ π, j π ∈ s (ρ.par π)) →
      IsDefinableValue Γ' fun π x => φ (ρ.par π) (ρ.pt x) (j π)) : IsDefinableValue Γ fun π x => ∏ j ∈ s π, φ π x j :=
  (definable_finset_prod holdsAtLocal D (K := fun π => s π) (fun _ => Finset.univ) (hs.of_le2 fun _ => by simp)
    (φ := fun π x k => φ π x k.1) (IsDefinableFamily.intro fun Γ' ρ k => h Γ' ρ (fun π => (k π).1) fun π => (k π).2)).congr
    fun π x => (Finset.prod_coe_sort (s π) (φ π x)).symm

theorem definable_det {n : Γ.P → ℕ} {M : ∀ π, Γ.X π → Matrix (Fin (n π)) (Fin (n π)) ℂ} (hn : ShiftChainCondition n)
    (h : IsDefinableFamily Γ (fun π => Fin (n π) × Fin (n π)) fun π x j => M π x j.1 j.2) : IsDefinableValue Γ fun π x => (M π x).det :=
  (definableValue_aeval holdsAtLocal D (fun π => (Matrix.of fun i j => (X (i, j) : MvPolynomial (Fin (n π) × Fin (n π)) ℤ)).det)
    (shiftChain_size_of_bounded (g := fun π => n π * (1 + n π)) (hn.mul ((ShiftChainCondition.const 1).add hn)) fun π => by
      simpa using bounded_det7 holdsAtLocal (Matrix.of fun i j => (X (i, j) : MvPolynomial (Fin (n π) × Fin (n π)) ℤ))
        fun i j => by simpa using bounded_X7 holdsAtLocal (i, j)) h).congr fun π x => by
    rw [AlgHom.map_det]
    congr 1
    ext i j
    simp

theorem definable_sum_univ_of_few {K : Γ.P → Type} (hK : IsAdmissible8 K) {φ : ∀ π, Γ.X π → K π → ℂ} (h : IsDefinableFamily Γ K φ) :
    IsDefinableValue Γ fun π x => ∑ k ∈ finsetOfFinite (hK.1 π), φ π x k :=
  definable_finset_sum holdsAtLocal D _ (hK.2.of_le2 fun π => by
    letI := hK.1 π
    letI : Fintype (K π) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card]
    exact le_of_eq Finset.card_univ) h

theorem definable_linearIndependent {I J : Γ.P → Type} {a : ∀ π, Γ.X π → I π → J π → ℂ} (hI : IsAdmissible8 I) (hIndexJ : IsAdmissible8 J)
    (ha : IsDefinableFamily Γ (fun π => I π × J π) fun π x j => a π x j.1 j.2) :
    UniformlyDefinable Γ fun π x => LinearIndependent ℂ (a π x) := by
  refine (D.existsFunction (W := I)
    (R := fun π x g => (∀ j, ∑ i ∈ finsetOfFinite (hI.1 π), g i * a π x i j = 0) → ∀ i, g i = 0)
    fun Γ' ρ c hc => D.imp (D.forallIndex (hIndexJ.comp ρ.components2) fun Γ'' ρ' j =>
      definable_eq_values D (definable_sum_univ_of_few holdsAtLocal D (hI.comp (ρ'.trans ρ).components2)
          (IsDefinableFamily.intro fun nextStage rhoNext i =>
        definableValue_mul holdsAtLocal D (hc.pullback4 (rhoNext.trans ρ') i) (ha.pullback4
            ((rhoNext.trans ρ').trans ρ) fun π => (i π, j (rhoNext.par π)))))
        (definableValue_zero holdsAtLocal D))
      (D.forallIndex (hI.comp ρ.components2) fun Γ'' ρ' i => definable_eq_values D (hc.pullback4 ρ' i)
          (definableValue_zero holdsAtLocal D))).congr fun π x => ?_
  letI := hI.1 π
  letI : Fintype (I π) := Fintype.ofFinite _
  rw [Fintype.linearIndependent_iff]
  refine forall_congr' fun g => imp_congr ?_ Iff.rfl
  simp only [funext_iff, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  rfl

end ArithmeticCore.Vojta.DefinableAlgebraOps
