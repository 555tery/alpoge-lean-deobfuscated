/- Reading edition
Shows that a transcendence basis ξ makes K formally étale over the polynomial ring, giving
Kähler differentials dξᵢ as a basis and dual derivations that expand every derivation and
differential.
-/

import P.Hyperbolicity.P.ProjectiveHyperbolicityAndValuativeForms

namespace ArithmeticCore.Hyperbolic2

variable {k K : Type} [Field k] [CharZero k] [Field K] [Algebra k K] {n : ℕ}

namespace TranscendenceDerivations

open KaehlerDifferential

noncomputable abbrev aevalAlgebra (ξ : Fin n → K) : Algebra (MvPolynomial (Fin n) k) K :=
  (MvPolynomial.aeval ξ).toRingHom.toAlgebra

theorem formally_etale_of_transcendence_basis {ξ : Fin n → K} (hξ : IsTranscendenceBasis k ξ) :
    let := aevalAlgebra (k := k) ξ
    Algebra.FormallyEtale (MvPolynomial (Fin n) k) K := by
  let := aevalAlgebra (k := k) ξ
  set A := MvPolynomial (Fin n) k
  set F := FractionRing A
  have hinj : Function.Injective (algebraMap A K) :=
    algebraicIndependent_iff_injective_aeval.1 hξ.1
  let : Algebra F K := (IsFractionRing.lift hinj).toAlgebra
  have : IsScalarTower A F K :=
    .of_algebraMap_eq fun a => (IsFractionRing.lift_algebraMap hinj a).symm
  have : Algebra.FormallyEtale A F := .of_isLocalization (nonZeroDivisors A)
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have : IsScalarTower k A K := .of_algebraMap_eq fun c => (MvPolynomial.aeval_C ξ c).symm
  have : IsScalarTower k F K := .of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply k A F, ← IsScalarTower.algebraMap_apply A F K,
      ← IsScalarTower.algebraMap_apply k A K]
  have : Algebra.IsAlgebraic F K := hξ.isAlgebraic_iff.2 fun i => by
    have : ξ i = algebraMap F K (algebraMap A F (MvPolynomial.X i)) := by
      rw [← IsScalarTower.algebraMap_apply A F K]; exact (MvPolynomial.aeval_X ξ i).symm
    rw [this]; exact isAlgebraic_algebraMap _
  have : Algebra.FormallyEtale F K := .of_isSeparable F K
  exact .comp A F K

end TranscendenceDerivations

open TranscendenceDerivations

theorem exists_kaehler_differential_basis {ξ : Fin n → K} (hξ : IsTranscendenceBasis k ξ) :
    ∃ b : Module.Basis (Fin n) K (Ω[K⁄k]), ∀ i, b i = KaehlerDifferential.D k K (ξ i) := by
  let := aevalAlgebra (k := k) ξ
  have : IsScalarTower k (MvPolynomial (Fin n) k) K :=
    .of_algebraMap_eq fun c => (MvPolynomial.aeval_C ξ c).symm
  have := formally_etale_of_transcendence_basis hξ
  have ibc := KaehlerDifferential.isBaseChange_of_formallyEtale k (MvPolynomial (Fin n) k) K
  refine ⟨ibc.basis (KaehlerDifferential.mvPolynomialBasis k (Fin n)), fun i => ?_⟩
  have hb : KaehlerDifferential.mvPolynomialBasis k (Fin n) i =
      KaehlerDifferential.D k (MvPolynomial (Fin n) k) (MvPolynomial.X i) := by
    apply (KaehlerDifferential.mvPolynomialBasis k (Fin n)).repr.injective
    simp
  rw [IsBaseChange.basis_apply, hb, KaehlerDifferential.map_D]
  exact congrArg _ (MvPolynomial.aeval_X ξ i)

theorem exists_dual_derivations4 {ξ : Fin n → K} (hξ : IsTranscendenceBasis k ξ) :
    ∃ D : Fin n → Derivation k K K, ∀ i j, D j (ξ i) = if i = j then 1 else 0 := by
  obtain ⟨b, hb⟩ := exists_kaehler_differential_basis hξ
  refine ⟨fun j => (b.coord j).compDer (KaehlerDifferential.D k K), fun i j => ?_⟩
  simp [← hb, Finsupp.single_apply]

theorem kaehler_D_eq_sum_dual_derivations {ξ : Fin n → K} (hξ : IsTranscendenceBasis k ξ)
    {D : Fin n → Derivation k K K}
    (hD : ∀ i j, D j (ξ i) = if i = j then 1 else 0) (z : K) :
    KaehlerDifferential.D k K z = ∑ j, D j z • KaehlerDifferential.D k K (ξ j) := by
  obtain ⟨b, hb⟩ := exists_kaehler_differential_basis hξ
  have hc : ∀ j, (D j).liftKaehlerDifferential = b.coord j := fun j => by
    refine b.ext fun i => ?_
    rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, hb,
      Derivation.liftKaehlerDifferential_comp_D, hD]
  conv_lhs => rw [← b.sum_repr (KaehlerDifferential.D k K z)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hb, ← b.coord_apply, ← hc, Derivation.liftKaehlerDifferential_comp_D]

theorem derivation_eq_sum_dual_derivations {ξ : Fin n → K} (hξ : IsTranscendenceBasis k ξ)
    {D : Fin n → Derivation k K K}
    (hD : ∀ i j, D j (ξ i) = if i = j then 1 else 0) (E : Derivation k K K) (z : K) :
    E z = ∑ j, E (ξ j) * D j z := by
  rw [← E.liftKaehlerDifferential_comp_D, kaehler_D_eq_sum_dual_derivations hξ hD z, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul, mul_comm]

end ArithmeticCore.Hyperbolic2
