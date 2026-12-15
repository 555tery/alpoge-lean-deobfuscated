/- Reading edition
Shows that for formally smooth quotients, relations whose gradients span all Jacobian rows
generate the ideal after multiplying by an element nonzero at the generic point.
-/

import P.Hyperbolicity.E.EvaluatedPolynomialGradient

namespace ArithmeticCore.Hyperbolic2.JacobianRankCriterion

open MvPolynomial TensorProduct

theorem exists_annihilator_of_subsingleton_baseChange {R Q F : Type} [CommRing R] [AddCommGroup Q]
    [Module R Q] [Module.Finite R Q] [Field F] [Algebra R F] (hQ : Subsingleton (F ⊗[R] Q)) :
    ∃ s : R, algebraMap R F s ≠ 0 ∧ ∀ m : Q, s • m = 0 := by
  let p : PrimeSpectrum R := ⟨RingHom.ker (algebraMap R F), RingHom.ker_isPrime _⟩
  have hp : p ∉ Module.support R Q := by
    intro hmem
    rw [Module.mem_support_iff_nontrivial_residueField_tensorProduct] at hmem
    have : p.asIdeal.IsPrime := p.isPrime
    have hunit : p.asIdeal.primeCompl ≤ (IsUnit.submonoid F).comap (algebraMap R F) :=
      fun x hx => isUnit_iff_ne_zero.mpr fun h => hx (RingHom.mem_ker.mpr h)
    let ψ := Ideal.ResidueField.lift p.asIdeal (algebraMap R F) le_rfl hunit
    let _ : Algebra p.asIdeal.ResidueField F := ψ.toAlgebra
    have : IsScalarTower R p.asIdeal.ResidueField F := IsScalarTower.of_algebraMap_eq
      fun r => (Ideal.ResidueField.lift_algebraMap p.asIdeal (algebraMap R F) le_rfl hunit r).symm
    have h1 : Nontrivial (F ⊗[p.asIdeal.ResidueField] (p.asIdeal.ResidueField ⊗[R] Q)) :=
      Module.FaithfullyFlat.lTensor_nontrivial _ _ _
    exact not_nontrivial_iff_subsingleton.mpr hQ
      (AlgebraTensorModule.cancelBaseChange R p.asIdeal.ResidueField F F Q).symm.toEquiv.nontrivial
  rw [Module.mem_support_iff_of_finite, SetLike.not_le_iff_exists] at hp
  obtain ⟨s, hs, homogeneous_eq_span_variable_pow⟩ := hp
  exact ⟨s, fun h => homogeneous_eq_span_variable_pow (RingHom.mem_ker.mpr h), fun m => Module.mem_annihilator.mp hs m⟩

theorem exists_multiplier_of_derivative_span {P F : Type} [CommRing P] [IsNoetherianRing P]
    [Field F] [Algebra P F] {n ι κ : Type} [Fintype n] (I : Ideal P)
    (hI : ∀ a ∈ I, algebraMap P F a = 0) (d : n → P) (hdMem7 : ∀ i, d i ∈ I) (D : n → P → P)
    (hd : ∀ x ∈ I, x - ∑ i, D i x * d i ∈ I ^ 2) (g : ι → P) (hg : Ideal.span (Set.range g) = I)
    (μ : κ → ι) (hμ : ∀ j, (fun i => algebraMap P F (D i (g j))) ∈
      Submodule.span F (Set.range fun a => fun i => algebraMap P F (D i (g (μ a))))) :
    ∃ h, algebraMap P F h ≠ 0 ∧ ∀ j, h * g j ∈ Ideal.span (Set.range (g ∘ μ)) := by
  have hgAux3 : ∀ j, g j ∈ I := fun j => hg ▸ Ideal.subset_span ⟨j, rfl⟩
  let K : Submodule P I := Submodule.comap I.subtype (Ideal.span (Set.range (g ∘ μ)))
  let T : I →ₗ[P] F ⊗[P] (I ⧸ K) := TensorProduct.mk P F (I ⧸ K) 1 ∘ₗ K.mkQ
  have hTK : ∀ y ∈ K, T y = 0 := fun y hy => by
    simp only [T, LinearMap.comp_apply, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero K).mpr hy, map_zero]
  have hsq : ∀ r (hr : r ∈ I), r ∈ I ^ 2 → T ⟨r, hr⟩ = 0 := by
    intro r hr hR5
    have hle : I ^ 2 ≤ Submodule.map I.subtype (LinearMap.ker T) := by
      rw [pow_two, Ideal.mul_le]
      intro a ha b hb
      refine ⟨a • ⟨b, hb⟩, ?_, rfl⟩
      change T (a • ⟨b, hb⟩) = 0
      rw [map_smul, ← algebraMap_smul F a (T _), hI a ha, zero_smul]
    obtain ⟨y, hy, hyr⟩ := hle hR5
    obtain rfl : y = ⟨r, hr⟩ := Subtype.ext hyr
    exact hy
  let L : (n → F) →ₗ[F] F ⊗[P] (I ⧸ K) := Fintype.linearCombination F fun i => T ⟨d i, hdMem7 i⟩
  have hL : ∀ x (hx : x ∈ I), T ⟨x, hx⟩ = L fun i => algebraMap P F (D i x) := by
    intro x hx
    have hsum : ∑ i, D i x * d i ∈ I := sum_mem fun i _ => Ideal.mul_mem_left _ _ (hdMem7 i)
    have hsplit : (⟨x, hx⟩ : I) = ⟨_, sub_mem hx hsum⟩ + ∑ i, D i x • ⟨d i, hdMem7 i⟩ :=
      Subtype.ext (by simp)
    rw [hsplit, map_add, hsq _ _ (hd x hx), zero_add, map_sum, Fintype.linearCombination_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, algebraMap_smul]
  have hDegreeEstimate : ∀ j, T ⟨g j, hgAux3 j⟩ = 0 := by
    intro j
    have hSpan : Submodule.span F
        (L '' Set.range fun a => fun i => algebraMap P F (D i (g (μ a)))) = ⊥ := by
      rw [Submodule.span_eq_bot]
      rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
      rw [← hL _ (hgAux3 (μ a))]
      exact hTK _ (Ideal.subset_span ⟨a, rfl⟩)
    have h1 := Submodule.mem_map_of_mem (f := L) (hμ j)
    rw [Submodule.map_span, hSpan, Submodule.mem_bot] at h1
    rw [hL (g j) (hgAux3 j), h1]
  have hT : ∀ y, T y = 0 := by
    intro y
    have hle : Ideal.span (Set.range g) ≤ Submodule.map I.subtype (LinearMap.ker T) :=
      Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact ⟨⟨g j, hgAux3 j⟩, hDegreeEstimate j, rfl⟩)
    obtain ⟨y', hy', hYY⟩ := hle (by rw [hg]; exact y.2)
    obtain rfl : y' = y := Subtype.ext hYY
    exact hy'
  have hsub : Subsingleton (F ⊗[P] (I ⧸ K)) := by
    refine subsingleton_of_forall_eq 0 fun z => ?_
    induction z with
    | tmul f m =>
      obtain ⟨y, rfl⟩ := K.mkQ_surjective m
      have h1 : f ⊗ₜ[P] K.mkQ y = f • T y := by
        change _ = f • (1 : F) ⊗ₜ[P] K.mkQ y
        rw [smul_tmul', smul_eq_mul, mul_one]
      rw [h1, hT, smul_zero]
    | add z w hz hw => rw [hz, hw, add_zero]
  obtain ⟨s, hs0, hs⟩ := exists_annihilator_of_subsingleton_baseChange hsub
  refine ⟨s, hs0, fun j => ?_⟩
  have h := hs (Submodule.Quotient.mk ⟨g j, hgAux3 j⟩)
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h
  simpa [K] using h

variable {k : Type} [Field k] {N : ℕ}

theorem exists_splitting_of_formallySmooth {S : Type} [CommRing S] [Algebra k S]
    [Algebra.FormallySmooth k S] (π : MvPolynomial (Fin N) k →ₐ[k] S)
    (hπ : Function.Surjective π) :
    ∃ d : Fin N → MvPolynomial (Fin N) k, (∀ i, d i ∈ RingHom.ker π) ∧
      ∀ x ∈ RingHom.ker π, x - ∑ i, pderiv i x * d i ∈ RingHom.ker π ^ 2 := by
  obtain ⟨σ, hσ⟩ := (Algebra.FormallySmooth.iff_split_surjection π hπ).mp inferInstance
  let mk := Ideal.Quotient.mkₐ k (RingHom.ker π.toRingHom ^ 2)
  have hSection : ∀ s, π.kerSquareLift (σ s) = s := fun s => congr($hσ s)
  have hAuxBound6 : ∀ x, π.kerSquareLift (mk x) = π x := fun x => π.kerSquareLift_mk x
  have hKer : ∀ u v, π.kerSquareLift u = 0 → π.kerSquareLift v = 0 → u * v = 0 := by
    intro u v hu hWitness
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mkₐ_surjective k _ u
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mkₐ_surjective k _ v
    rw [hAuxBound6] at hu hWitness
    rw [← map_mul, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, pow_two]
    exact Ideal.mul_mem_mul hu hWitness
  choose y hy using fun i => Ideal.Quotient.mkₐ_surjective k _ (σ (π (X i)))
  have hd : ∀ i, mk (X i - y i) = mk (X i) - σ (π (X i)) := fun i => by rw [map_sub, hy]
  have key : ∀ f, mk f - σ (π f) = ∑ i, mk (pderiv i f) * mk (X i - y i) := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C a =>
      simp only [pderiv_C, map_zero, zero_mul, Finset.sum_const_zero, MvPolynomial.algHom_C,
        AlgHom.commutes, sub_self]
    | add p q hp hq => simp only [map_add, add_mul, Finset.sum_add_distrib, ← hp, ← hq]; ring
    | mul_X p n hp =>
      have hz : (mk p - σ (π p)) * (mk (X n) - σ (π (X n))) = 0 :=
        hKer _ _ (by rw [map_sub, hAuxBound6, hSection, sub_self]) (by rw [map_sub, hAuxBound6, hSection, sub_self])
      have hsum : ∑ i, mk (pderiv i (p * X n)) * mk (X i - y i) =
          (∑ i, mk (pderiv i p) * mk (X i - y i)) * mk (X n) + mk p * mk (X n - y n) := by
        simp only [Derivation.leibniz, pderiv_X, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
          mul_zero, map_add, map_mul, add_mul, Finset.sum_add_distrib, apply_ite mk, map_zero,
          ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_mul]
        rw [add_comm]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hsum, ← hp, hd, map_mul, map_mul, map_mul]
      linear_combination -hz
  refine ⟨fun i => X i - y i, fun i => ?_, fun x hx => ?_⟩
  · rw [RingHom.mem_ker, map_sub, ← hAuxBound6 (y i), hy, hSection, sub_self]
  · have h := key x
    rw [RingHom.mem_ker.mp hx, map_zero, sub_zero] at h
    have : mk (x - ∑ i, pderiv i x * (X i - y i)) = 0 := by
      rw [map_sub, map_sum, h]
      simp only [map_mul, sub_self]
    rwa [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at this

theorem exists_multiplier_of_jacobian_span {S F : Type} [CommRing S] [Algebra k S]
    [Algebra.FormallySmooth k S] [Field F] [Algebra k F] [Algebra S F] [IsScalarTower k S F]
    (π : MvPolynomial (Fin N) k →ₐ[k] S) (hπ : Function.Surjective π) {ι : Type}
    (g : ι → MvPolynomial (Fin N) k) (hg : Ideal.span (Set.range g) = RingHom.ker π) {κ : Type}
    (μ : κ → ι) (hμ : ∀ j, evaluatedGradient ((IsScalarTower.toAlgHom k S F).comp π) (g j) ∈
      Submodule.span F
        (Set.range fun a => evaluatedGradient ((IsScalarTower.toAlgHom k S F).comp π) (g (μ a)))) :
    ∃ h, IsScalarTower.toAlgHom k S F (π h) ≠ 0 ∧
      ∀ j, h * g j ∈ Ideal.span (Set.range (g ∘ μ)) := by
  let _ : Algebra (MvPolynomial (Fin N) k) F :=
    ((IsScalarTower.toAlgHom k S F).comp π).toRingHom.toAlgebra
  obtain ⟨d, hdMem7, hd⟩ := exists_splitting_of_formallySmooth π hπ
  refine exists_multiplier_of_derivative_span (RingHom.ker π) (fun a ha => ?_) d hdMem7
    (fun i => pderiv i) hd g hg μ hμ
  change IsScalarTower.toAlgHom k S F (π a) = 0
  rw [RingHom.mem_ker.mp ha, map_zero]

end ArithmeticCore.Hyperbolic2.JacobianRankCriterion
