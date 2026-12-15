/- Reading edition
Finds a prime containing both maximal ideal images in a tensor product and extends a
dominating valuation along a flat local algebra map.
-/

module
public import P.Arithmetic.L.LocalAndAffineFrameStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.Complete2

open IsLocalRing TensorProduct

namespace ExtendDominatingValuation

variable {A R K : Type} [CommRing A] [IsLocalRing A] [CommRing R] [IsLocalRing R] [Algebra A R]
  [IsLocalHom (algebraMap A R)] [Field K] (O : ValuationSubring K) [Algebra A O]
  [IsLocalHom (algebraMap A O)]

theorem exists_prime_over_maximal_ideals :
    ∃ P : Ideal (O ⊗[A] R), P.IsPrime ∧
      (∀ x ∈ maximalIdeal O, x ⊗ₜ[A] (1 : R) ∈ P) ∧ ∀ y ∈ maximalIdeal R, (1 : O) ⊗ₜ[A] y ∈ P := by
  have : Nontrivial (ResidueField O ⊗[ResidueField A] ResidueField R) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain _ _ _
      (algebraMap (ResidueField A) (ResidueField O)).injective
      (algebraMap (ResidueField A) (ResidueField R)).injective
  let : CompatibleSMul (ResidueField A) A (ResidueField O) (ResidueField R) :=
    CompatibleSMul.isScalarTower
  let φ : O ⊗[A] R →+* ResidueField O ⊗[ResidueField A] ResidueField R :=
    ((Algebra.TensorProduct.mapOfCompatibleSMul (ResidueField A) A A (ResidueField O)
      (ResidueField R)).comp (Algebra.TensorProduct.map (IsScalarTower.toAlgHom A O (ResidueField O))
        (IsScalarTower.toAlgHom A R (ResidueField R)))).toRingHom
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (ResidueField O ⊗[ResidueField A] ResidueField R)
  refine ⟨M.comap φ, Ideal.comap_isPrime φ M, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · have hx0 : residue O x = 0 := (residue_eq_zero_iff x).2 hx
    simp [φ, Ideal.mem_comap, hx0]
  · have hy0 : residue R y = 0 := (residue_eq_zero_iff y).2 hy
    simp [φ, Ideal.mem_comap, hy0]

end ExtendDominatingValuation

open ExtendDominatingValuation in
theorem extend_dominating_valuation : ExtendDominatingValuation := by
  intro A R K _ _ _ _ _ _ _ _ ρ O hρ
  let hMemO3 : A →+* O := ρ.codRestrict O.toSubring hρ.1
  let : Algebra A O := hMemO3.toAlgebra
  have : IsLocalHom (algebraMap A O) := ⟨fun a ha ↦ by
    by_contra h
    exact ((O.valuation_lt_one_iff (algebraMap A O a)).2 (hρ.2 a h)) ha⟩
  obtain ⟨P, hP, hProdMem2, hPR⟩ := exists_prime_over_maximal_ideals (A := A) (R := R) O
  have : (P.under O).IsPrime := Ideal.comap_isPrime _ P
  have : P.LiesOver (P.under O) := ⟨rfl⟩
  obtain ⟨Q, hQP, hQ, hQNeBot⟩ :=
    Ideal.exists_ideal_le_liesOver_of_le (p := (⊥ : Ideal O)) (q := P.under O) P bot_le
  let θ : O ⊗[A] R →+* FractionRing (O ⊗[A] R ⧸ Q) :=
    (algebraMap (O ⊗[A] R ⧸ Q) _).comp (Ideal.Quotient.mk Q)
  have hθ : ∀ c, θ c = 0 ↔ c ∈ Q := fun c ↦
    (map_eq_zero_iff _ (IsFractionRing.injective (O ⊗[A] R ⧸ Q) _)).trans Ideal.Quotient.eq_zero_iff_mem
  have hinj : Function.Injective (θ.comp (algebraMap O (O ⊗[A] R))) := by
    refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
    have : x ∈ Q.under O := (hθ _).1 hx
    rwa [← hQNeBot.over, Ideal.mem_bot] at this
  let ι : K →+* FractionRing (O ⊗[A] R ⧸ Q) := IsFractionRing.lift hinj
  have hι : ∀ x : O, ι (x : K) = θ (x ⊗ₜ[A] (1 : R)) := fun x ↦
    IsFractionRing.lift_algebraMap hinj x
  have hKer : RingHom.ker θ.rangeRestrict ≤ P := fun c hc ↦
    hQP ((hθ c).1 (by simpa [RingHom.mem_ker] using hc))
  have := hP
  obtain ⟨B, hSB, hIB⟩ := Ideal.image_subset_nonunits_valuationSubring (Ideal.map θ.rangeRestrict P)
    (Ideal.map_isPrime_of_surjective θ.rangeRestrict_surjective hKer).ne_top
  have hBControl : ∀ c ∈ P, θ c ∈ B.nonunits := fun c hc ↦
    hIB ⟨θ.rangeRestrict c, Ideal.mem_map_of_mem _ hc, rfl⟩
  have hCB : ∀ c, θ c ∈ B := fun c ↦ hSB (RingHom.mem_range_self θ c)
  refine ⟨_, inferInstance, B, ι, θ.comp Algebra.TensorProduct.includeRight.toRingHom, ?_,
    ⟨fun r ↦ hCB _, fun r hr ↦ B.mem_nonunits_iff.1 (hBControl _ (hPR r hr))⟩, ?_⟩
  · ext a
    have h1 : (algebraMap A O a) ⊗ₜ[A] (1 : R) = (1 : O) ⊗ₜ[A] algebraMap A R a := by
      rw [Algebra.algebraMap_eq_smul_one, smul_tmul, Algebra.algebraMap_eq_smul_one]
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Algebra.TensorProduct.includeRight_apply]
    rw [show ρ a = ((algebraMap A O a : O) : K) from rfl, hι, h1]
  · ext x
    rw [ValuationSubring.mem_comap]
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · by_contra hNotMem62
      have hx0 : x ≠ 0 := fun h ↦ hNotMem62 (h ▸ O.zero_mem)
      have hinv : x⁻¹ ∈ O.nonunits := O.inv_mem_nonunits_iff.2 (Or.inr hNotMem62)
      have hy : (⟨x⁻¹, O.nonunits_subset hinv⟩ : O) ∈ maximalIdeal O :=
        ValuationSubring.coe_mem_nonunits_iff.1 hinv
      have h1 : ι x⁻¹ ∈ B.nonunits := by
        rw [show x⁻¹ = ((⟨x⁻¹, O.nonunits_subset hinv⟩ : O) : K) from rfl, hι]
        exact hBControl _ (hProdMem2 _ hy)
      rw [map_inv₀] at h1
      exact (B.inv_mem_nonunits_iff.1 h1).resolve_left ((map_ne_zero ι).2 hx0) hx
    · rw [show x = ((⟨x, hx⟩ : O) : K) from rfl, hι]
      exact hCB _

end ArithmeticCore.Complete2
