/- Reading edition
Extends polynomial ring automorphisms along a transcendence basis to automorphisms of the
field, and shows that in characteristic zero an element of an algebraically closed field
fixed by all automorphisms lies in the base.
-/

import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

namespace ArithmeticCore.ValuedFunctionFields.curve2.TranscendenceBasisTools

open MvPolynomial

section Extend

variable {R Ω ι : Type*} [Field R] [Field Ω] [Algebra R Ω] [IsAlgClosed Ω]

theorem exists_aut_extending_polynomial_equiv {v : ι → Ω} (hWitness : IsTranscendenceBasis R v)
    (φ : MvPolynomial ι R ≃+* MvPolynomial ι R) :
    ∃ σ : Ω ≃+* Ω, ∀ p, σ (aeval v p) = aeval v (φ p) := by
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis v hWitness
  let e : Algebra.adjoin R (Set.range v) ≃+* Algebra.adjoin R (Set.range v) :=
    hWitness.1.aevalEquiv.symm.toRingEquiv.trans (φ.trans hWitness.1.aevalEquiv.toRingEquiv)
  refine ⟨IsAlgClosure.equivOfEquiv Ω Ω e, fun p => ?_⟩
  rw [← hWitness.1.algebraMap_aevalEquiv, ← hWitness.1.algebraMap_aevalEquiv,
    IsAlgClosure.equivOfEquiv_algebraMap]
  simp [e]

end Extend

theorem mem_range_of_fixed_by_all_aut2 {E Ω : Type*} [Field E] [Field Ω] [Algebra E Ω] [CharZero E]
    [IsAlgClosed Ω] (x : Ω) (hx : ∀ σ : Ω ≃ₐ[E] Ω, σ x = x) :
    x ∈ Set.range (algebraMap E Ω) := by
  classical
  let A := algebraicClosure E Ω
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed E
  by_cases halg : IsAlgebraic E x
  · obtain ⟨B, hB⟩ := exists_isTranscendenceBasis A Ω
    have hxA : x ∈ A := mem_algebraicClosure_iff.mpr halg
    have key : (⟨x, hxA⟩ : A) ∈ Set.range (algebraMap E A) := by
      rw [InfiniteGalois.mem_range_algebraMap_iff_fixed]
      intro τ
      obtain ⟨σ, hσ⟩ :=
        exists_aut_extending_polynomial_equiv hB (MvPolynomial.mapEquiv _ τ.toRingEquiv)
      have hSigmaAux4 : ∀ a : A, σ (a : Ω) = ((τ a : A) : Ω) := by
        intro a
        simpa using hσ (C a)
      let sigmaExt : Ω ≃ₐ[E] Ω := AlgEquiv.ofRingEquiv (f := σ) (fun c => by
        simpa using hSigmaAux4 (algebraMap E A c))
      apply Subtype.ext
      rw [← hSigmaAux4]
      exact hx sigmaExt
    obtain ⟨c, hc⟩ := key
    exact ⟨c, by simpa using congrArg Subtype.val hc⟩
  · exfalso
    have hxA : Transcendental A x := fun h => halg (h.restrictScalars E)
    have hind : AlgebraicIndepOn A id ({x} : Set Ω) :=
      algebraicIndependent_unique_type_iff.mpr hxA
    obtain ⟨T, hxScale, hT⟩ := exists_isTranscendenceBasis_superset hind
    let i0 : T := ⟨x, hxScale rfl⟩
    let f : T → MvPolynomial T A := fun i => if i = i0 then X i + 1 else X i
    let g : T → MvPolynomial T A := fun i => if i = i0 then X i - 1 else X i
    let φ : MvPolynomial T A ≃ₐ[A] MvPolynomial T A :=
      AlgEquiv.ofAlgHom (aeval f) (aeval g)
        (by ext i : 1; by_cases h : i = i0 <;> simp [f, g, h])
        (by ext i : 1; by_cases h : i = i0 <;> simp [f, g, h])
    obtain ⟨σ, hσ⟩ := exists_aut_extending_polynomial_equiv hT φ.toRingEquiv
    have hSigmaAux4 : ∀ a : A, σ (a : Ω) = a := by
      intro a
      have h := hσ (algebraMap A (MvPolynomial T A) a)
      rw [AlgEquiv.coe_ringEquiv, AlgEquiv.commutes] at h
      simpa using h
    let sigmaExt : Ω ≃ₐ[E] Ω := AlgEquiv.ofRingEquiv (f := σ) (fun c => by
      simpa using hSigmaAux4 (algebraMap E A c))
    have h1 : σ x = x + 1 := by
      simpa [φ, f, i0] using hσ (X i0)
    have h2 := hx sigmaExt
    change σ x = x at h2
    rw [h1] at h2
    simp at h2

end ArithmeticCore.ValuedFunctionFields.curve2.TranscendenceBasisTools
