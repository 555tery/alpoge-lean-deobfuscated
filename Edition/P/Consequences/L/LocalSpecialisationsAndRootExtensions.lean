/- Reading edition
Constructs a local algebra realising a specialisation, establishes nonvanishing for
bounded elements under additional hypotheses, and extends the specialisation to selected
polynomial roots.
-/

module
public import P.Consequences.B.BoundedSpecializationAndFrameMonotonicity
public import P.Consequences.V.ValuationControlledAlgebraExtension

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.UniformArithmeticBoundsReduction
open MvPolynomial ArithmeticCore.V.Vojta

variable {E Ω ι : Type} [Field E] [Field Ω] [Algebra E Ω]

theorem nonempty_local_of_prime (W : ι → Ω) (x : ι → E) (hWx : SpecializesPolynomialRelations E W x) :
    ∃ (A : Subalgebra E Ω) (φ : A →ₐ[E] E) (hW : ∀ i, W i ∈ A), (∀ i, φ ⟨W i, hW i⟩ = x i) ∧
      (∀ a : A, φ a ≠ 0 → IsUnit a) ∧
      ∀ a : A, ∃ t s : MvPolynomial ι E, aeval x s ≠ 0 ∧ (a : Ω) * aeval W s = aeval W t ∧
        φ a * aeval x s = aeval x t := by
  classical
  let evalBounded : MvPolynomial ι E →ₐ[E] E := aeval x
  let evalWittVector : MvPolynomial ι E →ₐ[E] Ω := aeval W
  let P : Ideal (MvPolynomial ι E) := RingHom.ker evalBounded.toRingHom
  have : P.IsPrime := RingHom.ker_isPrime _
  have hxu : ∀ s : P.primeCompl, IsUnit (evalBounded s) := fun s => Ne.isUnit fun h => s.2 (RingHom.mem_ker.2 h)
  have hWNondeg : ∀ s : P.primeCompl, IsUnit (evalWittVector s) := fun s => Ne.isUnit fun h => s.2 (RingHom.mem_ker.2 (hWx _ h))
  let Lp := Localization.AtPrime P
  let hLocW : Lp →ₐ[E] Ω := IsLocalization.liftAlgHom hWNondeg
  let lx : Lp →ₐ[E] E := IsLocalization.liftAlgHom hxu
  have hLProductBound : ∀ (t : MvPolynomial ι E) (s : P.primeCompl) (v : Ω),
      hLocW (IsLocalization.mk' Lp t s) = v ↔ evalWittVector t = evalWittVector s * v := fun t s v => IsLocalization.lift_mk'_spec _ _ _ _
  have hLogX : ∀ (t : MvPolynomial ι E) (s : P.primeCompl) (v : E),
      lx (IsLocalization.mk' Lp t s) = v ↔ evalBounded t = evalBounded s * v := fun t s v => IsLocalization.lift_mk'_spec _ _ _ _
  let A : Subalgebra E Ω := hLocW.range
  let rr : Lp →+* A := (hLocW.rangeRestrict : Lp →+* A)
  have hrSq : Function.Surjective rr := hLocW.rangeRestrict_surjective
  let localEval : Lp →+* E := lx
  have hKer : RingHom.ker rr ≤ RingHom.ker localEval := by
    intro z hz
    rw [RingHom.mem_ker] at hz ⊢
    obtain ⟨⟨t, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl z
    have h0 : hLocW (IsLocalization.mk' Lp t s) = 0 := congrArg Subtype.val hz
    rw [hLProductBound, mul_zero] at h0
    exact (hLogX t s 0).2 (by rw [mul_zero]; exact hWx _ h0)
  let liftMap4 : A →+* E := rr.liftOfSurjective hrSq ⟨localEval, hKer⟩
  have hMemR : ∀ z, liftMap4 (rr z) = lx z := fun z => rr.liftOfSurjective_comp_apply hrSq ⟨localEval, hKer⟩ z
  have hEmbedding : ∀ p, (rr (algebraMap _ Lp p) : Ω) = evalWittVector p := fun p => IsLocalization.lift_eq _ _
  have hLiftEval2 : ∀ p, liftMap4 (rr (algebraMap _ Lp p)) = evalBounded p := fun p => (hMemR _).trans (IsLocalization.lift_eq _ _)
  have hcomm : ∀ e : E, liftMap4 (algebraMap E A e) = e := fun e => by
    have h : algebraMap E A e = rr (algebraMap _ Lp (C e)) := Subtype.ext (by rw [hEmbedding]; simp [evalWittVector])
    rw [h, hLiftEval2]
    simp [evalBounded]
  obtain ⟨φ, hφ⟩ : ∃ φ : A →ₐ[E] E, ∀ z, φ z = liftMap4 z := ⟨{ toRingHom := liftMap4, commutes' := hcomm }, fun _ => rfl⟩
  have hW : ∀ i, W i ∈ A := fun i => by rw [← show (rr (algebraMap _ Lp (X i)) : Ω) =
      W i by rw [hEmbedding]; simp [evalWittVector]]; exact (rr _).2
  refine ⟨A, φ, hW, fun i => ?_, fun a ha => ?_, fun a => ?_⟩
  · have e : (⟨W i, hW i⟩ : A) = rr (algebraMap _ Lp (X i)) := Subtype.ext (by rw [hEmbedding]; simp [evalWittVector])
    rw [hφ, e, hLiftEval2]
    simp [evalBounded]
  · obtain ⟨y, rfl⟩ := hrSq a
    obtain ⟨⟨t, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl y
    rw [hφ, hMemR] at ha
    have ht : t ∈ P.primeCompl := fun ht =>
      ha ((hLogX t s 0).2 (by rw [mul_zero]; exact RingHom.mem_ker.1 ht))
    exact ((IsLocalization.AtPrime.isUnit_mk'_iff Lp P t s).2 ht).map rr
  · obtain ⟨y, rfl⟩ := hrSq a
    obtain ⟨⟨t, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl y
    refine ⟨t, s, s.2 ∘ fun h => RingHom.mem_ker.2 h, ?_, ?_⟩
    · have h := (hLProductBound t s (hLocW (IsLocalization.mk' Lp t s))).1 rfl
      rw [mul_comm] at h
      exact h.symm
    · rw [hφ, hMemR]
      have h := (hLogX t s (lx (IsLocalization.mk' Lp t s))).1 rfl
      rw [mul_comm] at h
      exact h.symm

theorem specialisation_ne_zero_of_alg_of_size [CharZero E] {e : ℕ} {T : Finset ι} {W : ι → Ω} {x : ι →
    E} (h : ImportedGeneralCase e W T x)
    (hind : AlgebraicIndependent E fun t : T => W t) {A : Subalgebra E Ω} (φ : A →ₐ[E] E)
    (hloc : ∀ a : A, ∃ t s : MvPolynomial ι E, aeval x s ≠ 0 ∧ (a : Ω) * aeval W s = aeval W t ∧
      φ a * aeval x s = aeval x t) (a : A) (hsize : AlgOfSize2 e (fun t : T => W t) (a : Ω)) (h0 : (a : Ω) ≠ 0) :
    φ a ≠ 0 := by
  obtain ⟨t, s, hs, hW, hx⟩ := hloc a
  have ht := h.aeval_numerator_ne_zero hind t s hs hW hsize h0
  intro hφ
  rw [hφ, zero_mul] at hx
  exact ht hx.symm

theorem reduction_baseChange [IsAlgClosed E] {ν : Type} (A : Subalgebra E Ω) (φ : A →ₐ[E] E)
    (hunit : ∀ a : A, φ a ≠ 0 → IsUnit a) (η : ν → Ω) (R : ν → Polynomial A)
    (hR : ∀ l, (R l).eval₂ (algebraMap A Ω) (η l) = 0) (hlead : ∀ l, φ (R l).leadingCoeff ≠ 0) :
    ∃ (A' : Subalgebra E Ω) (hA : A ≤ A') (φ' : A' →ₐ[E] E) (_ : ∀ l, η l ∈ A'),
      ∀ a : A, φ' ⟨a, hA a.2⟩ = φ a := by
  classical
  have hint : ∀ l, IsIntegral A (η l) := by
    intro l
    obtain ⟨u, hu⟩ := hunit _ (hlead l)
    refine ⟨Polynomial.C (↑u⁻¹ : A) * R l,
      Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one (by rw [← hu, Units.inv_mul]), ?_⟩
    rw [Polynomial.eval₂_mul, hR l, mul_zero]
  let S' : Subalgebra A Ω := Algebra.adjoin A (Set.range η)
  have hS' : ∀ y : S', IsIntegral A (y : Ω) := fun y =>
    (mem_integralClosure_iff A Ω).1 (Algebra.adjoin_le (Set.range_subset_iff.2 fun l =>
      (mem_integralClosure_iff A Ω).2 (hint l)) y.2)
  obtain ⟨ψ, hψ, -⟩ := ArithmeticResults.LogCotangent2.ValuationControlledExtension.extend2 (R := A) (S := S') (F := Ω) (L := E)
    (fun _ _ h => Subtype.ext h) S'.val 1 one_ne_zero (fun y => ⟨0, by simpa using hS' y⟩) φ.toRingHom
    (by simp)
  let A' : Subalgebra E Ω := S'.restrictScalars E
  have hA : A ≤ A' := fun a ha => (Subalgebra.mem_restrictScalars E).2 (S'.algebraMap_mem ⟨a, ha⟩)
  let f : A' →+* S' := RingHom.codRestrict (A'.val : A' →+* Ω) S' fun z => (Subalgebra.mem_restrictScalars E).1 z.2
  have hfa2 : ∀ a : A, f ⟨a, hA a.2⟩ = algebraMap A S' a := fun a => Subtype.ext rfl
  have hPsiSpec2 : ∀ a : A, ψ (algebraMap A S' a) = φ a := fun a => RingHom.congr_fun hψ a
  let φ' : A' →ₐ[E] E :=
    { toRingHom := ψ.comp f
      commutes' := fun e => by
        have h : f (algebraMap E A' e) = algebraMap A S' (algebraMap E A e) := Subtype.ext rfl
        change ψ (f _) = e
        rw [h, hPsiSpec2, φ.commutes]
        rfl }
  refine ⟨A', hA, φ', fun l => (Subalgebra.mem_restrictScalars E).2 (Algebra.subset_adjoin ⟨l, rfl⟩), fun a => ?_⟩
  change ψ (f _) = φ a
  rw [hfa2, hPsiSpec2]

end ArithmeticResults.LogCotangent2.UniformArithmeticBoundsReduction
