/- Reading edition
Notes that subalgebras of a field act faithfully on it and assembles a separable vanishing
polynomial result from genus zero and residue prerequisites.
-/

import P.Curves.A.AuxiliaryNonvanishingDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData

open MilnorWood2

namespace separable_vanishing_assembly
theorem faithfulSMul_subalgebra {R K : Type} [CommRing R] [Field K] [Algebra R K] (A : Subalgebra R K) :
    FaithfulSMul A K :=
  (faithfulSMul_iff_algebraMap_injective A K).2 Subtype.val_injective

end separable_vanishing_assembly

theorem separable_vanishing_assembly : StageComparisonOfPoleAndResidue := by
  classical
  intro b sd va F _ _ C x j I hj hI hMemRadical
  obtain ⟨-, -, hgen, -⟩ := b.words' F C
  have ht : ∃ t, (j t).order = 1 := hj.1
  obtain ⟨hyPos, hClosureAux3, hClosureSpec⟩ := b.closureBound F C.field C.genus2 j hgen ht
  set n : ℕ := (-(j hyPos).order).toNat with hn
  have hValEq : (j hyPos).order = -(n : ℤ) := by omega
  have hnNonneg : 0 < n := by omega
  obtain ⟨hStepError, hfin, hClosed4⟩ := sd F C.field C.genus2 j hgen ht hyPos n hClosureAux3 hValEq hnNonneg
  have hfd : FiniteDimensional (IntermediateField.adjoin F {hyPos}) C.field :=
    Module.finite_of_finrank_pos (by omega)
  obtain ⟨-, hClosure19, hden, -⟩ := b.closure F C.field hyPos hStepError hfd
  set A := integralClosure (Algebra.adjoin F {hyPos}) C.field with hADef
  have hA : ∀ f, f ∈ A ↔ Field.IsRegularAwayFromCenter j f := fun f => hClosed4 f
  have : IsDedekindDomain A := hClosure19
  have : FaithfulSMul A C.field := separable_vanishing_assembly.faithfulSMul_subalgebra A
  have hfr : IsFractionRing A C.field := by
    refine IsFractionRing.of_field (R := A) (K := C.field) (surj := fun z => ?_)
    obtain ⟨c, hc, hc0, hcz⟩ := hden z
    have hMemA : c ∈ A := isIntegral_algebraMap (x := (⟨c, hc⟩ : Algebra.adjoin F {hyPos}))
    refine ⟨⟨c * z, hcz⟩, ⟨c, hMemA⟩, ?_⟩
    change z = c * z / c
    field_simp
  have hGrowthAux3 := (b.place_properties F C.field C.genus2 j hgen ht).1
  have hjInjective : Function.Injective j := j.toRingHom.injective
  have hMemRange3 : ∀ s : A, j s.1 ∈ regularOff2 j := fun s => (hGrowthAux3 _).2 ⟨s.1, (hA _).1 s.2, rfl⟩
  let φ : A →+* regularOff2 j :=
    { toFun := fun s => ⟨j s.1, hMemRange3 s⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun s s' => Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun s s' => Subtype.ext (by simp) }
  have hφ : ∀ s : A, (φ s).1 = j s.1 := fun s => rfl
  have hsurj : ∀ f (a : regularOff2 j), j f = a.1 → ∃ s : A, s.1 = f ∧ φ s = a := by
    intro f a h
    obtain ⟨f', hf', hFRelation⟩ := (hGrowthAux3 a.1).1 a.2
    have : f' = f := hjInjective (hFRelation.trans h.symm)
    subst this
    exact ⟨⟨f', (hA _).2 hf'⟩, rfl, Subtype.ext hFRelation⟩
  set J : Ideal A := I.comap φ with hJDef2
  have hJNonneg : J ≠ ⊥ := by
    intro hIndexJ
    apply hI
    rw [Submodule.eq_bot_iff] at hIndexJ ⊢
    intro a ha
    obtain ⟨f, hf, hfa2⟩ := (hGrowthAux3 a.1).1 a.2
    obtain ⟨s, hs, hsa⟩ := hsurj f a hfa2
    have : s ∈ J := by rw [hJDef2, Ideal.mem_comap, hsa]; exact ha
    rw [hIndexJ s this, map_zero] at hsa
    exact hsa.symm
  have hJRadical : J.IsRadical := by
    intro s ⟨m, hm⟩
    rw [hJDef2, Ideal.mem_comap] at hm ⊢
    exact hMemRadical ⟨m, by simpa [map_pow] using hm⟩
  have hEval15 : ∀ s : A, s ∈ J ↔
      ∀ v : IsDedekindDomain.HeightOneSpectrum A, J ≤ v.asIdeal → s ∈ v.asIdeal := by
    intro s
    refine ⟨fun hs v hWitness => hWitness hs, fun H => hJRadical ?_⟩
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro p ⟨hJPrime, hp⟩
    have hp0 : p ≠ ⊥ := fun e => hJNonneg (le_bot_iff.1 (e ▸ hJPrime))
    exact H ⟨p, hp, hp0⟩ hJPrime
  have hTfin : {v : IsDedekindDomain.HeightOneSpectrum A | J ≤ v.asIdeal}.Finite := by
    have := Ideal.finite_factors hJNonneg
    simpa only [Ideal.dvd_iff_le] using this
  let W : IsDedekindDomain.HeightOneSpectrum A → ValuationSubring C.field :=
    fun v => (v.valuation C.field).valuationSubring
  have hWAux5 : ∀ v s, (s : A).1 ∈ W v := fun v s => v.valuation_le_one (K := C.field) s
  have hOver : ∀ v, Over F (W v) := fun v c => by
    have : algebraMap F C.field c ∈ A := (hA _).2 (fun P hP _ => hP c)
    exact hWAux5 v ⟨_, this⟩
  have hlt : ∀ v (f : C.field), (W v).valuation f < 1 ↔ v.valuation C.field f < 1 := fun v f =>
    ((Valuation.isEquiv_valuation_valuationSubring (v.valuation C.field)).lt_one_iff_lt_one).symm
  have hWNeTop : ∀ v, W v ≠ ⊤ := by
    intro v hWitness
    obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
    have h1 : v.valuation C.field s.1 < 1 := (v.valuation_lt_one_iff_mem (K := C.field) s).2 hs
    have hsPos : s.1 ≠ 0 := fun e => hs0 (Subtype.ext e)
    have h2 : s.1⁻¹ ∈ W v := hWitness ▸ ValuationSubring.mem_top _
    rw [Valuation.val_lt_one_iff _ hsPos] at h1
    exact absurd h2 (not_le.2 h1)
  obtain ⟨-, e, he⟩ := b.hKernelInput F C
  let z : IsDedekindDomain.HeightOneSpectrum A → C.X := fun v => e.symm ⟨W v, hOver v⟩
  have hloc : ∀ v, (W v).toSubring = localRing2 (z v) := by
    intro v
    have := (he (z v)).1
    simp only [z, Equiv.apply_symm_apply] at this
    exact this
  have hEvalZero : ∀ v f, VanishesAt2 (z v) f ↔ v.valuation C.field f < 1 := fun v f =>
    ((va F C (z v) (W v) (hloc v)).1 f).trans (hlt v f)
  have hclosed : ∀ v, IsClosed {z v} := fun v => (va F C (z v) (W v) (hloc v)).2.1.2 (hWNeTop v)
  have hNonzero : ∀ v, z v ≠ x.centre2 := by
    intro v hWitness
    have h1 : hyPos ∈ localRing2 (z v) := by
      rw [← hloc v]
      exact hWAux5 v ⟨hyPos, (hA _).2 hClosureAux3⟩
    rw [hWitness, ← hj.2] at h1
    omega
  have hIneq : ∀ f (a : regularOff2 j), j f = a.1 →
      (a ∈ I ↔ ∀ y ∈ hTfin.toFinset.image z, VanishesAt2 y f) := by
    intro f a h
    obtain ⟨s, hMulEvalBound, hsa⟩ := hsurj f a h
    have key : a ∈ I ↔ s ∈ J := by rw [hJDef2, Ideal.mem_comap, hsa]
    rw [key, hEval15, Finset.forall_mem_image]
    refine forall_congr' fun v => ?_
    rw [Set.Finite.mem_toFinset, hEvalZero, ← hMulEvalBound]
    exact imp_congr_right fun _ => (v.valuation_lt_one_iff_mem (K := C.field) s).symm
  refine ⟨hTfin.toFinset.image z, ?_, ?_, hIneq⟩
  · intro y hy
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hy
    exact hclosed v
  · intro hx
    obtain ⟨v, -, hWitness⟩ := Finset.mem_image.1 hx
    exact hNonzero v hWitness

end ArithmeticCore.SmoothCurveData
