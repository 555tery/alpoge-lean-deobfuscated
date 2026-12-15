/- Reading edition
Builds the prime ideal of integers with absolute value below one and uses Galois
transitivity on primes to lift an automorphism close to the identity into one agreeing on
a normal field.
-/

module
public import P.Consequences.I.InertiaTorsionDegreeCorollaries
import Mathlib.RingTheory.Invariant.Profinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.RingTheory.DedekindDomain.Dvr

@[expose] public section

namespace ArithmeticResults

open NumberField
open scoped Pointwise

section AlgebraicIntegers3

variable {Ω : Type} [Field Ω] (v : AbsoluteValue Ω ℝ) (hna : IsNonarchimedean v)

private def valuationSubring3 : ValuationSubring Ω where
  carrier := {x | v x ≤ 1}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, map_mul] at ha hb ⊢
    simpa using mul_le_mul ha hb (v.nonneg _) zero_le_one
  one_mem' := by simp
  add_mem' := by
    intro a b ha hb
    exact (hna a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' := by
    intro x hx
    simpa using hx
  mem_or_inv_mem' := by
    intro x
    rcases le_total (v x) 1 with h | h
    · exact Or.inl h
    · right
      change v x⁻¹ ≤ 1
      rw [map_inv₀]
      exact inv_le_one_of_one_le₀ h

include hna in
private theorem valuation_integer_le_one2 (b : 𝓞 Ω) : v (b : Ω) ≤ 1 := by
  have hint : IsIntegral ℤ (b : Ω) := RingOfIntegers.isIntegral_coe b
  have hint' : IsIntegral (valuationSubring3 v hna) (b : Ω) := hint.tower_top
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint'
  have h1 : v (algebraMap (valuationSubring3 v hna) Ω y) ≤ 1 := y.2
  rwa [hy] at h1

private def smallAbsIdeal : Ideal (𝓞 Ω) where
  carrier := {b | v (b : Ω) < 1}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    push_cast
    exact lt_of_le_of_lt (hna _ _) (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_ofPred_eq, smul_eq_mul] at hx ⊢
    push_cast
    rw [map_mul]
    calc v (c : Ω) * v (x : Ω) ≤ 1 * v (x : Ω) :=
          mul_le_mul_of_nonneg_right (valuation_integer_le_one2 v hna c) (v.nonneg _)
      _ < 1 := by rw [one_mul]; exact hx

private theorem mem_smallAbsIdeal_iff (b : 𝓞 Ω) : b ∈ smallAbsIdeal v hna ↔ v (b : Ω) < 1 :=
  Iff.rfl

private instance smallAbsIdeal_isPrime : (smallAbsIdeal v hna).IsPrime := by
  refine ⟨?_, ?_⟩
  · rw [Ne, Ideal.eq_top_iff_one, mem_smallAbsIdeal_iff]
    simp
  · intro a b hab
    rw [mem_smallAbsIdeal_iff, mem_smallAbsIdeal_iff]
    rw [mem_smallAbsIdeal_iff] at hab
    push_cast at hab
    rw [map_mul] at hab
    by_contra hc
    simp only [not_or, not_lt] at hc
    have := mul_le_mul hc.1 hc.2 zero_le_one (v.nonneg _)
    linarith

include hna in
private theorem exists_unit_mul_eq_integral [CharZero Ω] (z : Ω) (hzi : IsIntegral ℚ z)
    (hz : v z ≤ 1) :
    ∃ b s : 𝓞 Ω, v (s : Ω) = 1 ∧ (s : Ω) * z = b := by
  rcases eq_or_ne z 0 with rfl | hzNe9
  · exact ⟨0, 1, by simp, by simp⟩
  let M : IntermediateField ℚ Ω := IntermediateField.adjoin ℚ {z}
  have : FiniteDimensional ℚ M := IntermediateField.adjoin.finiteDimensional hzi
  have : NumberField M := ⟨⟩
  let ι : 𝓞 M →+* 𝓞 Ω := algebraMap _ _
  have hι : ∀ a : 𝓞 M, ((ι a : 𝓞 Ω) : Ω) = ((a : M) : Ω) := fun _ => rfl
  let Q : Ideal (𝓞 M) := (smallAbsIdeal v hna).comap ι
  have : Q.IsPrime := Ideal.comap_isPrime _ _
  have hQ : ∀ a : 𝓞 M, a ∈ Q ↔ v ((a : M) : Ω) < 1 := fun _ => Iff.rfl
  have hs1 : ∀ s : 𝓞 M, s ∉ Q → v ((s : M) : Ω) = 1 := fun s hs =>
    le_antisymm (valuation_integer_le_one2 v hna (ι s)) (not_lt.mp hs)
  let z' : M := ⟨z, IntermediateField.mem_adjoin_simple_self ℚ z⟩
  have hz' : ((z' : M) : Ω) = z := rfl
  by_cases hQNonneg : Q = ⊥
  · obtain ⟨a, s, hs, har⟩ := IsFractionRing.div_surjective (A := 𝓞 M) z'
    have hsAux4 : s ∉ Q := by
      rw [hQNonneg, Ideal.mem_bot]
      exact nonZeroDivisors.ne_zero hs
    have hsne : (algebraMap (𝓞 M) M s) ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)]
      exact nonZeroDivisors.ne_zero hs
    refine ⟨ι a, ι s, hs1 s hsAux4, ?_⟩
    have h3 : algebraMap (𝓞 M) M s * z' = algebraMap (𝓞 M) M a := by
      rw [← har]; field_simp
    rw [hι, hι, ← hz']
    exact congrArg (fun t : M => (t : Ω)) h3
  let R := Localization.subalgebra.ofField M Q.primeCompl Q.primeCompl_le_nonZeroDivisors
  have : IsDiscreteValuationRing R :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 M) hQNonneg R
  rcases ValuationRing.isInteger_or_isInteger R z' with ⟨r, hr⟩ | ⟨r, hr⟩
  · obtain ⟨a, s, hs, har⟩ := r.2
    refine ⟨ι a, ι s, hs1 s hs, ?_⟩
    have hsne : (algebraMap (𝓞 M) M s) ≠ 0 := by
      intro h0
      apply hs
      change s ∈ Q
      rw [hQ, show ((s : M)) = algebraMap (𝓞 M) M s from rfl, h0]
      simp
    have h2 : (z' : M) = algebraMap (𝓞 M) M a * (algebraMap (𝓞 M) M s)⁻¹ := by
      rw [← hr]; exact har
    have h3 : algebraMap (𝓞 M) M s * z' = algebraMap (𝓞 M) M a := by
      rw [h2]; field_simp
    rw [hι, hι, ← hz']
    exact congrArg (fun t : M => (t : Ω)) h3
  · obtain ⟨a, s, hs, har⟩ := r.2
    have hsne : (algebraMap (𝓞 M) M s) ≠ 0 := by
      intro h0
      apply hs
      change s ∈ Q
      rw [hQ, show ((s : M)) = algebraMap (𝓞 M) M s from rfl, h0]
      simp
    have h2 : (z' : M)⁻¹ = algebraMap (𝓞 M) M a * (algebraMap (𝓞 M) M s)⁻¹ := by
      rw [← hr]; exact har
    have hzPrime2 : z' ≠ 0 := fun h0 => hzNe9 (by rw [← hz', h0]; rfl)
    have h3 : algebraMap (𝓞 M) M a * z' = algebraMap (𝓞 M) M s := by
      have h4 : z' * (z' : M)⁻¹ = 1 := mul_inv_cancel₀ hzPrime2
      rw [h2] at h4
      field_simp at h4
      linear_combination h4
    have hQEstimate : a ∉ Q := by
      intro ha
      have h5 := congrArg (fun t : M => v (t : Ω)) h3
      simp only [IntermediateField.coe_mul, map_mul] at h5
      rw [hs1 s hs] at h5
      rw [hQ] at ha
      have : v ((algebraMap (𝓞 M) M a : M) : Ω) * v (z' : Ω) < 1 := by
        calc _ ≤ v ((algebraMap (𝓞 M) M a : M) : Ω) * 1 :=
              mul_le_mul_of_nonneg_left hz (v.nonneg _)
          _ < 1 := by rw [mul_one]; exact ha
      linarith
    refine ⟨ι s, ι a, hs1 a hQEstimate, ?_⟩
    rw [hι, hι, ← hz']
    exact congrArg (fun t : M => (t : Ω)) h3

include hna in
private theorem galois_sub_lt_one_of_integral [CharZero Ω] (g : Ω →+* Ω)
    (hg : ∀ c : 𝓞 Ω, v (g c - c) < 1) (z : Ω) (hzi : IsIntegral ℚ z) (hz : v z ≤ 1) :
    v (g z - z) < 1 := by
  obtain ⟨b, s, hs, hAtomCount2⟩ := exists_unit_mul_eq_integral v hna z hzi hz
  have hb := valuation_integer_le_one2 v hna b
  have hgs : 1 ≤ v (g s) := by
    have h1 := hna (g s) (s - g s)
    rw [add_sub_cancel, hs] at h1
    have h2 : v ((s : Ω) - g s) < 1 := by
      rw [← neg_sub, map_neg_eq_map]; exact hg s
    rcases le_max_iff.mp h1 with h3 | h3
    · exact h3
    · exact absurd h3 (not_le.mpr h2)
  have key : (s : Ω) * g s * (g z - z) = s * (g b - b) - b * (g s - s) := by
    have hgb : g (b : Ω) = g s * g z := by rw [← hAtomCount2, map_mul]
    rw [hgb, ← hAtomCount2]; ring
  have hlt : v ((s : Ω) * g s * (g z - z)) < 1 := by
    rw [key, sub_eq_add_neg]
    refine lt_of_le_of_lt (hna _ _) (max_lt ?_ ?_)
    · rw [map_mul, hs, one_mul]; exact hg b
    · rw [map_neg_eq_map, map_mul]
      calc v (b : Ω) * v (g s - s) ≤ 1 * v (g s - s) := by gcongr
        _ < 1 := by rw [one_mul]; exact hg s
  rw [map_mul, map_mul, hs, one_mul] at hlt
  by_contra hControl4
  rw [not_lt] at hControl4
  have := mul_le_mul hgs hControl4 zero_le_one (v.nonneg _)
  linarith

end AlgebraicIntegers3

section Profinite

variable {Ω : Type} [Field Ω] (E : Type) [Field E] [Algebra E Ω] [IsGalois E Ω]

omit [IsGalois E Ω] in
private theorem smulCommClass_ringOfIntegers : SMulCommClass (Ω ≃ₐ[E] Ω) (𝓞 E) (𝓞 Ω) where
  smul_comm g a b := by
    apply RingOfIntegers.ext
    change g ((algebraMap E Ω (a : E)) * (b : Ω)) = (algebraMap E Ω (a : E)) * g (b : Ω)
    rw [map_mul, AlgEquiv.commutes]

private theorem isInvariant_ringOfIntegers2 : Algebra.IsInvariant (𝓞 E) (𝓞 Ω) (Ω ≃ₐ[E] Ω) := by
  constructor
  intro b hb
  have hfix : ∀ g : Ω ≃ₐ[E] Ω, g (b : Ω) = b := fun g =>
    congrArg (fun c : 𝓞 Ω => (c : Ω)) (hb g)
  obtain ⟨f, hf⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (b : Ω)).mpr hfix
  have hint : IsIntegral ℤ f := by
    have hb' : IsIntegral ℤ (b : Ω) := b.2
    rw [← hf] at hb'
    exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ E Ω)
      (algebraMap E Ω).injective).mp hb'
  exact ⟨⟨f, hint⟩, RingOfIntegers.ext hf⟩

private theorem continuousSMul_ringOfIntegers [TopologicalSpace (𝓞 Ω)] [DiscreteTopology (𝓞 Ω)] :
    ContinuousSMul (Ω ≃ₐ[E] Ω) (𝓞 Ω) := by
  refine continuousSMul_iff_stabilizer_isOpen.mpr fun b => ?_
  convert stabilizer_isOpen_of_isIntegral (K := E) (b : Ω) using 2
  ext g
  simp only [MulAction.mem_stabilizer_iff]
  exact RingOfIntegers.ext_iff

private theorem exists_galois_conj_of_same_under (P₁ P₂ : Ideal (𝓞 Ω)) [P₁.IsPrime] [P₂.IsPrime]
    (h : P₁.under (𝓞 E) = P₂.under (𝓞 E)) : ∃ g : Ω ≃ₐ[E] Ω, P₂ = g • P₁ := by
  let _ : TopologicalSpace (𝓞 Ω) := ⊥
  have : DiscreteTopology (𝓞 Ω) := ⟨rfl⟩
  have := continuousSMul_ringOfIntegers E (Ω := Ω)
  have := smulCommClass_ringOfIntegers E (Ω := Ω)
  have := isInvariant_ringOfIntegers2 E (Ω := Ω)
  exact Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (A := 𝓞 E)
    (G := Ω ≃ₐ[E] Ω) P₁ P₂ h

private theorem exists_lift_of_residue_automorphism (P : Ideal (𝓞 E)) (Q : Ideal (𝓞 Ω)) [Q.IsPrime]
    [Q.LiesOver P] (ρ : (𝓞 Ω ⧸ Q) ≃ₐ[𝓞 E ⧸ P] (𝓞 Ω ⧸ Q)) :
    ∃ g : Ω ≃ₐ[E] Ω, g • Q = Q ∧
      ∀ b : 𝓞 Ω, Ideal.Quotient.mk Q (g • b) = ρ (Ideal.Quotient.mk Q b) := by
  let _ : TopologicalSpace (𝓞 Ω) := ⊥
  have : DiscreteTopology (𝓞 Ω) := ⟨rfl⟩
  have := continuousSMul_ringOfIntegers E (Ω := Ω)
  have := smulCommClass_ringOfIntegers E (Ω := Ω)
  have := isInvariant_ringOfIntegers2 E (Ω := Ω)
  obtain ⟨g, hg⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite
    (G := Ω ≃ₐ[E] Ω) P Q ρ
  refine ⟨g.1, g.2, fun b => ?_⟩
  rw [← hg]
  rfl

end Profinite

private theorem abs_lt_one_iff_of_sub_lt_one {Ω : Type} [Field Ω] {v : AbsoluteValue Ω ℝ}
    (hna : IsNonarchimedean v) {x y : Ω} (h : v (x - y) < 1) : v x < 1 ↔ v y < 1 := by
  constructor
  · intro hx
    have h1 := hna x (-(x - y))
    rw [map_neg_eq_map, show x + -(x - y) = y by ring] at h1
    exact lt_of_le_of_lt h1 (max_lt hx h)
  · intro hy
    have h1 := hna y (x - y)
    rw [add_sub_cancel] at h1
    exact lt_of_le_of_lt h1 (max_lt hy h)

theorem exists_extension_agreeing_on_normal {F : Type} [Field F] [NumberField F]
    (K N : IntermediateField F (AlgebraicClosure F)) (w : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
    (v : AbsoluteValue (AlgebraicClosure F) ℝ)
    (D : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F))
    (hN' : Normal F N) (hKN : K ≤ N)
    (hWitness : IsDecompositionData w v D) (τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (hAlgIndep8 : τ ∈ K.fixingSubgroup) (hτ : ∀ z ∈ N, v z ≤ 1 → v (τ z - z) < 1) :
    ∃ σ, isInertiaFixing K v σ ∧ ∀ z ∈ N, σ z = τ z := by
  have hna : IsNonarchimedean v := hWitness.1
  have : IsAlgClosure N (AlgebraicClosure F) :=
    (isAlgClosure_iff _ _).mpr ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := F) N⟩
  have : IsGalois N (AlgebraicClosure F) := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  have hMapN : ∀ g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, ∀ z ∈ N, g z ∈ N := by
    intro g z hz
    exact (IntermediateField.normal_iff_forall_map_le'.mp hN') g ⟨z, hz, rfl⟩
  let Q := smallAbsIdeal v hna
  let P : Ideal (𝓞 N) := Q.under (𝓞 N)
  have : Q.LiesOver P := ⟨rfl⟩
  have hcoe : ∀ (g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (b : 𝓞 (AlgebraicClosure F)),
      ((g • b : 𝓞 (AlgebraicClosure F)) : AlgebraicClosure F) = g b := fun _ _ => rfl
  have hAlgebraMapCoe : ∀ a : 𝓞 N, ((algebraMap (𝓞 N) (𝓞 (AlgebraicClosure F)) a :
      𝓞 (AlgebraicClosure F)) : AlgebraicClosure F) = ((a : N) : AlgebraicClosure F) :=
    fun _ => rfl
  have hint : ∀ a : 𝓞 N, v ((a : N) : AlgebraicClosure F) ≤ 1 := fun a =>
    valuation_integer_le_one2 v hna (algebraMap (𝓞 N) (𝓞 (AlgebraicClosure F)) a)
  have hUnderEq : (τ • Q).under (𝓞 N) = Q.under (𝓞 N) := by
    ext a
    rw [Ideal.under_def, Ideal.under_def, Ideal.mem_comap, Ideal.mem_comap,
      Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    change v (((τ⁻¹ • algebraMap (𝓞 N) (𝓞 (AlgebraicClosure F)) a : 𝓞 (AlgebraicClosure F)) :
      AlgebraicClosure F)) < 1 ↔ v ((a : N) : AlgebraicClosure F) < 1
    rw [hcoe, hAlgebraMapCoe]
    have hu : τ⁻¹ ((a : N) : AlgebraicClosure F) ∈ N := hMapN τ⁻¹ _ (a : N).2
    have hu1 : v (τ⁻¹ ((a : N) : AlgebraicClosure F)) ≤ 1 := by
      have := valuation_integer_le_one2 v hna (τ⁻¹ • algebraMap (𝓞 N) (𝓞 (AlgebraicClosure F)) a)
      rwa [hcoe, hAlgebraMapCoe] at this
    have h1 := hτ _ hu hu1
    have h2 : τ (τ⁻¹ ((a : N) : AlgebraicClosure F)) = ((a : N) : AlgebraicClosure F) := by
      change τ (τ.symm _) = _
      exact τ.apply_symm_apply _
    rw [h2] at h1
    exact (abs_lt_one_iff_of_sub_lt_one hna h1).symm
  obtain ⟨δ, hδ⟩ := exists_galois_conj_of_same_under N (τ • Q) Q hUnderEq
  have hres : ∀ (g : AlgebraicClosure F ≃ₐ[N] AlgebraicClosure F)
      (I : Ideal (𝓞 (AlgebraicClosure F))), g.restrictScalars F • I = g • I := by
    intro g I
    ext x
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    rfl
  let γ₁ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F := δ.restrictScalars F * τ
  have hFixQ2 : γ₁ • Q = Q := by
    rw [mul_smul, hres, ← hδ]
  have hGammaOneEq : ∀ z ∈ N, γ₁ z = τ z := by
    intro z hz
    change δ (τ z) = _
    exact δ.commutes ⟨τ z, hMapN τ z hz⟩
  have hMapEq12 : Q = Q.map (MulSemiringAction.toRingEquiv _ (𝓞 (AlgebraicClosure F)) γ₁ :
      𝓞 (AlgebraicClosure F) →+* 𝓞 (AlgebraicClosure F)) := by
    conv_lhs => rw [← hFixQ2]
    rw [Ideal.pointwise_smul_def]
    rfl
  let ρ₀ := Ideal.quotientEquiv Q Q (MulSemiringAction.toRingEquiv _ _ γ₁) hMapEq12
  have hBoundAux : ∀ b, ρ₀ (Ideal.Quotient.mk Q b) = Ideal.Quotient.mk Q (γ₁ • b) := fun _ => rfl
  have hfix : ∀ a : 𝓞 N,
      Ideal.Quotient.mk Q (γ₁ • algebraMap (𝓞 N) (𝓞 (AlgebraicClosure F)) a) =
        Ideal.Quotient.mk Q (algebraMap (𝓞 N) (𝓞 (AlgebraicClosure F)) a) := by
    intro a
    rw [Ideal.Quotient.eq]
    change v ((((γ₁ • algebraMap (𝓞 N) (𝓞 (AlgebraicClosure F)) a) -
      algebraMap (𝓞 N) (𝓞 (AlgebraicClosure F)) a : 𝓞 (AlgebraicClosure F))) :
        AlgebraicClosure F) < 1
    push_cast
    rw [AlgEquiv.smul_def]
    change v (γ₁ ((a : N) : AlgebraicClosure F) - ((a : N) : AlgebraicClosure F)) < 1
    rw [hGammaOneEq _ (a : N).2]
    exact hτ _ (a : N).2 (hint a)
  let ρ : (𝓞 (AlgebraicClosure F) ⧸ Q) ≃ₐ[𝓞 N ⧸ P] (𝓞 (AlgebraicClosure F) ⧸ Q) :=
    AlgEquiv.ofRingEquiv (f := ρ₀) (by
      intro x
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      change ρ₀ (Ideal.Quotient.mk Q (algebraMap _ _ a)) = Ideal.Quotient.mk Q (algebraMap _ _ a)
      rw [hBoundAux, hfix])
  obtain ⟨δ₂, -, hδ₂⟩ := exists_lift_of_residue_automorphism N P Q ρ
  let σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F := (δ₂.restrictScalars F)⁻¹ * γ₁
  have hσ : ∀ z ∈ N, σ z = τ z := by
    intro z hz
    change δ₂.symm (γ₁ z) = _
    rw [hGammaOneEq z hz, AlgEquiv.symm_apply_eq]
    exact (δ₂.commutes ⟨τ z, hMapN τ z hz⟩).symm
  have trivialData2 : ∀ c : 𝓞 (AlgebraicClosure F), v (σ c - c) < 1 := by
    intro c
    have h1 : δ₂ • (σ • c) = γ₁ • c := by
      apply RingOfIntegers.ext
      change δ₂ (δ₂.symm (γ₁ c)) = γ₁ c
      simp
    have h2 : ρ (Ideal.Quotient.mk Q (σ • c)) = ρ (Ideal.Quotient.mk Q c) := by
      rw [← hδ₂, h1]
      rfl
    have h3 := Ideal.Quotient.eq.mp (ρ.injective h2)
    change v (((σ • c - c : 𝓞 (AlgebraicClosure F))) : AlgebraicClosure F) < 1 at h3
    push_cast at h3
    rwa [AlgEquiv.smul_def] at h3
  have : Algebra.IsIntegral ℚ (AlgebraicClosure F) := Algebra.IsIntegral.trans F
  refine ⟨σ, ⟨?_, fun x hx => ?_⟩, hσ⟩
  · rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    rw [hσ x (hKN hx)]
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp hAlgIndep8 x hx
  · exact galois_sub_lt_one_of_integral v hna (σ : AlgebraicClosure F →+* AlgebraicClosure F) trivialData2 x
      (Algebra.IsIntegral.isIntegral x) hx

end ArithmeticResults
